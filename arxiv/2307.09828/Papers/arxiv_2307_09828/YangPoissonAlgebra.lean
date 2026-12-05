module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Meljanac, S. Mignemi, "Realizations of
   the Yang-Poisson model on canonical phase space", arXiv:2307.09828 (v1),
   https://arxiv.org/abs/2307.09828. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# The Yang-Poisson Algebra, Lie-Poisson Realization, Born Duality, and Universal Casimir

Formalization of the algebraic foundations of the Yang-Poisson model on `n`-dimensional Minkowski
spacetime with signature `(-1, 1, ..., 1)` and deformation parameters `α, β : ℝ`.

## Main declarations

- `minkowskiSign`, `minkowskiMetric`, `minkowskiInner`, `minkowskiInner_four_eq`:
  `n`-dimensional Minkowski signature, metric tensor, and inner product, agreeing with
  `PseudoEuclidean.minkowskiInner` when `n = 4`.
- `IsYangPoissonRealization`, `IsYangPoissonRealization.map`,
  `IsYangPoissonRealization.mapEquiv`: predicate for a realization of the Yang-Poisson Poisson
  bracket relations in a commutative `ℝ`-algebra `P`, with projection lemmas and transfer along
  Poisson algebra morphisms.
- `WeightedSkewMatrix`, `YangPoissonLieAlgebra`, `ypM`, `ypX`, `ypP`, `ypH`: explicit matrix
  Lie algebra model of the `(n + 1)(n + 2) / 2`-dimensional Yang-Poisson Lie algebra, proving
  all defining bracket relations and the Jacobi identity for arbitrary `n` and `α, β`.
- `symYpM`, `symYpX`, `symYpP`, `symYpH`, `isYangPoissonRealization_symmetricAlgebra`: canonical
  Lie-Poisson realization on `SymmetricAlgebra ℝ (YangPoissonLieAlgebra n α β)` together with
  non-degeneracy witnesses.
- `bornDualityLieEquiv`, `bornDualityPoissonEquiv`, `IsYangPoissonRealization.bornDuality`:
  Born duality swapping `α ↔ β` and `(xHat, pHat) ↦ (-pHat, xHat)` on the abstract Lie algebra,
  its symmetric Lie-Poisson algebra, and general Poisson realizations.
- `IsYangPoissonRealization.snyder_bracket_p_p`, `IsYangPoissonRealization.snyder_bracket_h_p`,
  `IsYangPoissonRealization.deSitter_bracket_x_x`, `IsYangPoissonRealization.deSitter_bracket_h_x`:
  Snyder (`α = 0`) and de Sitter (`β = 0`) contractions.
- `LorentzLieAlgebra`, `lorentzLieAlgebraEquivSkewAdjoint`, `yangPoissonIsoSO15`: explicit Lie
  algebra isomorphism `YangPoissonLieAlgebra 4 α β ≃ₗ⁅ℝ⁆ LorentzLieAlgebra 6` (`so(1, 5)`) for
  `α ≠ 0` and `β ≠ 0`.
- `yangPoissonCasimir`, `IsYangPoissonRealization.casimir_bracket_M`,
  `IsYangPoissonRealization.casimir_bracket_x`, `IsYangPoissonRealization.casimir_bracket_p`,
  `IsYangPoissonRealization.casimir_bracket_h`, `yangPoissonCasimir_mem_poissonCenter`: universal
  quadratic Casimir invariant and proof that it Poisson-commutes with all generators and lies in
  the Poisson center of `SymmetricAlgebra ℝ (YangPoissonLieAlgebra n α β)`.

## Source correspondence

From `main.tex` (Section 1):
- Minkowski metric convention: `minkowskiSign`, `minkowskiMetric`, `minkowskiInner`,
  `minkowskiInner_four_eq`.
- Yang-Poisson bracket relations: `IsYangPoissonRealization`, `YangPoissonLieAlgebra`,
  `isYangPoissonRealization_symmetricAlgebra`.
- Snyder limit (`α = 0`), de Sitter limit (`β = 0`), Born duality, and `so(1, 5)` isomorphism:
  `bornDualityLieEquiv`, `IsYangPoissonRealization.bornDuality`,
  `IsYangPoissonRealization.snyder_bracket_p_p`,
  `IsYangPoissonRealization.deSitter_bracket_x_x`, `yangPoissonIsoSO15`.
- Universal quadratic invariant: `yangPoissonCasimir` and `yangPoissonCasimir_mem_poissonCenter`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_09828

/-! ### 1. Minkowski Metric in Arbitrary Dimension -/

section MinkowskiMetric

/-- Minkowski diagonal sign `η_{μμ}` on `Fin n`: `-1` for `μ = 0` and `1` for `μ > 0`. -/
def minkowskiSign (n : ℕ) (μ : Fin n) : ℝ := if μ.val = 0 then -1 else 1

/-- Definitional unfolding of `minkowskiSign`. -/
theorem minkowskiSign_def (n : ℕ) (μ : Fin n) :
    minkowskiSign n μ = if μ.val = 0 then -1 else 1 := rfl
/-- Temporal component `minkowskiSign (n + 1) 0 = -1`. -/
@[simp, grind =] theorem minkowskiSign_zero (n : ℕ) : minkowskiSign (n + 1) 0 = -1 := rfl
/-- Spatial components `minkowskiSign (n + 1) μ.succ = 1`. -/
@[simp, grind =] theorem minkowskiSign_succ (n : ℕ) (μ : Fin n) :
    minkowskiSign (n + 1) μ.succ = 1 := rfl
/-- Every entry of `minkowskiSign` squares to `1`. -/
@[simp, grind =] theorem minkowskiSign_sq (n : ℕ) (μ : Fin n) : minkowskiSign n μ ^ 2 = 1 := by
  simp only [minkowskiSign]; split_ifs <;> norm_num
/-- Every entry of `minkowskiSign` satisfies `minkowskiSign n μ * minkowskiSign n μ = 1`. -/
@[simp, grind =] theorem minkowskiSign_mul_self (n : ℕ) (μ : Fin n) :
    minkowskiSign n μ * minkowskiSign n μ = 1 := by
  simp only [minkowskiSign]; split_ifs <;> norm_num
/-- Every entry of `minkowskiSign` is nonzero. -/
theorem minkowskiSign_ne_zero (n : ℕ) (μ : Fin n) : minkowskiSign n μ ≠ 0 := by
  simp only [minkowskiSign]; split_ifs <;> norm_num
/-- `minkowskiSign n` is a causal sign vector in the sense of `PseudoEuclidean`. -/
theorem isCausalSignVec_minkowskiSign (n : ℕ) :
    PseudoEuclidean.IsCausalSignVec (minkowskiSign n) := fun μ ↦ minkowskiSign_sq n μ

/-- Minkowski metric tensor `η_{μν} = diag(-1, 1, ..., 1)` on `Fin n`. -/
def minkowskiMetric (n : ℕ) (μ ν : Fin n) : ℝ := if μ = ν then minkowskiSign n μ else 0

/-- Definitional unfolding of `minkowskiMetric`. -/
theorem minkowskiMetric_def (n : ℕ) (μ ν : Fin n) :
    minkowskiMetric n μ ν = if μ = ν then minkowskiSign n μ else 0 := rfl
/-- Pointwise evaluation of `minkowskiMetric`. -/
@[simp, grind =] theorem minkowskiMetric_apply (n : ℕ) (μ ν : Fin n) :
    minkowskiMetric n μ ν = if μ = ν then minkowskiSign n μ else 0 := rfl
/-- Symmetry `η_{μν} = η_{νμ}` of the Minkowski metric tensor. -/
theorem minkowskiMetric_symm (n : ℕ) (μ ν : Fin n) :
    minkowskiMetric n μ ν = minkowskiMetric n ν μ := by
  by_cases h : μ = ν <;> simp [minkowskiMetric, h, eq_comm]
/-- Diagonal evaluation `minkowskiMetric n μ μ = minkowskiSign n μ`. -/
theorem minkowskiMetric_self (n : ℕ) (μ : Fin n) :
    minkowskiMetric n μ μ = minkowskiSign n μ := by simp [minkowskiMetric]
/-- Off-diagonal vanishing of `minkowskiMetric`. -/
theorem minkowskiMetric_of_ne {n : ℕ} {μ ν : Fin n} (h : μ ≠ ν) :
    minkowskiMetric n μ ν = 0 := by simp [minkowskiMetric, h]

/-- `n`-dimensional Minkowski inner product `⟨u, v⟩ = ∑ μ, minkowskiSign n μ * u μ * v μ`. -/
def minkowskiInner (n : ℕ) (u v : Fin n → ℝ) : ℝ :=
  PseudoEuclidean.signedInner (minkowskiSign n) u v

/-- Definitional unfolding of `minkowskiInner`. -/
theorem minkowskiInner_def (n : ℕ) (u v : Fin n → ℝ) :
    minkowskiInner n u v = PseudoEuclidean.signedInner (minkowskiSign n) u v := rfl
/-- Coordinate sum formula for `minkowskiInner`. -/
@[simp, grind =] theorem minkowskiInner_apply (n : ℕ) (u v : Fin n → ℝ) :
    minkowskiInner n u v = ∑ μ : Fin n, minkowskiSign n μ * u μ * v μ :=
  PseudoEuclidean.signedInner_apply (minkowskiSign n) u v
/-- In dimension `4`, `minkowskiInner 4` coincides with `PseudoEuclidean.minkowskiInner`. -/
theorem minkowskiInner_four_eq : minkowskiInner 4 = PseudoEuclidean.minkowskiInner := by
  ext u v; rw [minkowskiInner_apply, PseudoEuclidean.minkowskiInner_apply, Fin.sum_univ_four]
  simp only [minkowskiSign]; norm_num

end MinkowskiMetric

/-! ### 2. Yang-Poisson Realization Predicate -/

section RealizationPredicate

/-- Predicate asserting that generators `(M, xHat, pHat, h)` in a commutative `ℝ`-algebra `P`
equipped with an `ℝ`-bilinear map `B` satisfy the Yang-Poisson Poisson bracket algebra with
parameters `(α, β)` and `n`-dimensional Minkowski metric `minkowskiMetric n`. -/
def IsYangPoissonRealization {P : Type*} [CommRing P] [Algebra ℝ P]
    (B : P →ₗ[ℝ] P →ₗ[ℝ] P) (n : ℕ) (α β : ℝ)
    (M : Fin n → Fin n → P) (xHat pHat : Fin n → P) (h : P) : Prop :=
  B.IsPoissonBracket ∧ (∀ μ ν, M μ ν = -M ν μ) ∧ (∀ μ ν ρ σ, B (M μ ν) (M ρ σ) =
    minkowskiMetric n μ ρ • M ν σ - minkowskiMetric n μ σ • M ν ρ - minkowskiMetric n ν ρ •
    M μ σ + minkowskiMetric n ν σ • M μ ρ) ∧ (∀ μ ν l, B (M μ ν) (xHat l) =
    minkowskiMetric n μ l • xHat ν - minkowskiMetric n ν l • xHat μ) ∧ (∀ μ ν l,
    B (M μ ν) (pHat l) = minkowskiMetric n μ l • pHat ν - minkowskiMetric n ν l • pHat μ) ∧
    (∀ μ ν, B (xHat μ) (xHat ν) = (β ^ 2) • M μ ν) ∧ (∀ μ ν, B (pHat μ) (pHat ν) =
    (α ^ 2) • M μ ν) ∧ (∀ μ ν, B (xHat μ) (pHat ν) = minkowskiMetric n μ ν • h) ∧
    (∀ μ, B h (xHat μ) = (β ^ 2) • pHat μ) ∧ (∀ μ, B h (pHat μ) = (-α ^ 2) • xHat μ) ∧
    (∀ μ ν, B (M μ ν) h = 0)

/-- Definitional unfolding of `IsYangPoissonRealization`. -/
theorem isYangPoissonRealization_def {P : Type*} [CommRing P] [Algebra ℝ P]
    (B : P →ₗ[ℝ] P →ₗ[ℝ] P) (n : ℕ) (α β : ℝ)
    (M : Fin n → Fin n → P) (xHat pHat : Fin n → P) (h : P) :
    IsYangPoissonRealization B n α β M xHat pHat h =
      (B.IsPoissonBracket ∧ (∀ μ ν, M μ ν = -M ν μ) ∧ (∀ μ ν ρ σ, B (M μ ν) (M ρ σ) =
        minkowskiMetric n μ ρ • M ν σ - minkowskiMetric n μ σ • M ν ρ - minkowskiMetric n ν ρ •
        M μ σ + minkowskiMetric n ν σ • M μ ρ) ∧ (∀ μ ν l, B (M μ ν) (xHat l) =
        minkowskiMetric n μ l • xHat ν - minkowskiMetric n ν l • xHat μ) ∧ (∀ μ ν l,
        B (M μ ν) (pHat l) = minkowskiMetric n μ l • pHat ν - minkowskiMetric n ν l • pHat μ) ∧
        (∀ μ ν, B (xHat μ) (xHat ν) = (β ^ 2) • M μ ν) ∧ (∀ μ ν, B (pHat μ) (pHat ν) =
        (α ^ 2) • M μ ν) ∧ (∀ μ ν, B (xHat μ) (pHat ν) = minkowskiMetric n μ ν • h) ∧
        (∀ μ, B h (xHat μ) = (β ^ 2) • pHat μ) ∧ (∀ μ, B h (pHat μ) = (-α ^ 2) • xHat μ) ∧
        (∀ μ ν, B (M μ ν) h = 0)) := rfl

/-- Equivalence unfolding `IsYangPoissonRealization`. -/
@[simp, grind =] theorem isYangPoissonRealization_iff {P : Type*} [CommRing P] [Algebra ℝ P]
    (B : P →ₗ[ℝ] P →ₗ[ℝ] P) (n : ℕ) (α β : ℝ)
    (M : Fin n → Fin n → P) (xHat pHat : Fin n → P) (h : P) :
    IsYangPoissonRealization B n α β M xHat pHat h ↔
      B.IsPoissonBracket ∧ (∀ μ ν, M μ ν = -M ν μ) ∧ (∀ μ ν ρ σ, B (M μ ν) (M ρ σ) =
        minkowskiMetric n μ ρ • M ν σ - minkowskiMetric n μ σ • M ν ρ - minkowskiMetric n ν ρ •
        M μ σ + minkowskiMetric n ν σ • M μ ρ) ∧ (∀ μ ν l, B (M μ ν) (xHat l) =
        minkowskiMetric n μ l • xHat ν - minkowskiMetric n ν l • xHat μ) ∧ (∀ μ ν l,
        B (M μ ν) (pHat l) = minkowskiMetric n μ l • pHat ν - minkowskiMetric n ν l • pHat μ) ∧
        (∀ μ ν, B (xHat μ) (xHat ν) = (β ^ 2) • M μ ν) ∧ (∀ μ ν, B (pHat μ) (pHat ν) =
        (α ^ 2) • M μ ν) ∧ (∀ μ ν, B (xHat μ) (pHat ν) = minkowskiMetric n μ ν • h) ∧
        (∀ μ, B h (xHat μ) = (β ^ 2) • pHat μ) ∧ (∀ μ, B h (pHat μ) = (-α ^ 2) • xHat μ) ∧
        (∀ μ ν, B (M μ ν) h = 0) := Iff.rfl

namespace IsYangPoissonRealization

section Projections

variable {P : Type*} [CommRing P] [Algebra ℝ P] {B : P →ₗ[ℝ] P →ₗ[ℝ] P}
  {n : ℕ} {α β : ℝ} {M : Fin n → Fin n → P} {xHat pHat : Fin n → P} {h : P}

/-- Underlying Poisson bracket property of a Yang-Poisson realization. -/
theorem isPoissonBracket (hr : IsYangPoissonRealization B n α β M xHat pHat h) :
    B.IsPoissonBracket := hr.1
/-- Antisymmetry `M μ ν = -M ν μ` of the Lorentz generators in a Yang-Poisson realization. -/
theorem lorentz_skew (hr : IsYangPoissonRealization B n α β M xHat pHat h) (μ ν : Fin n) :
    M μ ν = -M ν μ := hr.2.1 μ ν
/-- Lorentz subalgebra bracket `{M_{μν}, M_{ρσ}}`. -/
theorem bracket_M_M (hr : IsYangPoissonRealization B n α β M xHat pHat h) (μ ν ρ σ : Fin n) :
    B (M μ ν) (M ρ σ) = minkowskiMetric n μ ρ • M ν σ - minkowskiMetric n μ σ • M ν ρ -
      minkowskiMetric n ν ρ • M μ σ + minkowskiMetric n ν σ • M μ ρ := hr.2.2.1 μ ν ρ σ
/-- Lorentz vector action `{M_{μν}, xHat_l}` on position generators. -/
theorem bracket_M_x (hr : IsYangPoissonRealization B n α β M xHat pHat h) (μ ν l : Fin n) :
    B (M μ ν) (xHat l) = minkowskiMetric n μ l • xHat ν - minkowskiMetric n ν l • xHat μ :=
  hr.2.2.2.1 μ ν l
/-- Lorentz vector action `{M_{μν}, pHat_l}` on momentum generators. -/
theorem bracket_M_p (hr : IsYangPoissonRealization B n α β M xHat pHat h) (μ ν l : Fin n) :
    B (M μ ν) (pHat l) = minkowskiMetric n μ l • pHat ν - minkowskiMetric n ν l • pHat μ :=
  hr.2.2.2.2.1 μ ν l
/-- Noncommutative position bracket `{xHat_μ, xHat_ν} = β^2 M_{μν}`. -/
theorem bracket_x_x (hr : IsYangPoissonRealization B n α β M xHat pHat h) (μ ν : Fin n) :
    B (xHat μ) (xHat ν) = (β ^ 2) • M μ ν := hr.2.2.2.2.2.1 μ ν
/-- Noncommutative momentum bracket `{pHat_μ, pHat_ν} = α^2 M_{μν}`. -/
theorem bracket_p_p (hr : IsYangPoissonRealization B n α β M xHat pHat h) (μ ν : Fin n) :
    B (pHat μ) (pHat ν) = (α ^ 2) • M μ ν := hr.2.2.2.2.2.2.1 μ ν
/-- Deformed canonical bracket `{xHat_μ, pHat_ν} = η_{μν} h`. -/
theorem bracket_x_p (hr : IsYangPoissonRealization B n α β M xHat pHat h) (μ ν : Fin n) :
    B (xHat μ) (pHat ν) = minkowskiMetric n μ ν • h := hr.2.2.2.2.2.2.2.1 μ ν
/-- Reversed deformed canonical bracket `{pHat_μ, xHat_ν} = -η_{μν} h`. -/
theorem bracket_p_x (hr : IsYangPoissonRealization B n α β M xHat pHat h) (μ ν : Fin n) :
    B (pHat μ) (xHat ν) = -(minkowskiMetric n μ ν • h) := by
  rw [hr.isPoissonBracket.skew, hr.bracket_x_p ν μ, minkowskiMetric_symm]
/-- Bracket `{h, xHat_μ} = β^2 pHat_μ`. -/
theorem bracket_h_x (hr : IsYangPoissonRealization B n α β M xHat pHat h) (μ : Fin n) :
    B h (xHat μ) = (β ^ 2) • pHat μ := hr.2.2.2.2.2.2.2.2.1 μ
/-- Reversed bracket `{xHat_μ, h} = -β^2 pHat_μ`. -/
theorem bracket_x_h (hr : IsYangPoissonRealization B n α β M xHat pHat h) (μ : Fin n) :
    B (xHat μ) h = -((β ^ 2) • pHat μ) := by rw [hr.isPoissonBracket.skew, hr.bracket_h_x]
/-- Bracket `{h, pHat_μ} = -α^2 xHat_μ`. -/
theorem bracket_h_p (hr : IsYangPoissonRealization B n α β M xHat pHat h) (μ : Fin n) :
    B h (pHat μ) = (-α ^ 2) • xHat μ := hr.2.2.2.2.2.2.2.2.2.1 μ
/-- Reversed bracket `{pHat_μ, h} = α^2 xHat_μ`. -/
theorem bracket_p_h (hr : IsYangPoissonRealization B n α β M xHat pHat h) (μ : Fin n) :
    B (pHat μ) h = (α ^ 2) • xHat μ := by
  rw [hr.isPoissonBracket.skew, hr.bracket_h_p, ← neg_smul, neg_neg]
/-- Centrality `{M_{μν}, h} = 0` of `h` under Lorentz generators. -/
theorem bracket_M_h (hr : IsYangPoissonRealization B n α β M xHat pHat h) (μ ν : Fin n) :
    B (M μ ν) h = 0 := hr.2.2.2.2.2.2.2.2.2.2 μ ν
/-- Reversed centrality `{h, M_{μν}} = 0`. -/
theorem bracket_h_M (hr : IsYangPoissonRealization B n α β M xHat pHat h) (μ ν : Fin n) :
    B h (M μ ν) = 0 := by rw [hr.isPoissonBracket.skew, hr.bracket_M_h, neg_zero]

end Projections

/-- Pushforward of a Yang-Poisson realization along a Poisson `ℝ`-algebra morphism `φ` into a
Poisson algebra `(P₂, B₂)`. -/
theorem map {P₁ P₂ : Type*} [CommRing P₁] [Algebra ℝ P₁] [CommRing P₂] [Algebra ℝ P₂]
    {B₁ : P₁ →ₗ[ℝ] P₁ →ₗ[ℝ] P₁} {B₂ : P₂ →ₗ[ℝ] P₂ →ₗ[ℝ] P₂}
    {n : ℕ} {α β : ℝ} {M : Fin n → Fin n → P₁} {xHat pHat : Fin n → P₁} {h : P₁}
    (hr : IsYangPoissonRealization B₁ n α β M xHat pHat h)
    (hB₂ : B₂.IsPoissonBracket) {φ : P₁ →ₐ[ℝ] P₂} (hφ : LinearMap.IsPoissonAlgHom B₁ B₂ φ) :
    IsYangPoissonRealization B₂ n α β
      (fun μ ν ↦ φ (M μ ν)) (fun μ ↦ φ (xHat μ)) (fun μ ↦ φ (pHat μ)) (φ h) := by
  rw [LinearMap.isPoissonAlgHom_iff] at hφ
  refine ⟨hB₂, fun μ ν ↦ ?_, fun μ ν ρ σ ↦ ?_, fun μ ν l ↦ ?_, fun μ ν l ↦ ?_,
    fun μ ν ↦ ?_, fun μ ν ↦ ?_, fun μ ν ↦ ?_, fun μ ↦ ?_, fun μ ↦ ?_, fun μ ν ↦ ?_⟩
  · dsimp only; rw [hr.lorentz_skew μ ν, map_neg]
  · dsimp only; rw [← hφ, hr.bracket_M_M, map_add, map_sub, map_sub,
      map_smul, map_smul, map_smul, map_smul]
  · dsimp only; rw [← hφ, hr.bracket_M_x, map_sub, map_smul, map_smul]
  · dsimp only; rw [← hφ, hr.bracket_M_p, map_sub, map_smul, map_smul]
  · dsimp only; rw [← hφ, hr.bracket_x_x, map_smul]
  · dsimp only; rw [← hφ, hr.bracket_p_p, map_smul]
  · dsimp only; rw [← hφ, hr.bracket_x_p, map_smul]
  · dsimp only; rw [← hφ, hr.bracket_h_x, map_smul]
  · dsimp only; rw [← hφ, hr.bracket_h_p, map_smul]
  · dsimp only; rw [← hφ, hr.bracket_M_h, map_zero]

/-- Transport of a Yang-Poisson realization along a Poisson `ℝ`-algebra isomorphism `φ`. -/
theorem mapEquiv {P₁ P₂ : Type*} [CommRing P₁] [Algebra ℝ P₁] [CommRing P₂] [Algebra ℝ P₂]
    {B₁ : P₁ →ₗ[ℝ] P₁ →ₗ[ℝ] P₁} {B₂ : P₂ →ₗ[ℝ] P₂ →ₗ[ℝ] P₂}
    {n : ℕ} {α β : ℝ} {M : Fin n → Fin n → P₁} {xHat pHat : Fin n → P₁} {h : P₁}
    (hr : IsYangPoissonRealization B₁ n α β M xHat pHat h)
    (φ : P₁ ≃ₐ[ℝ] P₂) (hφ : LinearMap.IsPoissonAlgHom B₁ B₂ φ.toAlgHom) :
    IsYangPoissonRealization B₂ n α β
      (fun μ ν ↦ φ (M μ ν)) (fun μ ↦ φ (xHat μ)) (fun μ ↦ φ (pHat μ)) (φ h) := by
  have hB₁ := hr.isPoissonBracket; have hφ' := hφ; rw [LinearMap.isPoissonAlgHom_iff] at hφ'
  have hB₂ : B₂.IsPoissonBracket := by
    rw [LinearMap.isPoissonBracket_iff]
    refine ⟨fun f ↦ ?_, fun f g k ↦ ?_, fun f g k ↦ ?_⟩
    · obtain ⟨f', rfl⟩ := φ.surjective f; change B₂ (φ.toAlgHom f') (φ.toAlgHom f') = 0
      rw [← hφ' f' f', hB₁.apply_self, map_zero]
    · obtain ⟨f', rfl⟩ := φ.surjective f
      obtain ⟨g', rfl⟩ := φ.surjective g; obtain ⟨k', rfl⟩ := φ.surjective k
      change B₂ (φ.toAlgHom f') (B₂ (φ.toAlgHom g') (φ.toAlgHom k')) +
        B₂ (φ.toAlgHom g') (B₂ (φ.toAlgHom k') (φ.toAlgHom f')) +
        B₂ (φ.toAlgHom k') (B₂ (φ.toAlgHom f') (φ.toAlgHom g')) = 0
      rw [← hφ' g' k', ← hφ' f' (B₁ g' k'), ← hφ' k' f', ← hφ' g' (B₁ k' f'),
        ← hφ' f' g', ← hφ' k' (B₁ f' g'), ← map_add, ← map_add, hB₁.jacobi, map_zero]
    · obtain ⟨f', rfl⟩ := φ.surjective f
      obtain ⟨g', rfl⟩ := φ.surjective g; obtain ⟨k', rfl⟩ := φ.surjective k
      change B₂ (φ.toAlgHom f') (φ.toAlgHom g' * φ.toAlgHom k') =
        B₂ (φ.toAlgHom f') (φ.toAlgHom g') * φ.toAlgHom k' +
        φ.toAlgHom g' * B₂ (φ.toAlgHom f') (φ.toAlgHom k')
      rw [← map_mul, ← hφ' f' (g' * k'), hB₁.leibniz_right, map_add, map_mul, map_mul,
        hφ' f' g', hφ' f' k']
  exact hr.map hB₂ hφ

end IsYangPoissonRealization

end RealizationPredicate

/-! ### 3. Abstract Yang-Poisson Lie Algebra and Lie-Poisson Realization -/

/-- Real skew-symmetric `d × d` matrices equipped with the weighted commutator bracket
`A * Matrix.diagonal ε * B - B * Matrix.diagonal ε * A`. -/
@[ext]
structure WeightedSkewMatrix {d : ℕ} (ε : Fin d → ℝ) where
  /-- Underlying `d × d` real matrix. -/
  val : Matrix (Fin d) (Fin d) ℝ
  /-- Skew-symmetry condition `valᵀ = -val`. -/
  skew : valᵀ = -val

namespace WeightedSkewMatrix

variable {d : ℕ} {ε : Fin d → ℝ}

instance : Zero (WeightedSkewMatrix ε) := ⟨⟨0, by simp⟩⟩

instance : Add (WeightedSkewMatrix ε) := ⟨fun A B ↦ ⟨A.val + B.val, by
  ext i j; simp only [Matrix.transpose_add, Matrix.add_apply, Matrix.neg_apply, A.skew, B.skew]
  ring⟩⟩

instance : Neg (WeightedSkewMatrix ε) :=
  ⟨fun A ↦ ⟨-A.val, by simp [Matrix.transpose_neg, A.skew]⟩⟩

instance : Sub (WeightedSkewMatrix ε) := ⟨fun A B ↦ ⟨A.val - B.val, by
  ext i j; simp only [Matrix.transpose_sub, Matrix.sub_apply, Matrix.neg_apply, A.skew, B.skew]
  ring⟩⟩

instance : SMul ℝ (WeightedSkewMatrix ε) :=
  ⟨fun r A ↦ ⟨r • A.val, by rw [Matrix.transpose_smul, A.skew, smul_neg]⟩⟩

@[simp] theorem val_zero : (0 : WeightedSkewMatrix ε).val = 0 := rfl
@[simp] theorem val_add (A B : WeightedSkewMatrix ε) : (A + B).val = A.val + B.val := rfl
@[simp] theorem val_neg (A : WeightedSkewMatrix ε) : (-A).val = -A.val := rfl
@[simp] theorem val_sub (A B : WeightedSkewMatrix ε) : (A - B).val = A.val - B.val := rfl
@[simp] theorem val_smul (r : ℝ) (A : WeightedSkewMatrix ε) : (r • A).val = r • A.val := rfl

instance : AddCommGroup (WeightedSkewMatrix ε) where
  add_assoc A B C := by ext1; simp [add_assoc]
  zero_add A := by ext1; simp
  add_zero A := by ext1; simp
  nsmul n A := ⟨n • A.val, by rw [Matrix.transpose_smul, A.skew, smul_neg]⟩
  nsmul_zero A := by ext i j; exact zero_nsmul (A.val i j)
  nsmul_succ n A := by ext i j; exact succ_nsmul (A.val i j) n
  zsmul z A := ⟨z • A.val, by rw [Matrix.transpose_smul, A.skew, smul_neg]⟩
  zsmul_zero' A := by ext i j; exact zero_zsmul (A.val i j)
  zsmul_succ' n A := by
    ext i j; change ((n + 1 : ℕ) : ℤ) • A.val i j = (n : ℤ) • A.val i j + A.val i j
    rw [natCast_zsmul, natCast_zsmul]; exact succ_nsmul (A.val i j) n
  zsmul_neg' n A := by
    ext i j; change Int.negSucc n • A.val i j = -(((n + 1 : ℕ) : ℤ) • A.val i j)
    simp only [zsmul_eq_mul, Int.cast_negSucc]; push_cast; ring
  neg_add_cancel A := by ext1; simp
  add_comm A B := by ext1; simp [add_comm]
  sub_eq_add_neg A B := by ext1; simp [sub_eq_add_neg]

@[simp] theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → WeightedSkewMatrix ε) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance : Module ℝ (WeightedSkewMatrix ε) where
  one_smul A := by ext1; simp
  mul_smul r s A := by ext1; simp [mul_smul]
  smul_zero r := by ext1; simp
  smul_add r A B := by ext1; simp [smul_add]
  add_smul r s A := by ext1; simp [add_smul]
  zero_smul A := by ext1; simp

instance : Bracket (WeightedSkewMatrix ε) (WeightedSkewMatrix ε) :=
  ⟨fun A B ↦ ⟨A.val * Matrix.diagonal ε * B.val - B.val * Matrix.diagonal ε * A.val, by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, A.skew, B.skew]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_sub, Matrix.mul_assoc]⟩⟩

@[simp] theorem val_lie (A B : WeightedSkewMatrix ε) :
    ⁅A, B⁆.val = A.val * Matrix.diagonal ε * B.val - B.val * Matrix.diagonal ε * A.val := rfl

instance : LieRing (WeightedSkewMatrix ε) where
  add_lie A B C := by ext1; simp only [val_lie, val_add]; noncomm_ring
  lie_add A B C := by ext1; simp only [val_lie, val_add]; noncomm_ring
  lie_self A := by ext1; simp only [val_lie, val_zero]; noncomm_ring
  leibniz_lie A B C := by ext1; simp only [val_lie, val_add]; noncomm_ring

instance : LieAlgebra ℝ (WeightedSkewMatrix ε) where
  lie_smul r A B := by
    ext1; simp only [val_lie, val_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- Elementary antisymmetric generator `E_{ab}` with `1` at `(a, b)` and `-1` at `(b, a)`. -/
def skewElem (ε : Fin d → ℝ) (a b : Fin d) : WeightedSkewMatrix ε where
  val := Matrix.of fun i j : Fin d ↦ (if i = a then (1 : ℝ) else 0) *
    (if j = b then 1 else 0) - (if i = b then 1 else 0) * (if j = a then 1 else 0)
  skew := by ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]; ring

@[simp] theorem skewElem_apply (ε : Fin d → ℝ) (a b i j : Fin d) :
    (skewElem ε a b).val i j =
      (if i = a then (1 : ℝ) else 0) * (if j = b then 1 else 0) -
      (if i = b then 1 else 0) * (if j = a then 1 else 0) := rfl

theorem skewElem_swap (ε : Fin d → ℝ) (a b : Fin d) : skewElem ε b a = -skewElem ε a b := by
  ext i j; simp only [val_neg, Matrix.neg_apply, skewElem_apply]; ring

@[simp] theorem skewElem_self (ε : Fin d → ℝ) (a : Fin d) : skewElem ε a a = 0 := by
  ext i j; simp only [val_zero, Matrix.zero_apply, skewElem_apply, sub_self]

private lemma sum_kd_mul_weight_kd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (x y : ι) :
    ∑ k : ι, (if k = x then (1 : ℝ) else 0) * w k * (if k = y then 1 else 0) =
      (if x = y then w x else 0) := by
  rw [Finset.sum_eq_single x]
  · by_cases hxy : x = y <;> simp [hxy]
  · intro k _ hkx; simp [hkx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma mul_diag_skewElem_entry (ε : Fin d → ℝ) (a b c d' i j : Fin d) :
    ((skewElem ε a b).val * Matrix.diagonal ε * (skewElem ε c d').val) i j =
      (if i = a then (1 : ℝ) else 0) * (if j = d' then 1 else 0) * (if b = c then ε b else 0) -
      (if i = a then (1 : ℝ) else 0) * (if j = c then 1 else 0) * (if b = d' then ε b else 0) -
      (if i = b then (1 : ℝ) else 0) * (if j = d' then 1 else 0) * (if a = c then ε a else 0) +
      (if i = b then (1 : ℝ) else 0) * (if j = c then 1 else 0) * (if a = d' then ε a else 0) := by
  rw [Matrix.mul_apply]
  let δ : Fin d → Fin d → ℝ := fun u v ↦ if u = v then 1 else 0
  have h1 : ∀ k : Fin d,
      ((skewElem ε a b).val * Matrix.diagonal ε) i k * (skewElem ε c d').val k j =
      (δ i a * δ j d') * (δ k b * ε k * δ k c) - (δ i a * δ j c) * (δ k b * ε k * δ k d') -
      (δ i b * δ j d') * (δ k a * ε k * δ k c) + (δ i b * δ j c) * (δ k a * ε k * δ k d') :=
    fun k ↦ by rw [Matrix.mul_diagonal, skewElem_apply, skewElem_apply]; simp only [δ]; ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [δ, sum_kd_mul_weight_kd]

private lemma ite_weight_symm (ε : Fin d → ℝ) (x y : Fin d) :
    (if x = y then ε x else 0) = (if y = x then ε y else 0) := by
  by_cases h : x = y <;> simp [h, eq_comm]

/-- Universal Lie bracket formula for elementary antisymmetric generators `skewElem ε a b`. -/
theorem bracket_skewElem (ε : Fin d → ℝ) (a b c d' : Fin d) :
    ⁅skewElem ε a b, skewElem ε c d'⁆ =
      (if b = c then ε b else 0) • skewElem ε a d' -
      (if b = d' then ε b else 0) • skewElem ε a c -
      (if a = c then ε a else 0) • skewElem ε b d' +
      (if a = d' then ε a else 0) • skewElem ε b c := by
  ext i j; simp only [val_lie, Matrix.sub_apply, val_add, val_sub, val_smul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, skewElem_apply]
  rw [mul_diag_skewElem_entry, mul_diag_skewElem_entry,
    ite_weight_symm ε d' a, ite_weight_symm ε d' b, ite_weight_symm ε c a, ite_weight_symm ε c b]
  ring

/-- Every skew-symmetric matrix in `WeightedSkewMatrix ε` lies in the `ℝ`-span of the elementary
generators `skewElem ε a b`. -/
theorem eq_sum_skewElem (ε : Fin d → ℝ) (A : WeightedSkewMatrix ε) :
    A = ∑ a : Fin d, ∑ b : Fin d, ((1 / 2 : ℝ) * A.val a b) • skewElem ε a b := by
  ext i j
  simp only [val_sum, val_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, skewElem_apply]
  have hterm : ∀ a b : Fin d, (1 / 2 : ℝ) * A.val a b *
      ((if i = a then (1 : ℝ) else 0) * (if j = b then 1 else 0) -
       (if i = b then 1 else 0) * (if j = a then 1 else 0)) =
      (1 / 2 : ℝ) * ((if i = a then 1 else 0) * ((if j = b then 1 else 0) * A.val a b)) -
      (1 / 2 : ℝ) * ((if i = b then 1 else 0) * ((if j = a then 1 else 0) * A.val a b)) :=
    fun a b ↦ by ring
  have hmul : ∀ F : Fin d → Fin d → ℝ, (∑ a : Fin d, ∑ b : Fin d, (1 / 2 : ℝ) * F a b) =
      (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, F a b := fun F ↦ by simp_rw [← Finset.mul_sum]
  simp_rw [hterm, Finset.sum_sub_distrib, hmul]
  have hs1 : ∑ a : Fin d, ∑ b : Fin d, (if i = a then (1 : ℝ) else 0) *
      ((if j = b then 1 else 0) * A.val a b) = A.val i j := by simp
  have hs2 : ∑ a : Fin d, ∑ b : Fin d, (if i = b then (1 : ℝ) else 0) *
      ((if j = a then 1 else 0) * A.val a b) = A.val j i := by rw [Finset.sum_comm]; simp
  have hskew : A.val j i = -A.val i j := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun A.skew i) j
  rw [hs1, hs2, hskew]; ring

end WeightedSkewMatrix

/-- Diagonal weight vector `(-1, 1, ..., 1, β^2, α^2)` on `Fin (n + 2)` defining the
Yang-Poisson Lie algebra bracket. -/
def yangPoissonWeights (n : ℕ) (α β : ℝ) : Fin (n + 2) → ℝ :=
  Fin.append (minkowskiSign n) ![β ^ 2, α ^ 2]

@[simp] theorem yangPoissonWeights_castAdd (n : ℕ) (α β : ℝ) (μ : Fin n) :
    yangPoissonWeights n α β (Fin.castAdd 2 μ) = minkowskiSign n μ :=
  Fin.append_left (minkowskiSign n) ![β ^ 2, α ^ 2] μ
@[simp] theorem yangPoissonWeights_natAdd_zero (n : ℕ) (α β : ℝ) :
    yangPoissonWeights n α β (Fin.natAdd n 0) = β ^ 2 :=
  Fin.append_right (minkowskiSign n) ![β ^ 2, α ^ 2] 0
@[simp] theorem yangPoissonWeights_natAdd_one (n : ℕ) (α β : ℝ) :
    yangPoissonWeights n α β (Fin.natAdd n 1) = α ^ 2 :=
  Fin.append_right (minkowskiSign n) ![β ^ 2, α ^ 2] 1

/-- The abstract `(n + 1)(n + 2) / 2`-dimensional Yang-Poisson Lie algebra over `ℝ` with
deformation parameters `(α, β)`. -/
abbrev YangPoissonLieAlgebra (n : ℕ) (α β : ℝ) : Type :=
  WeightedSkewMatrix (yangPoissonWeights n α β)

section YangPoissonGenerators

variable (n : ℕ) (α β : ℝ)

/-- Lorentz generator `M_{μν}` in `YangPoissonLieAlgebra n α β`. -/
def ypM (μ ν : Fin n) : YangPoissonLieAlgebra n α β :=
  -WeightedSkewMatrix.skewElem (yangPoissonWeights n α β) (Fin.castAdd 2 μ) (Fin.castAdd 2 ν)
/-- Noncommutative position generator `xHat_μ` in `YangPoissonLieAlgebra n α β`. -/
def ypX (μ : Fin n) : YangPoissonLieAlgebra n α β :=
  WeightedSkewMatrix.skewElem (yangPoissonWeights n α β) (Fin.castAdd 2 μ) (Fin.natAdd n 0)
/-- Noncommutative momentum generator `pHat_μ` in `YangPoissonLieAlgebra n α β`. -/
def ypP (μ : Fin n) : YangPoissonLieAlgebra n α β :=
  WeightedSkewMatrix.skewElem (yangPoissonWeights n α β) (Fin.castAdd 2 μ) (Fin.natAdd n 1)
/-- Scalar central-extension generator `h` in `YangPoissonLieAlgebra n α β`. -/
def ypH : YangPoissonLieAlgebra n α β :=
  WeightedSkewMatrix.skewElem (yangPoissonWeights n α β) (Fin.natAdd n 1) (Fin.natAdd n 0)

private lemma castAdd_ne_natAdd (μ : Fin n) (a : Fin 2) :
    Fin.castAdd 2 μ ≠ Fin.natAdd n a := by
  intro h; have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
private lemma natAdd_ne_castAdd (a : Fin 2) (μ : Fin n) :
    Fin.natAdd n a ≠ Fin.castAdd 2 μ := (castAdd_ne_natAdd n μ a).symm
private lemma natAdd_zero_ne_one : (Fin.natAdd n 0 : Fin (n + 2)) ≠ Fin.natAdd n 1 := by
  intro h; simpa using congrArg Fin.val h
private lemma natAdd_one_ne_zero : (Fin.natAdd n 1 : Fin (n + 2)) ≠ Fin.natAdd n 0 :=
  (natAdd_zero_ne_one n).symm

/-- Antisymmetry `ypM n α β μ ν = -ypM n α β ν μ`. -/
theorem ypM_skew (μ ν : Fin n) : ypM n α β μ ν = -ypM n α β ν μ := by
  rw [ypM, ypM, WeightedSkewMatrix.skewElem_swap, neg_neg]

/-- Lorentz Lie bracket `⁅M_{μν}, M_{ρσ}⁆` in `YangPoissonLieAlgebra n α β`. -/
theorem lie_ypM_ypM (μ ν ρ σ : Fin n) :
    ⁅ypM n α β μ ν, ypM n α β ρ σ⁆ =
      minkowskiMetric n μ ρ • ypM n α β ν σ - minkowskiMetric n μ σ • ypM n α β ν ρ -
      minkowskiMetric n ν ρ • ypM n α β μ σ + minkowskiMetric n ν σ • ypM n α β μ ρ := by
  simp only [ypM, neg_lie, lie_neg, neg_neg, WeightedSkewMatrix.bracket_skewElem,
    Fin.castAdd_inj, yangPoissonWeights_castAdd, ← minkowskiMetric_apply, smul_neg]; abel

/-- Lorentz Lie bracket `⁅M_{μν}, xHat_l⁆` in `YangPoissonLieAlgebra n α β`. -/
theorem lie_ypM_ypX (μ ν l : Fin n) :
    ⁅ypM n α β μ ν, ypX n α β l⁆ =
      minkowskiMetric n μ l • ypX n α β ν - minkowskiMetric n ν l • ypX n α β μ := by
  simp only [ypM, ypX, neg_lie, WeightedSkewMatrix.bracket_skewElem, Fin.castAdd_inj,
    castAdd_ne_natAdd, ite_false, zero_smul, sub_zero, add_zero, yangPoissonWeights_castAdd,
    ← minkowskiMetric_apply]; abel

/-- Lorentz Lie bracket `⁅M_{μν}, pHat_l⁆` in `YangPoissonLieAlgebra n α β`. -/
theorem lie_ypM_ypP (μ ν l : Fin n) :
    ⁅ypM n α β μ ν, ypP n α β l⁆ =
      minkowskiMetric n μ l • ypP n α β ν - minkowskiMetric n ν l • ypP n α β μ := by
  simp only [ypM, ypP, neg_lie, WeightedSkewMatrix.bracket_skewElem, Fin.castAdd_inj,
    castAdd_ne_natAdd, ite_false, zero_smul, sub_zero, add_zero, yangPoissonWeights_castAdd,
    ← minkowskiMetric_apply]; abel

/-- Position Lie bracket `⁅xHat_μ, xHat_ν⁆ = β^2 M_{μν}` in `YangPoissonLieAlgebra n α β`. -/
theorem lie_ypX_ypX (μ ν : Fin n) :
    ⁅ypX n α β μ, ypX n α β ν⁆ = (β ^ 2) • ypM n α β μ ν := by
  simp only [ypX, ypM, WeightedSkewMatrix.bracket_skewElem, castAdd_ne_natAdd, natAdd_ne_castAdd,
    ite_true, ite_false, WeightedSkewMatrix.skewElem_self, zero_smul, smul_zero, sub_zero,
    add_zero, yangPoissonWeights_natAdd_zero, zero_sub, smul_neg]

/-- Momentum Lie bracket `⁅pHat_μ, pHat_ν⁆ = α^2 M_{μν}` in `YangPoissonLieAlgebra n α β`. -/
theorem lie_ypP_ypP (μ ν : Fin n) :
    ⁅ypP n α β μ, ypP n α β ν⁆ = (α ^ 2) • ypM n α β μ ν := by
  simp only [ypP, ypM, WeightedSkewMatrix.bracket_skewElem, castAdd_ne_natAdd, natAdd_ne_castAdd,
    ite_true, ite_false, WeightedSkewMatrix.skewElem_self, zero_smul, smul_zero, sub_zero,
    add_zero, yangPoissonWeights_natAdd_one, zero_sub, smul_neg]

/-- Mixed Lie bracket `⁅xHat_μ, pHat_ν⁆ = η_{μν} h` in `YangPoissonLieAlgebra n α β`. -/
theorem lie_ypX_ypP (μ ν : Fin n) :
    ⁅ypX n α β μ, ypP n α β ν⁆ = minkowskiMetric n μ ν • ypH n α β := by
  simp only [ypX, ypP, ypH, WeightedSkewMatrix.bracket_skewElem, natAdd_zero_ne_one,
    castAdd_ne_natAdd, natAdd_ne_castAdd, Fin.castAdd_inj, ite_false, zero_smul, sub_zero,
    add_zero, yangPoissonWeights_castAdd, ← minkowskiMetric_apply]
  rw [zero_sub, WeightedSkewMatrix.skewElem_swap _ (Fin.natAdd n 1) (Fin.natAdd n 0),
    smul_neg, neg_neg]

/-- Bracket `⁅h, xHat_μ⁆ = β^2 pHat_μ` in `YangPoissonLieAlgebra n α β`. -/
theorem lie_ypH_ypX (μ : Fin n) :
    ⁅ypH n α β, ypX n α β μ⁆ = (β ^ 2) • ypP n α β μ := by
  simp only [ypH, ypX, ypP, WeightedSkewMatrix.bracket_skewElem, natAdd_ne_castAdd,
    natAdd_one_ne_zero, ite_true, ite_false, zero_smul, sub_zero, add_zero,
    yangPoissonWeights_natAdd_zero]
  rw [zero_sub, WeightedSkewMatrix.skewElem_swap _ (Fin.castAdd 2 μ) (Fin.natAdd n 1),
    smul_neg, neg_neg]

/-- Bracket `⁅h, pHat_μ⁆ = -α^2 xHat_μ` in `YangPoissonLieAlgebra n α β`. -/
theorem lie_ypH_ypP (μ : Fin n) :
    ⁅ypH n α β, ypP n α β μ⁆ = (-α ^ 2) • ypX n α β μ := by
  simp only [ypH, ypP, ypX, WeightedSkewMatrix.bracket_skewElem, natAdd_ne_castAdd,
    natAdd_zero_ne_one, ite_true, ite_false, zero_smul, sub_zero, yangPoissonWeights_natAdd_one]
  rw [zero_add, WeightedSkewMatrix.skewElem_swap _ (Fin.castAdd 2 μ) (Fin.natAdd n 0),
    smul_neg, ← neg_smul]

/-- Centrality `⁅M_{μν}, h⁆ = 0` in `YangPoissonLieAlgebra n α β`. -/
theorem lie_ypM_ypH (μ ν : Fin n) : ⁅ypM n α β μ ν, ypH n α β⁆ = 0 := by
  simp only [ypM, ypH, neg_lie, WeightedSkewMatrix.bracket_skewElem,
    castAdd_ne_natAdd, ite_false, zero_smul, sub_zero, add_zero, neg_zero]

/-- Spanning property: every element of `YangPoissonLieAlgebra n α β` lies in the `ℝ`-linear span
of the canonical generators `ypM`, `ypX`, `ypP`, `ypH`. -/
theorem mem_span_ypGenerators (A : YangPoissonLieAlgebra n α β) :
    A ∈ Submodule.span ℝ
      (Set.range (fun p : Fin n × Fin n ↦ ypM n α β p.1 p.2) ∪
       Set.range (ypX n α β) ∪ Set.range (ypP n α β) ∪ {ypH n α β}) := by
  set S := Submodule.span ℝ (Set.range (fun p : Fin n × Fin n ↦ ypM n α β p.1 p.2) ∪
    Set.range (ypX n α β) ∪ Set.range (ypP n α β) ∪ {ypH n α β})
  have hM : ∀ μ ν : Fin n, ypM n α β μ ν ∈ S :=
    fun μ ν ↦ Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨(μ, ν), rfl⟩)))
  have hX : ∀ μ : Fin n, ypX n α β μ ∈ S :=
    fun μ ↦ Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨μ, rfl⟩)))
  have hP : ∀ μ : Fin n, ypP n α β μ ∈ S :=
    fun μ ↦ Submodule.subset_span (Or.inl (Or.inr ⟨μ, rfl⟩))
  have hH : ypH n α β ∈ S := Submodule.subset_span (Or.inr rfl)
  have helem : ∀ a b : Fin (n + 2),
      WeightedSkewMatrix.skewElem (yangPoissonWeights n α β) a b ∈ S := by
    intro a b; induction a using Fin.addCases with
    | left μ => induction b using Fin.addCases with
      | left ν =>
        have h : WeightedSkewMatrix.skewElem (yangPoissonWeights n α β)
            (Fin.castAdd 2 μ) (Fin.castAdd 2 ν) = -ypM n α β μ ν := by simp [ypM]
        rw [h]; exact S.neg_mem (hM μ ν)
      | right j => fin_cases j <;> [exact hX μ; exact hP μ]
    | right i => induction b using Fin.addCases with
      | left ν =>
        rw [WeightedSkewMatrix.skewElem_swap]
        fin_cases i <;> [exact S.neg_mem (hX ν); exact S.neg_mem (hP ν)]
      | right j =>
        fin_cases i <;> fin_cases j
        · simp [S.zero_mem]
        · rw [WeightedSkewMatrix.skewElem_swap]; exact S.neg_mem hH
        · exact hH
        · simp [S.zero_mem]
  rw [WeightedSkewMatrix.eq_sum_skewElem (yangPoissonWeights n α β) A]
  exact S.sum_mem fun a _ ↦ S.sum_mem fun b _ ↦ S.smul_mem _ (helem a b)

end YangPoissonGenerators

section SymmetricAlgebraRealization

variable (n : ℕ) (α β : ℝ)

/-- Symmetric-algebra Lorentz generator `SymmetricAlgebra.ι ℝ _ (ypM n α β μ ν)`. -/
noncomputable def symYpM (μ ν : Fin n) : SymmetricAlgebra ℝ (YangPoissonLieAlgebra n α β) :=
  SymmetricAlgebra.ι ℝ (YangPoissonLieAlgebra n α β) (ypM n α β μ ν)
/-- Symmetric-algebra position generator `SymmetricAlgebra.ι ℝ _ (ypX n α β μ)`. -/
noncomputable def symYpX (μ : Fin n) : SymmetricAlgebra ℝ (YangPoissonLieAlgebra n α β) :=
  SymmetricAlgebra.ι ℝ (YangPoissonLieAlgebra n α β) (ypX n α β μ)
/-- Symmetric-algebra momentum generator `SymmetricAlgebra.ι ℝ _ (ypP n α β μ)`. -/
noncomputable def symYpP (μ : Fin n) : SymmetricAlgebra ℝ (YangPoissonLieAlgebra n α β) :=
  SymmetricAlgebra.ι ℝ (YangPoissonLieAlgebra n α β) (ypP n α β μ)
/-- Symmetric-algebra central-extension generator `SymmetricAlgebra.ι ℝ _ (ypH n α β)`. -/
noncomputable def symYpH : SymmetricAlgebra ℝ (YangPoissonLieAlgebra n α β) :=
  SymmetricAlgebra.ι ℝ (YangPoissonLieAlgebra n α β) (ypH n α β)

/-- **Universal Lie-Poisson realization and Jacobi identity**: for every `n : ℕ` and all
parameters `α, β : ℝ`, the canonical generators `(symYpM, symYpX, symYpP, symYpH)` inside
`SymmetricAlgebra ℝ (YangPoissonLieAlgebra n α β)` equipped with the Kirillov-Kostant-Souriau
bracket `SymmetricAlgebra.liePoissonBracket` form a Yang-Poisson realization. -/
theorem isYangPoissonRealization_symmetricAlgebra :
    IsYangPoissonRealization
      (SymmetricAlgebra.liePoissonBracket ℝ (YangPoissonLieAlgebra n α β))
      n α β (symYpM n α β) (symYpX n α β) (symYpP n α β) (symYpH n α β) := by
  refine ⟨SymmetricAlgebra.isPoissonBracket_liePoissonBracket,
    fun μ ν ↦ ?_, fun μ ν ρ σ ↦ ?_, fun μ ν l ↦ ?_, fun μ ν l ↦ ?_,
    fun μ ν ↦ ?_, fun μ ν ↦ ?_, fun μ ν ↦ ?_, fun μ ↦ ?_, fun μ ↦ ?_, fun μ ν ↦ ?_⟩
  · rw [symYpM, symYpM, ypM_skew, map_neg]
  · simp only [symYpM, SymmetricAlgebra.liePoissonBracket_ι_ι, lie_ypM_ypM,
      map_add, map_sub, map_smul]
  · simp only [symYpM, symYpX, SymmetricAlgebra.liePoissonBracket_ι_ι, lie_ypM_ypX,
      map_sub, map_smul]
  · simp only [symYpM, symYpP, SymmetricAlgebra.liePoissonBracket_ι_ι, lie_ypM_ypP,
      map_sub, map_smul]
  · simp only [symYpX, symYpM, SymmetricAlgebra.liePoissonBracket_ι_ι, lie_ypX_ypX, map_smul]
  · simp only [symYpP, symYpM, SymmetricAlgebra.liePoissonBracket_ι_ι, lie_ypP_ypP, map_smul]
  · simp only [symYpX, symYpP, symYpH, SymmetricAlgebra.liePoissonBracket_ι_ι, lie_ypX_ypP,
      map_smul]
  · simp only [symYpH, symYpX, symYpP, SymmetricAlgebra.liePoissonBracket_ι_ι, lie_ypH_ypX,
      map_smul]
  · simp only [symYpH, symYpP, symYpX, SymmetricAlgebra.liePoissonBracket_ι_ι, lie_ypH_ypP,
      map_smul]
  · simp only [symYpM, symYpH, SymmetricAlgebra.liePoissonBracket_ι_ι, lie_ypM_ypH, map_zero]

private noncomputable def entryFunctional (n : ℕ) (α β : ℝ) (a b : Fin (n + 2)) :
    YangPoissonLieAlgebra n α β →ₗ[ℝ] ℝ where
  toFun A := A.val a b
  map_add' A B := by simp
  map_smul' r A := by simp

private lemma symYp_ne_zero_of_entry {x : YangPoissonLieAlgebra n α β}
    {a b : Fin (n + 2)} (hx : x.val a b ≠ 0) :
    SymmetricAlgebra.ι ℝ (YangPoissonLieAlgebra n α β) x ≠ 0 := by
  intro h0
  have h1 : SymmetricAlgebra.lift (entryFunctional n α β a b)
      (SymmetricAlgebra.ι ℝ (YangPoissonLieAlgebra n α β) x) = 0 := by rw [h0, map_zero]
  rw [SymmetricAlgebra.lift_ι_apply] at h1; exact hx h1

/-- Non-degeneracy witness: the generator `symYpH n α β` is nonzero for all `n, α, β`. -/
theorem symYpH_ne_zero : symYpH n α β ≠ 0 := by
  refine symYp_ne_zero_of_entry n α β (a := Fin.natAdd n 1) (b := Fin.natAdd n 0) ?_
  simp [ypH, natAdd_one_ne_zero]
/-- Non-degeneracy witness: `symYpX n α β μ` is nonzero for every `μ : Fin n`. -/
theorem symYpX_ne_zero (μ : Fin n) : symYpX n α β μ ≠ 0 := by
  refine symYp_ne_zero_of_entry n α β (a := Fin.castAdd 2 μ) (b := Fin.natAdd n 0) ?_
  simp [ypX, castAdd_ne_natAdd]
/-- Non-degeneracy witness: `symYpP n α β μ` is nonzero for every `μ : Fin n`. -/
theorem symYpP_ne_zero (μ : Fin n) : symYpP n α β μ ≠ 0 := by
  refine symYp_ne_zero_of_entry n α β (a := Fin.castAdd 2 μ) (b := Fin.natAdd n 1) ?_
  simp [ypP, castAdd_ne_natAdd]
/-- Non-degeneracy witness: `symYpM n α β μ ν` is nonzero whenever `μ ≠ ν`. -/
theorem symYpM_ne_zero {μ ν : Fin n} (hμν : μ ≠ ν) : symYpM n α β μ ν ≠ 0 := by
  refine symYp_ne_zero_of_entry n α β (a := Fin.castAdd 2 μ) (b := Fin.castAdd 2 ν) ?_
  simp [ypM, Fin.castAdd_inj, hμν]

end SymmetricAlgebraRealization

/-! ### 4. Born Duality, Snyder & de Sitter Limits, and Isomorphism to `so(1, 5)` -/

section BornDuality

/-- Coordinate transposition swapping the `x` and `p` auxiliary indices in `Fin (n + 2)`. -/
def bornPerm (n : ℕ) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.swap (Fin.natAdd n 0) (Fin.natAdd n 1)

/-- Sign vector negating the `x` auxiliary coordinate under Born duality. -/
def bornSign (n : ℕ) (k : Fin (n + 2)) : ℝ :=
  if k = Fin.natAdd n 0 then -1 else 1

private lemma bornPerm_involutive (n : ℕ) : Function.Involutive (bornPerm n) :=
  fun x ↦ Equiv.swap_apply_self _ _ x
private lemma bornSign_sq (n : ℕ) (k : Fin (n + 2)) : bornSign n k * bornSign n k = 1 := by
  simp only [bornSign]; split_ifs <;> norm_num

/-- Orthogonal signed-permutation matrix implementing Born duality on `Fin (n + 2)`. -/
def bornMatrix (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦ if i = bornPerm n j then bornSign n j else 0

private lemma bornMatrix_mul_transpose (n : ℕ) : bornMatrix n * (bornMatrix n)ᵀ = 1 := by
  ext i k; simp only [Matrix.mul_apply, Matrix.transpose_apply, bornMatrix, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (bornPerm n i)]
  · rw [bornPerm_involutive n i]; by_cases hik : i = k <;> simp [hik, bornSign_sq, eq_comm]
  · intro j _ hj; have hij : i ≠ bornPerm n j := fun h ↦
      hj ((congrArg (bornPerm n) h).trans (bornPerm_involutive n j)).symm; simp [hij]
  · intro hi; exact absurd (Finset.mem_univ (bornPerm n i)) hi

private lemma bornMatrix_transpose_mul (n : ℕ) : (bornMatrix n)ᵀ * bornMatrix n = 1 := by
  ext j l; simp only [Matrix.mul_apply, Matrix.transpose_apply, bornMatrix, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (bornPerm n j)]
  · by_cases hjl : j = l <;> simp [hjl, (bornPerm n).injective.eq_iff, bornSign_sq]
  · intro i _ hi; simp [hi]
  · intro hj; exact absurd (Finset.mem_univ (bornPerm n j)) hj

private lemma bornPerm_castAdd (n : ℕ) (μ : Fin n) :
    bornPerm n (Fin.castAdd 2 μ) = Fin.castAdd 2 μ :=
  Equiv.swap_apply_of_ne_of_ne (castAdd_ne_natAdd n μ 0) (castAdd_ne_natAdd n μ 1)
private lemma bornPerm_natAdd_zero (n : ℕ) : bornPerm n (Fin.natAdd n 0) = Fin.natAdd n 1 :=
  Equiv.swap_apply_left _ _
private lemma bornPerm_natAdd_one (n : ℕ) : bornPerm n (Fin.natAdd n 1) = Fin.natAdd n 0 :=
  Equiv.swap_apply_right _ _
private lemma bornSign_castAdd (n : ℕ) (μ : Fin n) : bornSign n (Fin.castAdd 2 μ) = 1 := by
  simp [bornSign, castAdd_ne_natAdd]
private lemma bornSign_natAdd_zero (n : ℕ) : bornSign n (Fin.natAdd n 0) = -1 := by simp [bornSign]
private lemma bornSign_natAdd_one (n : ℕ) : bornSign n (Fin.natAdd n 1) = 1 := by
  simp [bornSign, natAdd_one_ne_zero]

private lemma yangPoissonWeights_bornPerm (n : ℕ) (α β : ℝ) (j : Fin (n + 2)) :
    yangPoissonWeights n β α (bornPerm n j) = yangPoissonWeights n α β j := by
  induction j using Fin.addCases with
  | left μ => rw [bornPerm_castAdd, yangPoissonWeights_castAdd, yangPoissonWeights_castAdd]
  | right i =>
    fin_cases i
    · change yangPoissonWeights n β α (bornPerm n (Fin.natAdd n 0)) =
        yangPoissonWeights n α β (Fin.natAdd n 0)
      rw [bornPerm_natAdd_zero, yangPoissonWeights_natAdd_one, yangPoissonWeights_natAdd_zero]
    · change yangPoissonWeights n β α (bornPerm n (Fin.natAdd n 1)) =
        yangPoissonWeights n α β (Fin.natAdd n 1)
      rw [bornPerm_natAdd_one, yangPoissonWeights_natAdd_zero, yangPoissonWeights_natAdd_one]

private lemma bornMatrix_diag_conjugate (n : ℕ) (α β : ℝ) :
    (bornMatrix n)ᵀ * Matrix.diagonal (yangPoissonWeights n β α) * bornMatrix n =
      Matrix.diagonal (yangPoissonWeights n α β) := by
  ext j l; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    bornMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (bornPerm n l), Finset.sum_eq_single (bornPerm n l)]
  · by_cases hjl : j = l
    · subst hjl; simp only [↓reduceIte]
      rw [mul_comm (bornSign n j), mul_assoc, bornSign_sq, mul_one, yangPoissonWeights_bornPerm]
    · simp [hjl, (bornPerm n).injective.eq_iff, eq_comm]
  · intro k _ hk; simp [hk]
  · intro hl; exact absurd (Finset.mem_univ (bornPerm n l)) hl
  · intro i _ hi; simp [hi]
  · intro hl; exact absurd (Finset.mem_univ (bornPerm n l)) hl

private lemma sum_bornMatrix_entry (n : ℕ) (a b i j : Fin (n + 2)) :
    (∑ x : Fin (n + 2), ∑ y : Fin (n + 2), (if i = bornPerm n y then bornSign n y else 0) *
      ((if y = a then (1 : ℝ) else 0) * (if x = b then 1 else 0)) *
      (if j = bornPerm n x then bornSign n x else 0)) =
      (if i = bornPerm n a then 1 else 0) * (if j = bornPerm n b then 1 else 0) *
        (bornSign n a * bornSign n b) := by
  rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
  · simp only [↓reduceIte, mul_one]
    by_cases hia : i = bornPerm n a <;> by_cases hjb : j = bornPerm n b <;>
      simp [hia, hjb, mul_comm]
  · intro k _ hka; simp [hka]
  · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro k _ hkb; simp [hkb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma bornMatrix_conj_skewElem (n : ℕ) (ε₁ ε₂ : Fin (n + 2) → ℝ) (a b : Fin (n + 2)) :
    bornMatrix n * (WeightedSkewMatrix.skewElem ε₁ a b).val * (bornMatrix n)ᵀ =
      ((bornSign n a * bornSign n b) •
        WeightedSkewMatrix.skewElem ε₂ (bornPerm n a) (bornPerm n b)).val := by
  ext i j; simp only [WeightedSkewMatrix.val_smul, Matrix.smul_apply, smul_eq_mul,
    WeightedSkewMatrix.skewElem_apply, Matrix.mul_apply, Matrix.transpose_apply,
    bornMatrix, Matrix.of_apply]
  simp_rw [Finset.sum_mul, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [sum_bornMatrix_entry n a b i j, sum_bornMatrix_entry n b a i j]; ring

/-- **Born duality Lie algebra isomorphism** `YangPoissonLieAlgebra n α β ≃ₗ⁅ℝ⁆
YangPoissonLieAlgebra n β α`, swapping `α ↔ β`, sending `M_{μν} ↦ M_{μν}`, `xHat_μ ↦ -pHat_μ`,
`pHat_μ ↦ xHat_μ`, and `h ↦ h`. -/
def bornDualityLieEquiv (n : ℕ) (α β : ℝ) :
    YangPoissonLieAlgebra n α β ≃ₗ⁅ℝ⁆ YangPoissonLieAlgebra n β α where
  toFun A := ⟨bornMatrix n * A.val * (bornMatrix n)ᵀ, by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, A.skew]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]⟩
  invFun B := ⟨(bornMatrix n)ᵀ * B.val * bornMatrix n, by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, B.skew]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]⟩
  left_inv A := by
    ext1; let P := bornMatrix n; change Pᵀ * (P * A.val * Pᵀ) * P = A.val
    rw [show Pᵀ * (P * A.val * Pᵀ) * P = (Pᵀ * P) * A.val * (Pᵀ * P) by
      simp only [Matrix.mul_assoc], bornMatrix_transpose_mul, one_mul, Matrix.mul_one]
  right_inv B := by
    ext1; let P := bornMatrix n; change P * (Pᵀ * B.val * P) * Pᵀ = B.val
    rw [show P * (Pᵀ * B.val * P) * Pᵀ = (P * Pᵀ) * B.val * (P * Pᵀ) by
      simp only [Matrix.mul_assoc], bornMatrix_mul_transpose, one_mul, Matrix.mul_one]
  map_add' A₁ A₂ := by ext1; simp only [WeightedSkewMatrix.val_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' r A := by
    ext1; simp only [WeightedSkewMatrix.val_smul, RingHom.id_apply]
    rw [Matrix.mul_smul, Matrix.smul_mul]
  map_lie' {A₁ A₂} := by
    ext1; simp only [WeightedSkewMatrix.val_lie]; let P := bornMatrix n
    have hconj : ∀ X Y : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ,
        (P * X * Pᵀ) * Matrix.diagonal (yangPoissonWeights n β α) * (P * Y * Pᵀ) =
        P * X * Matrix.diagonal (yangPoissonWeights n α β) * Y * Pᵀ := fun X Y ↦ by
      rw [← bornMatrix_diag_conjugate n α β]; simp only [P, Matrix.mul_assoc]
    change P * (A₁.val * Matrix.diagonal (yangPoissonWeights n α β) * A₂.val -
        A₂.val * Matrix.diagonal (yangPoissonWeights n α β) * A₁.val) * Pᵀ =
      (P * A₁.val * Pᵀ) * Matrix.diagonal (yangPoissonWeights n β α) * (P * A₂.val * Pᵀ) -
        (P * A₂.val * Pᵀ) * Matrix.diagonal (yangPoissonWeights n β α) * (P * A₁.val * Pᵀ)
    rw [hconj A₁.val A₂.val, hconj A₂.val A₁.val]; noncomm_ring

@[simp] theorem bornDualityLieEquiv_apply (n : ℕ) (α β : ℝ) (A : YangPoissonLieAlgebra n α β) :
    (bornDualityLieEquiv n α β A).val = bornMatrix n * A.val * (bornMatrix n)ᵀ := rfl

@[simp] theorem bornDualityLieEquiv_ypM (n : ℕ) (α β : ℝ) (μ ν : Fin n) :
    bornDualityLieEquiv n α β (ypM n α β μ ν) = ypM n β α μ ν := by
  ext1; rw [bornDualityLieEquiv_apply]
  have h := bornMatrix_conj_skewElem n (yangPoissonWeights n α β) (yangPoissonWeights n β α)
    (Fin.castAdd 2 μ) (Fin.castAdd 2 ν)
  simp only [bornSign_castAdd, bornPerm_castAdd, one_mul, one_smul] at h
  simp only [ypM, WeightedSkewMatrix.val_neg, Matrix.mul_neg, Matrix.neg_mul, h]

@[simp] theorem bornDualityLieEquiv_ypX (n : ℕ) (α β : ℝ) (μ : Fin n) :
    bornDualityLieEquiv n α β (ypX n α β μ) = -ypP n β α μ := by
  ext1; rw [bornDualityLieEquiv_apply]
  have h := bornMatrix_conj_skewElem n (yangPoissonWeights n α β) (yangPoissonWeights n β α)
    (Fin.castAdd 2 μ) (Fin.natAdd n 0)
  simp only [bornSign_castAdd, bornSign_natAdd_zero, bornPerm_castAdd, bornPerm_natAdd_zero,
    mul_neg, mul_one, neg_smul, one_smul, WeightedSkewMatrix.val_neg] at h; exact h

@[simp] theorem bornDualityLieEquiv_ypP (n : ℕ) (α β : ℝ) (μ : Fin n) :
    bornDualityLieEquiv n α β (ypP n α β μ) = ypX n β α μ := by
  ext1; rw [bornDualityLieEquiv_apply]
  have h := bornMatrix_conj_skewElem n (yangPoissonWeights n α β) (yangPoissonWeights n β α)
    (Fin.castAdd 2 μ) (Fin.natAdd n 1)
  simp only [bornSign_castAdd, bornSign_natAdd_one, bornPerm_castAdd, bornPerm_natAdd_one,
    mul_one, one_smul] at h; exact h

@[simp] theorem bornDualityLieEquiv_ypH (n : ℕ) (α β : ℝ) :
    bornDualityLieEquiv n α β (ypH n α β) = ypH n β α := by
  ext1; rw [bornDualityLieEquiv_apply]
  have h := bornMatrix_conj_skewElem n (yangPoissonWeights n α β) (yangPoissonWeights n β α)
    (Fin.natAdd n 1) (Fin.natAdd n 0)
  simp only [bornSign_natAdd_one, bornSign_natAdd_zero, bornPerm_natAdd_one,
    bornPerm_natAdd_zero, one_mul, neg_smul, one_smul, WeightedSkewMatrix.val_neg] at h
  have hswap := congrArg WeightedSkewMatrix.val (WeightedSkewMatrix.skewElem_swap
    (yangPoissonWeights n β α) (Fin.natAdd n 0) (Fin.natAdd n 1))
  change bornMatrix n * (WeightedSkewMatrix.skewElem (yangPoissonWeights n α β)
    (Fin.natAdd n 1) (Fin.natAdd n 0)).val * (bornMatrix n)ᵀ = (ypH n β α).val
  rw [h, ← WeightedSkewMatrix.val_neg, hswap.symm]; rfl

@[simp] theorem bornDualityLieEquiv_symm_ypM (n : ℕ) (α β : ℝ) (μ ν : Fin n) :
    (bornDualityLieEquiv n α β).symm (ypM n β α μ ν) = ypM n α β μ ν :=
  (bornDualityLieEquiv n α β).symm_apply_eq.mpr (bornDualityLieEquiv_ypM n α β μ ν).symm
@[simp] theorem bornDualityLieEquiv_symm_ypX (n : ℕ) (α β : ℝ) (μ : Fin n) :
    (bornDualityLieEquiv n α β).symm (ypX n β α μ) = ypP n α β μ :=
  (bornDualityLieEquiv n α β).symm_apply_eq.mpr (bornDualityLieEquiv_ypP n α β μ).symm
@[simp] theorem bornDualityLieEquiv_symm_ypP (n : ℕ) (α β : ℝ) (μ : Fin n) :
    (bornDualityLieEquiv n α β).symm (ypP n β α μ) = -ypX n α β μ :=
  (bornDualityLieEquiv n α β).symm_apply_eq.mpr (by rw [map_neg, bornDualityLieEquiv_ypX, neg_neg])
@[simp] theorem bornDualityLieEquiv_symm_ypH (n : ℕ) (α β : ℝ) :
    (bornDualityLieEquiv n α β).symm (ypH n β α) = ypH n α β :=
  (bornDualityLieEquiv n α β).symm_apply_eq.mpr (bornDualityLieEquiv_ypH n α β).symm

/-- Algebra isomorphism `SymmetricAlgebra R L₁ ≃ₐ[R] SymmetricAlgebra R L₂` induced by a
Lie algebra isomorphism `e : L₁ ≃ₗ⁅R⁆ L₂`. -/
noncomputable def lieEquivSymmetricAlgEquiv {R L₁ L₂ : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
    (e : L₁ ≃ₗ⁅R⁆ L₂) : SymmetricAlgebra R L₁ ≃ₐ[R] SymmetricAlgebra R L₂ :=
  AlgEquiv.ofAlgHom
    (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R L₂).comp e.toLinearEquiv.toLinearMap))
    (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R L₁).comp e.toLinearEquiv.symm.toLinearMap))
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun y ↦ by
      change (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R L₂).comp e.toLinearEquiv.toLinearMap))
        ((SymmetricAlgebra.lift ((SymmetricAlgebra.ι R L₁).comp e.toLinearEquiv.symm.toLinearMap))
          (SymmetricAlgebra.ι R L₂ y)) = SymmetricAlgebra.ι R L₂ y
      rw [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        e.toLinearEquiv.apply_symm_apply]))
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ by
      change (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R L₁).comp
          e.toLinearEquiv.symm.toLinearMap))
        ((SymmetricAlgebra.lift ((SymmetricAlgebra.ι R L₂).comp e.toLinearEquiv.toLinearMap))
          (SymmetricAlgebra.ι R L₁ x)) = SymmetricAlgebra.ι R L₁ x
      rw [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        e.toLinearEquiv.symm_apply_apply]))

@[simp] theorem lieEquivSymmetricAlgEquiv_ι {R L₁ L₂ : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
    (e : L₁ ≃ₗ⁅R⁆ L₂) (x : L₁) :
    lieEquivSymmetricAlgEquiv e (SymmetricAlgebra.ι R L₁ x) = SymmetricAlgebra.ι R L₂ (e x) :=
  SymmetricAlgebra.lift_ι_apply _ x

@[simp] theorem lieEquivSymmetricAlgEquiv_symm_ι {R L₁ L₂ : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
    (e : L₁ ≃ₗ⁅R⁆ L₂) (y : L₂) :
    (lieEquivSymmetricAlgEquiv e).symm (SymmetricAlgebra.ι R L₂ y) =
      SymmetricAlgebra.ι R L₁ (e.symm y) :=
  SymmetricAlgebra.lift_ι_apply _ y

/-- Every Lie algebra isomorphism `e : L₁ ≃ₗ⁅R⁆ L₂` induces a Poisson `R`-algebra morphism
between the Lie-Poisson algebras `SymmetricAlgebra R L₁` and `SymmetricAlgebra R L₂`. -/
theorem isPoissonAlgHom_lieEquivSymmetricAlgEquiv {R L₁ L₂ : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
    (e : L₁ ≃ₗ⁅R⁆ L₂) :
    LinearMap.IsPoissonAlgHom
      (SymmetricAlgebra.liePoissonBracket R L₁)
      (SymmetricAlgebra.liePoissonBracket R L₂)
      (lieEquivSymmetricAlgEquiv e).toAlgHom := by
  let φ := lieEquivSymmetricAlgEquiv e
  let B₁ := SymmetricAlgebra.liePoissonBracket R L₁
  let B₂ := SymmetricAlgebra.liePoissonBracket R L₂
  let B' : SymmetricAlgebra R L₁ →ₗ[R] SymmetricAlgebra R L₁ →ₗ[R] SymmetricAlgebra R L₁ :=
    { toFun := fun f ↦
        { toFun := fun g ↦ φ.symm (B₂ (φ f) (φ g))
          map_add' := fun _ _ ↦ by simp only [map_add]
          map_smul' := fun _ _ ↦ by simp only [map_smul, RingHom.id_apply] }
      map_add' := fun _ _ ↦ by ext; simp [map_add]
      map_smul' := fun _ _ ↦ by ext; simp [map_smul] }
  have hB'_apply : ∀ u v, B' u v = φ.symm (B₂ (φ u) (φ v)) := fun _ _ ↦ rfl
  have hB₂ := SymmetricAlgebra.isPoissonBracket_liePoissonBracket (R := R) (L := L₂)
  have hB' : B'.IsPoissonBracket := by
    rw [LinearMap.isPoissonBracket_iff]
    refine ⟨fun f ↦ ?_, fun f g k ↦ ?_, fun f g k ↦ ?_⟩
    · rw [hB'_apply, hB₂.apply_self, map_zero]
    · rw [hB'_apply, hB'_apply, hB'_apply, hB'_apply, hB'_apply, hB'_apply,
        φ.apply_symm_apply, φ.apply_symm_apply, φ.apply_symm_apply,
        ← map_add, ← map_add, hB₂.jacobi, map_zero]
    · rw [hB'_apply, hB'_apply, hB'_apply, map_mul, hB₂.leibniz_right, map_add,
        map_mul, map_mul, φ.symm_apply_apply, φ.symm_apply_apply]
  have hι : ∀ x y : L₁, B' (SymmetricAlgebra.ι R L₁ x) (SymmetricAlgebra.ι R L₁ y) =
      SymmetricAlgebra.ι R L₁ ⁅x, y⁆ := fun x y ↦ by
    rw [hB'_apply]; dsimp only [φ, B₂]
    rw [lieEquivSymmetricAlgEquiv_ι, lieEquivSymmetricAlgEquiv_ι,
      SymmetricAlgebra.liePoissonBracket_ι_ι, ← e.map_lie, lieEquivSymmetricAlgEquiv_symm_ι,
      e.symm_apply_apply]
  rw [LinearMap.isPoissonAlgHom_iff]; intro f g
  have hfg := DFunLike.congr_fun
    (DFunLike.congr_fun (SymmetricAlgebra.eq_liePoissonBracket_of_ι_ι hB' hι) f) g
  change φ.symm (B₂ (φ f) (φ g)) = B₁ f g at hfg; exact (φ.symm_apply_eq.mp hfg).symm

/-- Induced Poisson algebra isomorphism on `SymmetricAlgebra ℝ` implementing Born duality. -/
noncomputable def bornDualityPoissonEquiv (n : ℕ) (α β : ℝ) :
    SymmetricAlgebra ℝ (YangPoissonLieAlgebra n α β) ≃ₐ[ℝ]
      SymmetricAlgebra ℝ (YangPoissonLieAlgebra n β α) :=
  lieEquivSymmetricAlgEquiv (bornDualityLieEquiv n α β)

/-- `bornDualityPoissonEquiv n α β` is a Poisson `ℝ`-algebra morphism with respect to the
Lie-Poisson brackets. -/
theorem isPoissonAlgHom_bornDualityPoissonEquiv (n : ℕ) (α β : ℝ) :
    LinearMap.IsPoissonAlgHom
      (SymmetricAlgebra.liePoissonBracket ℝ (YangPoissonLieAlgebra n α β))
      (SymmetricAlgebra.liePoissonBracket ℝ (YangPoissonLieAlgebra n β α))
      (bornDualityPoissonEquiv n α β).toAlgHom :=
  isPoissonAlgHom_lieEquivSymmetricAlgEquiv (bornDualityLieEquiv n α β)

/-- **Born duality for general Yang-Poisson realizations**: if `(M, xHat, pHat, h)` realizes
the Yang-Poisson algebra with parameters `(α, β)`, then `(M, -pHat, xHat, h)` realizes the
Yang-Poisson algebra with swapped parameters `(β, α)`. -/
theorem IsYangPoissonRealization.bornDuality {P : Type*} [CommRing P] [Algebra ℝ P]
    {B : P →ₗ[ℝ] P →ₗ[ℝ] P} {n : ℕ} {α β : ℝ}
    {M : Fin n → Fin n → P} {xHat pHat : Fin n → P} {h : P}
    (hr : IsYangPoissonRealization B n α β M xHat pHat h) :
    IsYangPoissonRealization B n β α M (-pHat) xHat h := by
  refine ⟨hr.isPoissonBracket, hr.lorentz_skew, hr.bracket_M_M,
    fun μ ν l ↦ ?_, hr.bracket_M_x, fun μ ν ↦ ?_, hr.bracket_x_x,
    fun μ ν ↦ ?_, fun μ ↦ ?_, fun μ ↦ ?_, hr.bracket_M_h⟩
  · simp only [Pi.neg_apply, map_neg, hr.bracket_M_p, smul_neg, sub_neg_eq_add]; abel
  · simp only [Pi.neg_apply, map_neg, LinearMap.neg_apply, neg_neg, hr.bracket_p_p]
  · rw [Pi.neg_apply, map_neg, LinearMap.neg_apply, hr.bracket_p_x, neg_neg]
  · simp only [Pi.neg_apply, map_neg, hr.bracket_h_p, ← neg_smul, neg_neg]
  · simp only [Pi.neg_apply, smul_neg, neg_smul, neg_neg, hr.bracket_h_x]

end BornDuality

section ContractionLimits

variable {P : Type*} [CommRing P] [Algebra ℝ P]
  {B : P →ₗ[ℝ] P →ₗ[ℝ] P} {n : ℕ} {α β : ℝ}
  {M : Fin n → Fin n → P} {xHat pHat : Fin n → P} {h : P}

/-- **Snyder limit (`α = 0`)**: momentum coordinates Poisson-commute. -/
theorem IsYangPoissonRealization.snyder_bracket_p_p
    (hr : IsYangPoissonRealization B n 0 β M xHat pHat h) (μ ν : Fin n) :
    B (pHat μ) (pHat ν) = 0 := by rw [hr.bracket_p_p]; simp
/-- **Snyder limit (`α = 0`)**: `h` Poisson-commutes with all momentum coordinates. -/
theorem IsYangPoissonRealization.snyder_bracket_h_p
    (hr : IsYangPoissonRealization B n 0 β M xHat pHat h) (μ : Fin n) :
    B h (pHat μ) = 0 := by rw [hr.bracket_h_p]; simp
/-- **de Sitter limit (`β = 0`)**: position coordinates Poisson-commute. -/
theorem IsYangPoissonRealization.deSitter_bracket_x_x
    (hr : IsYangPoissonRealization B n α 0 M xHat pHat h) (μ ν : Fin n) :
    B (xHat μ) (xHat ν) = 0 := by rw [hr.bracket_x_x]; simp
/-- **de Sitter limit (`β = 0`)**: `h` Poisson-commutes with all position coordinates. -/
theorem IsYangPoissonRealization.deSitter_bracket_h_x
    (hr : IsYangPoissonRealization B n α 0 M xHat pHat h) (μ : Fin n) :
    B h (xHat μ) = 0 := by rw [hr.bracket_h_x]; simp
/-- Abstract Lie-algebra Snyder contraction (`α = 0`): `⁅ypP n 0 β μ, ypP n 0 β ν⁆ = 0`. -/
theorem lie_ypP_ypP_snyder (n : ℕ) (β : ℝ) (μ ν : Fin n) :
    ⁅ypP n 0 β μ, ypP n 0 β ν⁆ = 0 := by rw [lie_ypP_ypP]; simp
/-- Abstract Lie-algebra Snyder contraction (`α = 0`): `⁅ypH n 0 β, ypP n 0 β μ⁆ = 0`. -/
theorem lie_ypH_ypP_snyder (n : ℕ) (β : ℝ) (μ : Fin n) :
    ⁅ypH n 0 β, ypP n 0 β μ⁆ = 0 := by rw [lie_ypH_ypP]; simp
/-- Abstract Lie-algebra de Sitter contraction (`β = 0`): `⁅ypX n α 0 μ, ypX n α 0 ν⁆ = 0`. -/
theorem lie_ypX_ypX_deSitter (n : ℕ) (α : ℝ) (μ ν : Fin n) :
    ⁅ypX n α 0 μ, ypX n α 0 ν⁆ = 0 := by rw [lie_ypX_ypX]; simp
/-- Abstract Lie-algebra de Sitter contraction (`β = 0`): `⁅ypH n α 0, ypX n α 0 μ⁆ = 0`. -/
theorem lie_ypH_ypX_deSitter (n : ℕ) (α : ℝ) (μ : Fin n) :
    ⁅ypH n α 0, ypX n α 0 μ⁆ = 0 := by rw [lie_ypH_ypX]; simp

end ContractionLimits

section IsomorphismSO15

/-- The Lorentz Lie algebra `so(1, m - 1)` of antisymmetric `m × m` real matrices equipped with
the `minkowskiSign m`-weighted commutator bracket. -/
abbrev LorentzLieAlgebra (m : ℕ) : Type := WeightedSkewMatrix (minkowskiSign m)

/-- Standard Lorentz generator `L_{ab}` in `LorentzLieAlgebra m`. -/
def lorentzGen (m : ℕ) (a b : Fin m) : LorentzLieAlgebra m :=
  -WeightedSkewMatrix.skewElem (minkowskiSign m) a b

private lemma minkowski_diag_sq (m : ℕ) :
    Matrix.diagonal (minkowskiSign m) * Matrix.diagonal (minkowskiSign m) = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [minkowskiSign_mul_self]
  · simp [hij]

/-- Explicit Lie algebra isomorphism identifying `LorentzLieAlgebra m` with Mathlib's
`skewAdjointMatricesLieSubalgebra (Matrix.diagonal (minkowskiSign m))`. -/
def lorentzLieAlgebraEquivSkewAdjoint (m : ℕ) :
    LorentzLieAlgebra m ≃ₗ⁅ℝ⁆
      skewAdjointMatricesLieSubalgebra (Matrix.diagonal (minkowskiSign m)) where
  toFun A := ⟨A.val * Matrix.diagonal (minkowskiSign m), by
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.transpose_mul,
      Matrix.diagonal_transpose, A.skew]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]⟩
  invFun X := ⟨(X : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal (minkowskiSign m), by
    have hX := X.2
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hX
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    let D := Matrix.diagonal (minkowskiSign m)
    have h1 : D * (X : Matrix (Fin m) (Fin m) ℝ)ᵀ =
        (D * ((X : Matrix (Fin m) (Fin m) ℝ)ᵀ * D)) * D := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, minkowski_diag_sq, Matrix.mul_one]
    rw [h1, hX, ← Matrix.mul_assoc, minkowski_diag_sq, one_mul, Matrix.neg_mul]⟩
  left_inv A := by
    ext1; let D := Matrix.diagonal (minkowskiSign m)
    change A.val * D * D = A.val; rw [Matrix.mul_assoc, minkowski_diag_sq, Matrix.mul_one]
  right_inv X := by
    ext i j; let D := Matrix.diagonal (minkowskiSign m)
    change ((X : Matrix (Fin m) (Fin m) ℝ) * D * D) i j = (X : Matrix (Fin m) (Fin m) ℝ) i j
    rw [Matrix.mul_assoc, minkowski_diag_sq, Matrix.mul_one]
  map_add' A B := by ext i j; simp; ring
  map_smul' r A := by ext i j; simp; ring
  map_lie' {A B} := by
    ext1; simp only [WeightedSkewMatrix.val_lie, LieSubalgebra.coe_bracket,
      LieRing.of_associative_ring_bracket]; noncomm_ring

/-- Rescaling vector `![1, 1, 1, 1, β, α]` on `Fin 6` intertwining `YangPoissonLieAlgebra 4 α β`
with `LorentzLieAlgebra 6`. -/
def so15Scale (α β : ℝ) : Fin 6 → ℝ := ![1, 1, 1, 1, β, α]

private lemma so15Scale_ne_zero {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (k : Fin 6) :
    so15Scale α β k ≠ 0 := by
  fin_cases k <;> simp only [so15Scale] <;> first | exact one_ne_zero | exact hβ | exact hα
private lemma yangPoissonWeights_four (α β : ℝ) :
    yangPoissonWeights 4 α β = ![-1, 1, 1, 1, β ^ 2, α ^ 2] := by ext k; fin_cases k <;> rfl
private lemma so15Scale_mul_minkowski (α β : ℝ) :
    Matrix.diagonal (so15Scale α β) * Matrix.diagonal (minkowskiSign 6) *
      Matrix.diagonal (so15Scale α β) = Matrix.diagonal (yangPoissonWeights 4 α β) := by
  rw [yangPoissonWeights_four]; ext i j; by_cases hij : i = j
  · subst hij; fin_cases i <;> simp [so15Scale, minkowskiSign] <;> ring
  · simp [hij]
private lemma so15Inv_mul_scale {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    Matrix.diagonal (fun k ↦ (so15Scale α β k)⁻¹) * Matrix.diagonal (so15Scale α β) = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ (so15Scale_ne_zero hα hβ _)]
  · simp [hij]
private lemma so15Scale_mul_inv {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    Matrix.diagonal (so15Scale α β) * Matrix.diagonal (fun k ↦ (so15Scale α β k)⁻¹) = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (so15Scale_ne_zero hα hβ _)]
  · simp [hij]

/-- **Isomorphism with `so(1, 5)`**: for `n = 4` and nonzero deformation parameters `α ≠ 0`,
`β ≠ 0`, `YangPoissonLieAlgebra 4 α β` is isomorphic as a real Lie algebra to `LorentzLieAlgebra 6`
(`so(1, 5)`). -/
noncomputable def yangPoissonIsoSO15 (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    YangPoissonLieAlgebra 4 α β ≃ₗ⁅ℝ⁆ LorentzLieAlgebra 6 where
  toFun A := ⟨Matrix.diagonal (so15Scale α β) * A.val * Matrix.diagonal (so15Scale α β), by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, A.skew]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]⟩
  invFun C := ⟨Matrix.diagonal (fun k ↦ (so15Scale α β k)⁻¹) * C.val *
      Matrix.diagonal (fun k ↦ (so15Scale α β k)⁻¹), by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, C.skew]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]⟩
  left_inv A := by
    ext1; let D := Matrix.diagonal (so15Scale α β)
    let I := Matrix.diagonal (fun k ↦ (so15Scale α β k)⁻¹)
    change I * (D * A.val * D) * I = A.val
    rw [show I * (D * A.val * D) * I = (I * D) * A.val * (D * I) by simp only [Matrix.mul_assoc],
      so15Inv_mul_scale hα hβ, so15Scale_mul_inv hα hβ, one_mul, Matrix.mul_one]
  right_inv C := by
    ext1; let D := Matrix.diagonal (so15Scale α β)
    let I := Matrix.diagonal (fun k ↦ (so15Scale α β k)⁻¹)
    change D * (I * C.val * I) * D = C.val
    rw [show D * (I * C.val * I) * D = (D * I) * C.val * (I * D) by simp only [Matrix.mul_assoc],
      so15Scale_mul_inv hα hβ, so15Inv_mul_scale hα hβ, one_mul, Matrix.mul_one]
  map_add' A₁ A₂ := by ext1; simp only [WeightedSkewMatrix.val_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' r A := by
    ext1; simp only [WeightedSkewMatrix.val_smul, RingHom.id_apply]
    rw [Matrix.mul_smul, Matrix.smul_mul]
  map_lie' {A₁ A₂} := by
    ext1; simp only [WeightedSkewMatrix.val_lie]; let D := Matrix.diagonal (so15Scale α β)
    have hconj : ∀ X Y : Matrix (Fin 6) (Fin 6) ℝ,
        (D * X * D) * Matrix.diagonal (minkowskiSign 6) * (D * Y * D) =
        D * X * Matrix.diagonal (yangPoissonWeights 4 α β) * Y * D := fun X Y ↦ by
      rw [← so15Scale_mul_minkowski α β]; simp only [D, Matrix.mul_assoc]
    change D * (A₁.val * Matrix.diagonal (yangPoissonWeights 4 α β) * A₂.val -
        A₂.val * Matrix.diagonal (yangPoissonWeights 4 α β) * A₁.val) * D =
      (D * A₁.val * D) * Matrix.diagonal (minkowskiSign 6) * (D * A₂.val * D) -
        (D * A₂.val * D) * Matrix.diagonal (minkowskiSign 6) * (D * A₁.val * D)
    rw [hconj A₁.val A₂.val, hconj A₂.val A₁.val]; noncomm_ring

@[simp] theorem yangPoissonIsoSO15_apply (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (A : YangPoissonLieAlgebra 4 α β) :
    (yangPoissonIsoSO15 α β hα hβ A).val =
      Matrix.diagonal (so15Scale α β) * A.val * Matrix.diagonal (so15Scale α β) := rfl

private lemma diag_conj_skewElem_entry (α β : ℝ) (s : Fin 6 → ℝ) (a b i j : Fin 6) :
    (Matrix.diagonal s * (WeightedSkewMatrix.skewElem (yangPoissonWeights 4 α β) a b).val *
      Matrix.diagonal s) i j =
    (s a * s b) * (WeightedSkewMatrix.skewElem (minkowskiSign 6) a b).val i j := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, WeightedSkewMatrix.skewElem_apply]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
  · by_cases hia : i = a <;> by_cases hjb : j = b <;>
      by_cases hib : i = b <;> by_cases hja : j = a <;> simp [hia, hjb, hib, hja] <;> ring
  · intro k _ hki; simp [hki.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro l _ hlj; simp [hlj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma so15Scale_castAdd (α β : ℝ) (μ : Fin 4) :
    so15Scale α β (Fin.castAdd 2 μ) = 1 := by fin_cases μ <;> rfl

/-- Image of `ypM 4 α β μ ν` under `yangPoissonIsoSO15`. -/
theorem yangPoissonIsoSO15_ypM (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) (μ ν : Fin 4) :
    yangPoissonIsoSO15 α β hα hβ (ypM 4 α β μ ν) =
      lorentzGen 6 (Fin.castAdd 2 μ) (Fin.castAdd 2 ν) := by
  ext i j; rw [yangPoissonIsoSO15_apply]
  simp only [ypM, lorentzGen, WeightedSkewMatrix.val_neg, Matrix.neg_apply, Matrix.mul_neg,
    Matrix.neg_mul, diag_conj_skewElem_entry α β, so15Scale_castAdd, mul_one, one_mul]
/-- Image of `ypX 4 α β μ` under `yangPoissonIsoSO15`. -/
theorem yangPoissonIsoSO15_ypX (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) (μ : Fin 4) :
    yangPoissonIsoSO15 α β hα hβ (ypX 4 α β μ) =
      (-β) • lorentzGen 6 (Fin.castAdd 2 μ) (Fin.natAdd 4 (0 : Fin 2)) := by
  ext i j; rw [yangPoissonIsoSO15_apply]
  simp only [ypX, lorentzGen, WeightedSkewMatrix.val_smul, WeightedSkewMatrix.val_neg,
    Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, diag_conj_skewElem_entry α β,
    so15Scale_castAdd]; change 1 * β * _ = _; ring
/-- Image of `ypP 4 α β μ` under `yangPoissonIsoSO15`. -/
theorem yangPoissonIsoSO15_ypP (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) (μ : Fin 4) :
    yangPoissonIsoSO15 α β hα hβ (ypP 4 α β μ) =
      (-α) • lorentzGen 6 (Fin.castAdd 2 μ) (Fin.natAdd 4 (1 : Fin 2)) := by
  ext i j; rw [yangPoissonIsoSO15_apply]
  simp only [ypP, lorentzGen, WeightedSkewMatrix.val_smul, WeightedSkewMatrix.val_neg,
    Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, diag_conj_skewElem_entry α β,
    so15Scale_castAdd]; change 1 * α * _ = _; ring
/-- Image of `ypH 4 α β` under `yangPoissonIsoSO15`. -/
theorem yangPoissonIsoSO15_ypH (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    yangPoissonIsoSO15 α β hα hβ (ypH 4 α β) =
      (-(α * β)) • lorentzGen 6 (Fin.natAdd 4 (1 : Fin 2)) (Fin.natAdd 4 (0 : Fin 2)) := by
  ext i j; rw [yangPoissonIsoSO15_apply]
  simp only [ypH, lorentzGen, WeightedSkewMatrix.val_smul, WeightedSkewMatrix.val_neg,
    Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, diag_conj_skewElem_entry α β]
  change α * β * _ = _; ring

end IsomorphismSO15

/-! ### 5. Universal Quadratic Casimir Invariant -/

section UniversalCasimir

/-- Universal quadratic Casimir element of the Yang-Poisson algebra:
`h^2 + α^2 ∑ μ, η_μ xHat_μ^2 + β^2 ∑ μ, η_μ pHat_μ^2 + (α^2 β^2 / 2) ∑ μ ν, η_μ η_ν M_{μν}^2`. -/
noncomputable def yangPoissonCasimir {P : Type*} [CommRing P] [Algebra ℝ P]
    (n : ℕ) (α β : ℝ) (M : Fin n → Fin n → P) (xHat pHat : Fin n → P) (h : P) : P :=
  h ^ 2 + α ^ 2 • ∑ μ : Fin n, minkowskiSign n μ • xHat μ ^ 2 +
    β ^ 2 • ∑ μ : Fin n, minkowskiSign n μ • pHat μ ^ 2 + (α ^ 2 * β ^ 2 / 2) •
      ∑ μ : Fin n, ∑ ν : Fin n, (minkowskiSign n μ * minkowskiSign n ν) • M μ ν ^ 2

/-- Definitional unfolding of `yangPoissonCasimir`. -/
theorem yangPoissonCasimir_def {P : Type*} [CommRing P] [Algebra ℝ P]
    (n : ℕ) (α β : ℝ) (M : Fin n → Fin n → P) (xHat pHat : Fin n → P) (h : P) :
    yangPoissonCasimir n α β M xHat pHat h =
      h ^ 2 + α ^ 2 • ∑ μ : Fin n, minkowskiSign n μ • xHat μ ^ 2 +
        β ^ 2 • ∑ μ : Fin n, minkowskiSign n μ • pHat μ ^ 2 + (α ^ 2 * β ^ 2 / 2) •
          ∑ μ : Fin n, ∑ ν : Fin n,
            (minkowskiSign n μ * minkowskiSign n ν) • M μ ν ^ 2 := rfl

/-- Invariance of `yangPoissonCasimir` under Born duality
`(α, β, xHat, pHat) ↦ (β, α, -pHat, xHat)`. -/
theorem yangPoissonCasimir_bornDuality {P : Type*} [CommRing P] [Algebra ℝ P]
    (n : ℕ) (α β : ℝ) (M : Fin n → Fin n → P) (xHat pHat : Fin n → P) (h : P) :
    yangPoissonCasimir n β α M (-pHat) xHat h = yangPoissonCasimir n α β M xHat pHat h := by
  simp only [yangPoissonCasimir, Pi.neg_apply, neg_sq]; rw [mul_comm (β ^ 2) (α ^ 2)]; abel

private lemma bracket_sq_left {P : Type*} [CommRing P] [Algebra ℝ P]
    {B : P →ₗ[ℝ] P →ₗ[ℝ] P} (hB : B.IsPoissonBracket) (f g : P) :
    B (f ^ 2) g = (2 : ℝ) • (f * B f g) := by
  rw [sq, hB.leibniz_left, mul_comm (B f g) f, ← two_smul ℝ (f * B f g)]
private lemma sum_minkowskiSign_smul_const {P : Type*} [AddCommGroup P] [Module ℝ P]
    (n : ℕ) (c : ℝ) (f : Fin n → P) :
    (∑ μ : Fin n, minkowskiSign n μ • (c • f μ)) =
      c • ∑ μ : Fin n, minkowskiSign n μ • f μ := by
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [smul_smul, smul_smul, mul_comm]
private lemma sum_minkowskiSign_mul_metric_left {P : Type*} [AddCommMonoid P] [Module ℝ P]
    (n : ℕ) (l : Fin n) (f : Fin n → P) :
    ∑ μ : Fin n, (minkowskiSign n μ * minkowskiMetric n μ l) • f μ = f l := by
  rw [Finset.sum_eq_single l]
  · simp [minkowskiSign_mul_self]
  · intro μ _ hμl; rw [minkowskiMetric_of_ne hμl, mul_zero, zero_smul]
  · intro hl; exact absurd (Finset.mem_univ l) hl
private lemma sum_minkowskiSign_mul_metric_right {P : Type*} [AddCommMonoid P] [Module ℝ P]
    (n : ℕ) (l : Fin n) (f : Fin n → P) :
    ∑ μ : Fin n, (minkowskiSign n μ * minkowskiMetric n l μ) • f μ = f l := by
  simp_rw [minkowskiMetric_symm n l]; exact sum_minkowskiSign_mul_metric_left n l f
private lemma sum_sum_minkowskiSign_metric_left {P : Type*} [AddCommGroup P] [Module ℝ P]
    (n : ℕ) (l : Fin n) (F : Fin n → Fin n → P) :
    (∑ μ : Fin n, ∑ ν : Fin n,
      (minkowskiSign n μ * minkowskiMetric n μ l) • (minkowskiSign n ν • F μ ν)) =
      ∑ ν : Fin n, minkowskiSign n ν • F l ν := by
  simp_rw [fun μ : Fin n ↦ show (∑ ν : Fin n,
      (minkowskiSign n μ * minkowskiMetric n μ l) • (minkowskiSign n ν • F μ ν)) =
      (minkowskiSign n μ * minkowskiMetric n μ l) • ∑ ν : Fin n, minkowskiSign n ν • F μ ν by
    rw [Finset.smul_sum], sum_minkowskiSign_mul_metric_left]
private lemma sum_sum_minkowskiSign_metric_right {P : Type*} [AddCommGroup P] [Module ℝ P]
    (n : ℕ) (l : Fin n) (F : Fin n → Fin n → P) :
    (∑ μ : Fin n, ∑ ν : Fin n,
      (minkowskiSign n ν * minkowskiMetric n ν l) • (minkowskiSign n μ • F μ ν)) =
      ∑ μ : Fin n, minkowskiSign n μ • F μ l := by
  rw [Finset.sum_comm]; exact sum_sum_minkowskiSign_metric_left n l (fun ν μ ↦ F μ ν)
private lemma sum_minkowskiSign_mul_vec_M {P : Type*} [CommRing P] [Algebra ℝ P]
    (n : ℕ) (ρ σ : Fin n) (v : Fin n → P) :
    ∑ μ : Fin n, minkowskiSign n μ •
      ((2 : ℝ) • (v μ * -(minkowskiMetric n ρ μ • v σ - minkowskiMetric n σ μ • v ρ))) = 0 := by
  have hterm : ∀ μ : Fin n, minkowskiSign n μ •
      ((2 : ℝ) • (v μ * -(minkowskiMetric n ρ μ • v σ - minkowskiMetric n σ μ • v ρ))) =
      (2 : ℝ) • (minkowskiSign n μ * minkowskiMetric n σ μ) • (v μ * v ρ) -
        (2 : ℝ) • (minkowskiSign n μ * minkowskiMetric n ρ μ) • (v μ * v σ) := fun μ ↦ by
    rw [neg_sub, mul_sub, mul_smul_comm, mul_smul_comm, smul_sub, smul_sub]
    simp only [smul_smul]; refine congrArg₂ (· - ·) ?_ ?_ <;> congr 1 <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum,
    sum_minkowskiSign_mul_metric_right, mul_comm (v σ) (v ρ), sub_self]

/-- `yangPoissonCasimir` Poisson-commutes with the scalar generator `h` in any Yang-Poisson
realization. -/
theorem IsYangPoissonRealization.casimir_bracket_h {P : Type*} [CommRing P] [Algebra ℝ P]
    {B : P →ₗ[ℝ] P →ₗ[ℝ] P} {n : ℕ} {α β : ℝ}
    {M : Fin n → Fin n → P} {xHat pHat : Fin n → P} {h : P}
    (hr : IsYangPoissonRealization B n α β M xHat pHat h) :
    B (yangPoissonCasimir n α β M xHat pHat h) h = 0 := by
  have hB := hr.isPoissonBracket; rw [yangPoissonCasimir_def]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sum,
    LinearMap.sum_apply, bracket_sq_left hB, hB.apply_self, hr.bracket_x_h, hr.bracket_p_h,
    hr.bracket_M_h, mul_zero, smul_zero, Finset.sum_const_zero]
  simp_rw [fun μ ↦ show (2 : ℝ) • (xHat μ * -((β ^ 2) • pHat μ)) =
    (-2 * β ^ 2) • (xHat μ * pHat μ) by
      rw [mul_neg, mul_smul_comm, smul_neg, ← neg_smul, smul_smul],
    fun μ ↦ show (2 : ℝ) • (pHat μ * (α ^ 2) • xHat μ) = (2 * α ^ 2) • (xHat μ * pHat μ) by
      rw [mul_smul_comm, mul_comm (pHat μ) (xHat μ), smul_smul]]
  rw [sum_minkowskiSign_smul_const, sum_minkowskiSign_smul_const, smul_smul, smul_smul,
    zero_add, add_zero, ← add_smul,
    show α ^ 2 * (-2 * β ^ 2) + β ^ 2 * (2 * α ^ 2) = 0 by ring, zero_smul]

/-- `yangPoissonCasimir` Poisson-commutes with every position generator `xHat l` in any
Yang-Poisson realization. -/
theorem IsYangPoissonRealization.casimir_bracket_x {P : Type*} [CommRing P] [Algebra ℝ P]
    {B : P →ₗ[ℝ] P →ₗ[ℝ] P} {n : ℕ} {α β : ℝ}
    {M : Fin n → Fin n → P} {xHat pHat : Fin n → P} {h : P}
    (hr : IsYangPoissonRealization B n α β M xHat pHat h) (l : Fin n) :
    B (yangPoissonCasimir n α β M xHat pHat h) (xHat l) = 0 := by
  have hB := hr.isPoissonBracket; rw [yangPoissonCasimir_def]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sum,
    LinearMap.sum_apply, bracket_sq_left hB, hr.bracket_h_x, hr.bracket_x_x, hr.bracket_p_x,
    hr.bracket_M_x]
  have ht2 : (α ^ 2) • ∑ μ : Fin n, minkowskiSign n μ • ((2 : ℝ) • (xHat μ * (β ^ 2) • M μ l)) =
      (2 * α ^ 2 * β ^ 2) • ∑ μ : Fin n, minkowskiSign n μ • (xHat μ * M μ l) := by
    simp_rw [fun μ ↦ show (2 : ℝ) • (xHat μ * (β ^ 2) • M μ l) =
      (2 * β ^ 2) • (xHat μ * M μ l) by rw [mul_smul_comm, smul_smul]]
    rw [sum_minkowskiSign_smul_const, smul_smul]; congr 1; ring
  have ht3 : (β ^ 2) • ∑ μ : Fin n, minkowskiSign n μ •
      ((2 : ℝ) • (pHat μ * -(minkowskiMetric n μ l • h))) = (-2 * β ^ 2) • (h * pHat l) := by
    rw [show (∑ μ : Fin n, minkowskiSign n μ • ((2 : ℝ) •
        (pHat μ * -(minkowskiMetric n μ l • h)))) = (-2 : ℝ) • ∑ μ : Fin n,
        (minkowskiSign n μ * minkowskiMetric n μ l) • (pHat μ * h) by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun μ _ ↦ by
        rw [mul_neg, mul_smul_comm, smul_neg, ← neg_smul, smul_smul, smul_smul, smul_smul]
        congr 1; ring,
      sum_minkowskiSign_mul_metric_left, mul_comm (pHat l) h, smul_smul]; congr 1; ring
  have ht4 : (α ^ 2 * β ^ 2 / 2) • ∑ μ : Fin n, ∑ ν : Fin n,
      (minkowskiSign n μ * minkowskiSign n ν) • ((2 : ℝ) • (M μ ν *
        (minkowskiMetric n μ l • xHat ν - minkowskiMetric n ν l • xHat μ))) =
      (-2 * α ^ 2 * β ^ 2) • ∑ μ : Fin n, minkowskiSign n μ • (xHat μ * M μ l) := by
    have hsplit : (∑ μ : Fin n, ∑ ν : Fin n,
        (minkowskiSign n μ * minkowskiSign n ν) • ((2 : ℝ) • (M μ ν *
          (minkowskiMetric n μ l • xHat ν - minkowskiMetric n ν l • xHat μ)))) =
        (2 : ℝ) • ((∑ μ : Fin n, ∑ ν : Fin n,
          (minkowskiSign n μ * minkowskiMetric n μ l) • (minkowskiSign n ν • (M μ ν * xHat ν))) -
          (∑ μ : Fin n, ∑ ν : Fin n, (minkowskiSign n ν * minkowskiMetric n ν l) •
            (minkowskiSign n μ • (M μ ν * xHat μ)))) := by
      simp_rw [mul_sub, mul_smul_comm, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      simp only [smul_smul]; refine congrArg₂ (· - ·) ?_ ?_ <;> congr 1 <;> ring
    rw [hsplit, sum_sum_minkowskiSign_metric_left, sum_sum_minkowskiSign_metric_right]
    have hskew : (∑ ν : Fin n, minkowskiSign n ν • (M l ν * xHat ν)) =
        - ∑ ν : Fin n, minkowskiSign n ν • (xHat ν * M ν l) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun ν _ ↦ by
        rw [hr.lorentz_skew l ν, neg_mul, mul_comm (M ν l) (xHat ν), smul_neg]
    have hcomm : (∑ μ : Fin n, minkowskiSign n μ • (M μ l * xHat μ)) =
        ∑ μ : Fin n, minkowskiSign n μ • (xHat μ * M μ l) :=
      Finset.sum_congr rfl fun μ _ ↦ by rw [mul_comm (M μ l) (xHat μ)]
    set S := ∑ μ : Fin n, minkowskiSign n μ • (xHat μ * M μ l)
    rw [hskew, hcomm, show (-S - S) = (-2 : ℝ) • S by rw [neg_smul, two_smul]; abel,
      smul_smul, smul_smul]; congr 1; ring
  rw [show (2 : ℝ) • (h * (β ^ 2) • pHat l) = (2 * β ^ 2) • (h * pHat l) by
    rw [mul_smul_comm, smul_smul, mul_comm (2 : ℝ) (β ^ 2)], ht2, ht3, ht4]
  set A := h * pHat l; set S := ∑ μ : Fin n, minkowskiSign n μ • (xHat μ * M μ l)
  rw [add_assoc ((2 * β ^ 2) • A), add_comm ((2 * α ^ 2 * β ^ 2) • S), ← add_assoc,
    ← add_smul, add_assoc, ← add_smul]; norm_num

/-- `yangPoissonCasimir` Poisson-commutes with every momentum generator `pHat l` in any
Yang-Poisson realization. -/
theorem IsYangPoissonRealization.casimir_bracket_p {P : Type*} [CommRing P] [Algebra ℝ P]
    {B : P →ₗ[ℝ] P →ₗ[ℝ] P} {n : ℕ} {α β : ℝ}
    {M : Fin n → Fin n → P} {xHat pHat : Fin n → P} {h : P}
    (hr : IsYangPoissonRealization B n α β M xHat pHat h) (l : Fin n) :
    B (yangPoissonCasimir n α β M xHat pHat h) (pHat l) = 0 := by
  have h1 := hr.bornDuality.casimir_bracket_x l
  rw [yangPoissonCasimir_bornDuality] at h1; simpa using h1

/-- `yangPoissonCasimir` Poisson-commutes with every Lorentz generator `M ρ σ` in any
Yang-Poisson realization. -/
theorem IsYangPoissonRealization.casimir_bracket_M {P : Type*} [CommRing P] [Algebra ℝ P]
    {B : P →ₗ[ℝ] P →ₗ[ℝ] P} {n : ℕ} {α β : ℝ}
    {M : Fin n → Fin n → P} {xHat pHat : Fin n → P} {h : P}
    (hr : IsYangPoissonRealization B n α β M xHat pHat h) (ρ σ : Fin n) :
    B (yangPoissonCasimir n α β M xHat pHat h) (M ρ σ) = 0 := by
  have hB := hr.isPoissonBracket
  have hx : ∑ μ : Fin n, minkowskiSign n μ • ((2 : ℝ) • (xHat μ * B (xHat μ) (M ρ σ))) = 0 := by
    simp_rw [fun μ ↦ show B (xHat μ) (M ρ σ) = -(minkowskiMetric n ρ μ • xHat σ -
      minkowskiMetric n σ μ • xHat ρ) by rw [hB.skew, hr.bracket_M_x], sum_minkowskiSign_mul_vec_M]
  have hp : ∑ μ : Fin n, minkowskiSign n μ • ((2 : ℝ) • (pHat μ * B (pHat μ) (M ρ σ))) = 0 := by
    simp_rw [fun μ ↦ show B (pHat μ) (M ρ σ) = -(minkowskiMetric n ρ μ • pHat σ -
      minkowskiMetric n σ μ • pHat ρ) by rw [hB.skew, hr.bracket_M_p], sum_minkowskiSign_mul_vec_M]
  have hM : ∑ μ : Fin n, ∑ ν : Fin n, (minkowskiSign n μ * minkowskiSign n ν) •
      ((2 : ℝ) • (M μ ν * B (M μ ν) (M ρ σ))) = 0 := by
    have hsplit : (∑ μ : Fin n, ∑ ν : Fin n, (minkowskiSign n μ * minkowskiSign n ν) •
        ((2 : ℝ) • (M μ ν * B (M μ ν) (M ρ σ)))) =
        (2 : ℝ) • ((∑ μ : Fin n, ∑ ν : Fin n,
          (minkowskiSign n μ * minkowskiMetric n μ ρ) • (minkowskiSign n ν • (M μ ν * M ν σ))) -
          (∑ μ : Fin n, ∑ ν : Fin n,
            (minkowskiSign n μ * minkowskiMetric n μ σ) • (minkowskiSign n ν • (M μ ν * M ν ρ))) -
          (∑ μ : Fin n, ∑ ν : Fin n,
            (minkowskiSign n ν * minkowskiMetric n ν ρ) • (minkowskiSign n μ • (M μ ν * M μ σ))) +
          (∑ μ : Fin n, ∑ ν : Fin n, (minkowskiSign n ν * minkowskiMetric n ν σ) •
            (minkowskiSign n μ • (M μ ν * M μ ρ)))) := by
      simp_rw [hr.bracket_M_M, mul_add, mul_sub, mul_smul_comm, smul_add, smul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_) ?_ <;>
        refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_ <;>
        simp only [smul_smul] <;> congr 1 <;> ring
    rw [hsplit, sum_sum_minkowskiSign_metric_left, sum_sum_minkowskiSign_metric_left,
      sum_sum_minkowskiSign_metric_right, sum_sum_minkowskiSign_metric_right]
    have ha1 : (∑ ν : Fin n, minkowskiSign n ν • (M ρ ν * M ν σ)) =
        - ∑ ν : Fin n, minkowskiSign n ν • (M ν ρ * M ν σ) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun ν _ ↦ by
        rw [hr.lorentz_skew ρ ν, neg_mul, smul_neg]
    have ha2 : (∑ ν : Fin n, minkowskiSign n ν • (M σ ν * M ν ρ)) =
        - ∑ ν : Fin n, minkowskiSign n ν • (M ν ρ * M ν σ) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun ν _ ↦ by
        rw [hr.lorentz_skew σ ν, neg_mul, mul_comm (M ν σ) (M ν ρ), smul_neg]
    have ha4 : (∑ μ : Fin n, minkowskiSign n μ • (M μ σ * M μ ρ)) =
        ∑ μ : Fin n, minkowskiSign n μ • (M μ ρ * M μ σ) :=
      Finset.sum_congr rfl fun μ _ ↦ by rw [mul_comm (M μ σ) (M μ ρ)]
    rw [ha1, ha2, ha4]; simp
  rw [yangPoissonCasimir_def]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sum,
    LinearMap.sum_apply, bracket_sq_left hB, hr.bracket_h_M, mul_zero, smul_zero, hx, hp, hM,
    add_zero]

/-- **Poisson centrality of the universal quadratic Casimir**: in the Lie-Poisson algebra
`SymmetricAlgebra ℝ (YangPoissonLieAlgebra n α β)`, `yangPoissonCasimir` belongs to the
Poisson center `poissonCenter`. -/
theorem yangPoissonCasimir_mem_poissonCenter (n : ℕ) (α β : ℝ) :
    yangPoissonCasimir n α β (symYpM n α β) (symYpX n α β) (symYpP n α β) (symYpH n α β) ∈
      (SymmetricAlgebra.isPoissonBracket_liePoissonBracket
        (R := ℝ) (L := YangPoissonLieAlgebra n α β)).poissonCenter := by
  have hB := SymmetricAlgebra.isPoissonBracket_liePoissonBracket
    (R := ℝ) (L := YangPoissonLieAlgebra n α β)
  rw [hB.mem_poissonCenter_iff_hamiltonianDerivation_eq_zero]
  refine SymmetricAlgebra.derivation_ext fun x ↦ ?_
  simp only [zero_apply, LinearMap.IsPoissonBracket.hamiltonianDerivation_apply]
  have hr := isYangPoissonRealization_symmetricAlgebra n α β
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂, add_zero])
    (fun _ _ _ h₁ ↦ by simp only [map_smul, h₁, smul_zero]) (mem_span_ypGenerators n α β x)
  rintro y (((⟨⟨μ, ν⟩, rfl⟩ | ⟨μ, rfl⟩) | ⟨μ, rfl⟩) | rfl)
  · exact hr.casimir_bracket_M μ ν
  · exact hr.casimir_bracket_x μ
  · exact hr.casimir_bracket_p μ
  · exact hr.casimir_bracket_h

end UniversalCasimir

end Papers.arxiv_2307_09828
