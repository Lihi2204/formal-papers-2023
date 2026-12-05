module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antônio H. Ribeiro, Dave Zachariah, Francis
   Bach, Thomas B. Schön, "Regularization properties of adversarially-trained linear
   regression", arXiv:2310.10807 (v1), https://arxiv.org/abs/2310.10807. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.NormedSpace.CoordinateDualNorm
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Shared Definitions for Adversarially-Trained Linear Regression

Core risk functionals, interpolator and dual optimization predicates, disturbance sets, and
population risk quantities for `arXiv:2310.10807v1` (*Regularization properties of
adversarially-trained linear regression* by Antônio H. Ribeiro, Dave Zachariah, Francis Bach,
and Thomas B. Schön).

## Main declarations

- **Adversarial & linear-map risks**: `advRisk`, `advRiskLinMap`, `proxyAdvRisk`.
- **Shrinkage & robust risks**: `lassoRisk`, `ridgeRisk`, `sqrtLassoRisk`, `robustRisk`,
  `rowDisturbanceSet`, `colDisturbanceSet`.
- **Minimum-norm interpolators & dual problems**: `IsMinNormInterpolator`, `IsMinNormDualSol`,
  `IsMinNormLinMapInterpolator`, `IsMinNormLinMapDualSol`.
- **Population risks**: `popRisk`, `popAdvRisk`.

## Source correspondence

- `eq:AdvTrainOrig`, Section 2 (`sec:background`), Section 3 (`sec:overparametrized`),
  Section 4 (`sec:regularization`), Section 5 (`sec:robust-regression-and-sqrtlasso`),
  Appendix A (`sec:bounds_on_bardelta`, `sec:linear-maps-extra`), Appendix B
  (`sec:properties-advattack`).

## Formalization notes

See `Papers/arxiv_2310_10807/Errata.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_10807

open Matrix MeasureTheory Set

section EmpiricalRisks

variable {m p : Type*} [Fintype m] [Fintype p]

/-- Empirical adversarial squared-error risk `R^{adv}(β; δ, ν)` with sample perturbations
constrained to `{Δx | ν Δx ≤ δ}`. -/
def advRisk (X : Matrix m p ℝ) (y : m → ℝ) (δ : ℝ) (ν : Seminorm ℝ (p → ℝ))
    (β : p → ℝ) : ℝ :=
  (Fintype.card m : ℝ)⁻¹ *
    ∑ i : m, sSup ((fun Δx : p → ℝ ↦ |y i - (X i + Δx) ⬝ᵥ β| ^ 2) '' {Δx | ν Δx ≤ δ})

/-- Functional definition of `advRisk`. -/
theorem advRisk_def (X : Matrix m p ℝ) (y : m → ℝ) (δ : ℝ) (ν : Seminorm ℝ (p → ℝ)) :
    advRisk X y δ ν = fun β ↦ (Fintype.card m : ℝ)⁻¹ *
      ∑ i : m, sSup ((fun Δx : p → ℝ ↦ |y i - (X i + Δx) ⬝ᵥ β| ^ 2) '' {Δx | ν Δx ≤ δ}) := by
  rfl

/-- Pointwise evaluation formula for `advRisk`. -/
theorem advRisk_apply (X : Matrix m p ℝ) (y : m → ℝ) (δ : ℝ) (ν : Seminorm ℝ (p → ℝ))
    (β : p → ℝ) :
    advRisk X y δ ν β = (Fintype.card m : ℝ)⁻¹ *
      ∑ i : m, sSup ((fun Δx : p → ℝ ↦ |y i - (X i + Δx) ⬝ᵥ β| ^ 2) '' {Δx | ν Δx ≤ δ}) := by
  rfl

/-- Empirical adversarial squared-error risk under a linear feature map `S : Matrix p d ℝ`,
corresponding to `R^{adv}_S(β; δ, ν)` in Appendix A.4 (`eq:AdvTrainOrig-linmap`). -/
def advRiskLinMap {d : Type*} [Fintype d] (S : Matrix p d ℝ) (X : Matrix m d ℝ) (y : m → ℝ)
    (δ : ℝ) (ν : Seminorm ℝ (d → ℝ)) (β : p → ℝ) : ℝ :=
  (Fintype.card m : ℝ)⁻¹ *
    ∑ i : m,
      sSup ((fun Δx : d → ℝ ↦ |y i - (X i + Δx) ⬝ᵥ (Sᵀ *ᵥ β)| ^ 2) '' {Δx | ν Δx ≤ δ})

/-- Functional definition of `advRiskLinMap`. -/
theorem advRiskLinMap_def {d : Type*} [Fintype d] (S : Matrix p d ℝ) (X : Matrix m d ℝ)
    (y : m → ℝ) (δ : ℝ) (ν : Seminorm ℝ (d → ℝ)) :
    advRiskLinMap S X y δ ν = fun β ↦ (Fintype.card m : ℝ)⁻¹ * ∑ i : m,
      sSup ((fun Δx : d → ℝ ↦ |y i - (X i + Δx) ⬝ᵥ (Sᵀ *ᵥ β)| ^ 2) '' {Δx | ν Δx ≤ δ}) := by
  rfl

/-- Pointwise evaluation formula for `advRiskLinMap`. -/
theorem advRiskLinMap_apply {d : Type*} [Fintype d] (S : Matrix p d ℝ) (X : Matrix m d ℝ)
    (y : m → ℝ) (δ : ℝ) (ν : Seminorm ℝ (d → ℝ)) (β : p → ℝ) :
    advRiskLinMap S X y δ ν β = (Fintype.card m : ℝ)⁻¹ * ∑ i : m,
      sSup ((fun Δx : d → ℝ ↦ |y i - (X i + Δx) ⬝ᵥ (Sᵀ *ᵥ β)| ^ 2) '' {Δx | ν Δx ≤ δ}) := by
  rfl

/-- Relating `advRiskLinMap S X y δ ν β` to `advRisk X y δ ν (Sᵀ *ᵥ β)`. -/
theorem advRiskLinMap_eq_advRisk {d : Type*} [Fintype d] (S : Matrix p d ℝ) (X : Matrix m d ℝ)
    (y : m → ℝ) (δ : ℝ) (ν : Seminorm ℝ (d → ℝ)) (β : p → ℝ) :
    advRiskLinMap S X y δ ν β = advRisk X y δ ν (Sᵀ *ᵥ β) := by
  rfl

/-- Lasso empirical objective `R^{lasso}(β; λ) = n⁻¹ ∑ |y_i - x_i ⬝ᵥ β|² + λ ‖β‖₁`. -/
def lassoRisk (X : Matrix m p ℝ) (y : m → ℝ) (lam : ℝ) (β : p → ℝ) : ℝ :=
  (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2 + lam * Seminorm.l1Coord p β

/-- Functional definition of `lassoRisk`. -/
theorem lassoRisk_def (X : Matrix m p ℝ) (y : m → ℝ) (lam : ℝ) :
    lassoRisk X y lam = fun β ↦
      (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2 + lam * Seminorm.l1Coord p β := by
  rfl

/-- Pointwise evaluation formula for `lassoRisk`. -/
theorem lassoRisk_apply (X : Matrix m p ℝ) (y : m → ℝ) (lam : ℝ) (β : p → ℝ) :
    lassoRisk X y lam β =
      (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2 + lam * Seminorm.l1Coord p β := by
  rfl

/-- Ridge regression empirical objective `R^{ridge}(β; λ) = n⁻¹ ∑ |y_i - x_i ⬝ᵥ β|² + λ ‖β‖₂²`. -/
def ridgeRisk (X : Matrix m p ℝ) (y : m → ℝ) (lam : ℝ) (β : p → ℝ) : ℝ :=
  (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2 + lam * Seminorm.l2Coord p β ^ 2

/-- Functional definition of `ridgeRisk`. -/
theorem ridgeRisk_def (X : Matrix m p ℝ) (y : m → ℝ) (lam : ℝ) :
    ridgeRisk X y lam = fun β ↦
      (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2 +
        lam * Seminorm.l2Coord p β ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `ridgeRisk`. -/
theorem ridgeRisk_apply (X : Matrix m p ℝ) (y : m → ℝ) (lam : ℝ) (β : p → ℝ) :
    ridgeRisk X y lam β =
      (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2 +
        lam * Seminorm.l2Coord p β ^ 2 := by
  rfl

/-- Square-root Lasso empirical objective
`R^{√lasso}(β; λ) = √(n⁻¹ ∑ |y_i - x_i ⬝ᵥ β|²) + λ ‖β‖₁`. -/
def sqrtLassoRisk (X : Matrix m p ℝ) (y : m → ℝ) (lam : ℝ) (β : p → ℝ) : ℝ :=
  Real.sqrt ((Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2) +
    lam * Seminorm.l1Coord p β

/-- Functional definition of `sqrtLassoRisk`. -/
theorem sqrtLassoRisk_def (X : Matrix m p ℝ) (y : m → ℝ) (lam : ℝ) :
    sqrtLassoRisk X y lam = fun β ↦
      Real.sqrt ((Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2) +
        lam * Seminorm.l1Coord p β := by
  rfl

/-- Pointwise evaluation formula for `sqrtLassoRisk`. -/
theorem sqrtLassoRisk_apply (X : Matrix m p ℝ) (y : m → ℝ) (lam : ℝ) (β : p → ℝ) :
    sqrtLassoRisk X y lam β =
      Real.sqrt ((Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2) +
        lam * Seminorm.l1Coord p β := by
  rfl

/-- Proxy penalized objective `(1/n) ‖y - X β‖₂² + (δ ‖β‖_* + (1/n) s ⬝ᵥ y)²` used in
comparing adversarial training to parameter-shrinking methods. -/
def proxyAdvRisk (X : Matrix m p ℝ) (y : m → ℝ) (δ : ℝ) (ν : Seminorm ℝ (p → ℝ))
    (hν : ν.IsDefinite) (s : m → ℝ) (β : p → ℝ) : ℝ :=
  (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2 +
    (δ * Seminorm.coordDual ν hν β + (Fintype.card m : ℝ)⁻¹ * (s ⬝ᵥ y)) ^ 2

/-- Functional definition of `proxyAdvRisk`. -/
theorem proxyAdvRisk_def (X : Matrix m p ℝ) (y : m → ℝ) (δ : ℝ) (ν : Seminorm ℝ (p → ℝ))
    (hν : ν.IsDefinite) (s : m → ℝ) :
    proxyAdvRisk X y δ ν hν s = fun β ↦
      (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2 +
        (δ * Seminorm.coordDual ν hν β + (Fintype.card m : ℝ)⁻¹ * (s ⬝ᵥ y)) ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `proxyAdvRisk`. -/
theorem proxyAdvRisk_apply (X : Matrix m p ℝ) (y : m → ℝ) (δ : ℝ) (ν : Seminorm ℝ (p → ℝ))
    (hν : ν.IsDefinite) (s : m → ℝ) (β : p → ℝ) :
    proxyAdvRisk X y δ ν hν s β =
      (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2 +
        (δ * Seminorm.coordDual ν hν β + (Fintype.card m : ℝ)⁻¹ * (s ⬝ᵥ y)) ^ 2 := by
  rfl

end EmpiricalRisks

section DisturbanceSets

/-- Row-bounded disturbance set `R_{ν, δ}` consisting of matrices whose rows satisfy
`ν (Δ i) ≤ δ`. -/
def rowDisturbanceSet (m : Type*) {p : Type*} (ν : Seminorm ℝ (p → ℝ))
    (δ : ℝ) : Set (Matrix m p ℝ) :=
  {Δ | ∀ i : m, ν (Δ i) ≤ δ}

/-- Definitional unfolding of `rowDisturbanceSet`. -/
theorem rowDisturbanceSet_def (m : Type*) {p : Type*} (ν : Seminorm ℝ (p → ℝ))
    (δ : ℝ) :
    rowDisturbanceSet m ν δ = {Δ | ∀ i : m, ν (Δ i) ≤ δ} := by
  rfl

/-- Membership characterization for `rowDisturbanceSet`. -/
@[simp, grind =]
theorem mem_rowDisturbanceSet_iff {m p : Type*} {ν : Seminorm ℝ (p → ℝ)}
    {δ : ℝ} {Δ : Matrix m p ℝ} :
    Δ ∈ rowDisturbanceSet m ν δ ↔ ∀ i : m, ν (Δ i) ≤ δ := by
  rfl

/-- Column-bounded disturbance set `C_{2, δ}` consisting of matrices whose columns have
`ℓ²`-norm at most `δ`. -/
def colDisturbanceSet (m p : Type*) [Fintype m] (δ : ℝ) : Set (Matrix m p ℝ) :=
  {Δ | ∀ j : p, Seminorm.l2Coord m (fun i ↦ Δ i j) ≤ δ}

/-- Definitional unfolding of `colDisturbanceSet`. -/
theorem colDisturbanceSet_def (m p : Type*) [Fintype m] (δ : ℝ) :
    colDisturbanceSet m p δ = {Δ | ∀ j : p, Seminorm.l2Coord m (fun i ↦ Δ i j) ≤ δ} := by
  rfl

/-- Membership characterization for `colDisturbanceSet`. -/
@[simp, grind =]
theorem mem_colDisturbanceSet_iff {m p : Type*} [Fintype m] {δ : ℝ} {Δ : Matrix m p ℝ} :
    Δ ∈ colDisturbanceSet m p δ ↔ ∀ j : p, Seminorm.l2Coord m (fun i ↦ Δ i j) ≤ δ := by
  rfl

/-- Robust linear regression objective `R^{robust}(β; S) = sup_{Δ ∈ S} ‖y - (X + Δ) β‖₂`. -/
def robustRisk {m p : Type*} [Fintype m] [Fintype p] (X : Matrix m p ℝ) (y : m → ℝ)
    (S : Set (Matrix m p ℝ)) (β : p → ℝ) : ℝ :=
  sSup ((fun Δ : Matrix m p ℝ ↦ Seminorm.l2Coord m (y - (X + Δ) *ᵥ β)) '' S)

/-- Functional definition of `robustRisk`. -/
theorem robustRisk_def {m p : Type*} [Fintype m] [Fintype p] (X : Matrix m p ℝ) (y : m → ℝ)
    (S : Set (Matrix m p ℝ)) :
    robustRisk X y S = fun β ↦
      sSup ((fun Δ : Matrix m p ℝ ↦ Seminorm.l2Coord m (y - (X + Δ) *ᵥ β)) '' S) := by
  rfl

/-- Pointwise evaluation formula for `robustRisk`. -/
theorem robustRisk_apply {m p : Type*} [Fintype m] [Fintype p] (X : Matrix m p ℝ) (y : m → ℝ)
    (S : Set (Matrix m p ℝ)) (β : p → ℝ) :
    robustRisk X y S β =
      sSup ((fun Δ : Matrix m p ℝ ↦ Seminorm.l2Coord m (y - (X + Δ) *ᵥ β)) '' S) := by
  rfl

end DisturbanceSets

section Interpolators

/-- `β` is a minimum `coordDual ν hν`-norm interpolator of `X *ᵥ w = y`. -/
def IsMinNormInterpolator {m p : Type*} [Fintype p] (X : Matrix m p ℝ) (y : m → ℝ)
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite) (β : p → ℝ) : Prop :=
  X *ᵥ β = y ∧ ∀ w : p → ℝ, X *ᵥ w = y → Seminorm.coordDual ν hν β ≤ Seminorm.coordDual ν hν w

/-- Definitional expansion of `IsMinNormInterpolator`. -/
theorem isMinNormInterpolator_def {m p : Type*} [Fintype p] (X : Matrix m p ℝ) (y : m → ℝ)
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite) (β : p → ℝ) :
    IsMinNormInterpolator X y ν hν β =
      (X *ᵥ β = y ∧
        ∀ w : p → ℝ, X *ᵥ w = y → Seminorm.coordDual ν hν β ≤ Seminorm.coordDual ν hν w) := by
  rfl

/-- Membership-style characterization of `IsMinNormInterpolator`. -/
@[simp, grind =]
theorem isMinNormInterpolator_iff {m p : Type*} [Fintype p] {X : Matrix m p ℝ} {y : m → ℝ}
    {ν : Seminorm ℝ (p → ℝ)} {hν : ν.IsDefinite} {β : p → ℝ} :
    IsMinNormInterpolator X y ν hν β ↔
      X *ᵥ β = y ∧
        ∀ w : p → ℝ, X *ᵥ w = y → Seminorm.coordDual ν hν β ≤ Seminorm.coordDual ν hν w := by
  rfl

/-- `α` solves the dual problem `max_{ν (Xᵀ α) ≤ 1} α ⬝ᵥ y` associated to minimum-norm
interpolation. -/
def IsMinNormDualSol {m p : Type*} [Fintype m] (X : Matrix m p ℝ) (y : m → ℝ)
    (ν : Seminorm ℝ (p → ℝ)) (α : m → ℝ) : Prop :=
  ν (Xᵀ *ᵥ α) ≤ 1 ∧ ∀ γ : m → ℝ, ν (Xᵀ *ᵥ γ) ≤ 1 → γ ⬝ᵥ y ≤ α ⬝ᵥ y

/-- Definitional expansion of `IsMinNormDualSol`. -/
theorem isMinNormDualSol_def {m p : Type*} [Fintype m] (X : Matrix m p ℝ) (y : m → ℝ)
    (ν : Seminorm ℝ (p → ℝ)) (α : m → ℝ) :
    IsMinNormDualSol X y ν α =
      (ν (Xᵀ *ᵥ α) ≤ 1 ∧ ∀ γ : m → ℝ, ν (Xᵀ *ᵥ γ) ≤ 1 → γ ⬝ᵥ y ≤ α ⬝ᵥ y) := by
  rfl

/-- Equivalence characterization of `IsMinNormDualSol`. -/
@[simp, grind =]
theorem isMinNormDualSol_iff {m p : Type*} [Fintype m] {X : Matrix m p ℝ} {y : m → ℝ}
    {ν : Seminorm ℝ (p → ℝ)} {α : m → ℝ} :
    IsMinNormDualSol X y ν α ↔
      ν (Xᵀ *ᵥ α) ≤ 1 ∧ ∀ γ : m → ℝ, ν (Xᵀ *ᵥ γ) ≤ 1 → γ ⬝ᵥ y ≤ α ⬝ᵥ y := by
  rfl

/-- `β` minimizes `coordDual ν hν (Sᵀ *ᵥ w)` subject to `X *ᵥ (Sᵀ *ᵥ w) = y`. -/
def IsMinNormLinMapInterpolator {m p d : Type*} [Fintype p] [Fintype d] (S : Matrix p d ℝ)
    (X : Matrix m d ℝ) (y : m → ℝ) (ν : Seminorm ℝ (d → ℝ)) (hν : ν.IsDefinite)
    (β : p → ℝ) : Prop :=
  X *ᵥ (Sᵀ *ᵥ β) = y ∧
    ∀ w : p → ℝ, X *ᵥ (Sᵀ *ᵥ w) = y →
      Seminorm.coordDual ν hν (Sᵀ *ᵥ β) ≤ Seminorm.coordDual ν hν (Sᵀ *ᵥ w)

/-- Definitional expansion of `IsMinNormLinMapInterpolator`. -/
theorem isMinNormLinMapInterpolator_def {m p d : Type*} [Fintype p] [Fintype d]
    (S : Matrix p d ℝ) (X : Matrix m d ℝ) (y : m → ℝ) (ν : Seminorm ℝ (d → ℝ))
    (hν : ν.IsDefinite) (β : p → ℝ) :
    IsMinNormLinMapInterpolator S X y ν hν β =
      (X *ᵥ (Sᵀ *ᵥ β) = y ∧
        ∀ w : p → ℝ, X *ᵥ (Sᵀ *ᵥ w) = y →
          Seminorm.coordDual ν hν (Sᵀ *ᵥ β) ≤ Seminorm.coordDual ν hν (Sᵀ *ᵥ w)) := by
  rfl

/-- Equivalence characterization of `IsMinNormLinMapInterpolator`. -/
@[simp, grind =]
theorem isMinNormLinMapInterpolator_iff {m p d : Type*} [Fintype p] [Fintype d]
    {S : Matrix p d ℝ} {X : Matrix m d ℝ} {y : m → ℝ} {ν : Seminorm ℝ (d → ℝ)}
    {hν : ν.IsDefinite} {β : p → ℝ} :
    IsMinNormLinMapInterpolator S X y ν hν β ↔
      X *ᵥ (Sᵀ *ᵥ β) = y ∧
        ∀ w : p → ℝ, X *ᵥ (Sᵀ *ᵥ w) = y →
          Seminorm.coordDual ν hν (Sᵀ *ᵥ β) ≤ Seminorm.coordDual ν hν (Sᵀ *ᵥ w) := by
  rfl

/-- Repaired dual problem for linear-map minimum-norm interpolation: `α` maximizes `α ⬝ᵥ y`
subject to `sup_{‖Sᵀ β‖_* ≤ 1} |αᵀ X Sᵀ β| ≤ 1`. -/
def IsMinNormLinMapDualSol {m p d : Type*} [Fintype m] [Fintype p] [Fintype d]
    (S : Matrix p d ℝ) (X : Matrix m d ℝ) (y : m → ℝ) (ν : Seminorm ℝ (d → ℝ))
    (hν : ν.IsDefinite) (α : m → ℝ) : Prop :=
  (∀ β : p → ℝ, |(Xᵀ *ᵥ α) ⬝ᵥ (Sᵀ *ᵥ β)| ≤ Seminorm.coordDual ν hν (Sᵀ *ᵥ β)) ∧
    ∀ γ : m → ℝ,
      (∀ β : p → ℝ, |(Xᵀ *ᵥ γ) ⬝ᵥ (Sᵀ *ᵥ β)| ≤ Seminorm.coordDual ν hν (Sᵀ *ᵥ β)) →
      γ ⬝ᵥ y ≤ α ⬝ᵥ y

/-- Definitional expansion of `IsMinNormLinMapDualSol`. -/
theorem isMinNormLinMapDualSol_def {m p d : Type*} [Fintype m] [Fintype p] [Fintype d]
    (S : Matrix p d ℝ) (X : Matrix m d ℝ) (y : m → ℝ) (ν : Seminorm ℝ (d → ℝ))
    (hν : ν.IsDefinite) (α : m → ℝ) :
    IsMinNormLinMapDualSol S X y ν hν α =
      ((∀ β : p → ℝ, |(Xᵀ *ᵥ α) ⬝ᵥ (Sᵀ *ᵥ β)| ≤ Seminorm.coordDual ν hν (Sᵀ *ᵥ β)) ∧
        ∀ γ : m → ℝ,
          (∀ β : p → ℝ, |(Xᵀ *ᵥ γ) ⬝ᵥ (Sᵀ *ᵥ β)| ≤ Seminorm.coordDual ν hν (Sᵀ *ᵥ β)) →
          γ ⬝ᵥ y ≤ α ⬝ᵥ y) := by
  rfl

/-- Equivalence characterization of `IsMinNormLinMapDualSol`. -/
@[simp, grind =]
theorem isMinNormLinMapDualSol_iff {m p d : Type*} [Fintype m] [Fintype p] [Fintype d]
    {S : Matrix p d ℝ} {X : Matrix m d ℝ} {y : m → ℝ} {ν : Seminorm ℝ (d → ℝ)}
    {hν : ν.IsDefinite} {α : m → ℝ} :
    IsMinNormLinMapDualSol S X y ν hν α ↔
      (∀ β : p → ℝ, |(Xᵀ *ᵥ α) ⬝ᵥ (Sᵀ *ᵥ β)| ≤ Seminorm.coordDual ν hν (Sᵀ *ᵥ β)) ∧
        ∀ γ : m → ℝ,
          (∀ β : p → ℝ, |(Xᵀ *ᵥ γ) ⬝ᵥ (Sᵀ *ᵥ β)| ≤ Seminorm.coordDual ν hν (Sᵀ *ᵥ β)) →
          γ ⬝ᵥ y ≤ α ⬝ᵥ y := by
  rfl

end Interpolators

section PopulationRisks

variable {p : Type*} [Fintype p]

/-- Population squared-error risk `R_*(β) = E[(y - x ⬝ᵥ β)²]` under a joint test law `μ`. -/
def popRisk (μ : Measure ((p → ℝ) × ℝ)) (β : p → ℝ) : ℝ :=
  ∫ xy : (p → ℝ) × ℝ, (xy.2 - xy.1 ⬝ᵥ β) ^ 2 ∂μ

/-- Functional definition of `popRisk`. -/
theorem popRisk_def (μ : Measure ((p → ℝ) × ℝ)) :
    popRisk μ = fun β ↦ ∫ xy : (p → ℝ) × ℝ, (xy.2 - xy.1 ⬝ᵥ β) ^ 2 ∂μ := by
  rfl

/-- Pointwise evaluation formula for `popRisk`. -/
theorem popRisk_apply (μ : Measure ((p → ℝ) × ℝ)) (β : p → ℝ) :
    popRisk μ β = ∫ xy : (p → ℝ) × ℝ, (xy.2 - xy.1 ⬝ᵥ β) ^ 2 ∂μ := by
  rfl

/-- Population adversarial squared-error risk
`R^{adv}_*(β; δ, ν) = E[sup_{ν Δx ≤ δ} (y - (x + Δx) ⬝ᵥ β)²]` under a joint test law `μ`. -/
def popAdvRisk (μ : Measure ((p → ℝ) × ℝ)) (δ : ℝ) (ν : Seminorm ℝ (p → ℝ))
    (β : p → ℝ) : ℝ :=
  ∫ xy : (p → ℝ) × ℝ,
    sSup ((fun Δx : p → ℝ ↦ (xy.2 - (xy.1 + Δx) ⬝ᵥ β) ^ 2) '' {Δx | ν Δx ≤ δ}) ∂μ

/-- Functional definition of `popAdvRisk`. -/
theorem popAdvRisk_def (μ : Measure ((p → ℝ) × ℝ)) (δ : ℝ) (ν : Seminorm ℝ (p → ℝ)) :
    popAdvRisk μ δ ν = fun β ↦ ∫ xy : (p → ℝ) × ℝ,
      sSup ((fun Δx : p → ℝ ↦ (xy.2 - (xy.1 + Δx) ⬝ᵥ β) ^ 2) '' {Δx | ν Δx ≤ δ}) ∂μ := by
  rfl

/-- Pointwise evaluation formula for `popAdvRisk`. -/
theorem popAdvRisk_apply (μ : Measure ((p → ℝ) × ℝ)) (δ : ℝ) (ν : Seminorm ℝ (p → ℝ))
    (β : p → ℝ) :
    popAdvRisk μ δ ν β = ∫ xy : (p → ℝ) × ℝ,
      sSup ((fun Δx : p → ℝ ↦ (xy.2 - (xy.1 + Δx) ⬝ᵥ β) ^ 2) '' {Δx | ν Δx ≤ δ}) ∂μ := by
  rfl

end PopulationRisks

end Papers.arxiv_2310_10807

end
