module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pulak Swain and Akshay Kumar Ojha, "Robust Portfolio Optimization under Ambiguous Chance
Constraints", arXiv:2311.04598 (arXiv:2311.04598v1), https://arxiv.org/abs/2311.04598.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.ChanceConstrained.GeneratingApprox
public import Papers.arxiv_2311_04598.PortfolioModel

/-!
# Generating-Function Safe Convex Approximations (`arXiv:2311.04598v1`, Section 3)

Formalization of Section 3 (`\label{section3}`) of Pulak Swain and Akshay Kumar Ojha, *Robust
Portfolio Optimization under Ambiguous Chance Constraints* (`arXiv:2311.04598v1`,
`template.tex`):

1. **Safe convex approximations (Definition 5, `\label{def5}`)**:
   `Papers.«arxiv-2311.04598».IsSafeConvexApproximation` formalizing auxiliary variables `v : V` and
   convex constraints `S : Set ((Fin n → ℝ) × V)` whose `x`-projection is feasible for the
   ambiguous chance-constrained portfolio model `IsAmbiguousPortfolioFeasible`.
2. **Exact violation probability and expectation of `posStep` (`eq6`, `eq6a`)**:
   `portfolioViolationProb` and `portfolioViolationProb_eq_integral`.
3. **Theorem 1 / `prop1` (`\label{prop1}`, `eq7`, `eq7a`)**:
   Expectation upper bound via `ChanceConstrained.IsGeneratingFunction` and soundness of the
   unscaled safe convex approximation `ψPlus P x ≤ 1 - β` (`prop1_safe_approx` and convexity of the
   safe approximation set when `ψPlus` is convex).
4. **Scaled safe approximations (`eq8` repaired, `eq9`, `eq10`)**:
   Repaired inequality (`p ≤ ψPlus`, fixing the reversed `≥` sign in printed `eq8`), single-scale
   safe approximation `(\ref{eq9})`, and scaled-infimum safe approximation `(\ref{eq10})`
   (`eq9_scaled_safe_approx`, `eq10_sInf_safe_approx`).

## Main declarations

- `Papers.«arxiv-2311.04598».IsSafeConvexApproximation`,
  `Papers.«arxiv-2311.04598».portfolioViolationProb`,
  `Papers.«arxiv-2311.04598».portfolioViolationProb_eq_integral`.
- `Papers.«arxiv-2311.04598».prop1_integral_bound`,
  `Papers.«arxiv-2311.04598».prop1_safe_approx`,
  `Papers.«arxiv-2311.04598».prop1_isSafeConvexApproximation`.
- `Papers.«arxiv-2311.04598».eq8_repaired_scaled_bound`,
  `Papers.«arxiv-2311.04598».eq9_scaled_safe_approx`,
  `Papers.«arxiv-2311.04598».eq10_sInf_safe_approx`,
  `Papers.«arxiv-2311.04598».eq10_isSafeConvexApproximation`.

## Source correspondence

Anchored to `template.tex` (Section 3, lines 251–336):
- `\label{def5}`: `IsSafeConvexApproximation`.
- `\label{eq6}`, `\label{eq6a}`: `portfolioViolationProb`, `portfolioViolationProb_eq_integral`.
- `\label{eq7}`, `\label{eq7a}`, `\label{prop1}`: `prop1_integral_bound`, `prop1_safe_approx`,
  `prop1_isSafeConvexApproximation`.
- `\label{eq8}` (repaired `≥` to `≤`), `\label{eq9}`, `\label{eq10}`: `eq8_repaired_scaled_bound`,
  `eq9_scaled_safe_approx`, `eq10_sInf_safe_approx`, `eq10_isSafeConvexApproximation`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2311_04598

section Section3SafeApprox

variable {n : ℕ}

/-- Safe convex approximation predicate (`\label{def5}`): `S` is a convex system on
`(Fin n → ℝ) × V` such that every feasible `(x, v) ∈ S` has `x` feasible for the ambiguous
portfolio chance constraint `IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x`. -/
def IsSafeConvexApproximation {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (Pset : Set (Measure (Fin n → ℝ))) (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ)
    (τ β : ℝ) (S : Set ((Fin n → ℝ) × V)) : Prop :=
  Convex ℝ S ∧ ∀ x v, (x, v) ∈ S → IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x

/-- Definitional unfolding of `IsSafeConvexApproximation`. -/
theorem isSafeConvexApproximation_def {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (Pset : Set (Measure (Fin n → ℝ))) (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ)
    (τ β : ℝ) (S : Set ((Fin n → ℝ) × V)) :
    IsSafeConvexApproximation Pset μ0 shifts τ β S ↔
      Convex ℝ S ∧ ∀ x v, (x, v) ∈ S → IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x :=
  Iff.rfl

/-- Violation probability `p(\mu, x) = P {ζ | \mu(ζ)^T x < τ}` (`eq5`, `eq6`). -/
noncomputable def portfolioViolationProb (P : Measure (Fin n → ℝ))
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ : ℝ) (x : Fin n → ℝ) : ℝ :=
  P.real {ζ | portfolioReturnPerturbed μ0 shifts x ζ < τ}

/-- Definitional unfolding of `portfolioViolationProb`. -/
theorem portfolioViolationProb_def (P : Measure (Fin n → ℝ))
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ : ℝ) (x : Fin n → ℝ) :
    portfolioViolationProb P μ0 shifts τ x =
      P.real {ζ | portfolioReturnPerturbed μ0 shifts x ζ < τ} := rfl

private lemma measurable_portfolioReturnPerturbed (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) : Measurable (fun ζ : Fin n → ℝ ↦ portfolioReturnPerturbed μ0 shifts x ζ) := by
  have heq : (fun ζ : Fin n → ℝ ↦ portfolioReturnPerturbed μ0 shifts x ζ) =
      fun ζ ↦ μ0 ⬝ᵥ x + ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j :=
    funext (portfolioReturnPerturbed_eq μ0 shifts x)
  rw [heq]
  exact measurable_const.add
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))

private lemma measurable_portfolioLoss (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ)
    (τ : ℝ) (x : Fin n → ℝ) :
    Measurable (fun ζ : Fin n → ℝ ↦ portfolioLoss μ0 shifts τ x ζ) :=
  measurable_const.sub (measurable_portfolioReturnPerturbed μ0 shifts x)

/-- Expectation identity (`eq6a`): `p(μ, x) = ∫ χ(τ - μ(ζ)^T x) dP(ζ)`. -/
theorem portfolioViolationProb_eq_integral (P : Measure (Fin n → ℝ))
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ : ℝ) (x : Fin n → ℝ) :
    portfolioViolationProb P μ0 shifts τ x =
      ∫ ζ, ChanceConstrained.posStep (portfolioLoss μ0 shifts τ x ζ) ∂P := by
  have heq : {ζ : Fin n → ℝ | portfolioReturnPerturbed μ0 shifts x ζ < τ} =
      {ζ : Fin n → ℝ | 0 < portfolioLoss μ0 shifts τ x ζ} := by
    ext ζ
    simp only [Set.mem_ofPred_eq, portfolioLoss_pos_iff]
  rw [portfolioViolationProb_def, heq]
  exact (ChanceConstrained.integral_posStep_eq_measureReal
    (measurable_portfolioLoss μ0 shifts τ x).aemeasurable).symm

/-- Generating-function expectation upper bound (`eq7`):
`p(μ, x) ≤ ∫ γ(τ - μ(ζ)^T x) dP(ζ)`. -/
theorem prop1_integral_bound {γ : ℝ → ℝ} (hγ : ChanceConstrained.IsGeneratingFunction γ)
    (P : Measure (Fin n → ℝ)) [IsFiniteMeasure P] (μ0 : Fin n → ℝ)
    (shifts : Fin n → Fin n → ℝ) (τ : ℝ) (x : Fin n → ℝ)
    (hint : Integrable (fun ζ ↦ γ (portfolioLoss μ0 shifts τ x ζ)) P) :
    portfolioViolationProb P μ0 shifts τ x ≤
      ∫ ζ, γ (portfolioLoss μ0 shifts τ x ζ) ∂P := by
  have heq : {ζ : Fin n → ℝ | portfolioReturnPerturbed μ0 shifts x ζ < τ} =
      {ζ : Fin n → ℝ | 0 < portfolioLoss μ0 shifts τ x ζ} := by
    ext ζ
    simp only [Set.mem_ofPred_eq, portfolioLoss_pos_iff]
  rw [portfolioViolationProb_def, heq]
  exact ChanceConstrained.measureReal_pos_le_of_integral_gen_le hγ
    (measurable_portfolioLoss μ0 shifts τ x).aemeasurable hint le_rfl

/-- Safe approximation theorem (`\label{prop1}`, `eq7a`):
if `ψPlus P x ≥ ∫ γ(τ - μ(ζ)^T x) dP(ζ)` and `ψPlus P x ≤ 1 - β` for all `P ∈ Pset` with
`x ∈ portfolioSimplex n`, then `x` is feasible for the ambiguous chance-constrained portfolio model
`(\ref{eq4})`. -/
theorem prop1_safe_approx {γ : ℝ → ℝ} (hγ : ChanceConstrained.IsGeneratingFunction γ)
    {Pset : Set (Measure (Fin n → ℝ))} (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ β : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ portfolioSimplex n)
    (hint : ∀ P ∈ Pset, Integrable (fun ζ ↦ γ (portfolioLoss μ0 shifts τ x ζ)) P)
    {ψPlus : Measure (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hψ : ∀ P ∈ Pset, ∫ ζ, γ (portfolioLoss μ0 shifts τ x ζ) ∂P ≤ ψPlus P x)
    (hle : ∀ P ∈ Pset, ψPlus P x ≤ 1 - β) :
    IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x := by
  refine (isAmbiguousPortfolioFeasible_iff_isDRJCCFeasible Pset μ0 shifts τ β x).mpr ⟨hx, ?_⟩
  exact ChanceConstrained.isDRJCCFeasible_of_forall_integral_gen_le hγ hprob
    (fun P _ x' ↦ (measurable_portfolioLoss μ0 shifts τ x').aemeasurable)
    hint fun P hP ↦ (hψ P hP).trans (hle P hP)

/-- Convexity and soundness of the unscaled safe approximation (`\label{prop1}` paired with
`\label{def5}`) when each upper bound `ψPlus P` is convex on `portfolioSimplex n`. -/
theorem prop1_isSafeConvexApproximation {γ : ℝ → ℝ}
    (hγ : ChanceConstrained.IsGeneratingFunction γ)
    {Pset : Set (Measure (Fin n → ℝ))} (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ β : ℝ)
    (hint : ∀ P ∈ Pset, ∀ x ∈ portfolioSimplex n,
      Integrable (fun ζ ↦ γ (portfolioLoss μ0 shifts τ x ζ)) P)
    {ψPlus : Measure (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hψ : ∀ P ∈ Pset, ∀ x ∈ portfolioSimplex n,
      ∫ ζ, γ (portfolioLoss μ0 shifts τ x ζ) ∂P ≤ ψPlus P x)
    (hconv : ∀ P ∈ Pset, ConvexOn ℝ (portfolioSimplex n) (ψPlus P)) :
    IsSafeConvexApproximation Pset μ0 shifts τ β
      {p : (Fin n → ℝ) × (Fin 1 → ℝ) |
        p.1 ∈ portfolioSimplex n ∧ ∀ P ∈ Pset, ψPlus P p.1 ≤ 1 - β} := by
  refine ⟨?_, fun x _ ⟨hx, hle⟩ ↦ prop1_safe_approx hγ hprob μ0 shifts τ β hx
    (fun P hP ↦ hint P hP x hx) (fun P hP ↦ hψ P hP x hx) hle⟩
  rintro ⟨x₁, v₁⟩ ⟨hx₁, h₁⟩ ⟨x₂, v₂⟩ ⟨hx₂, h₂⟩ a b ha hb hab
  have hSconv : Convex ℝ (portfolioSimplex n) := convex_portfolioSimplex n
  refine ⟨hSconv hx₁ hx₂ ha hb hab, fun P hP ↦ ?_⟩
  have hle_comb := (hconv P hP).2 hx₁ hx₂ ha hb hab
  simp only [smul_eq_mul] at hle_comb
  calc
    ψPlus P (a • x₁ + b • x₂)
        ≤ a * ψPlus P x₁ + b * ψPlus P x₂ := hle_comb
    _ ≤ a * (1 - β) + b * (1 - β) :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁ P hP) ha)
          (mul_le_mul_of_nonneg_left (h₂ P hP) hb)
    _ = 1 - β := by rw [← add_mul, hab, one_mul]

/-- Repaired scaled expectation bound (`\ref{eq8}` with `≤` in place of the source's reversed `≥`):
for any `α > 0`, `p(μ, x) ≤ ψPlus P α x`. -/
theorem eq8_repaired_scaled_bound {γ : ℝ → ℝ} (hγ : ChanceConstrained.IsGeneratingFunction γ)
    (P : Measure (Fin n → ℝ)) [IsFiniteMeasure P]
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ : ℝ) (x : Fin n → ℝ)
    {α : ℝ} (hα : 0 < α)
    (hint : Integrable (fun ζ ↦ γ (α⁻¹ * portfolioLoss μ0 shifts τ x ζ)) P)
    {ψPlus : ℝ → ℝ}
    (hψ : ∫ ζ, γ (α⁻¹ * portfolioLoss μ0 shifts τ x ζ) ∂P ≤ ψPlus α) :
    portfolioViolationProb P μ0 shifts τ x ≤ ψPlus α := by
  have heq : {ζ : Fin n → ℝ | portfolioReturnPerturbed μ0 shifts x ζ < τ} =
      {ζ : Fin n → ℝ | 0 < portfolioLoss μ0 shifts τ x ζ} := by
    ext ζ
    simp only [Set.mem_ofPred_eq, portfolioLoss_pos_iff]
  rw [portfolioViolationProb_def, heq]
  have heq_mul : {ζ : Fin n → ℝ | 0 < portfolioLoss μ0 shifts τ x ζ} =
      {ζ : Fin n → ℝ | 0 < α⁻¹ * portfolioLoss μ0 shifts τ x ζ} := by
    ext ζ
    simp [mul_pos_iff_of_pos_left (inv_pos.mpr hα)]
  rw [heq_mul]
  exact (ChanceConstrained.measureReal_pos_le_of_integral_gen_le hγ
    ((measurable_portfolioLoss μ0 shifts τ x).aemeasurable.const_mul α⁻¹) hint le_rfl).trans hψ

/-- Single-scale safe approximation (`\label{eq9}`):
for any `α > 0`, `ψPlus P α x ≤ 1 - β` across `P ∈ Pset` ensures ambiguous feasibility. -/
theorem eq9_scaled_safe_approx {γ : ℝ → ℝ} (hγ : ChanceConstrained.IsGeneratingFunction γ)
    {Pset : Set (Measure (Fin n → ℝ))} (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ β : ℝ)
    {α : ℝ} (hα : 0 < α) {x : Fin n → ℝ} (hx : x ∈ portfolioSimplex n)
    (hint : ∀ P ∈ Pset,
      Integrable (fun ζ ↦ γ (α⁻¹ * portfolioLoss μ0 shifts τ x ζ)) P)
    {ψPlus : Measure (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ}
    (hψ : ∀ P ∈ Pset,
      ∫ ζ, γ (α⁻¹ * portfolioLoss μ0 shifts τ x ζ) ∂P ≤ ψPlus P α x)
    (hle : ∀ P ∈ Pset, ψPlus P α x ≤ 1 - β) :
    IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x := by
  refine (isAmbiguousPortfolioFeasible_iff_isDRJCCFeasible Pset μ0 shifts τ β x).mpr ⟨hx, ?_⟩
  refine ChanceConstrained.isDRJCCFeasible_of_forall_measureReal_pos_le hprob
    (fun P _ y ↦ (measurableSet_le (measurable_portfolioLoss μ0 shifts τ y)
      measurable_const).nullMeasurableSet)
    fun P hP ↦ ?_
  have := hprob P hP
  have heq : {ζ : Fin n → ℝ | 0 < portfolioLoss μ0 shifts τ x ζ} =
      {ζ : Fin n → ℝ | portfolioReturnPerturbed μ0 shifts x ζ < τ} := by
    ext ζ; simp only [Set.mem_ofPred_eq, portfolioLoss_pos_iff]
  rw [heq, ← portfolioViolationProb_def]
  exact (eq8_repaired_scaled_bound hγ P μ0 shifts τ x hα (hint P hP)
    (ψPlus := fun α' ↦ ψPlus P α' x) (hψ P hP)).trans (hle P hP)

/-- Scaled-infimum safe approximation (`\label{eq10}`):
for `β ≤ 1`, if `inf_{α > 0} (α * ψPlus P α x - α * (1 - β)) ≤ 0` for all `P ∈ Pset`, then
`x` is feasible for `(\ref{eq4})`. -/
theorem eq10_sInf_safe_approx {γ : ℝ → ℝ} (hγ : ChanceConstrained.IsGeneratingFunction γ)
    {Pset : Set (Measure (Fin n → ℝ))} (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ β : ℝ) (hβ : β ≤ 1)
    {x : Fin n → ℝ} (hx : x ∈ portfolioSimplex n)
    (hint : ∀ P ∈ Pset, ∀ α > 0,
      Integrable (fun ζ ↦ γ (α⁻¹ * portfolioLoss μ0 shifts τ x ζ)) P)
    {ψPlus : Measure (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ}
    (hψ : ∀ P ∈ Pset, ∀ α > 0,
      ∫ ζ, γ (α⁻¹ * portfolioLoss μ0 shifts τ x ζ) ∂P ≤ ψPlus P α x)
    (hinf : ∀ P ∈ Pset,
      sInf {r : ℝ | ∃ α > 0, r = α * ψPlus P α x - α * (1 - β)} ≤ 0) :
    IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x := by
  refine (isAmbiguousPortfolioFeasible_iff_isDRJCCFeasible Pset μ0 shifts τ β x).mpr ⟨hx, ?_⟩
  exact ChanceConstrained.isDRJCCFeasible_of_forall_sInf_scaled_le hγ hprob
    (fun P _ x' ↦ (measurable_portfolioLoss μ0 shifts τ x').aemeasurable)
    hint hψ hβ hinf

/-- Joint convexity and soundness of the perspective-scaled safe approximation (`\label{eq10}` +
`\label{def5}`) when the perspective `(x, α) ↦ α * ψPlus P α x` is convex on
`portfolioSimplex n × (0, ∞)` (including the finite-scale closure via explicit `α > 0` witness). -/
theorem eq10_isSafeConvexApproximation {γ : ℝ → ℝ}
    (hγ : ChanceConstrained.IsGeneratingFunction γ)
    {Pset : Set (Measure (Fin n → ℝ))} (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ β : ℝ)
    (hint : ∀ P ∈ Pset, ∀ x ∈ portfolioSimplex n, ∀ α > 0,
      Integrable (fun ζ ↦ γ (α⁻¹ * portfolioLoss μ0 shifts τ x ζ)) P)
    {ψPlus : Measure (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ}
    (hψ : ∀ P ∈ Pset, ∀ x ∈ portfolioSimplex n, ∀ α > 0,
      ∫ ζ, γ (α⁻¹ * portfolioLoss μ0 shifts τ x ζ) ∂P ≤ ψPlus P α x)
    (hpersp : ∀ P ∈ Pset,
      ConvexOn ℝ {q : (Fin n → ℝ) × (Fin 1 → ℝ) | q.1 ∈ portfolioSimplex n ∧ 0 < q.2 0}
        (fun q ↦ q.2 0 * ψPlus P (q.2 0) q.1)) :
    IsSafeConvexApproximation Pset μ0 shifts τ β
      {q : (Fin n → ℝ) × (Fin 1 → ℝ) |
        q.1 ∈ portfolioSimplex n ∧ 0 < q.2 0 ∧
          ∀ P ∈ Pset, q.2 0 * ψPlus P (q.2 0) q.1 - q.2 0 * (1 - β) ≤ 0} := by
  refine ⟨?_, fun x α ⟨hx, hα, hle⟩ ↦ ?_⟩
  · rintro ⟨x₁, α₁⟩ ⟨hx₁, hα₁, h₁⟩ ⟨x₂, α₂⟩ ⟨hx₂, hα₂, h₂⟩ a b ha hb hab
    have hSconv : Convex ℝ (portfolioSimplex n) := convex_portfolioSimplex n
    have hα_pos : 0 < (a • α₁ + b • α₂) 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul]
        exact hα₂
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hα₁) (mul_nonneg hb hα₂.le)
    refine ⟨hSconv hx₁ hx₂ ha hb hab, hα_pos, fun P hP ↦ ?_⟩
    have hcomb := (hpersp P hP).2 ⟨hx₁, hα₁⟩ ⟨hx₂, hα₂⟩ ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb ⊢
    have h1 := h₁ P hP
    have h2 := h₂ P hP
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcomb ⊢
    nlinarith
  · exact eq9_scaled_safe_approx hγ hprob μ0 shifts τ β hα hx
      (fun P hP ↦ hint P hP x hx (α 0) hα)
      (fun P hP ↦ hψ P hP x hx (α 0) hα)
      fun P hP ↦ by
        have h1 : α 0 * ψPlus P (α 0) x ≤ α 0 * (1 - β) := sub_nonpos.mp (hle P hP)
        exact le_of_mul_le_mul_left h1 hα

end Section3SafeApprox

end Papers.arxiv_2311_04598
