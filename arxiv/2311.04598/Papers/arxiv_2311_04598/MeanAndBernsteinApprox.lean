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
public import Papers.arxiv_2311_04598.GeneratingApprox

/-!
# First-Moment and Bernstein Safe Convex Approximations (`arXiv:2311.04598v1`, Section 4.1)

Formalization of Section 4.1 (`\label{sec4.1}`) and the Section 4 ambiguity families of Pulak Swain
and Akshay Kumar Ojha, *Robust Portfolio Optimization under Ambiguous Chance Constraints*
(`arXiv:2311.04598v1`, `template.tex`):

1. **Ambiguity Families (`\label{section4}`, `\label{sec4.1}`, `\label{sec4.2}`)**:
   - `firstMomentAmbiguitySet mL mU` (`mL j ≤ E[ζ_j] ≤ mU j`).
   - `mgfAmbiguitySet M` (product-independent perturbations with finite global MGFs bounded by
     `M j t`).
   - `meanVarianceAmbiguitySet mL mU s` (pairwise-independent perturbations with mean bounds
     `[mL j, mU j]` and variance bounds `Var[ζ_j] ≤ s j ^ 2`).
2. **Section 4.1.1 — Piecewise Linear Generating Function (`\label{theorem1}`, `eq10a`–`eq10g`)**:
   - Sign-aware first-moment bound (`eq10f_repaired_pwl_bound`), safe convex approximation
     (`theorem1_pwl_safe_approx`, `theorem1_isSafeConvexApproximation`), and the sharp
     specialization recovering printed `eq10g` under non-negative shifts and almost-sure hinge
     nonnegativity (`theorem1_pwl_nonneg_shifts_of_ae_nonneg`).
3. **Section 4.1.2 — Exponential / Bernstein Approximation (`\label{theorem2}`, `eq10h`–`eq12`)**:
   - True Bernstein / Chernoff MGF (`theorem2_mgf_safe_approx`) and cumulant log-MGF
     (`theorem2_log_mgf_safe_approx`, `theorem2_log_mgf_isSafeConvexApproximation`) safe convex
     approximations fixing the reversed Jensen logarithm in printed `eq10j`–`eq12`.

## Main declarations

- `Papers.«arxiv-2311.04598».firstMomentAmbiguitySet`,
  `Papers.«arxiv-2311.04598».mgfAmbiguitySet`,
  `Papers.«arxiv-2311.04598».meanVarianceAmbiguitySet`.
- `Papers.«arxiv-2311.04598».eq10f_repaired_pwl_bound`,
  `Papers.«arxiv-2311.04598».theorem1_pwl_safe_approx`,
  `Papers.«arxiv-2311.04598».theorem1_isSafeConvexApproximation`,
  `Papers.«arxiv-2311.04598».theorem1_pwl_nonneg_shifts_of_ae_nonneg`.
- `Papers.«arxiv-2311.04598».theorem2_mgf_safe_approx`,
  `Papers.«arxiv-2311.04598».theorem2_log_mgf_safe_approx`,
  `Papers.«arxiv-2311.04598».theorem2_log_mgf_isSafeConvexApproximation`.

## Source correspondence

Anchored to `template.tex` (Section 4.1, lines 337–553):
- `\label{sec4.1}`, `\label{eq10a}`–`\label{eq10g}`, `\label{theorem1}`:
  `firstMomentAmbiguitySet`, `eq10f_repaired_pwl_bound`, `theorem1_pwl_safe_approx`,
  `theorem1_isSafeConvexApproximation`, `theorem1_pwl_nonneg_shifts_of_ae_nonneg`.
- `\label{eq10h}`–`\label{eq12}`, `\label{theorem2}`:
  `mgfAmbiguitySet`, `theorem2_mgf_safe_approx`, `theorem2_log_mgf_safe_approx`,
  `theorem2_log_mgf_isSafeConvexApproximation`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2311_04598

/-! ### 1. Ambiguity Families of Perturbation Distributions (`\label{section4}`) -/

section AmbiguitySets

variable {n : ℕ}

/-- Ambiguity set `𝒫₁(mL, mU)` of probability distributions `P` on `Fin n → ℝ` whose coordinate
projections `ζ ↦ ζ j` are integrable and satisfy mean bounds `mL j ≤ ∫ ζ, ζ j ∂P ≤ mU j`
(`\label{sec4.1}`). -/
def firstMomentAmbiguitySet (mL mU : Fin n → ℝ) : Set (Measure (Fin n → ℝ)) :=
  {P | IsProbabilityMeasure P ∧
    ∀ j : Fin n, Integrable (fun ζ : Fin n → ℝ ↦ ζ j) P ∧
      mL j ≤ (∫ ζ : Fin n → ℝ, ζ j ∂P) ∧ (∫ ζ : Fin n → ℝ, ζ j ∂P) ≤ mU j}

/-- Definitional unfolding of `firstMomentAmbiguitySet`. -/
theorem firstMomentAmbiguitySet_def (mL mU : Fin n → ℝ) :
    firstMomentAmbiguitySet mL mU =
      {P | IsProbabilityMeasure P ∧
        ∀ j : Fin n, Integrable (fun ζ : Fin n → ℝ ↦ ζ j) P ∧
          mL j ≤ (∫ ζ : Fin n → ℝ, ζ j ∂P) ∧ (∫ ζ : Fin n → ℝ, ζ j ∂P) ≤ mU j} := rfl

@[simp, grind =]
theorem mem_firstMomentAmbiguitySet_iff {mL mU : Fin n → ℝ} {P : Measure (Fin n → ℝ)} :
    P ∈ firstMomentAmbiguitySet mL mU ↔
      IsProbabilityMeasure P ∧
        ∀ j : Fin n, Integrable (fun ζ : Fin n → ℝ ↦ ζ j) P ∧
          mL j ≤ (∫ ζ : Fin n → ℝ, ζ j ∂P) ∧ (∫ ζ : Fin n → ℝ, ζ j ∂P) ≤ mU j :=
  Iff.rfl

/-- Ambiguity set `𝒫_mgf(M)` of product-independent probability distributions `P` on `Fin n → ℝ`
whose coordinate MGFs `mgf (fun ζ ↦ ζ j) P t` are globally finite and bounded by `M j t`
(`\label{sec4.1}`). -/
def mgfAmbiguitySet (M : Fin n → ℝ → ℝ) : Set (Measure (Fin n → ℝ)) :=
  {P | IsProbabilityMeasure P ∧
    iIndepFun (fun j (ζ : Fin n → ℝ) ↦ ζ j) P ∧
    ∀ j t, Integrable (fun ζ : Fin n → ℝ ↦ Real.exp (t * ζ j)) P ∧
      mgf (fun ζ : Fin n → ℝ ↦ ζ j) P t ≤ M j t}

/-- Definitional unfolding of `mgfAmbiguitySet`. -/
theorem mgfAmbiguitySet_def (M : Fin n → ℝ → ℝ) :
    mgfAmbiguitySet M =
      {P | IsProbabilityMeasure P ∧
        iIndepFun (fun j (ζ : Fin n → ℝ) ↦ ζ j) P ∧
        ∀ j t, Integrable (fun ζ : Fin n → ℝ ↦ Real.exp (t * ζ j)) P ∧
          mgf (fun ζ : Fin n → ℝ ↦ ζ j) P t ≤ M j t} := rfl

@[simp, grind =]
theorem mem_mgfAmbiguitySet_iff {M : Fin n → ℝ → ℝ} {P : Measure (Fin n → ℝ)} :
    P ∈ mgfAmbiguitySet M ↔
      IsProbabilityMeasure P ∧
        iIndepFun (fun j (ζ : Fin n → ℝ) ↦ ζ j) P ∧
        ∀ j t, Integrable (fun ζ : Fin n → ℝ ↦ Real.exp (t * ζ j)) P ∧
          mgf (fun ζ : Fin n → ℝ ↦ ζ j) P t ≤ M j t :=
  Iff.rfl

/-- Ambiguity set `𝒫₂(mL, mU, s)` of pairwise-independent square-integrable distributions `P` on
`Fin n → ℝ` with coordinate mean intervals `[mL j, mU j]` and variance bounds `Var[ζ_j; P] ≤ s_j^2`
(`\label{sec4.2}`). -/
def meanVarianceAmbiguitySet (mL mU s : Fin n → ℝ) : Set (Measure (Fin n → ℝ)) :=
  {P | IsProbabilityMeasure P ∧
    Pairwise (fun i j ↦ IndepFun (fun ζ : Fin n → ℝ ↦ ζ i) (fun ζ : Fin n → ℝ ↦ ζ j) P) ∧
    ∀ j : Fin n, MemLp (fun ζ : Fin n → ℝ ↦ ζ j) 2 P ∧
      mL j ≤ (∫ ζ : Fin n → ℝ, ζ j ∂P) ∧ (∫ ζ : Fin n → ℝ, ζ j ∂P) ≤ mU j ∧
      Var[fun ζ : Fin n → ℝ ↦ ζ j; P] ≤ s j ^ 2}

/-- Definitional unfolding of `meanVarianceAmbiguitySet`. -/
theorem meanVarianceAmbiguitySet_def (mL mU s : Fin n → ℝ) :
    meanVarianceAmbiguitySet mL mU s =
      {P | IsProbabilityMeasure P ∧
        Pairwise (fun i j ↦ IndepFun (fun ζ : Fin n → ℝ ↦ ζ i) (fun ζ : Fin n → ℝ ↦ ζ j) P) ∧
        ∀ j : Fin n, MemLp (fun ζ : Fin n → ℝ ↦ ζ j) 2 P ∧
          mL j ≤ (∫ ζ : Fin n → ℝ, ζ j ∂P) ∧ (∫ ζ : Fin n → ℝ, ζ j ∂P) ≤ mU j ∧
          Var[fun ζ : Fin n → ℝ ↦ ζ j; P] ≤ s j ^ 2} := rfl

@[simp, grind =]
theorem mem_meanVarianceAmbiguitySet_iff {mL mU s : Fin n → ℝ} {P : Measure (Fin n → ℝ)} :
    P ∈ meanVarianceAmbiguitySet mL mU s ↔
      IsProbabilityMeasure P ∧
        Pairwise (fun i j ↦ IndepFun (fun ζ : Fin n → ℝ ↦ ζ i) (fun ζ : Fin n → ℝ ↦ ζ j) P) ∧
        ∀ j : Fin n, MemLp (fun ζ : Fin n → ℝ ↦ ζ j) 2 P ∧
          mL j ≤ (∫ ζ : Fin n → ℝ, ζ j ∂P) ∧ (∫ ζ : Fin n → ℝ, ζ j ∂P) ≤ mU j ∧
          Var[fun ζ : Fin n → ℝ ↦ ζ j; P] ≤ s j ^ 2 :=
  Iff.rfl

end AmbiguitySets

/-! ### 2. Piecewise Linear Generating Function (`\label{theorem1}`, `eq10a`–`eq10g`) -/

section Theorem1PWL

variable {n : ℕ}

private lemma measurable_portfolioLoss_aux (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ)
    (τ : ℝ) (x : Fin n → ℝ) :
    Measurable (fun ζ : Fin n → ℝ ↦ portfolioLoss μ0 shifts τ x ζ) := by
  have heq : (fun ζ : Fin n → ℝ ↦ portfolioLoss μ0 shifts τ x ζ) =
      fun ζ ↦ (τ - μ0 ⬝ᵥ x) - ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j :=
    funext (portfolioLoss_eq μ0 shifts τ x)
  rw [heq]
  exact measurable_const.sub
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))

/-- Repaired componentwise expectation bound (`eq10e`–`eq10f`) for the affine expression
`1 + τ - μ(ζ)^T x` under `P ∈ firstMomentAmbiguitySet mL mU`, using `min` to handle arbitrary signs
of `(shifts j) ⬝ᵥ x`. -/
theorem eq10f_repaired_pwl_bound {P : Measure (Fin n → ℝ)} {mL mU : Fin n → ℝ}
    (hP : P ∈ firstMomentAmbiguitySet mL mU) (μ0 : Fin n → ℝ)
    (shifts : Fin n → Fin n → ℝ) (τ : ℝ) (x : Fin n → ℝ) :
    ∫ ζ : Fin n → ℝ, (1 + portfolioLoss μ0 shifts τ x ζ) ∂P ≤
      1 + τ - μ0 ⬝ᵥ x - ∑ j : Fin n, min (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j) := by
  rw [mem_firstMomentAmbiguitySet_iff] at hP
  rcases hP with ⟨_, hζ⟩
  have heq : (fun ζ : Fin n → ℝ ↦ 1 + portfolioLoss μ0 shifts τ x ζ) =
      fun ζ ↦ (1 + τ - μ0 ⬝ᵥ x) - ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j := by
    ext ζ
    rw [portfolioLoss_eq]
    ring
  rw [heq]
  exact ChanceConstrained.integral_sub_weighted_le
    (fun j ↦ (hζ j).1) (fun j ↦ (hζ j).2) (1 + τ - μ0 ⬝ᵥ x) fun j ↦ (shifts j) ⬝ᵥ x

/-- Repaired Theorem 1 (`\label{theorem1}`, `eq10a`–`eq10c`):
The exact piecewise-linear expectation constraint `∫ pwlGenFun (τ - μ(ζ)^T x) ∂P ≤ 1 - β` across
`P ∈ Pset` ensures ambiguous portfolio chance-constraint feasibility. -/
theorem theorem1_pwl_safe_approx {Pset : Set (Measure (Fin n → ℝ))}
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ β : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ portfolioSimplex n)
    (hint : ∀ P ∈ Pset,
      Integrable (fun ζ ↦ ChanceConstrained.pwlGenFun (portfolioLoss μ0 shifts τ x ζ)) P)
    (hle : ∀ P ∈ Pset,
      ∫ ζ, ChanceConstrained.pwlGenFun (portfolioLoss μ0 shifts τ x ζ) ∂P ≤ 1 - β) :
    IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x :=
  prop1_safe_approx ChanceConstrained.isGeneratingFunction_pwlGenFun hprob μ0 shifts τ β hx
    hint (ψPlus := fun P x' ↦
      ∫ ζ, ChanceConstrained.pwlGenFun (portfolioLoss μ0 shifts τ x' ζ) ∂P)
    (fun _ _ ↦ le_rfl) hle

/-- Convexity and soundness of the exact piecewise-linear safe approximation (`\label{theorem1}`
with `pwlGenFun`, `eq10b`–`eq10c`) over any subset of `Pset` where integrability holds. -/
theorem theorem1_isSafeConvexApproximation {Pset : Set (Measure (Fin n → ℝ))}
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ β : ℝ)
    (hint : ∀ P ∈ Pset, ∀ x ∈ portfolioSimplex n,
      Integrable (fun ζ ↦ ChanceConstrained.pwlGenFun (portfolioLoss μ0 shifts τ x ζ)) P) :
    IsSafeConvexApproximation Pset μ0 shifts τ β
      {p : (Fin n → ℝ) × (Fin 1 → ℝ) | p.1 ∈ portfolioSimplex n ∧
        ∀ P ∈ Pset,
          ∫ ζ, ChanceConstrained.pwlGenFun (portfolioLoss μ0 shifts τ p.1 ζ) ∂P ≤ 1 - β} := by
  have hconv : ∀ P ∈ Pset, ConvexOn ℝ (portfolioSimplex n)
      (fun x ↦ ∫ ζ, ChanceConstrained.pwlGenFun (portfolioLoss μ0 shifts τ x ζ) ∂P) := by
    intro P hP
    have := hprob P hP
    refine ⟨convex_portfolioSimplex n, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
    have haff : ∀ ζ : Fin n → ℝ,
        portfolioLoss μ0 shifts τ (a • x₁ + b • x₂) ζ =
          a * portfolioLoss μ0 shifts τ x₁ ζ + b * portfolioLoss μ0 shifts τ x₂ ζ := fun ζ ↦ by
      simp only [portfolioLoss_eq, dotProduct_smul, dotProduct_add, smul_eq_mul]
      rw [show (∑ j : Fin n, (a * (shifts j ⬝ᵥ x₁) + b * (shifts j ⬝ᵥ x₂)) * ζ j) =
          a * ∑ j : Fin n, ((shifts j) ⬝ᵥ x₁) * ζ j +
          b * ∑ j : Fin n, ((shifts j) ⬝ᵥ x₂) * ζ j by
        simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]]
      calc
        τ - (a * (μ0 ⬝ᵥ x₁) + b * (μ0 ⬝ᵥ x₂)) -
            (a * ∑ j : Fin n, ((shifts j) ⬝ᵥ x₁) * ζ j +
             b * ∑ j : Fin n, ((shifts j) ⬝ᵥ x₂) * ζ j)
            = (a + b) * τ - (a * (μ0 ⬝ᵥ x₁) + b * (μ0 ⬝ᵥ x₂)) -
                (a * ∑ j : Fin n, ((shifts j) ⬝ᵥ x₁) * ζ j +
                 b * ∑ j : Fin n, ((shifts j) ⬝ᵥ x₂) * ζ j) := by rw [hab, one_mul]
        _ = a * (τ - μ0 ⬝ᵥ x₁ - ∑ j : Fin n, ((shifts j) ⬝ᵥ x₁) * ζ j) +
              b * (τ - μ0 ⬝ᵥ x₂ - ∑ j : Fin n, ((shifts j) ⬝ᵥ x₂) * ζ j) := by ring
    have hpt : ∀ ζ : Fin n → ℝ,
        ChanceConstrained.pwlGenFun (portfolioLoss μ0 shifts τ (a • x₁ + b • x₂) ζ) ≤
          a * ChanceConstrained.pwlGenFun (portfolioLoss μ0 shifts τ x₁ ζ) +
          b * ChanceConstrained.pwlGenFun (portfolioLoss μ0 shifts τ x₂ ζ) := fun ζ ↦ by
      rw [haff ζ]
      simpa [smul_eq_mul] using ChanceConstrained.isGeneratingFunction_pwlGenFun.convex.2
        (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    have hint_rhs : Integrable (fun ζ ↦
        a * ChanceConstrained.pwlGenFun (portfolioLoss μ0 shifts τ x₁ ζ) +
        b * ChanceConstrained.pwlGenFun (portfolioLoss μ0 shifts τ x₂ ζ)) P :=
      ((hint P hP x₁ hx₁).const_mul a).add ((hint P hP x₂ hx₂).const_mul b)
    have hmono := integral_mono (hint P hP _ (convex_portfolioSimplex n hx₁ hx₂ ha hb hab))
      hint_rhs hpt
    rw [integral_add ((hint P hP x₁ hx₁).const_mul a) ((hint P hP x₂ hx₂).const_mul b),
      integral_const_mul, integral_const_mul] at hmono
    simpa [smul_eq_mul] using hmono
  exact prop1_isSafeConvexApproximation ChanceConstrained.isGeneratingFunction_pwlGenFun
    hprob μ0 shifts τ β hint (fun _ _ _ _ ↦ le_rfl) hconv

/-- Sharp Theorem 1 specialization recovering printed `eq10g` under its missing sufficient
hypotheses: `P ⊆ firstMomentAmbiguitySet mL mU`, non-negative shifts `0 ≤ (shifts j) ⬝ᵥ x`, and
almost-sure nonnegativity `0 ≤ 1 + τ - μ(ζ)^T x` (so `pwlGenFun` equals `1 + τ - μ(ζ)^T x` a.e.,
e.g. when `τ - μ(ζ)^T x ≥ -1` a.s. as in the reduction `eq10c → eq10dii`). -/
theorem theorem1_pwl_nonneg_shifts_of_ae_nonneg {mL mU : Fin n → ℝ}
    {Pset : Set (Measure (Fin n → ℝ))} (hPset : Pset ⊆ firstMomentAmbiguitySet mL mU)
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ β : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ portfolioSimplex n)
    (hc : ∀ j : Fin n, 0 ≤ (shifts j) ⬝ᵥ x)
    (hhinge : ∀ P ∈ Pset, ∀ᵐ ζ ∂P, -1 ≤ portfolioLoss μ0 shifts τ x ζ)
    (hle : 1 + τ - μ0 ⬝ᵥ x - ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mL j ≤ 1 - β) :
    IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x := by
  have hprob : ∀ P ∈ Pset, IsProbabilityMeasure P := fun P hP ↦ (hPset hP).1
  refine theorem1_pwl_safe_approx hprob μ0 shifts τ β hx (fun P hP ↦ ?_) (fun P hP ↦ ?_)
  · have := hprob P hP
    have hζ := (hPset hP).2
    have hint_aff : Integrable (fun ζ : Fin n → ℝ ↦ 1 + portfolioLoss μ0 shifts τ x ζ) P := by
      have heq : (fun ζ : Fin n → ℝ ↦ 1 + portfolioLoss μ0 shifts τ x ζ) =
          fun ζ ↦ (1 + τ - μ0 ⬝ᵥ x) - ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j := by
        ext ζ; rw [portfolioLoss_eq]; ring
      rw [heq]
      exact (integrable_const _).sub
        (integrable_finsetSum Finset.univ fun j _ ↦ (hζ j).1.const_mul _)
    refine hint_aff.congr ?_
    filter_upwards [hhinge P hP] with ζ hζ
    exact (ChanceConstrained.pwlGenFun_of_ge hζ).symm
  · have := hprob P hP
    have hae : (fun ζ : Fin n → ℝ ↦ ChanceConstrained.pwlGenFun (portfolioLoss μ0 shifts τ x ζ))
        =ᵐ[P] fun ζ ↦ 1 + portfolioLoss μ0 shifts τ x ζ := by
      filter_upwards [hhinge P hP] with ζ hζ
      exact ChanceConstrained.pwlGenFun_of_ge hζ
    rw [integral_congr_ae hae]
    have hbound := eq10f_repaired_pwl_bound (hPset hP) μ0 shifts τ x
    have hmin : ∑ j : Fin n, min (((shifts j) ⬝ᵥ x) * mL j) (((shifts j) ⬝ᵥ x) * mU j) =
        ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * mL j := by
      refine Finset.sum_congr rfl fun j _ ↦ min_eq_left ?_
      have hm_le : mL j ≤ mU j := ((hPset hP).2 j).2.1.trans ((hPset hP).2 j).2.2
      exact mul_le_mul_of_nonneg_left hm_le (hc j)
    rw [hmin] at hbound
    exact hbound.trans hle

end Theorem1PWL

/-! ### 3. Exponential / Bernstein Approximation (`\label{theorem2}`, `eq10h`–`eq12`) -/

section Theorem2Bernstein

variable {n : ℕ}

/-- True exponential / Bernstein safe approximation (`\label{theorem2}` repaired, MGF form):
under product-independent coordinates `P ∈ mgfAmbiguitySet M`, the tractable convex-in-`x`
product MGF constraint `exp(τ - μ0^T x) * ∏ j, M j (-shifts j ⬝ᵥ x) ≤ 1 - β` implies ambiguous
chance-constraint feasibility. -/
theorem theorem2_mgf_safe_approx {M : Fin n → ℝ → ℝ}
    {Pset : Set (Measure (Fin n → ℝ))} (hPset : Pset ⊆ mgfAmbiguitySet M)
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ β : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ portfolioSimplex n)
    (hle : Real.exp (τ - μ0 ⬝ᵥ x) * ∏ j : Fin n, M j (-((shifts j) ⬝ᵥ x)) ≤ 1 - β) :
    IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x := by
  have hprob : ∀ P ∈ Pset, IsProbabilityMeasure P := fun P hP ↦ (hPset hP).1
  refine (isAmbiguousPortfolioFeasible_iff_isDRJCCFeasible Pset μ0 shifts τ β x).mpr ⟨hx, ?_⟩
  refine ChanceConstrained.isDRJCCFeasible_of_forall_measureReal_pos_le hprob
    (fun P _ y ↦ (measurableSet_le (measurable_portfolioLoss_aux μ0 shifts τ y)
      measurable_const).nullMeasurableSet)
    fun P hP ↦ ?_
  have hmem := hPset hP
  rw [mem_mgfAmbiguitySet_iff] at hmem
  rcases hmem with ⟨_, hindep, hM⟩
  have hbound : Real.exp (τ - μ0 ⬝ᵥ x) *
      ∏ j : Fin n, mgf (fun ζ : Fin n → ℝ ↦ ζ j) P (-((shifts j) ⬝ᵥ x)) ≤ 1 - β := by
    refine le_trans ?_ hle
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hprod : ∏ j : Fin n, mgf (fun ζ : Fin n → ℝ ↦ ζ j) P (-((shifts j) ⬝ᵥ x)) ≤
        ∏ j : Fin n, M j (-((shifts j) ⬝ᵥ x)) := by
      refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp) fun j s hjs ih ↦ ?_
      rw [Finset.prod_insert hjs, Finset.prod_insert hjs]
      exact mul_le_mul (hM j (-((shifts j) ⬝ᵥ x))).2 ih
        (Finset.prod_nonneg fun _ _ ↦ mgf_nonneg)
        (mgf_nonneg.trans (hM j (-((shifts j) ⬝ᵥ x))).2)
    exact hprod
  have hres := ChanceConstrained.measureReal_pos_le_of_mgf_bound hindep
    (fun j ↦ (measurable_pi_apply j).aemeasurable) (τ - μ0 ⬝ᵥ x) (fun j ↦ (shifts j) ⬝ᵥ x)
    (fun j ↦ (hM j (-((shifts j) ⬝ᵥ x))).1) hbound
  have heq : {ζ : Fin n → ℝ | 0 < portfolioLoss μ0 shifts τ x ζ} =
      {ζ : Fin n → ℝ | 0 < (τ - μ0 ⬝ᵥ x) - ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j} := by
    ext ζ; simp only [Set.mem_ofPred_eq, portfolioLoss_eq]
  rw [heq]
  exact hres

/-- True cumulant-generating-function (log-MGF) Bernstein safe approximation (`\label{theorem2}`
repaired, replacing printed `eq12`): for `β < 1`, if each MGF bound `M j t` is strictly positive
and `τ - μ0^T x + ∑ j, log (M j (-shifts j ⬝ᵥ x)) ≤ log (1 - β)`, then `x` is feasible for the
ambiguous chance-constrained portfolio model `(\ref{eq4})`. -/
theorem theorem2_log_mgf_safe_approx {M : Fin n → ℝ → ℝ}
    {Pset : Set (Measure (Fin n → ℝ))} (hPset : Pset ⊆ mgfAmbiguitySet M)
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ β : ℝ) (hβ : β < 1)
    {x : Fin n → ℝ} (hx : x ∈ portfolioSimplex n)
    (hMpos : ∀ j t, 0 < M j t)
    (hlog : τ - μ0 ⬝ᵥ x + ∑ j : Fin n, Real.log (M j (-((shifts j) ⬝ᵥ x))) ≤
      Real.log (1 - β)) :
    IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x := by
  have hexp_le : Real.exp (τ - μ0 ⬝ᵥ x) * ∏ j : Fin n, M j (-((shifts j) ⬝ᵥ x)) ≤ 1 - β := by
    have h1 := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (sub_pos.mpr hβ), Real.exp_add, Real.exp_sum] at h1
    have hprod : ∏ j : Fin n, Real.exp (Real.log (M j (-((shifts j) ⬝ᵥ x)))) =
        ∏ j : Fin n, M j (-((shifts j) ⬝ᵥ x)) :=
      Finset.prod_congr rfl fun j _ ↦ Real.exp_log (hMpos j _)
    rwa [hprod] at h1
  exact theorem2_mgf_safe_approx hPset μ0 shifts τ β hx hexp_le

/-- Convexity and soundness (`\label{def5}`) of the log-MGF Bernstein safe approximation
`theorem2_log_mgf_safe_approx` whenever each upper cumulant `t ↦ Real.log (M j t)` is convex on
`ℝ` (which holds automatically for any exact log-MGF `log ∘ mgf`). -/
theorem theorem2_log_mgf_isSafeConvexApproximation {M : Fin n → ℝ → ℝ}
    {Pset : Set (Measure (Fin n → ℝ))} (hPset : Pset ⊆ mgfAmbiguitySet M)
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ β : ℝ) (hβ : β < 1)
    (hMpos : ∀ j t, 0 < M j t)
    (hlogConv : ∀ j : Fin n, ConvexOn ℝ Set.univ (fun t ↦ Real.log (M j t))) :
    IsSafeConvexApproximation Pset μ0 shifts τ β
      {p : (Fin n → ℝ) × (Fin 1 → ℝ) | p.1 ∈ portfolioSimplex n ∧
        τ - μ0 ⬝ᵥ p.1 + ∑ j : Fin n, Real.log (M j (-((shifts j) ⬝ᵥ p.1))) ≤
          Real.log (1 - β)} := by
  refine ⟨?_, fun x _ ⟨hx, hlog⟩ ↦
    theorem2_log_mgf_safe_approx hPset μ0 shifts τ β hβ hx hMpos hlog⟩
  rintro ⟨x₁, v₁⟩ ⟨hx₁, h₁⟩ ⟨x₂, v₂⟩ ⟨hx₂, h₂⟩ a b ha hb hab
  refine ⟨convex_portfolioSimplex n hx₁ hx₂ ha hb hab, ?_⟩
  have hlin : τ - μ0 ⬝ᵥ (a • x₁ + b • x₂) =
      a * (τ - μ0 ⬝ᵥ x₁) + b * (τ - μ0 ⬝ᵥ x₂) := by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    calc
      τ - (a * (μ0 ⬝ᵥ x₁) + b * (μ0 ⬝ᵥ x₂))
          = (a + b) * τ - (a * (μ0 ⬝ᵥ x₁) + b * (μ0 ⬝ᵥ x₂)) := by rw [hab, one_mul]
      _ = a * (τ - μ0 ⬝ᵥ x₁) + b * (τ - μ0 ⬝ᵥ x₂) := by ring
  have hlog_sum : ∑ j : Fin n, Real.log (M j (-((shifts j) ⬝ᵥ (a • x₁ + b • x₂)))) ≤
      a * ∑ j : Fin n, Real.log (M j (-((shifts j) ⬝ᵥ x₁))) +
      b * ∑ j : Fin n, Real.log (M j (-((shifts j) ⬝ᵥ x₂))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have harg : -((shifts j) ⬝ᵥ (a • x₁ + b • x₂)) =
        a * (-((shifts j) ⬝ᵥ x₁)) + b * (-((shifts j) ⬝ᵥ x₂)) := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    rw [harg]
    have hconv_j := (hlogConv j).2 (Set.mem_univ (-((shifts j) ⬝ᵥ x₁)))
      (Set.mem_univ (-((shifts j) ⬝ᵥ x₂))) ha hb hab
    simpa [smul_eq_mul] using hconv_j
  have hcomb : a * (τ - μ0 ⬝ᵥ x₁ + ∑ j : Fin n, Real.log (M j (-((shifts j) ⬝ᵥ x₁)))) +
      b * (τ - μ0 ⬝ᵥ x₂ + ∑ j : Fin n, Real.log (M j (-((shifts j) ⬝ᵥ x₂)))) ≤
      Real.log (1 - β) := by
    calc
      a * (τ - μ0 ⬝ᵥ x₁ + ∑ j : Fin n, Real.log (M j (-((shifts j) ⬝ᵥ x₁)))) +
          b * (τ - μ0 ⬝ᵥ x₂ + ∑ j : Fin n, Real.log (M j (-((shifts j) ⬝ᵥ x₂))))
          ≤ a * Real.log (1 - β) + b * Real.log (1 - β) :=
            add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
      _ = Real.log (1 - β) := by rw [← add_mul, hab, one_mul]
  change τ - μ0 ⬝ᵥ (a • x₁ + b • x₂) +
      ∑ j : Fin n, Real.log (M j (-((shifts j) ⬝ᵥ (a • x₁ + b • x₂)))) ≤ Real.log (1 - β)
  linarith [hlin, hlog_sum, hcomb]

end Theorem2Bernstein

end Papers.arxiv_2311_04598
