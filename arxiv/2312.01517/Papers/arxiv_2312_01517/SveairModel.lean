module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliki Bitsouni, Nikolaos Gialelis,
   Vasilis Tsilidis, "A novel comparison framework for epidemiological strategies applied to
   age-based restrictions versus horizontal lockdowns", arXiv:2312.01517,
   https://arxiv.org/abs/2312.01517. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Age-Structured SVEAIR Model and Basic Reproductive Number

This module formalizes the core age-structured SVEAIR compartmental model from Appendix A of
Bitsouni, Gialelis, and Tsilidis (`arXiv:2312.01517`) under standard Lean axioms: the
epidemiological parameter structure, the scaled PDE/ODE system, its disease-free equilibrium,
survival probabilities, transition fractions, transmission integrals, and the basic reproductive
number `\mathcal{R}_0`, together with characteristic ODEs and nonnegativity bounds.

## Main declarations

* `SveairEpidemic`, `SveairEpidemic.withRates`, `SveairEpidemic.ofScalarRates`,
  `IsNonnegSveairEpidemic`: model parameters and epidemiological admissibility conditions.
* `forceOfInfection`, `IsSveairSolution`: the age-structured SVEAIR PDE/ODE system.
* `dfeS`, `dfeV`, `isSveairSolution_dfe`, `dfe_effectiveSusceptible`,
  `dfe_effectiveSusceptible_nonneg`, `dfe_effectiveSusceptible_pos`: the disease-free equilibrium
  and its effective susceptible population factor.
* `survivalE`, `survivalA`, `survivalI`, `fracEtoA`, `fracEtoIDirect`, `fracAtoI`, `transA`,
  `transI`, `sveairRA`, `sveairRI`, `sveairR0`: survival probabilities, transition fractions,
  transmission integrals, and the basic reproductive number.
* Survival bounds, characteristic ODEs (`survivalE_hasDerivAt`, `survivalA_hasDerivAt`,
  `survivalI_hasDerivAt`), and nonnegativity of transition fractions, transmission integrals,
  `\mathcal{R}_A`, `\mathcal{R}_I`, and `\mathcal{R}_0`.

## Source correspondence

* Appendix A, SVEAIR PDE/ODE system: `forceOfInfection`, `IsSveairSolution`.
* Appendix A, disease-free equilibrium and basic reproductive number: `dfeS`, `dfeV`,
  `survivalE`, `survivalA`, `survivalI`, `fracEtoA`, `fracEtoIDirect`, `fracAtoI`, `transA`,
  `transI`, `sveairRA`, `sveairRI`, `sveairR0`.
-/

public section

namespace Papers.arxiv_2312_01517

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### Model parameters -/

/-- Parameters of the scaled age-structured SVEAIR epidemiological model. -/
@[ext]
structure SveairEpidemic where
  /-- Total population size `N₀`. -/
  N₀ : ℝ
  /-- Natural birth and death rate `μ`. -/
  μ : ℝ
  /-- Vaccination rate `p`. -/
  p : ℝ
  /-- Vaccine effectiveness `ε`. -/
  ε : ℝ
  /-- Vaccine-induced immunity rate `ζ`. -/
  ζ : ℝ
  /-- Age-dependent latent exit rate `k`. -/
  k : ℝ → ℝ
  /-- Age-dependent asymptomatic progression proportion `q`. -/
  q : ℝ → ℝ
  /-- Age-dependent incubation rate `χ` from asymptomatic to symptomatic infection. -/
  χ : ℝ → ℝ
  /-- Age-dependent asymptomatic transmission rate `β_A`. -/
  βA : ℝ → ℝ
  /-- Age-dependent symptomatic transmission rate `β_I`. -/
  βI : ℝ → ℝ
  /-- Age-dependent asymptomatic recovery rate `γ_A`. -/
  γA : ℝ → ℝ
  /-- Age-dependent symptomatic recovery/removal rate `γ_I`. -/
  γI : ℝ → ℝ
  /-- Age-dependent proportion `ξ` of asymptomatic individuals recovering without symptoms. -/
  ξ : ℝ → ℝ

namespace SveairEpidemic

/-- Replace the intervention-controlled rates `(β_A, β_I, γ_I)` while holding all other
parameters fixed. -/
def withRates (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) : SveairEpidemic :=
  { P with βA := βA', βI := βI', γI := γI' }

/-- Definitional characterization of `SveairEpidemic.withRates`. -/
theorem withRates_def (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    P.withRates βA' βI' γI' = { P with βA := βA', βI := βI', γI := γI' } := by rfl

/-- `withRates` preserves `N₀`. -/
@[simp] theorem withRates_N₀ (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    (P.withRates βA' βI' γI').N₀ = P.N₀ := by rfl

/-- `withRates` preserves `μ`. -/
@[simp] theorem withRates_μ (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    (P.withRates βA' βI' γI').μ = P.μ := by rfl

/-- `withRates` preserves `p`. -/
@[simp] theorem withRates_p (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    (P.withRates βA' βI' γI').p = P.p := by rfl

/-- `withRates` preserves `ε`. -/
@[simp] theorem withRates_ε (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    (P.withRates βA' βI' γI').ε = P.ε := by rfl

/-- `withRates` preserves `ζ`. -/
@[simp] theorem withRates_ζ (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    (P.withRates βA' βI' γI').ζ = P.ζ := by rfl

/-- `withRates` preserves `k`. -/
@[simp] theorem withRates_k (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    (P.withRates βA' βI' γI').k = P.k := by rfl

/-- `withRates` preserves `q`. -/
@[simp] theorem withRates_q (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    (P.withRates βA' βI' γI').q = P.q := by rfl

/-- `withRates` preserves `χ`. -/
@[simp] theorem withRates_χ (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    (P.withRates βA' βI' γI').χ = P.χ := by rfl

/-- `withRates` updates `β_A`. -/
@[simp] theorem withRates_βA (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    (P.withRates βA' βI' γI').βA = βA' := by rfl

/-- `withRates` updates `β_I`. -/
@[simp] theorem withRates_βI (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    (P.withRates βA' βI' γI').βI = βI' := by rfl

/-- `withRates` preserves `γ_A`. -/
@[simp] theorem withRates_γA (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    (P.withRates βA' βI' γI').γA = P.γA := by rfl

/-- `withRates` updates `γ_I`. -/
@[simp] theorem withRates_γI (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    (P.withRates βA' βI' γI').γI = γI' := by rfl

/-- `withRates` preserves `ξ`. -/
@[simp] theorem withRates_ξ (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    (P.withRates βA' βI' γI').ξ = P.ξ := by rfl

/-- Replacing rates by the original rates leaves `P` unchanged. -/
@[simp] theorem withRates_self (P : SveairEpidemic) :
    P.withRates P.βA P.βI P.γI = P := by rfl

/-- Successive `withRates` updates keep the outer rates. -/
@[simp] theorem withRates_withRates (P : SveairEpidemic) (βA₁ βI₁ γI₁ βA₂ βI₂ γI₂ : ℝ → ℝ) :
    (P.withRates βA₁ βI₁ γI₁).withRates βA₂ βI₂ γI₂ = P.withRates βA₂ βI₂ γI₂ := by rfl

/-- Construct `SveairEpidemic` from scalar `ξ`, `γ_A`, and `γ_I` and age-dependent `k`, `q`, `χ`,
`β_A`, and `β_I`. -/
def ofScalarRates (N₀ μ p ε ζ ξ γA γI : ℝ) (k q χ βA βI : ℝ → ℝ) : SveairEpidemic :=
  { N₀ := N₀
    μ := μ
    p := p
    ε := ε
    ζ := ζ
    k := k
    q := q
    χ := χ
    βA := βA
    βI := βI
    γA := fun _ ↦ γA
    γI := fun _ ↦ γI
    ξ := fun _ ↦ ξ }

/-- Definitional characterization of `SveairEpidemic.ofScalarRates`. -/
theorem ofScalarRates_def (N₀ μ p ε ζ ξ γA γI : ℝ) (k q χ βA βI : ℝ → ℝ) :
    ofScalarRates N₀ μ p ε ζ ξ γA γI k q χ βA βI =
      { N₀ := N₀, μ := μ, p := p, ε := ε, ζ := ζ, k := k, q := q, χ := χ,
        βA := βA, βI := βI, γA := fun _ ↦ γA, γI := fun _ ↦ γI, ξ := fun _ ↦ ξ } := by rfl

/-- `ofScalarRates` stores `N₀`. -/
@[simp] theorem ofScalarRates_N₀ (N₀ μ p ε ζ ξ γA γI : ℝ) (k q χ βA βI : ℝ → ℝ) :
    (ofScalarRates N₀ μ p ε ζ ξ γA γI k q χ βA βI).N₀ = N₀ := by rfl

/-- `ofScalarRates` stores `μ`. -/
@[simp] theorem ofScalarRates_μ (N₀ μ p ε ζ ξ γA γI : ℝ) (k q χ βA βI : ℝ → ℝ) :
    (ofScalarRates N₀ μ p ε ζ ξ γA γI k q χ βA βI).μ = μ := by rfl

/-- `ofScalarRates` stores `p`. -/
@[simp] theorem ofScalarRates_p (N₀ μ p ε ζ ξ γA γI : ℝ) (k q χ βA βI : ℝ → ℝ) :
    (ofScalarRates N₀ μ p ε ζ ξ γA γI k q χ βA βI).p = p := by rfl

/-- `ofScalarRates` stores `ε`. -/
@[simp] theorem ofScalarRates_ε (N₀ μ p ε ζ ξ γA γI : ℝ) (k q χ βA βI : ℝ → ℝ) :
    (ofScalarRates N₀ μ p ε ζ ξ γA γI k q χ βA βI).ε = ε := by rfl

/-- `ofScalarRates` stores `ζ`. -/
@[simp] theorem ofScalarRates_ζ (N₀ μ p ε ζ ξ γA γI : ℝ) (k q χ βA βI : ℝ → ℝ) :
    (ofScalarRates N₀ μ p ε ζ ξ γA γI k q χ βA βI).ζ = ζ := by rfl

/-- `ofScalarRates` stores `k`. -/
@[simp] theorem ofScalarRates_k (N₀ μ p ε ζ ξ γA γI : ℝ) (k q χ βA βI : ℝ → ℝ) :
    (ofScalarRates N₀ μ p ε ζ ξ γA γI k q χ βA βI).k = k := by rfl

/-- `ofScalarRates` stores `q`. -/
@[simp] theorem ofScalarRates_q (N₀ μ p ε ζ ξ γA γI : ℝ) (k q χ βA βI : ℝ → ℝ) :
    (ofScalarRates N₀ μ p ε ζ ξ γA γI k q χ βA βI).q = q := by rfl

/-- `ofScalarRates` stores `χ`. -/
@[simp] theorem ofScalarRates_χ (N₀ μ p ε ζ ξ γA γI : ℝ) (k q χ βA βI : ℝ → ℝ) :
    (ofScalarRates N₀ μ p ε ζ ξ γA γI k q χ βA βI).χ = χ := by rfl

/-- `ofScalarRates` stores `β_A`. -/
@[simp] theorem ofScalarRates_βA (N₀ μ p ε ζ ξ γA γI : ℝ) (k q χ βA βI : ℝ → ℝ) :
    (ofScalarRates N₀ μ p ε ζ ξ γA γI k q χ βA βI).βA = βA := by rfl

/-- `ofScalarRates` stores `β_I`. -/
@[simp] theorem ofScalarRates_βI (N₀ μ p ε ζ ξ γA γI : ℝ) (k q χ βA βI : ℝ → ℝ) :
    (ofScalarRates N₀ μ p ε ζ ξ γA γI k q χ βA βI).βI = βI := by rfl

/-- `ofScalarRates` lifts scalar `γ_A` to a constant age-dependent rate. -/
@[simp] theorem ofScalarRates_γA (N₀ μ p ε ζ ξ γA γI : ℝ) (k q χ βA βI : ℝ → ℝ) :
    (ofScalarRates N₀ μ p ε ζ ξ γA γI k q χ βA βI).γA = fun _ ↦ γA := by rfl

/-- `ofScalarRates` lifts scalar `γ_I` to a constant age-dependent rate. -/
@[simp] theorem ofScalarRates_γI (N₀ μ p ε ζ ξ γA γI : ℝ) (k q χ βA βI : ℝ → ℝ) :
    (ofScalarRates N₀ μ p ε ζ ξ γA γI k q χ βA βI).γI = fun _ ↦ γI := by rfl

/-- `ofScalarRates` lifts scalar `ξ` to a constant age-dependent proportion. -/
@[simp] theorem ofScalarRates_ξ (N₀ μ p ε ζ ξ γA γI : ℝ) (k q χ βA βI : ℝ → ℝ) :
    (ofScalarRates N₀ μ p ε ζ ξ γA γI k q χ βA βI).ξ = fun _ ↦ ξ := by rfl

end SveairEpidemic

/-- Epidemiological admissibility conditions (positivity, nonnegativity, and `[0, 1]` bounds) for
`SveairEpidemic`. -/
def IsNonnegSveairEpidemic (P : SveairEpidemic) : Prop :=
  0 ≤ P.N₀ ∧ 0 < P.μ ∧ 0 ≤ P.p ∧ 0 ≤ P.ε ∧ P.ε ≤ 1 ∧ 0 ≤ P.ζ ∧
    (∀ s, 0 ≤ P.k s) ∧ (∀ s, 0 ≤ P.q s ∧ P.q s ≤ 1) ∧ (∀ s, 0 ≤ P.χ s) ∧
    (∀ s, 0 ≤ P.ξ s ∧ P.ξ s ≤ 1) ∧ (∀ s, 0 ≤ P.γA s) ∧ (∀ s, 0 ≤ P.γI s) ∧
    (∀ s, 0 ≤ P.βA s) ∧ (∀ s, 0 ≤ P.βI s)

/-- Characterization of `IsNonnegSveairEpidemic` in terms of componentwise parameter bounds. -/
theorem isNonnegSveairEpidemic_iff (P : SveairEpidemic) :
    IsNonnegSveairEpidemic P ↔
      0 ≤ P.N₀ ∧ 0 < P.μ ∧ 0 ≤ P.p ∧ 0 ≤ P.ε ∧ P.ε ≤ 1 ∧ 0 ≤ P.ζ ∧
        (∀ s, 0 ≤ P.k s) ∧ (∀ s, 0 ≤ P.q s ∧ P.q s ≤ 1) ∧ (∀ s, 0 ≤ P.χ s) ∧
        (∀ s, 0 ≤ P.ξ s ∧ P.ξ s ≤ 1) ∧ (∀ s, 0 ≤ P.γA s) ∧ (∀ s, 0 ≤ P.γI s) ∧
        (∀ s, 0 ≤ P.βA s) ∧ (∀ s, 0 ≤ P.βI s) :=
  Iff.rfl

namespace IsNonnegSveairEpidemic

/-- Nonnegativity of `N₀` from `IsNonnegSveairEpidemic`. -/
theorem N₀_nonneg {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) : 0 ≤ P.N₀ := h.1

/-- Positivity of `μ` from `IsNonnegSveairEpidemic`. -/
theorem μ_pos {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) : 0 < P.μ := h.2.1

/-- Nonnegativity of `μ` from `IsNonnegSveairEpidemic`. -/
theorem μ_nonneg {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) : 0 ≤ P.μ := h.2.1.le

/-- Nonnegativity of `p` from `IsNonnegSveairEpidemic`. -/
theorem p_nonneg {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) : 0 ≤ P.p := h.2.2.1

/-- Nonnegativity of `ε` from `IsNonnegSveairEpidemic`. -/
theorem ε_nonneg {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) : 0 ≤ P.ε := h.2.2.2.1

/-- Upper unit bound on `ε` from `IsNonnegSveairEpidemic`. -/
theorem ε_le_one {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) : P.ε ≤ 1 := h.2.2.2.2.1

/-- Nonnegativity of `1 - ε` from `IsNonnegSveairEpidemic`. -/
theorem one_sub_ε_nonneg {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) : 0 ≤ 1 - P.ε :=
  sub_nonneg.mpr h.ε_le_one

/-- Nonnegativity of `ζ` from `IsNonnegSveairEpidemic`. -/
theorem ζ_nonneg {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) : 0 ≤ P.ζ := h.2.2.2.2.2.1

/-- Nonnegativity of `k` from `IsNonnegSveairEpidemic`. -/
theorem k_nonneg {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) (s : ℝ) : 0 ≤ P.k s :=
  h.2.2.2.2.2.2.1 s

/-- Nonnegativity of `q` from `IsNonnegSveairEpidemic`. -/
theorem q_nonneg {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) (s : ℝ) : 0 ≤ P.q s :=
  (h.2.2.2.2.2.2.2.1 s).1

/-- Upper unit bound on `q` from `IsNonnegSveairEpidemic`. -/
theorem q_le_one {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) (s : ℝ) : P.q s ≤ 1 :=
  (h.2.2.2.2.2.2.2.1 s).2

/-- Nonnegativity of `1 - q` from `IsNonnegSveairEpidemic`. -/
theorem one_sub_q_nonneg {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) (s : ℝ) :
    0 ≤ 1 - P.q s :=
  sub_nonneg.mpr (h.q_le_one s)

/-- Nonnegativity of `χ` from `IsNonnegSveairEpidemic`. -/
theorem χ_nonneg {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) (s : ℝ) : 0 ≤ P.χ s :=
  h.2.2.2.2.2.2.2.2.1 s

/-- Nonnegativity of `ξ` from `IsNonnegSveairEpidemic`. -/
theorem ξ_nonneg {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) (s : ℝ) : 0 ≤ P.ξ s :=
  (h.2.2.2.2.2.2.2.2.2.1 s).1

/-- Upper unit bound on `ξ` from `IsNonnegSveairEpidemic`. -/
theorem ξ_le_one {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) (s : ℝ) : P.ξ s ≤ 1 :=
  (h.2.2.2.2.2.2.2.2.2.1 s).2

/-- Nonnegativity of `1 - ξ` from `IsNonnegSveairEpidemic`. -/
theorem one_sub_ξ_nonneg {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) (s : ℝ) :
    0 ≤ 1 - P.ξ s :=
  sub_nonneg.mpr (h.ξ_le_one s)

/-- Nonnegativity of `γ_A` from `IsNonnegSveairEpidemic`. -/
theorem γA_nonneg {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) (s : ℝ) : 0 ≤ P.γA s :=
  h.2.2.2.2.2.2.2.2.2.2.1 s

/-- Nonnegativity of `γ_I` from `IsNonnegSveairEpidemic`. -/
theorem γI_nonneg {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) (s : ℝ) : 0 ≤ P.γI s :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 s

/-- Nonnegativity of `β_A` from `IsNonnegSveairEpidemic`. -/
theorem βA_nonneg {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) (s : ℝ) : 0 ≤ P.βA s :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1 s

/-- Nonnegativity of `β_I` from `IsNonnegSveairEpidemic`. -/
theorem βI_nonneg {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P) (s : ℝ) : 0 ≤ P.βI s :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2 s

/-- Admissibility is preserved when replacing `(β_A, β_I, γ_I)` with nonnegative functions. -/
theorem withRates {P : SveairEpidemic} (h : IsNonnegSveairEpidemic P)
    {βA' βI' γI' : ℝ → ℝ} (hβA : ∀ s, 0 ≤ βA' s) (hβI : ∀ s, 0 ≤ βI' s)
    (hγI : ∀ s, 0 ≤ γI' s) :
    IsNonnegSveairEpidemic (P.withRates βA' βI' γI') :=
  ⟨h.N₀_nonneg, h.μ_pos, h.p_nonneg, h.ε_nonneg, h.ε_le_one, h.ζ_nonneg,
    h.k_nonneg, fun s ↦ ⟨h.q_nonneg s, h.q_le_one s⟩, h.χ_nonneg,
    fun s ↦ ⟨h.ξ_nonneg s, h.ξ_le_one s⟩, h.γA_nonneg, hγI, hβA, hβI⟩

end IsNonnegSveairEpidemic

/-! ### Age-structured SVEAIR PDE/ODE system -/

/-- Force of infection at time `t` generated by asymptomatic density `a` and symptomatic
density `i` over positive ages `θ > 0`. -/
noncomputable def forceOfInfection (P : SveairEpidemic) (a i : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ θ in Set.Ioi 0, (P.βA θ * a t θ + P.βI θ * i t θ)

/-- Definitional characterization of `forceOfInfection`. -/
theorem forceOfInfection_def (P : SveairEpidemic) (a i : ℝ → ℝ → ℝ) (t : ℝ) :
    forceOfInfection P a i t = ∫ θ in Set.Ioi 0, (P.βA θ * a t θ + P.βI θ * i t θ) := by
  rfl

/-- Zero infectious densities produce zero force of infection. -/
@[simp] theorem forceOfInfection_zero (P : SveairEpidemic) (t : ℝ) :
    forceOfInfection P (fun _ _ ↦ 0) (fun _ _ ↦ 0) t = 0 := by
  rw [forceOfInfection_def]
  simp

/-- A tuple `(S, V, e, a, i)` is a classical solution on `t ≥ 0, θ ≥ 0` to the scaled
age-structured SVEAIR PDE/ODE system with initial values `(S₀, V₀, e₀, a₀, i₀)` and integrable
boundary/infection integrals. -/
def IsSveairSolution (P : SveairEpidemic) (S V : ℝ → ℝ) (e a i : ℝ → ℝ → ℝ)
    (S₀ V₀ : ℝ) (e₀ a₀ i₀ : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t →
    IntegrableOn (fun θ ↦ P.βA θ * a t θ + P.βI θ * i t θ) (Set.Ioi 0)) ∧
  (∀ t, 0 ≤ t → IntegrableOn (fun θ ↦ P.k θ * P.q θ * e t θ) (Set.Ioi 0)) ∧
  (∀ t, 0 ≤ t →
    IntegrableOn (fun θ ↦ P.k θ * (1 - P.q θ) * e t θ + P.χ θ * (1 - P.ξ θ) * a t θ)
      (Set.Ioi 0)) ∧
  (∀ t, 0 ≤ t →
    HasDerivAt S (P.μ * P.N₀ - (P.p + forceOfInfection P a i t + P.μ) * S t) t) ∧
  S 0 = S₀ ∧
  (∀ t, 0 ≤ t →
    HasDerivAt V (P.p * S t - (P.ζ * P.ε + forceOfInfection P a i t * (1 - P.ε) + P.μ) * V t)
      t) ∧
  V 0 = V₀ ∧
  (∀ t, 0 ≤ t → ∀ θ, 0 ≤ θ → ∃ et eθ : ℝ,
    HasDerivAt (fun τ ↦ e τ θ) et t ∧
    HasDerivAt (fun σ ↦ e t σ) eθ θ ∧
    et + eθ = -(P.k θ + P.μ) * e t θ) ∧
  (∀ t, 0 ≤ t → e t 0 = forceOfInfection P a i t * (S t + (1 - P.ε) * V t)) ∧
  (∀ θ, 0 ≤ θ → e 0 θ = e₀ θ) ∧
  (∀ t, 0 ≤ t → ∀ θ, 0 ≤ θ → ∃ at_ aθ : ℝ,
    HasDerivAt (fun τ ↦ a τ θ) at_ t ∧
    HasDerivAt (fun σ ↦ a t σ) aθ θ ∧
    at_ + aθ = -(P.γA θ * P.ξ θ + P.χ θ * (1 - P.ξ θ) + P.μ) * a t θ) ∧
  (∀ t, 0 ≤ t → a t 0 = ∫ θ in Set.Ioi 0, P.k θ * P.q θ * e t θ) ∧
  (∀ θ, 0 ≤ θ → a 0 θ = a₀ θ) ∧
  (∀ t, 0 ≤ t → ∀ θ, 0 ≤ θ → ∃ it iθ : ℝ,
    HasDerivAt (fun τ ↦ i τ θ) it t ∧
    HasDerivAt (fun σ ↦ i t σ) iθ θ ∧
    it + iθ = -(P.γI θ + P.μ) * i t θ) ∧
  (∀ t, 0 ≤ t →
    i t 0 = ∫ θ in Set.Ioi 0, (P.k θ * (1 - P.q θ) * e t θ + P.χ θ * (1 - P.ξ θ) * a t θ)) ∧
  (∀ θ, 0 ≤ θ → i 0 θ = i₀ θ)

/-- Definitional characterization of `IsSveairSolution`. -/
theorem isSveairSolution_iff (P : SveairEpidemic) (S V : ℝ → ℝ) (e a i : ℝ → ℝ → ℝ)
    (S₀ V₀ : ℝ) (e₀ a₀ i₀ : ℝ → ℝ) :
    IsSveairSolution P S V e a i S₀ V₀ e₀ a₀ i₀ ↔
      (∀ t, 0 ≤ t →
        IntegrableOn (fun θ ↦ P.βA θ * a t θ + P.βI θ * i t θ) (Set.Ioi 0)) ∧
      (∀ t, 0 ≤ t → IntegrableOn (fun θ ↦ P.k θ * P.q θ * e t θ) (Set.Ioi 0)) ∧
      (∀ t, 0 ≤ t →
        IntegrableOn (fun θ ↦ P.k θ * (1 - P.q θ) * e t θ + P.χ θ * (1 - P.ξ θ) * a t θ)
          (Set.Ioi 0)) ∧
      (∀ t, 0 ≤ t →
        HasDerivAt S (P.μ * P.N₀ - (P.p + forceOfInfection P a i t + P.μ) * S t) t) ∧
      S 0 = S₀ ∧
      (∀ t, 0 ≤ t →
        HasDerivAt V
          (P.p * S t - (P.ζ * P.ε + forceOfInfection P a i t * (1 - P.ε) + P.μ) * V t) t) ∧
      V 0 = V₀ ∧
      (∀ t, 0 ≤ t → ∀ θ, 0 ≤ θ → ∃ et eθ : ℝ,
        HasDerivAt (fun τ ↦ e τ θ) et t ∧
        HasDerivAt (fun σ ↦ e t σ) eθ θ ∧
        et + eθ = -(P.k θ + P.μ) * e t θ) ∧
      (∀ t, 0 ≤ t → e t 0 = forceOfInfection P a i t * (S t + (1 - P.ε) * V t)) ∧
      (∀ θ, 0 ≤ θ → e 0 θ = e₀ θ) ∧
      (∀ t, 0 ≤ t → ∀ θ, 0 ≤ θ → ∃ at_ aθ : ℝ,
        HasDerivAt (fun τ ↦ a τ θ) at_ t ∧
        HasDerivAt (fun σ ↦ a t σ) aθ θ ∧
        at_ + aθ = -(P.γA θ * P.ξ θ + P.χ θ * (1 - P.ξ θ) + P.μ) * a t θ) ∧
      (∀ t, 0 ≤ t → a t 0 = ∫ θ in Set.Ioi 0, P.k θ * P.q θ * e t θ) ∧
      (∀ θ, 0 ≤ θ → a 0 θ = a₀ θ) ∧
      (∀ t, 0 ≤ t → ∀ θ, 0 ≤ θ → ∃ it iθ : ℝ,
        HasDerivAt (fun τ ↦ i τ θ) it t ∧
        HasDerivAt (fun σ ↦ i t σ) iθ θ ∧
        it + iθ = -(P.γI θ + P.μ) * i t θ) ∧
      (∀ t, 0 ≤ t →
        i t 0 =
          ∫ θ in Set.Ioi 0, (P.k θ * (1 - P.q θ) * e t θ + P.χ θ * (1 - P.ξ θ) * a t θ)) ∧
      (∀ θ, 0 ≤ θ → i 0 θ = i₀ θ) :=
  Iff.rfl

/-! ### Disease-free equilibrium -/

/-- Susceptible population at the disease-free equilibrium. -/
noncomputable def dfeS (P : SveairEpidemic) : ℝ :=
  P.μ * P.N₀ / (P.p + P.μ)

/-- Definitional characterization of `dfeS`. -/
theorem dfeS_def (P : SveairEpidemic) : dfeS P = P.μ * P.N₀ / (P.p + P.μ) := by rfl

/-- Vaccinated population at the disease-free equilibrium. -/
noncomputable def dfeV (P : SveairEpidemic) : ℝ :=
  P.p * dfeS P / (P.ζ * P.ε + P.μ)

/-- Definitional characterization of `dfeV`. -/
theorem dfeV_def (P : SveairEpidemic) : dfeV P = P.p * dfeS P / (P.ζ * P.ε + P.μ) := by rfl

/-- Nonnegativity of `dfeS` under admissible parameters. -/
theorem dfeS_nonneg {P : SveairEpidemic} (hP : IsNonnegSveairEpidemic P) : 0 ≤ dfeS P :=
  div_nonneg (mul_nonneg hP.μ_nonneg hP.N₀_nonneg) (add_nonneg hP.p_nonneg hP.μ_nonneg)

/-- Positivity of `dfeS` when `N₀ > 0`. -/
theorem dfeS_pos {P : SveairEpidemic} (hP : IsNonnegSveairEpidemic P) (hN₀ : 0 < P.N₀) :
    0 < dfeS P :=
  div_pos (mul_pos hP.μ_pos hN₀) (add_pos_of_nonneg_of_pos hP.p_nonneg hP.μ_pos)

/-- Nonnegativity of `dfeV` under admissible parameters. -/
theorem dfeV_nonneg {P : SveairEpidemic} (hP : IsNonnegSveairEpidemic P) : 0 ≤ dfeV P :=
  div_nonneg (mul_nonneg hP.p_nonneg (dfeS_nonneg hP))
    (add_nonneg (mul_nonneg hP.ζ_nonneg hP.ε_nonneg) hP.μ_nonneg)

/-- The constant disease-free state `(dfeS P, dfeV P, 0, 0, 0)` is a solution of the
age-structured SVEAIR system. -/
theorem isSveairSolution_dfe (P : SveairEpidemic) (hμ : 0 < P.μ) (hp : 0 ≤ P.p)
    (hζ : 0 ≤ P.ζ) (hε : 0 ≤ P.ε) :
    IsSveairSolution P (fun _ ↦ dfeS P) (fun _ ↦ dfeV P)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (dfeS P) (dfeV P) 0 0 0 := by
  have hpμ : P.p + P.μ ≠ 0 := (add_pos_of_nonneg_of_pos hp hμ).ne'
  have hζεμ : P.ζ * P.ε + P.μ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hζ hε) hμ).ne'
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun t _ ↦ ?_, rfl, fun t _ ↦ ?_, rfl,
    fun t _ θ _ ↦ ?_, fun t _ ↦ ?_, fun _ _ ↦ rfl, fun t _ θ _ ↦ ?_, fun t _ ↦ ?_,
    fun _ _ ↦ rfl, fun t _ θ _ ↦ ?_, fun t _ ↦ ?_, fun _ _ ↦ rfl⟩
  · simp
  · simp
  · simp
  · have hS : P.μ * P.N₀ - (P.p + forceOfInfection P (fun _ _ ↦ 0) (fun _ _ ↦ 0) t + P.μ) *
        dfeS P = 0 := by
      simp only [forceOfInfection_zero, add_zero, dfeS_def]
      field_simp [hpμ]
      ring
    rw [hS]
    exact hasDerivAt_const t (dfeS P)
  · have hV : P.p * dfeS P -
        (P.ζ * P.ε + forceOfInfection P (fun _ _ ↦ 0) (fun _ _ ↦ 0) t * (1 - P.ε) + P.μ) *
          dfeV P = 0 := by
      simp only [forceOfInfection_zero, zero_mul, add_zero, dfeV_def]
      field_simp [hζεμ]
      ring
    rw [hV]
    exact hasDerivAt_const t (dfeV P)
  · refine ⟨0, 0, hasDerivAt_const t (0 : ℝ), hasDerivAt_const θ (0 : ℝ), ?_⟩
    simp
  · simp
  · refine ⟨0, 0, hasDerivAt_const t (0 : ℝ), hasDerivAt_const θ (0 : ℝ), ?_⟩
    simp
  · simp
  · refine ⟨0, 0, hasDerivAt_const t (0 : ℝ), hasDerivAt_const θ (0 : ℝ), ?_⟩
    simp
  · simp

/-- Effective susceptible population at the disease-free equilibrium. -/
theorem dfe_effectiveSusceptible (P : SveairEpidemic) :
    dfeS P + (1 - P.ε) * dfeV P =
      (P.μ * P.N₀ / (P.p + P.μ)) * (1 + P.p * (1 - P.ε) / (P.ζ * P.ε + P.μ)) := by
  rw [dfeV_def, dfeS_def]
  ring

/-- Nonnegativity of the effective susceptible population factor at the disease-free
equilibrium. -/
theorem dfe_effectiveSusceptible_nonneg {P : SveairEpidemic} (hP : IsNonnegSveairEpidemic P) :
    0 ≤ (P.μ * P.N₀ / (P.p + P.μ)) * (1 + P.p * (1 - P.ε) / (P.ζ * P.ε + P.μ)) := by
  have h1 : 0 ≤ P.μ * P.N₀ / (P.p + P.μ) :=
    div_nonneg (mul_nonneg hP.μ_nonneg hP.N₀_nonneg) (add_nonneg hP.p_nonneg hP.μ_nonneg)
  have h2 : 0 ≤ 1 + P.p * (1 - P.ε) / (P.ζ * P.ε + P.μ) :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg hP.p_nonneg hP.one_sub_ε_nonneg)
      (add_nonneg (mul_nonneg hP.ζ_nonneg hP.ε_nonneg) hP.μ_nonneg))
  exact mul_nonneg h1 h2

/-- Positivity of the effective susceptible population factor at the disease-free equilibrium
when `N₀ > 0`. -/
theorem dfe_effectiveSusceptible_pos {P : SveairEpidemic} (hP : IsNonnegSveairEpidemic P)
    (hN₀ : 0 < P.N₀) :
    0 < (P.μ * P.N₀ / (P.p + P.μ)) * (1 + P.p * (1 - P.ε) / (P.ζ * P.ε + P.μ)) := by
  have h1 : 0 < P.μ * P.N₀ / (P.p + P.μ) :=
    div_pos (mul_pos hP.μ_pos hN₀) (add_pos_of_nonneg_of_pos hP.p_nonneg hP.μ_pos)
  have h2 : 0 ≤ P.p * (1 - P.ε) / (P.ζ * P.ε + P.μ) :=
    div_nonneg (mul_nonneg hP.p_nonneg hP.one_sub_ε_nonneg)
      (add_nonneg (mul_nonneg hP.ζ_nonneg hP.ε_nonneg) hP.μ_nonneg)
  exact mul_pos h1 (by linarith)

/-! ### Survival probabilities and basic reproductive number -/

/-- Survival probability in the exposed compartment `E` up to infection age `s`. -/
noncomputable def survivalE (P : SveairEpidemic) (s : ℝ) : ℝ :=
  Real.exp (- ∫ τ in (0 : ℝ)..s, (P.k τ + P.μ))

/-- Definitional characterization of `survivalE`. -/
theorem survivalE_def (P : SveairEpidemic) (s : ℝ) :
    survivalE P s = Real.exp (- ∫ τ in (0 : ℝ)..s, (P.k τ + P.μ)) := by rfl

/-- Survival probability in the asymptomatic infectious compartment `A` up to age `s`. -/
noncomputable def survivalA (P : SveairEpidemic) (s : ℝ) : ℝ :=
  Real.exp (- ∫ τ in (0 : ℝ)..s, (P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ))

/-- Definitional characterization of `survivalA`. -/
theorem survivalA_def (P : SveairEpidemic) (s : ℝ) :
    survivalA P s =
      Real.exp (- ∫ τ in (0 : ℝ)..s, (P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ)) := by rfl

/-- Survival probability in the symptomatic infectious compartment `I` up to age `s`. -/
noncomputable def survivalI (P : SveairEpidemic) (s : ℝ) : ℝ :=
  Real.exp (- ∫ τ in (0 : ℝ)..s, (P.γI τ + P.μ))

/-- Definitional characterization of `survivalI`. -/
theorem survivalI_def (P : SveairEpidemic) (s : ℝ) :
    survivalI P s = Real.exp (- ∫ τ in (0 : ℝ)..s, (P.γI τ + P.μ)) := by rfl

/-- Fraction of exposed individuals progressing to the asymptomatic compartment `A`. -/
noncomputable def fracEtoA (P : SveairEpidemic) : ℝ :=
  ∫ s in Set.Ioi 0, P.k s * P.q s * survivalE P s

/-- Definitional characterization of `fracEtoA`. -/
theorem fracEtoA_def (P : SveairEpidemic) :
    fracEtoA P = ∫ s in Set.Ioi 0, P.k s * P.q s * survivalE P s := by rfl

/-- Fraction of exposed individuals progressing directly to the symptomatic compartment `I`. -/
noncomputable def fracEtoIDirect (P : SveairEpidemic) : ℝ :=
  ∫ s in Set.Ioi 0, P.k s * (1 - P.q s) * survivalE P s

/-- Definitional characterization of `fracEtoIDirect`. -/
theorem fracEtoIDirect_def (P : SveairEpidemic) :
    fracEtoIDirect P = ∫ s in Set.Ioi 0, P.k s * (1 - P.q s) * survivalE P s := by rfl

/-- Fraction of asymptomatic individuals progressing to the symptomatic compartment `I`. -/
noncomputable def fracAtoI (P : SveairEpidemic) : ℝ :=
  ∫ s in Set.Ioi 0, P.χ s * (1 - P.ξ s) * survivalA P s

/-- Definitional characterization of `fracAtoI`. -/
theorem fracAtoI_def (P : SveairEpidemic) :
    fracAtoI P = ∫ s in Set.Ioi 0, P.χ s * (1 - P.ξ s) * survivalA P s := by rfl

/-- Cumulative weighted asymptomatic transmission rate `∫₀^∞ β_A(s) S_A(s) ds`. -/
noncomputable def transA (P : SveairEpidemic) : ℝ :=
  ∫ s in Set.Ioi 0, P.βA s * survivalA P s

/-- Definitional characterization of `transA`. -/
theorem transA_def (P : SveairEpidemic) :
    transA P = ∫ s in Set.Ioi 0, P.βA s * survivalA P s := by rfl

/-- Cumulative weighted symptomatic transmission rate `∫₀^∞ β_I(s) S_I(s) ds`. -/
noncomputable def transI (P : SveairEpidemic) : ℝ :=
  ∫ s in Set.Ioi 0, P.βI s * survivalI P s

/-- Definitional characterization of `transI`. -/
theorem transI_def (P : SveairEpidemic) :
    transI P = ∫ s in Set.Ioi 0, P.βI s * survivalI P s := by rfl

/-- Asymptomatic contribution `\mathcal{R}_A` to the basic reproductive number. -/
noncomputable def sveairRA (P : SveairEpidemic) : ℝ :=
  fracEtoA P * transA P

/-- Definitional characterization of `sveairRA`. -/
theorem sveairRA_def (P : SveairEpidemic) :
    sveairRA P = fracEtoA P * transA P := by rfl

/-- Symptomatic contribution `\mathcal{R}_I` to the basic reproductive number. -/
noncomputable def sveairRI (P : SveairEpidemic) : ℝ :=
  (fracEtoIDirect P + fracEtoA P * fracAtoI P) * transI P

/-- Definitional characterization of `sveairRI`. -/
theorem sveairRI_def (P : SveairEpidemic) :
    sveairRI P = (fracEtoIDirect P + fracEtoA P * fracAtoI P) * transI P := by rfl

/-- Basic reproductive number `\mathcal{R}_0` of the age-structured SVEAIR model. -/
noncomputable def sveairR0 (P : SveairEpidemic) : ℝ :=
  (P.μ * P.N₀ / (P.p + P.μ)) * (1 + P.p * (1 - P.ε) / (P.ζ * P.ε + P.μ)) *
    (sveairRA P + sveairRI P)

/-- Definitional characterization of `sveairR0`. -/
theorem sveairR0_def (P : SveairEpidemic) :
    sveairR0 P = (P.μ * P.N₀ / (P.p + P.μ)) * (1 + P.p * (1 - P.ε) / (P.ζ * P.ε + P.μ)) *
      (sveairRA P + sveairRI P) := by rfl

/-- Initial survival probability in compartment `E` at age `0` equals `1`. -/
@[simp] theorem survivalE_zero (P : SveairEpidemic) : survivalE P 0 = 1 := by
  rw [survivalE_def]
  simp

/-- Initial survival probability in compartment `A` at age `0` equals `1`. -/
@[simp] theorem survivalA_zero (P : SveairEpidemic) : survivalA P 0 = 1 := by
  rw [survivalA_def]
  simp

/-- Initial survival probability in compartment `I` at age `0` equals `1`. -/
@[simp] theorem survivalI_zero (P : SveairEpidemic) : survivalI P 0 = 1 := by
  rw [survivalI_def]
  simp

/-- Exposed survival probability is unaffected by updating `(β_A, β_I, γ_I)`. -/
@[simp] theorem survivalE_withRates (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    survivalE (P.withRates βA' βI' γI') = survivalE P := by rfl

/-- Asymptomatic survival probability is unaffected by updating `(β_A, β_I, γ_I)`. -/
@[simp] theorem survivalA_withRates (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    survivalA (P.withRates βA' βI' γI') = survivalA P := by rfl

/-- Latent-to-asymptomatic fraction is unaffected by updating `(β_A, β_I, γ_I)`. -/
@[simp] theorem fracEtoA_withRates (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    fracEtoA (P.withRates βA' βI' γI') = fracEtoA P := by rfl

/-- Direct latent-to-symptomatic fraction is unaffected by updating `(β_A, β_I, γ_I)`. -/
@[simp] theorem fracEtoIDirect_withRates (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    fracEtoIDirect (P.withRates βA' βI' γI') = fracEtoIDirect P := by rfl

/-- Asymptomatic-to-symptomatic fraction is unaffected by updating `(β_A, β_I, γ_I)`. -/
@[simp] theorem fracAtoI_withRates (P : SveairEpidemic) (βA' βI' γI' : ℝ → ℝ) :
    fracAtoI (P.withRates βA' βI' γI') = fracAtoI P := by rfl

/-- Symptomatic survival probability is unchanged when `γ_I` is held fixed. -/
theorem survivalI_withRates_of_eq (P : SveairEpidemic) (βA' βI' : ℝ → ℝ) :
    survivalI (P.withRates βA' βI' P.γI) = survivalI P := by rfl

/-- Cumulative asymptomatic transmission is unchanged when `β_A` is held fixed. -/
theorem transA_withRates_of_eq (P : SveairEpidemic) (βI' γI' : ℝ → ℝ) :
    transA (P.withRates P.βA βI' γI') = transA P := by rfl

/-- Cumulative symptomatic transmission is unchanged when `β_I` and `γ_I` are held fixed. -/
theorem transI_withRates_of_eq (P : SveairEpidemic) (βA' : ℝ → ℝ) :
    transI (P.withRates βA' P.βI P.γI) = transI P := by rfl

/-! ### Survival positivity, bounds, and characteristic ODEs -/

/-- Exposed survival probability is strictly positive for all ages. -/
theorem survivalE_pos (P : SveairEpidemic) (s : ℝ) : 0 < survivalE P s :=
  Real.exp_pos _

/-- Asymptomatic survival probability is strictly positive for all ages. -/
theorem survivalA_pos (P : SveairEpidemic) (s : ℝ) : 0 < survivalA P s :=
  Real.exp_pos _

/-- Symptomatic survival probability is strictly positive for all ages. -/
theorem survivalI_pos (P : SveairEpidemic) (s : ℝ) : 0 < survivalI P s :=
  Real.exp_pos _

/-- Exposed survival probability is bounded above by `1` on `[0, ∞)`. -/
theorem survivalE_le_one (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P) {s : ℝ} (hs : 0 ≤ s)
    (hi : IntervalIntegrable (fun τ ↦ P.k τ + P.μ) volume 0 s) :
    survivalE P s ≤ 1 := by
  have h_int : 0 ≤ ∫ τ in (0 : ℝ)..s, (P.k τ + P.μ) := by
    simpa using intervalIntegral.integral_mono_on hs intervalIntegrable_const hi
      fun τ _ ↦ add_nonneg (hP.k_nonneg τ) hP.μ_nonneg
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr h_int)

/-- Asymptomatic survival probability is bounded above by `1` on `[0, ∞)`. -/
theorem survivalA_le_one (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P) {s : ℝ} (hs : 0 ≤ s)
    (hi : IntervalIntegrable (fun τ ↦ P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ) volume 0 s) :
    survivalA P s ≤ 1 := by
  have h_int : 0 ≤ ∫ τ in (0 : ℝ)..s, (P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ) := by
    simpa using intervalIntegral.integral_mono_on hs intervalIntegrable_const hi fun τ _ ↦
      add_nonneg (add_nonneg (mul_nonneg (hP.γA_nonneg τ) (hP.ξ_nonneg τ))
        (mul_nonneg (hP.χ_nonneg τ) (hP.one_sub_ξ_nonneg τ))) hP.μ_nonneg
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr h_int)

/-- Symptomatic survival probability is bounded above by `1` on `[0, ∞)`. -/
theorem survivalI_le_one (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P) {s : ℝ} (hs : 0 ≤ s)
    (hi : IntervalIntegrable (fun τ ↦ P.γI τ + P.μ) volume 0 s) :
    survivalI P s ≤ 1 := by
  have h_int : 0 ≤ ∫ τ in (0 : ℝ)..s, (P.γI τ + P.μ) := by
    simpa using intervalIntegral.integral_mono_on hs intervalIntegrable_const hi
      fun τ _ ↦ add_nonneg (hP.γI_nonneg τ) hP.μ_nonneg
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr h_int)

/-- Characteristic ODE for the exposed survival probability `survivalE`. -/
theorem survivalE_hasDerivAt (P : SveairEpidemic) {s : ℝ}
    (hi : IntervalIntegrable (fun τ ↦ P.k τ + P.μ) volume 0 s)
    (hm : StronglyMeasurableAtFilter (fun τ ↦ P.k τ + P.μ) (𝓝 s))
    (hc : ContinuousAt (fun τ ↦ P.k τ + P.μ) s) :
    HasDerivAt (survivalE P) (-(P.k s + P.μ) * survivalE P s) s := by
  have h_int := (intervalIntegral.integral_hasDerivAt_right hi hm hc).neg
  change HasDerivAt (fun x ↦ Real.exp (-∫ τ in (0 : ℝ)..x, (P.k τ + P.μ)))
    (-(P.k s + P.μ) * Real.exp (-∫ τ in (0 : ℝ)..s, (P.k τ + P.μ))) s
  rw [show -(P.k s + P.μ) * Real.exp (-∫ τ in (0 : ℝ)..s, (P.k τ + P.μ)) =
    Real.exp (-∫ τ in (0 : ℝ)..s, (P.k τ + P.μ)) * -(P.k s + P.μ) by ring]
  exact h_int.exp

/-- Characteristic ODE for the asymptomatic survival probability `survivalA`. -/
theorem survivalA_hasDerivAt (P : SveairEpidemic) {s : ℝ}
    (hi : IntervalIntegrable (fun τ ↦ P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ) volume 0 s)
    (hm : StronglyMeasurableAtFilter
      (fun τ ↦ P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ) (𝓝 s))
    (hc : ContinuousAt (fun τ ↦ P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ) s) :
    HasDerivAt (survivalA P)
      (-(P.γA s * P.ξ s + P.χ s * (1 - P.ξ s) + P.μ) * survivalA P s) s := by
  have h_int := (intervalIntegral.integral_hasDerivAt_right hi hm hc).neg
  change HasDerivAt
    (fun x ↦ Real.exp (-∫ τ in (0 : ℝ)..x, (P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ)))
    (-(P.γA s * P.ξ s + P.χ s * (1 - P.ξ s) + P.μ) *
      Real.exp (-∫ τ in (0 : ℝ)..s, (P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ))) s
  rw [show -(P.γA s * P.ξ s + P.χ s * (1 - P.ξ s) + P.μ) *
      Real.exp (-∫ τ in (0 : ℝ)..s, (P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ)) =
    Real.exp (-∫ τ in (0 : ℝ)..s, (P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ)) *
      -(P.γA s * P.ξ s + P.χ s * (1 - P.ξ s) + P.μ) by ring]
  exact h_int.exp

/-- Characteristic ODE for the symptomatic survival probability `survivalI`. -/
theorem survivalI_hasDerivAt (P : SveairEpidemic) {s : ℝ}
    (hi : IntervalIntegrable (fun τ ↦ P.γI τ + P.μ) volume 0 s)
    (hm : StronglyMeasurableAtFilter (fun τ ↦ P.γI τ + P.μ) (𝓝 s))
    (hc : ContinuousAt (fun τ ↦ P.γI τ + P.μ) s) :
    HasDerivAt (survivalI P) (-(P.γI s + P.μ) * survivalI P s) s := by
  have h_int := (intervalIntegral.integral_hasDerivAt_right hi hm hc).neg
  change HasDerivAt (fun x ↦ Real.exp (-∫ τ in (0 : ℝ)..x, (P.γI τ + P.μ)))
    (-(P.γI s + P.μ) * Real.exp (-∫ τ in (0 : ℝ)..s, (P.γI τ + P.μ))) s
  rw [show -(P.γI s + P.μ) * Real.exp (-∫ τ in (0 : ℝ)..s, (P.γI τ + P.μ)) =
    Real.exp (-∫ τ in (0 : ℝ)..s, (P.γI τ + P.μ)) * -(P.γI s + P.μ) by ring]
  exact h_int.exp

/-! ### Nonnegativity of R_A, R_I, and R_0 -/

/-- Nonnegativity of the latent-to-asymptomatic progression fraction. -/
theorem fracEtoA_nonneg (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P) : 0 ≤ fracEtoA P :=
  setIntegral_nonneg measurableSet_Ioi fun s _ ↦
    mul_nonneg (mul_nonneg (hP.k_nonneg s) (hP.q_nonneg s)) (survivalE_pos P s).le

/-- Nonnegativity of the direct latent-to-symptomatic progression fraction. -/
theorem fracEtoIDirect_nonneg (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P) :
    0 ≤ fracEtoIDirect P :=
  setIntegral_nonneg measurableSet_Ioi fun s _ ↦
    mul_nonneg (mul_nonneg (hP.k_nonneg s) (hP.one_sub_q_nonneg s)) (survivalE_pos P s).le

/-- Nonnegativity of the asymptomatic-to-symptomatic progression fraction. -/
theorem fracAtoI_nonneg (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P) : 0 ≤ fracAtoI P :=
  setIntegral_nonneg measurableSet_Ioi fun s _ ↦
    mul_nonneg (mul_nonneg (hP.χ_nonneg s) (hP.one_sub_ξ_nonneg s)) (survivalA_pos P s).le

/-- Nonnegativity of the cumulative weighted asymptomatic transmission rate. -/
theorem transA_nonneg (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P) : 0 ≤ transA P :=
  setIntegral_nonneg measurableSet_Ioi fun s _ ↦
    mul_nonneg (hP.βA_nonneg s) (survivalA_pos P s).le

/-- Nonnegativity of the cumulative weighted symptomatic transmission rate. -/
theorem transI_nonneg (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P) : 0 ≤ transI P :=
  setIntegral_nonneg measurableSet_Ioi fun s _ ↦
    mul_nonneg (hP.βI_nonneg s) (survivalI_pos P s).le

/-- Nonnegativity of the asymptomatic contribution `\mathcal{R}_A`. -/
theorem sveairRA_nonneg (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P) : 0 ≤ sveairRA P :=
  mul_nonneg (fracEtoA_nonneg P hP) (transA_nonneg P hP)

/-- Nonnegativity of the symptomatic contribution `\mathcal{R}_I`. -/
theorem sveairRI_nonneg (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P) : 0 ≤ sveairRI P :=
  mul_nonneg
    (add_nonneg (fracEtoIDirect_nonneg P hP)
      (mul_nonneg (fracEtoA_nonneg P hP) (fracAtoI_nonneg P hP)))
    (transI_nonneg P hP)

/-- Nonnegativity of the basic reproductive number `\mathcal{R}_0`. -/
theorem sveairR0_nonneg (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P) : 0 ≤ sveairR0 P :=
  mul_nonneg (dfe_effectiveSusceptible_nonneg hP)
    (add_nonneg (sveairRA_nonneg P hP) (sveairRI_nonneg P hP))

end Papers.arxiv_2312_01517
