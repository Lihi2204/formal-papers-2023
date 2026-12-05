module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fazeel Anwar, Muhammad Usman, Muhammad
   Danish Zia, "Perturbation determinant and Levinson's formula for Schr\"odinger operators with
   generalized point interaction", arXiv:2301.11388 (v2), https://arxiv.org/abs/2301.11388.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2301_11388.Defs
public import Papers.arxiv_2301_11388.HalfLineJostLowEnergy
public import Papers.arxiv_2301_11388.SchrodingerOperator

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.SetTheory.Cardinal.Finite
import Papers.arxiv_2301_11388.ContourArgument
import Papers.arxiv_2301_11388.HalfLineJost

/-!
# Low-Energy Asymptotics and Levinson's Formula for Generalized Point Interaction

This module formalizes Section 3 of `arXiv:2301.11388v2`
(`main.tex`), establishing:

* Genuine Faddeev low-energy asymptotics of the perturbation determinant `D(\zeta^2)` as
  `\zeta \to 0` in the closed upper half-plane (Lemma 3.1), derived
  solely from `a d - b c = -1` and `IsFaddeevPotential V_j` (`j = 1, 2`).
* Finiteness and cardinality of the negative discrete spectrum `negEigenvaluesOpA` of the
  unbounded Schrödinger operator `H_V^{\mathcal{A}}` (`schrodingerOpA`) and of its free counterpart
  `H_0^{\mathcal{A}}`.
* Existence, uniqueness, continuity, oddness on `\mathbb{R} \setminus \{0\}`, and high/low-energy
  limits of the canonical scattering phase shift `scatteringPhaseShift`.
* The sharp repaired generalized Levinson formula (Theorem 1.2), proved via the
  indented semicircular contour argument principle (`indented_semicircle_argument_principle`),
  together with the verbatim corollary when `H_0^{\mathcal{A}}` has no negative eigenvalues, a
  Case-1 source disproof when `H_0^{\mathcal{A}}` has a negative bound state, and a non-degenerate
  joint non-vacuity witness.

All proofs use standard Lean axioms only.
-/

public section

open Asymptotics Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_2301_11388

/-! ### Section 1: Low-Energy Constants and Pole/Zero Order Identifications -/

/-- Corrected linear coefficient `\tilde{\alpha}_1` in `L(\zeta) w_1(\zeta) w_2(\zeta)` when
`w_1(0) \neq 0`, `w_2(0) \neq 0`, and `L(0) = 0`. -/
noncomputable def correctedAlpha1 (a b d : ℝ) (w₁₀ w₁'₀ w₂₀ w₂'₀ : ℂ) : ℂ :=
  ((b : ℂ) * (w₁'₀ / w₂₀ + w₂'₀ / w₁₀) + (a : ℂ) * (w₂₀ / w₁₀) - (d : ℂ) * (w₁₀ / w₂₀)) * I

/-- Definitional unfolding of `correctedAlpha1`. -/
theorem correctedAlpha1_def (a b d : ℝ) (w₁₀ w₁'₀ w₂₀ w₂'₀ : ℂ) :
    correctedAlpha1 a b d w₁₀ w₁'₀ w₂₀ w₂'₀ =
      ((b : ℂ) * (w₁'₀ / w₂₀ + w₂'₀ / w₁₀) +
        (a : ℂ) * (w₂₀ / w₁₀) - (d : ℂ) * (w₁₀ / w₂₀)) * I := by
  rw [correctedAlpha1]

/-- `correctedAlpha1` coincides with `faddeevCorrectedAlpha1`. -/
@[simp]
theorem correctedAlpha1_eq_faddeevCorrectedAlpha1 (a b d : ℝ) (w₁₀ w₁'₀ w₂₀ w₂'₀ : ℂ) :
    correctedAlpha1 a b d w₁₀ w₁'₀ w₂₀ w₂'₀ =
      faddeevCorrectedAlpha1 a b d w₁₀ w₁'₀ w₂₀ w₂'₀ := by
  rw [correctedAlpha1_def, faddeevCorrectedAlpha1_def]

/-- When `b = 0`, `correctedAlpha1 = -alpha1`, so the Case-2 zero-order condition agrees on both
`correctedAlpha1` and `alpha1`. -/
theorem hasZeroOrderQ_iff_of_b_eq_zero (a d : ℝ) (L₀ w₁₀ w₁'₀ w₂₀ w₂'₀ : ℂ) :
    (if L₀ ≠ 0 then (0 : ℤ)
      else if correctedAlpha1 a 0 d w₁₀ w₁'₀ w₂₀ w₂'₀ ≠ 0 then 1 else 0) =
    (if L₀ ≠ 0 then (0 : ℤ)
      else if alpha1 a 0 d w₁₀ w₁'₀ w₂₀ w₂'₀ ≠ 0 then 1 else 0) := by
  have hneg : correctedAlpha1 a 0 d w₁₀ w₁'₀ w₂₀ w₂'₀ =
      -alpha1 a 0 d w₁₀ w₁'₀ w₂₀ w₂'₀ := by
    rw [correctedAlpha1_def, alpha1_def]
    simp only [ofReal_zero, zero_mul, zero_add, zero_sub]
    ring
  rw [hneg]
  simp only [neg_ne_zero]

/-- Explicit zero-order integer `Q \in \{0, 1, 2\}` for Case 1/2 (`w_1(0) \neq 0`,
`w_2(0) \neq 0`) evaluated with `correctedAlpha1`. -/
noncomputable def faddeevZeroOrderQ (a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) : ℤ :=
  let w₁₀ := faddeevJost V₁ 0 0
  let w₁'₀ := faddeevJostDeriv V₁ 0 0
  let w₂₀ := faddeevJost V₂ 0 0
  let w₂'₀ := faddeevJostDeriv V₂ 0 0
  if charFuncL a b c d w₁₀ w₁'₀ w₂₀ w₂'₀ ≠ 0 then 0
  else if correctedAlpha1 a b d w₁₀ w₁'₀ w₂₀ w₂'₀ ≠ 0 then 1
  else if b ≠ 0 then 2
  else 0

/-- Explicit zero-order integer `R \in \{0, 1\}` for Case 3 (`w_1(0) = 0`, `w_2(0) \neq 0`). -/
noncomputable def faddeevZeroOrderR (a b : ℝ) (V₁ V₂ : ℝ → ℝ) : ℤ :=
  if alpha2 a b (faddeevJostDeriv V₁ 0 0) (faddeevJost V₂ 0 0)
      (faddeevJostDeriv V₂ 0 0) ≠ 0 then 0 else 1

/-- Explicit zero-order integer `S \in \{0, 1\}` for Case 4 (`w_1(0) \neq 0`, `w_2(0) = 0`). -/
noncomputable def faddeevZeroOrderS (b d : ℝ) (V₁ V₂ : ℝ → ℝ) : ℤ :=
  if alpha3 b d (faddeevJost V₁ 0 0) (faddeevJostDeriv V₁ 0 0)
      (faddeevJostDeriv V₂ 0 0) ≠ 0 then 0 else 1

/-- Explicit zero-order integer `T \in \{0, 1, 2\}` for Case 5 (`w_1(0) = 0`, `w_2(0) = 0`). -/
noncomputable def faddeevZeroOrderT (a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) : ℤ :=
  let w₁'₀ := faddeevJostDeriv V₁ 0 0
  let w₂'₀ := faddeevJostDeriv V₂ 0 0
  if b ≠ 0 then 0
  else if alpha4 a d w₁'₀ w₂'₀ (-I / w₁'₀) (-I / w₂'₀) ≠ 0 then 1
  else if c ≠ 0 then 2
  else 0

/-- Definitional unfolding of `faddeevZeroOrderQ`. -/
theorem faddeevZeroOrderQ_def (a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) :
    faddeevZeroOrderQ a b c d V₁ V₂ =
      let w₁₀ := faddeevJost V₁ 0 0
      let w₁'₀ := faddeevJostDeriv V₁ 0 0
      let w₂₀ := faddeevJost V₂ 0 0
      let w₂'₀ := faddeevJostDeriv V₂ 0 0
      if charFuncL a b c d w₁₀ w₁'₀ w₂₀ w₂'₀ ≠ 0 then 0
      else if correctedAlpha1 a b d w₁₀ w₁'₀ w₂₀ w₂'₀ ≠ 0 then 1
      else if b ≠ 0 then 2
      else 0 := by
  rw [faddeevZeroOrderQ]

/-- Definitional unfolding of `faddeevZeroOrderR`. -/
theorem faddeevZeroOrderR_def (a b : ℝ) (V₁ V₂ : ℝ → ℝ) :
    faddeevZeroOrderR a b V₁ V₂ =
      if alpha2 a b (faddeevJostDeriv V₁ 0 0) (faddeevJost V₂ 0 0)
          (faddeevJostDeriv V₂ 0 0) ≠ 0 then 0 else 1 := by
  rw [faddeevZeroOrderR]

/-- Definitional unfolding of `faddeevZeroOrderS`. -/
theorem faddeevZeroOrderS_def (b d : ℝ) (V₁ V₂ : ℝ → ℝ) :
    faddeevZeroOrderS b d V₁ V₂ =
      if alpha3 b d (faddeevJost V₁ 0 0) (faddeevJostDeriv V₁ 0 0)
          (faddeevJostDeriv V₂ 0 0) ≠ 0 then 0 else 1 := by
  rw [faddeevZeroOrderS]

/-- Definitional unfolding of `faddeevZeroOrderT`. -/
theorem faddeevZeroOrderT_def (a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) :
    faddeevZeroOrderT a b c d V₁ V₂ =
      let w₁'₀ := faddeevJostDeriv V₁ 0 0
      let w₂'₀ := faddeevJostDeriv V₂ 0 0
      if b ≠ 0 then 0
      else if alpha4 a d w₁'₀ w₂'₀ (-I / w₁'₀) (-I / w₂'₀) ≠ 0 then 1
      else if c ≠ 0 then 2
      else 0 := by
  rw [faddeevZeroOrderT]

/-- In Case 1/2 (`w_1(0) \neq 0`, `w_2(0) \neq 0`), `faddeevZeroOrder` equals
`faddeevZeroOrderQ`. -/
theorem faddeevZeroOrder_eq_Q {a b c d : ℝ} {V₁ V₂ : ℝ → ℝ}
    (hw₁₀ : faddeevJost V₁ 0 0 ≠ 0) (hw₂₀ : faddeevJost V₂ 0 0 ≠ 0) :
    faddeevZeroOrder a b c d V₁ V₂ = faddeevZeroOrderQ a b c d V₁ V₂ := by
  rw [faddeevZeroOrder_def, faddeevZeroOrderQ_def]
  simp only [hw₁₀, hw₂₀, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
    correctedAlpha1_eq_faddeevCorrectedAlpha1]

/-- In Case 3 (`w_1(0) = 0`, `w_2(0) \neq 0`), `faddeevZeroOrder` equals `faddeevZeroOrderR`. -/
theorem faddeevZeroOrder_eq_R {a b c d : ℝ} {V₁ V₂ : ℝ → ℝ}
    (hw₁₀ : faddeevJost V₁ 0 0 = 0) (hw₂₀ : faddeevJost V₂ 0 0 ≠ 0) :
    faddeevZeroOrder a b c d V₁ V₂ = faddeevZeroOrderR a b V₁ V₂ := by
  rw [faddeevZeroOrder_def, faddeevZeroOrderR_def]
  simp only [hw₁₀, hw₂₀, ne_eq, not_true_eq_false, false_and, ↓reduceIte, not_false_eq_true,
    and_self]

/-- In Case 4 (`w_1(0) \neq 0`, `w_2(0) = 0`), `faddeevZeroOrder` equals `faddeevZeroOrderS`. -/
theorem faddeevZeroOrder_eq_S {a b c d : ℝ} {V₁ V₂ : ℝ → ℝ}
    (hw₁₀ : faddeevJost V₁ 0 0 ≠ 0) (hw₂₀ : faddeevJost V₂ 0 0 = 0) :
    faddeevZeroOrder a b c d V₁ V₂ = faddeevZeroOrderS b d V₁ V₂ := by
  rw [faddeevZeroOrder_def, faddeevZeroOrderS_def]
  simp only [hw₁₀, hw₂₀, ne_eq, not_true_eq_false, and_false, ↓reduceIte, not_false_eq_true,
    and_self]

/-- In Case 5 (`w_1(0) = 0`, `w_2(0) = 0`), `faddeevZeroOrder` equals `faddeevZeroOrderT`. -/
theorem faddeevZeroOrder_eq_T {a b c d : ℝ} {V₁ V₂ : ℝ → ℝ}
    (hw₁₀ : faddeevJost V₁ 0 0 = 0) (hw₂₀ : faddeevJost V₂ 0 0 = 0) :
    faddeevZeroOrder a b c d V₁ V₂ = faddeevZeroOrderT a b c d V₁ V₂ := by
  rw [faddeevZeroOrder_def, faddeevZeroOrderT_def]
  simp only [hw₁₀, hw₂₀, ne_eq, not_true_eq_false, and_self, ↓reduceIte, and_false, false_and]

/-! ### Section 2: Genuine Faddeev Lemma 3.1 -/

/-- **Lemma 3.1**: for any real Faddeev potentials `V_1, V_2` and
real point-interaction parameters satisfying `a d - b c = -1`, the perturbation determinant
satisfies `D(\zeta^2) = C_0 \zeta^{X - P} (1 + o(1))` with `C_0 \neq 0` as `\zeta \to 0` in
the punctured closed upper half-plane, where `P = faddeevPoleOrder a b c d` and
`X = faddeevZeroOrder a b c d V_1 V_2`. -/
theorem low_energy_asymptotics_perturbationDet {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    ∃ C₀ : ℂ, C₀ ≠ 0 ∧
      (fun ζ ↦ faddeevPerturbationDet a b c d V₁ V₂ ζ -
        C₀ * ζ ^ (faddeevZeroOrder a b c d V₁ V₂ - faddeevPoleOrder a b c d))
      =o[𝓝[upperClosedPunct] (0 : ℂ)]
      (fun ζ ↦ ζ ^ (faddeevZeroOrder a b c d V₁ V₂ - faddeevPoleOrder a b c d)) :=
  faddeevPerturbationDet_low_energy_asymp hdet hV₁ hV₂

/-- **Lemma 3.1 (`\label{Low_ergy_Asymp}`, explicit four-case form)**: low-energy asymptotics of
`faddeevPerturbationDet` split into the four zero/nonzero cases of `w_1(0)` and `w_2(0)` with
explicit orders `Q, R, S, T` and `P = faddeevPoleOrder a b c d`. -/
theorem low_energy_asymptotics_perturbationDet_cases {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    let P := faddeevPoleOrder a b c d
    let w₁₀ := faddeevJost V₁ 0 0
    let w₂₀ := faddeevJost V₂ 0 0
    (w₁₀ ≠ 0 ∧ w₂₀ ≠ 0 →
      let Q := faddeevZeroOrderQ a b c d V₁ V₂
      ∃ C₀ : ℂ, C₀ ≠ 0 ∧
        (fun ζ ↦ faddeevPerturbationDet a b c d V₁ V₂ ζ - C₀ * ζ ^ (Q - P))
        =o[𝓝[upperClosedPunct] (0 : ℂ)] (fun ζ ↦ ζ ^ (Q - P))) ∧
    (w₁₀ = 0 ∧ w₂₀ ≠ 0 →
      let R := faddeevZeroOrderR a b V₁ V₂
      ∃ C₀ : ℂ, C₀ ≠ 0 ∧
        (fun ζ ↦ faddeevPerturbationDet a b c d V₁ V₂ ζ - C₀ * ζ ^ (R - P))
        =o[𝓝[upperClosedPunct] (0 : ℂ)] (fun ζ ↦ ζ ^ (R - P))) ∧
    (w₁₀ ≠ 0 ∧ w₂₀ = 0 →
      let S := faddeevZeroOrderS b d V₁ V₂
      ∃ C₀ : ℂ, C₀ ≠ 0 ∧
        (fun ζ ↦ faddeevPerturbationDet a b c d V₁ V₂ ζ - C₀ * ζ ^ (S - P))
        =o[𝓝[upperClosedPunct] (0 : ℂ)] (fun ζ ↦ ζ ^ (S - P))) ∧
    (w₁₀ = 0 ∧ w₂₀ = 0 →
      let T := faddeevZeroOrderT a b c d V₁ V₂
      ∃ C₀ : ℂ, C₀ ≠ 0 ∧
        (fun ζ ↦ faddeevPerturbationDet a b c d V₁ V₂ ζ - C₀ * ζ ^ (T - P))
        =o[𝓝[upperClosedPunct] (0 : ℂ)] (fun ζ ↦ ζ ^ (T - P))) := by
  have hbase := low_energy_asymptotics_perturbationDet hdet hV₁ hV₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    simpa only [faddeevZeroOrder_eq_Q h1 h2] using hbase
  · rintro ⟨h1, h2⟩
    simpa only [faddeevZeroOrder_eq_R h1 h2] using hbase
  · rintro ⟨h1, h2⟩
    simpa only [faddeevZeroOrder_eq_S h1 h2] using hbase
  · rintro ⟨h1, h2⟩
    simpa only [faddeevZeroOrder_eq_T h1 h2] using hbase

/-! ### Section 3: Negative Eigenvalues of `H_V^{\mathcal{A}}` and Finiteness -/

/-- The set of negative eigenvalues of the generalized point-interaction Schrödinger operator
`H_V^{\mathcal{A}}` (`schrodingerOpA`). -/
def negEigenvaluesOpA (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) : Set ℝ :=
  {lam : ℝ | lam < 0 ∧ ∃ u : TwoEdgeL2, u ≠ 0 ∧
    (u, (lam : ℂ) • u) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).graph}

/-- Definitional unfolding of `negEigenvaluesOpA`. -/
theorem negEigenvaluesOpA_def (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) :
    negEigenvaluesOpA ϕ a b c d V₁ V₂ =
      {lam : ℝ | lam < 0 ∧ ∃ u : TwoEdgeL2, u ≠ 0 ∧
        (u, (lam : ℂ) • u) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).graph} := by
  rw [negEigenvaluesOpA]

/-- Membership characterization of `negEigenvaluesOpA`. -/
@[grind =]
theorem mem_negEigenvaluesOpA_iff {ϕ a b c d : ℝ} {V₁ V₂ : ℝ → ℝ} {lam : ℝ} :
    lam ∈ negEigenvaluesOpA ϕ a b c d V₁ V₂ ↔
      lam < 0 ∧ ∃ u : TwoEdgeL2, u ≠ 0 ∧
        (u, (lam : ℂ) • u) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).graph := by
  rw [negEigenvaluesOpA]
  rfl

/-- Number of negative eigenvalues of `H_V^{\mathcal{A}}` (`schrodingerOpA`). -/
noncomputable def negEigenvalueCount (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) : ℕ :=
  Nat.card (negEigenvaluesOpA ϕ a b c d V₁ V₂)

/-- Definitional unfolding of `negEigenvalueCount`. -/
theorem negEigenvalueCount_def (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) :
    negEigenvalueCount ϕ a b c d V₁ V₂ =
      Nat.card (negEigenvaluesOpA ϕ a b c d V₁ V₂) := by
  rw [negEigenvalueCount]

/-- Number of negative eigenvalues of the unperturbed operator `H_0^{\mathcal{A}}`. -/
noncomputable def freeNegEigenvalueCount (ϕ a b c d : ℝ) : ℕ :=
  negEigenvalueCount ϕ a b c d 0 0

/-- Definitional unfolding of `freeNegEigenvalueCount`. -/
theorem freeNegEigenvalueCount_def (ϕ a b c d : ℝ) :
    freeNegEigenvalueCount ϕ a b c d = negEigenvalueCount ϕ a b c d 0 0 := by
  rw [freeNegEigenvalueCount]

/-- The zero potential satisfies the Faddeev–Marchenko condition. -/
theorem isFaddeevPotential_zero : IsFaddeevPotential 0 := by
  rw [isFaddeevPotential_iff]
  refine ⟨aestronglyMeasurable_const, ?_⟩
  have hzero : (fun x : ℝ ↦ (1 + x) * |(0 : ℝ → ℝ) x|) = fun _ ↦ (0 : ℝ) := by
    ext x; simp
  rw [hzero]
  exact integrableOn_zero

/-- For zero potentials `V_1 = V_2 = 0`, the characteristic numerator `charNumN` built from
`faddeevJost` equals `freeDenom` everywhere on `\mathbb{C}`. -/
theorem charNumN_faddeevJost_zero_pot (a b c d : ℝ) (ζ : ℂ) :
    charNumN a b c d (faddeevJost 0 ζ 0) (faddeevJostDeriv 0 ζ 0)
      (faddeevJost 0 ζ 0) (faddeevJostDeriv 0 ζ 0) = freeDenom a b c d ζ := by
  rw [faddeevJost_zero_pot, faddeevJostDeriv_zero_pot, charNumN_def, freeDenom_def]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  linear_combination (b : ℂ) * ζ ^ 2 * I_sq

private noncomputable def faddeevCharNum (a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) (ζ : ℂ) : ℂ :=
  charNumN a b c d (faddeevJost V₁ ζ 0) (faddeevJostDeriv V₁ ζ 0)
    (faddeevJost V₂ ζ 0) (faddeevJostDeriv V₂ ζ 0)

private lemma faddeevCharNum_eq_halfLine (a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    faddeevCharNum a b c d V₁ V₂ ζ =
      charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
        (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) := by
  simp only [faddeevCharNum, halfLineJost_eq_faddeevJost _ hζ,
    halfLineJostDeriv_eq_faddeevJostDeriv _ hζ]

private lemma continuousOn_faddeevCharNum (a b c d : ℝ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    ContinuousOn (faddeevCharNum a b c d V₁ V₂) upperClosed := by
  have c₁ := continuousOn_faddeevJost hV₁ le_rfl
  have c₁' := continuousOn_faddeevJostDeriv hV₁ le_rfl
  have c₂ := continuousOn_faddeevJost hV₂ le_rfl
  have c₂' := continuousOn_faddeevJostDeriv hV₂ le_rfl
  have heq : faddeevCharNum a b c d V₁ V₂ = fun ζ ↦
      (a : ℂ) * faddeevJostDeriv V₁ ζ 0 * faddeevJost V₂ ζ 0 -
        (d : ℂ) * faddeevJost V₁ ζ 0 * faddeevJostDeriv V₂ ζ 0 +
        (b : ℂ) * faddeevJostDeriv V₁ ζ 0 * faddeevJostDeriv V₂ ζ 0 -
        (c : ℂ) * faddeevJost V₁ ζ 0 * faddeevJost V₂ ζ 0 :=
    funext fun _ ↦ charNumN_def ..
  rw [heq]
  exact (((((continuousOn_const.mul c₁').mul c₂).sub
      ((continuousOn_const.mul c₁).mul c₂')).add
    ((continuousOn_const.mul c₁').mul c₂')).sub
    ((continuousOn_const.mul c₁).mul c₂))

private lemma differentiableOn_faddeevCharNum_uhp (a b c d : ℝ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    DifferentiableOn ℂ (faddeevCharNum a b c d V₁ V₂) {ζ : ℂ | 0 < ζ.im} := by
  refine (differentiableOn_charNumN_halfLineJost_uhp a b c d
    hV₁.isL1Potential hV₂.isL1Potential).congr fun ζ hζ ↦ ?_
  have hζ_im : 0 < ζ.im := hζ
  have hne : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hζ_im; exact lt_irrefl 0 hζ_im
  exact faddeevCharNum_eq_halfLine a b c d V₁ V₂ hne

private lemma exists_low_energy_no_zero {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    ∃ ε₁ > 0, ∀ ζ : ℂ, 0 ≤ ζ.im → ζ ≠ 0 → ‖ζ‖ < ε₁ →
      faddeevCharNum a b c d V₁ V₂ ζ ≠ 0 ∧ freeDenom a b c d ζ ≠ 0 := by
  obtain ⟨C₀, hC₀, hasymp⟩ := faddeevPerturbationDet_low_energy_asymp hdet hV₁ hV₂
  set m := faddeevZeroOrder a b c d V₁ V₂ - faddeevPoleOrder a b c d
  have hpos : 0 < ‖C₀‖ / 2 := half_pos (norm_pos_iff.mpr hC₀)
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (isLittleO_iff.mp hasymp hpos))
  refine ⟨ε₁, hε₁, fun ζ hζ_im hζ_ne hζ_lt ↦ ?_⟩
  have hbd := hball (by rwa [dist_zero_right]) (mem_upperClosedPunct.mpr ⟨hζ_im, hζ_ne⟩)
  have hD_ne : faddeevPerturbationDet a b c d V₁ V₂ ζ ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_mul] at hbd
    have hpow : 0 < ‖ζ ^ m‖ := norm_pos_iff.mpr (zpow_ne_zero m hζ_ne)
    nlinarith [norm_pos_iff.mpr hC₀]
  rw [faddeevPerturbationDet_def] at hD_ne
  exact ⟨fun h0 ↦ hD_ne (by simp [faddeevCharNum] at h0; simp [h0]),
    fun h0 ↦ hD_ne (by simp [h0])⟩

private lemma exists_high_energy_no_zero {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    ∃ R₁ > 0, ∀ ζ : ℂ, 0 ≤ ζ.im → R₁ ≤ ‖ζ‖ →
      faddeevCharNum a b c d V₁ V₂ ζ ≠ 0 ∧ freeDenom a b c d ζ ≠ 0 := by
  have hlim := faddeevPerturbationDet_tendsto_one_atTop hdet hV₁ hV₂
  have hmem := hlim.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0))
  rw [Filter.eventually_inf_principal] at hmem
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp hmem)
  refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun ζ hζ_im hζ_ge ↦ ?_⟩
  have hD_ne : faddeevPerturbationDet a b c d V₁ V₂ ζ ≠ 0 :=
    hR₀ ‖ζ‖ ((le_max_left _ _).trans hζ_ge) ζ rfl (mem_upperClosed.mpr hζ_im)
  rw [faddeevPerturbationDet_def] at hD_ne
  exact ⟨fun h0 ↦ hD_ne (by simp [faddeevCharNum] at h0; simp [h0]),
    fun h0 ↦ hD_ne (by simp [h0])⟩

private lemma uhp_zero_re_eq_zero_and_deriv_ne_zero {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂)
    {ζ : ℂ} (hζ : 0 < ζ.im) (hN : faddeevCharNum a b c d V₁ V₂ ζ = 0) :
    ζ.re = 0 ∧ deriv (faddeevCharNum a b c d V₁ V₂) ζ ≠ 0 := by
  have hne : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hζ; exact lt_irrefl 0 hζ
  have hN_hl : charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
      (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) = 0 := by
    rwa [← faddeevCharNum_eq_halfLine a b c d V₁ V₂ hne]
  have hre : ζ.re = 0 := by
    by_contra hre
    exact charNumN_halfLineJost_ne_zero_of_re_ne_zero
      hV₁.isL1Potential hV₂.isL1Potential hdet hζ hre hN_hl
  have hζ_eq : ζ = I * (ζ.im : ℂ) := by
    apply Complex.ext <;> simp [hre]
  have hopen : IsOpen {ξ : ℂ | 0 < ξ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hev : faddeevCharNum a b c d V₁ V₂ =ᶠ[𝓝 ζ] fun ξ : ℂ ↦
      charNumN a b c d (halfLineJost V₁ ξ 0) (halfLineJostDeriv V₁ ξ 0)
        (halfLineJost V₂ ξ 0) (halfLineJostDeriv V₂ ξ 0) := by
    filter_upwards [hopen.mem_nhds hζ] with ξ hξ
    have hξ' : 0 < ξ.im := hξ
    exact faddeevCharNum_eq_halfLine a b c d V₁ V₂
      (fun h0 ↦ by rw [h0, zero_im] at hξ'; exact lt_irrefl 0 hξ')
  refine ⟨hre, ?_⟩
  rw [hev.deriv_eq, hζ_eq]
  rw [hζ_eq] at hN_hl
  exact deriv_charNumN_halfLineJost_ne_zero_of_eq_zero
    hV₁.isL1Potential hV₂.isL1Potential hdet hζ hN_hl

private lemma finite_uhp_faddeevCharNum_zeros {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    {ζ : ℂ | 0 < ζ.im ∧ faddeevCharNum a b c d V₁ V₂ ζ = 0}.Finite := by
  obtain ⟨ε₁, hε₁, hlo⟩ := exists_low_energy_no_zero hdet hV₁ hV₂
  obtain ⟨R₁, hR₁, hhi⟩ := exists_high_energy_no_zero hdet hV₁ hV₂
  set ε₀ : ℝ := ε₁ / 2
  set R₀ : ℝ := max R₁ ε₀
  have hε₀ : 0 < ε₀ := half_pos hε₁
  let S : Set ℝ := {κ : ℝ | κ ∈ Icc ε₀ R₀ ∧ faddeevCharNum a b c d V₁ V₂ (I * (κ : ℂ)) = 0}
  have hS_compact : IsCompact S := by
    have hcont : ContinuousOn (fun κ : ℝ ↦ faddeevCharNum a b c d V₁ V₂ (I * (κ : ℂ)))
        (Icc ε₀ R₀) :=
      (continuousOn_faddeevCharNum a b c d hV₁ hV₂).comp
        (continuous_const.mul Complex.continuous_ofReal).continuousOn
        fun κ hκ ↦ by simp [mem_upperClosed]; linarith [hκ.1]
    have hclosed : IsClosed S := by
      have hpre := hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x :=
        (0 : ℂ)))
      have hSeq : S = Icc ε₀ R₀ ∩
          (fun κ : ℝ ↦ faddeevCharNum a b c d V₁ V₂ (I * (κ : ℂ))) ⁻¹' {(0 : ℂ)} := rfl
      rwa [hSeq]
    exact isCompact_Icc.of_isClosed_subset hclosed fun κ hκ ↦ hκ.1
  have hisol : ∀ κ₀ ∈ S, ∃ δ > 0, ∀ κ ∈ S, |κ - κ₀| < δ → κ = κ₀ := by
    intro κ₀ hκ₀
    have hκ₀_pos : 0 < κ₀ := lt_of_lt_of_le hε₀ hκ₀.1.1
    have him : 0 < (I * (κ₀ : ℂ)).im := by simpa using hκ₀_pos
    have hopen : IsOpen {ξ : ℂ | 0 < ξ.im} := isOpen_lt continuous_const Complex.continuous_im
    have hdiff := (differentiableOn_faddeevCharNum_uhp a b c d hV₁ hV₂).differentiableAt
      (hopen.mem_nhds him)
    have hd_ne : deriv (faddeevCharNum a b c d V₁ V₂) (I * (κ₀ : ℂ)) ≠ 0 :=
      (uhp_zero_re_eq_zero_and_deriv_ne_zero hdet hV₁ hV₂ him hκ₀.2).2
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).eventually_ne hd_ne
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hslope)
    refine ⟨δ, hδ, fun κ hκ hdist ↦ ?_⟩
    by_contra hne
    have hneC : I * (κ : ℂ) ≠ I * (κ₀ : ℂ) := fun heq ↦
      hne (Complex.ofReal_injective (mul_left_cancel₀ I_ne_zero heq))
    have hdistC : dist (I * (κ : ℂ)) (I * (κ₀ : ℂ)) < δ := by
      rw [Complex.dist_eq, ← mul_sub, norm_mul, norm_I, one_mul, ← ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      exact hdist
    have hq := hball hdistC hneC
    simp only [slope_def_field, hκ.2, hκ₀.2, sub_self, zero_div, ne_eq, not_true_eq_false] at hq
  choose δ hδ_pos hδ_isol using fun x : S ↦ hisol x.1 x.2
  have hcov : S ⊆ ⋃ x : S, Metric.ball x.1 (δ x) := fun κ hκ ↦
    Set.mem_iUnion.mpr ⟨⟨κ, hκ⟩, Metric.mem_ball_self (hδ_pos ⟨κ, hκ⟩)⟩
  obtain ⟨t, ht⟩ := hS_compact.elim_finite_subcover (fun x : S ↦ Metric.ball x.1 (δ x))
    (fun x ↦ Metric.isOpen_ball) hcov
  have hS_sub : S ⊆ (t.image Subtype.val : Set ℝ) := fun κ hκ ↦ by
    obtain ⟨x, hx_t, hx_ball⟩ := Set.mem_iUnion₂.mp (ht hκ)
    rw [Metric.mem_ball, Real.dist_eq] at hx_ball
    have heq : κ = x.1 := hδ_isol x κ hκ hx_ball
    rw [Finset.coe_image]
    exact ⟨x, hx_t, heq.symm⟩
  have hS_fin : S.Finite := (t.image Subtype.val).finite_toSet.subset hS_sub
  have hZ_sub : {ζ : ℂ | 0 < ζ.im ∧ faddeevCharNum a b c d V₁ V₂ ζ = 0} ⊆
      (fun κ : ℝ ↦ I * (κ : ℂ)) '' S := by
    rintro ζ ⟨hζ_im, hζ_N⟩
    have hre := (uhp_zero_re_eq_zero_and_deriv_ne_zero hdet hV₁ hV₂ hζ_im hζ_N).1
    have hζ_eq : ζ = I * (ζ.im : ℂ) := Complex.ext (by simp [hre]) (by simp)
    have hnorm : ‖ζ‖ = ζ.im := by
      conv_lhs => rw [hζ_eq]
      rw [norm_mul, norm_I, one_mul, Complex.norm_of_nonneg hζ_im.le]
    have hne : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hζ_im; exact lt_irrefl 0 hζ_im
    have hge : ε₀ ≤ ζ.im := by
      by_contra hlt
      push Not at hlt
      have hlt₁ : ‖ζ‖ < ε₁ := by rw [hnorm]; dsimp [ε₀] at hlt; linarith
      exact (hlo ζ hζ_im.le hne hlt₁).1 hζ_N
    have hle : ζ.im ≤ R₀ := by
      by_contra hgt
      push Not at hgt
      have hgeR₁ : R₁ ≤ ‖ζ‖ := by rw [hnorm]; exact le_trans (le_max_left R₁ ε₀) hgt.le
      exact (hhi ζ hζ_im.le hgeR₁).1 hζ_N
    exact ⟨ζ.im, ⟨⟨hge, hle⟩, by rwa [← hζ_eq]⟩, hζ_eq.symm⟩
  exact (hS_fin.image _).subset hZ_sub

private lemma negEigenvaluesOpA_eq_image_uhp_zeros (ϕ : ℝ) {a b c d : ℝ}
    (hdet : a * d - b * c = -1) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    negEigenvaluesOpA ϕ a b c d V₁ V₂ =
      (fun ζ : ℂ ↦ -(ζ.im ^ 2)) '' {ζ : ℂ | 0 < ζ.im ∧ faddeevCharNum a b c d V₁ V₂ ζ = 0} := by
  ext lam
  constructor
  · rintro ⟨hlam, hu⟩
    set κ : ℝ := Real.sqrt (-lam)
    have hκ : 0 < κ := Real.sqrt_pos.mpr (by linarith)
    set ζ : ℂ := I * (κ : ℂ)
    have hζ_im : 0 < ζ.im := by simpa [ζ] using hκ
    have hζ_ne : ζ ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hκ.ne')
    have hζ_sq : ζ ^ 2 = (lam : ℂ) := by
      dsimp [ζ, κ]
      rw [mul_pow, I_sq, neg_one_mul, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
      push_cast; ring
    have hN : faddeevCharNum a b c d V₁ V₂ ζ = 0 := by
      rw [faddeevCharNum_eq_halfLine a b c d V₁ V₂ hζ_ne]
      rw [← isEigenvalue_schrodingerOpA_iff (ϕ := ϕ) hV₁.isL1Potential hV₂.isL1Potential
        hdet hζ_im, hζ_sq]
      exact hu
    refine ⟨ζ, ⟨hζ_im, hN⟩, ?_⟩
    dsimp only
    have him : ζ.im = κ := by simp [ζ]
    rw [him, Real.sq_sqrt (by linarith)]
    ring
  · rintro ⟨ζ, ⟨hζ_im, hN⟩, rfl⟩
    have hre := (uhp_zero_re_eq_zero_and_deriv_ne_zero hdet hV₁ hV₂ hζ_im hN).1
    have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hζ_im; exact lt_irrefl 0 hζ_im
    have hζ_eq : ζ = I * (ζ.im : ℂ) := Complex.ext (by simp [hre]) (by simp)
    have hζ_sq : ζ ^ 2 = ((-(ζ.im ^ 2) : ℝ) : ℂ) := by
      conv_lhs => rw [hζ_eq]
      rw [mul_pow, I_sq]
      push_cast; ring
    refine ⟨neg_lt_zero.mpr (sq_pos_of_pos hζ_im), ?_⟩
    rw [← hζ_sq]
    rw [isEigenvalue_schrodingerOpA_iff (ϕ := ϕ) hV₁.isL1Potential hV₂.isL1Potential hdet hζ_im]
    rwa [← faddeevCharNum_eq_halfLine a b c d V₁ V₂ hζ_ne]

/-- **Finiteness of negative eigenvalues**: for any real Faddeev potentials `V_1, V_2` and
parameters with `a d - b c = -1`, the operator `H_V^{\mathcal{A}}` has finitely many negative
eigenvalues. -/
theorem finite_negEigenvaluesOpA (ϕ : ℝ) {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    (negEigenvaluesOpA ϕ a b c d V₁ V₂).Finite := by
  rw [negEigenvaluesOpA_eq_image_uhp_zeros ϕ hdet hV₁ hV₂]
  exact (finite_uhp_faddeevCharNum_zeros hdet hV₁ hV₂).image _

private lemma card_uhp_faddeevCharNum_zeros_eq (ϕ : ℝ) {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    (finite_uhp_faddeevCharNum_zeros hdet hV₁ hV₂).toFinset.card =
      negEigenvalueCount ϕ a b c d V₁ V₂ := by
  set Z : Set ℂ := {ζ : ℂ | 0 < ζ.im ∧ faddeevCharNum a b c d V₁ V₂ ζ = 0}
  have hfin : Z.Finite := finite_uhp_faddeevCharNum_zeros hdet hV₁ hV₂
  have hinj : Set.InjOn (fun ζ : ℂ ↦ -(ζ.im ^ 2)) Z := by
    rintro z₁ hz₁ z₂ hz₂ heq
    have hre₁ := (uhp_zero_re_eq_zero_and_deriv_ne_zero hdet hV₁ hV₂ hz₁.1 hz₁.2).1
    have hre₂ := (uhp_zero_re_eq_zero_and_deriv_ne_zero hdet hV₁ hV₂ hz₂.1 hz₂.2).1
    have hsq : z₁.im ^ 2 = z₂.im ^ 2 := by linarith
    have him : z₁.im = z₂.im := by
      nlinarith [hz₁.1, hz₂.1]
    exact Complex.ext (hre₁.trans hre₂.symm) him
  rw [negEigenvalueCount_def, negEigenvaluesOpA_eq_image_uhp_zeros ϕ hdet hV₁ hV₂]
  have hcard_img : Nat.card ((fun ζ : ℂ ↦ -(ζ.im ^ 2)) '' Z) = Nat.card Z :=
    Nat.card_image_of_injOn hinj
  rw [hcard_img, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card Z hfin]

/-- **Finiteness of upper half-plane zeros of `freeDenom`**: for `a d - b c = -1`,
`freeDenom a b c d` has finitely many zeros in the open upper half-plane, and their count equals
`freeNegEigenvalueCount ϕ a b c d`. -/
theorem finite_freeDenom_uhp_zeros (ϕ : ℝ) {a b c d : ℝ} (hdet : a * d - b * c = -1) :
    {ζ : ℂ | 0 < ζ.im ∧ freeDenom a b c d ζ = 0}.Finite ∧
      Nat.card {ζ : ℂ | 0 < ζ.im ∧ freeDenom a b c d ζ = 0} =
        freeNegEigenvalueCount ϕ a b c d := by
  have heq : {ζ : ℂ | 0 < ζ.im ∧ freeDenom a b c d ζ = 0} =
      {ζ : ℂ | 0 < ζ.im ∧ faddeevCharNum a b c d 0 0 ζ = 0} := by
    ext ζ
    simp only [Set.mem_ofPred_eq, faddeevCharNum, charNumN_faddeevJost_zero_pot]
  rw [heq]
  have hfin := finite_uhp_faddeevCharNum_zeros hdet isFaddeevPotential_zero isFaddeevPotential_zero
  refine ⟨hfin, ?_⟩
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin, freeNegEigenvalueCount_def]
  exact card_uhp_faddeevCharNum_zeros_eq ϕ hdet isFaddeevPotential_zero isFaddeevPotential_zero

/-- For any repulsive or Kirchhoff `\delta`-interaction (`a = 1, b = 0, c \ge 0, d = -1`), the
free operator `H_0^{\mathcal{A}}` has no negative eigenvalues (`N_0 = 0`). -/
theorem freeNegEigenvalueCount_delta_eq_zero (ϕ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    freeNegEigenvalueCount ϕ 1 0 c (-1) = 0 := by
  have hdet : (1 : ℝ) * (-1) - 0 * c = -1 := by ring
  rw [← (finite_freeDenom_uhp_zeros ϕ hdet).2]
  have hemp : {ζ : ℂ | 0 < ζ.im ∧ freeDenom 1 0 c (-1) ζ = 0} = ∅ := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hζ h0
    have hre : ζ.re = 0 := by
      have hN : faddeevCharNum 1 0 c (-1) 0 0 ζ = 0 := by
        simpa only [faddeevCharNum, charNumN_faddeevJost_zero_pot] using h0
      exact (uhp_zero_re_eq_zero_and_deriv_ne_zero hdet
        isFaddeevPotential_zero isFaddeevPotential_zero hζ hN).1
    have hζ_eq : ζ = I * (ζ.im : ℂ) := Complex.ext (by simp [hre]) (by simp)
    rw [hζ_eq, freeDenom_def] at h0
    have hval : (((1 : ℝ) : ℂ) - ((-1 : ℝ) : ℂ)) * I * (I * (ζ.im : ℂ)) -
        (((0 : ℝ) : ℂ) * (I * (ζ.im : ℂ)) ^ 2 + (c : ℂ)) = (-((2 * ζ.im + c : ℝ) : ℂ)) := by
      push_cast
      linear_combination 2 * (ζ.im : ℂ) * I_sq
    rw [hval, neg_eq_zero, ofReal_eq_zero] at h0
    linarith
  rw [hemp]
  simp

/-! ### Section 4: Canonical Scattering Phase Shift `\eta(k)` -/

private lemma continuousOn_faddeevPerturbationDet_real {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    ContinuousOn (fun k : ℝ ↦ faddeevPerturbationDet a b c d V₁ V₂ (k : ℂ)) (Ioi (0 : ℝ)) := by
  have hnum : ContinuousOn (fun k : ℝ ↦ faddeevCharNum a b c d V₁ V₂ (k : ℂ)) (Ioi (0 : ℝ)) :=
    (continuousOn_faddeevCharNum a b c d hV₁ hV₂).comp
      Complex.continuous_ofReal.continuousOn fun k _ ↦ by simp [mem_upperClosed]
  have hden : ContinuousOn (fun k : ℝ ↦ freeDenom a b c d (k : ℂ)) (Ioi (0 : ℝ)) :=
    ((differentiable_freeDenom a b c d).continuous.comp Complex.continuous_ofReal).continuousOn
  refine (hnum.div hden fun k hk ↦ freeDenom_real_ne_zero hdet (ne_of_gt hk)).congr fun k _ ↦ ?_
  simp only [Pi.div_apply, faddeevPerturbationDet_def, faddeevCharNum]

private lemma tendsto_faddeevPerturbationDet_real_atTop {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    Tendsto (fun k : ℝ ↦ faddeevPerturbationDet a b c d V₁ V₂ (k : ℂ)) atTop (𝓝 (1 : ℂ)) := by
  refine (faddeevPerturbationDet_tendsto_one_atTop hdet hV₁ hV₂).comp ?_
  rw [Filter.tendsto_inf]
  refine ⟨Filter.tendsto_comap_iff.mpr ?_,
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun k ↦ by simp [mem_upperClosed])⟩
  refine tendsto_id.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun k hk ↦ ?_)
  dsimp only [Function.comp_apply, id_eq]
  rw [Complex.norm_of_nonneg hk]

private lemma exists_canonical_phaseShift_faddeev {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    ∃ η₀ : ℝ → ℝ, ContinuousOn η₀ (Ioi (0 : ℝ)) ∧
      (∀ k : ℝ, 0 < k → faddeevPerturbationDet a b c d V₁ V₂ (k : ℂ) =
        (‖faddeevPerturbationDet a b c d V₁ V₂ (k : ℂ)‖ : ℂ) *
          Complex.exp (I * (η₀ k : ℂ))) ∧
      Tendsto η₀ atTop (𝓝 (0 : ℝ)) :=
  exists_canonical_phaseShift
    (continuousOn_faddeevPerturbationDet_real hdet hV₁ hV₂)
    (fun _ hk ↦ faddeevPerturbationDet_real_ne_zero hdet hV₁ hV₂ hk.ne')
    (tendsto_faddeevPerturbationDet_real_atTop hdet hV₁ hV₂)

/-- The canonical scattering phase shift `\eta(k)` of `faddeevPerturbationDet a b c d V₁ V₂`:
continuous on `(0, \infty)` with `D(k^2) = \|D(k^2)\| e^{i \eta(k)}` and `\eta(k) \to 0` as
`k \to \infty`, extended oddly to `(-\infty, 0)` by `\eta(-k) = -\eta(k)`, and defined at `0`
by the right-hand low-energy limit `\eta(0) = \lim_{k \to 0^+} \eta(k)`. -/
noncomputable def scatteringPhaseShift (a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) (k : ℝ) : ℝ := by
  classical
  exact if h : ∃ η₀ : ℝ → ℝ, ContinuousOn η₀ (Ioi (0 : ℝ)) ∧
      (∀ t : ℝ, 0 < t → faddeevPerturbationDet a b c d V₁ V₂ (t : ℂ) =
        (‖faddeevPerturbationDet a b c d V₁ V₂ (t : ℂ)‖ : ℂ) *
          Complex.exp (I * (η₀ t : ℂ))) ∧
      Tendsto η₀ atTop (𝓝 (0 : ℝ)) then
    let η₀ := Classical.choose h
    if 0 < k then η₀ k
    else if k < 0 then -η₀ (-k)
    else limUnder (𝓝[>] (0 : ℝ)) η₀
  else 0

/-- Continuity of `scatteringPhaseShift` on `(0, \infty)`. -/
theorem continuousOn_scatteringPhaseShift {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    ContinuousOn (scatteringPhaseShift a b c d V₁ V₂) (Ioi (0 : ℝ)) := by
  have hex := exists_canonical_phaseShift_faddeev hdet hV₁ hV₂
  refine (Classical.choose_spec hex).1.congr fun k hk ↦ ?_
  have hk0 : 0 < k := hk
  rw [scatteringPhaseShift]
  simp only [hex, ↓reduceDIte, hk0, ↓reduceIte]

/-- Polar decomposition `D(k^2) = \|D(k^2)\| e^{i \eta(k)}` for `k > 0`. -/
theorem scatteringPhaseShift_polar {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂)
    {k : ℝ} (hk : 0 < k) :
    faddeevPerturbationDet a b c d V₁ V₂ (k : ℂ) =
      (‖faddeevPerturbationDet a b c d V₁ V₂ (k : ℂ)‖ : ℂ) *
        Complex.exp (I * (scatteringPhaseShift a b c d V₁ V₂ k : ℂ)) := by
  have hex := exists_canonical_phaseShift_faddeev hdet hV₁ hV₂
  have hval : scatteringPhaseShift a b c d V₁ V₂ k = Classical.choose hex k := by
    rw [scatteringPhaseShift]
    simp only [hex, ↓reduceDIte, hk, ↓reduceIte]
  rw [hval]
  exact (Classical.choose_spec hex).2.1 k hk

/-- Oddness `\eta(-k) = -\eta(k)` of `scatteringPhaseShift` for every nonzero `k \in \mathbb{R}`. -/
theorem scatteringPhaseShift_neg (a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) {k : ℝ} (hk : k ≠ 0) :
    scatteringPhaseShift a b c d V₁ V₂ (-k) = -scatteringPhaseShift a b c d V₁ V₂ k := by
  classical
  rw [scatteringPhaseShift, scatteringPhaseShift]
  by_cases h : ∃ η₀ : ℝ → ℝ, ContinuousOn η₀ (Ioi (0 : ℝ)) ∧
      (∀ t : ℝ, 0 < t → faddeevPerturbationDet a b c d V₁ V₂ (t : ℂ) =
        (‖faddeevPerturbationDet a b c d V₁ V₂ (t : ℂ)‖ : ℂ) *
          Complex.exp (I * (η₀ t : ℂ))) ∧
      Tendsto η₀ atTop (𝓝 (0 : ℝ))
  · simp only [h, ↓reduceDIte]
    rcases lt_or_gt_of_ne hk with hneg | hpos
    · have hpos' : 0 < -k := neg_pos.mpr hneg
      have hnot : ¬ (0 < k) := not_lt.mpr hneg.le
      simp only [hpos', ↓reduceIte, hnot, hneg, neg_neg]
    · have hneg' : -k < 0 := neg_lt_zero.mpr hpos
      have hnot' : ¬ (0 < -k) := not_lt.mpr hneg'.le
      simp only [hnot', ↓reduceIte, hneg', hpos, neg_neg]
  · simp only [h, ↓reduceDIte, neg_zero]

/-- High-energy normalization `\eta(k) \to 0` as `k \to \infty`. -/
theorem tendsto_scatteringPhaseShift_atTop {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    Tendsto (scatteringPhaseShift a b c d V₁ V₂) atTop (𝓝 (0 : ℝ)) := by
  have hex := exists_canonical_phaseShift_faddeev hdet hV₁ hV₂
  refine (Classical.choose_spec hex).2.2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun k hk ↦ ?_)
  rw [scatteringPhaseShift]
  simp only [hex, ↓reduceDIte, hk, ↓reduceIte]

/-- Low-energy limit `\eta(k) \to \eta(0)` as `k \to 0^+`. -/
theorem tendsto_scatteringPhaseShift_nhdsGT_zero {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    Tendsto (scatteringPhaseShift a b c d V₁ V₂) (𝓝[>] (0 : ℝ))
      (𝓝 (scatteringPhaseShift a b c d V₁ V₂ 0)) := by
  have hex := exists_canonical_phaseShift_faddeev hdet hV₁ hV₂
  set η₀ := Classical.choose hex
  have hspec := Classical.choose_spec hex
  obtain ⟨C₀, hC₀, hasymp⟩ := faddeevPerturbationDet_low_energy_asymp hdet hV₁ hV₂
  have hmap : Tendsto (fun k : ℝ ↦ (k : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[upperClosedPunct] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds,
        Filter.eventually_of_mem self_mem_nhdsWithin fun k hk ↦
          mem_upperClosedPunct.mpr ⟨by simp, Complex.ofReal_ne_zero.mpr (ne_of_gt hk)⟩⟩
  have hreal_asymp := hasymp.comp_tendsto hmap
  obtain ⟨η_zero, hη_lim⟩ := tendsto_phaseShift_nhdsGT_zero_of_isLittleO hC₀
    (continuousOn_faddeevPerturbationDet_real hdet hV₁ hV₂) hspec.1 hspec.2.1 hreal_asymp
  have hval0 : scatteringPhaseShift a b c d V₁ V₂ 0 = η_zero := by
    rw [scatteringPhaseShift]
    simp only [hex, ↓reduceDIte, lt_irrefl, ↓reduceIte]
    exact hη_lim.limUnder_eq
  rw [hval0]
  refine hη_lim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun k hk ↦ ?_)
  have hk0 : 0 < k := hk
  rw [scatteringPhaseShift]
  simp only [hex, ↓reduceDIte, hk0, ↓reduceIte]

/-- Uniqueness of `scatteringPhaseShift` among continuous phase lifts on `(0, \infty)` vanishing
at `+\infty`. -/
theorem scatteringPhaseShift_unique {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂)
    {η : ℝ → ℝ} (hcont : ContinuousOn η (Ioi (0 : ℝ)))
    (hpolar : ∀ k : ℝ, 0 < k → faddeevPerturbationDet a b c d V₁ V₂ (k : ℂ) =
      (‖faddeevPerturbationDet a b c d V₁ V₂ (k : ℂ)‖ : ℂ) * Complex.exp (I * (η k : ℂ)))
    (hlim : Tendsto η atTop (𝓝 (0 : ℝ))) :
    ∀ k : ℝ, 0 < k → η k = scatteringPhaseShift a b c d V₁ V₂ k :=
  canonical_phaseShift_unique
    (fun _ hk ↦ faddeevPerturbationDet_real_ne_zero hdet hV₁ hV₂ hk.ne')
    hcont hpolar hlim
    (continuousOn_scatteringPhaseShift hdet hV₁ hV₂)
    (fun _ hk ↦ scatteringPhaseShift_polar hdet hV₁ hV₂ hk)
    (tendsto_scatteringPhaseShift_atTop hdet hV₁ hV₂)

/-! ### Section 5: Semicircle Phase Variations and Levinson's Formula (Theorem 1.2) -/

private lemma upperSemicircle_mem_upperClosed {r t : ℝ} (hr : 0 ≤ r)
    (ht : t ∈ Icc (0 : ℝ) Real.pi) :
    ((r : ℂ) * Complex.exp (I * (t : ℂ))) ∈ upperClosed := by
  rw [mem_upperClosed]
  have him : ((r : ℂ) * Complex.exp (I * (t : ℂ))).im = r * Real.sin t := by
    rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, mul_comm I,
      Complex.exp_ofReal_mul_I_im]
  rw [him]
  exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)

private lemma norm_upperSemicircle {r t : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ) * Complex.exp (I * (t : ℂ))‖ = r := by
  rw [norm_mul, Complex.norm_of_nonneg hr, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma continuousOn_D_semicircle {a b c d : ℝ}
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂)
    {r : ℝ} (hr : 0 < r)
    (hden_ne : ∀ t ∈ Icc (0 : ℝ) Real.pi,
      freeDenom a b c d ((r : ℂ) * Complex.exp (I * (t : ℂ))) ≠ 0) :
    ContinuousOn (fun t : ℝ ↦ faddeevPerturbationDet a b c d V₁ V₂
      ((r : ℂ) * Complex.exp (I * (t : ℂ)))) (Icc (0 : ℝ) Real.pi) := by
  have hγ : ContinuousOn (fun t : ℝ ↦ (r : ℂ) * Complex.exp (I * (t : ℂ))) (Icc (0 : ℝ) Real.pi) :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).continuousOn
  have hnum : ContinuousOn (fun t : ℝ ↦ faddeevCharNum a b c d V₁ V₂
      ((r : ℂ) * Complex.exp (I * (t : ℂ)))) (Icc (0 : ℝ) Real.pi) :=
    (continuousOn_faddeevCharNum a b c d hV₁ hV₂).comp hγ
      fun _ ht ↦ upperSemicircle_mem_upperClosed hr.le ht
  have hden : ContinuousOn (fun t : ℝ ↦ freeDenom a b c d
      ((r : ℂ) * Complex.exp (I * (t : ℂ)))) (Icc (0 : ℝ) Real.pi) :=
    ((differentiable_freeDenom a b c d).continuous.comp
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)))).continuousOn
  refine (hnum.div hden hden_ne).congr fun t _ ↦ ?_
  simp only [Pi.div_apply, faddeevPerturbationDet_def, faddeevCharNum]

private lemma exists_large_semicircle_phase_small {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂)
    {R_min δ : ℝ} (hR_min : 0 < R_min) (hδ : 0 < δ) :
    ∃ R : ℝ, R_min < R ∧
      |scatteringPhaseShift a b c d V₁ V₂ R| < δ ∧
      ∃ Φ_R : ℝ → ℝ,
        HasContinuousPhaseOn
          (fun t ↦ faddeevPerturbationDet a b c d V₁ V₂ ((R : ℂ) * Complex.exp (I * (t : ℂ))))
          Φ_R 0 Real.pi ∧
        |Φ_R Real.pi - Φ_R 0| < δ := by
  have h1_slit : (1 : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one)
  have harg_cont : ContinuousAt Complex.arg (1 : ℂ) := Complex.continuousAt_arg h1_slit
  obtain ⟨ρ, hρ_pos, hρ_arg⟩ := Metric.continuousAt_iff.mp harg_cont (δ / 2) (half_pos hδ)
  set ρ' : ℝ := min ρ (1 / 2)
  have hρ'_pos : 0 < ρ' := lt_min hρ_pos (by norm_num)
  have hlim := faddeevPerturbationDet_tendsto_one_atTop hdet hV₁ hV₂
  have hmem := hlim.eventually (Metric.ball_mem_nhds (1 : ℂ) hρ'_pos)
  rw [Filter.eventually_inf_principal] at hmem
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp hmem)
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_scatteringPhaseShift_atTop hdet hV₁ hV₂).eventually
      (Metric.ball_mem_nhds (0 : ℝ) hδ))
  obtain ⟨R₃, _, hR₃⟩ := exists_high_energy_no_zero hdet hV₁ hV₂
  set R : ℝ := max (max (R_min + 1) R₁) (max R₂ R₃)
  have hR_gt : R_min < R := by
    have h1 : R_min + 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have hR_pos : 0 < R := hR_min.trans hR_gt
  have hR_ge₁ : R₁ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR_ge₂ : R₂ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR_ge₃ : R₃ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hη_lt : |scatteringPhaseShift a b c d V₁ V₂ R| < δ := by
    simpa [Real.dist_eq] using hR₂ R hR_ge₂
  let γ₂ : ℝ → ℂ := fun t ↦ faddeevPerturbationDet a b c d V₁ V₂
    ((R : ℂ) * Complex.exp (I * (t : ℂ)))
  have hγ₂_ball : ∀ t ∈ Icc (0 : ℝ) Real.pi, ‖γ₂ t - 1‖ < ρ' := fun t ht ↦ by
    have hz_uc := upperSemicircle_mem_upperClosed hR_pos.le ht
    have hz_norm : ‖(R : ℂ) * Complex.exp (I * (t : ℂ))‖ = R := norm_upperSemicircle hR_pos.le
    have h := hR₁ R hR_ge₁ ((R : ℂ) * Complex.exp (I * (t : ℂ))) hz_norm hz_uc
    rwa [Complex.dist_eq] at h
  have hpert : ∀ t ∈ Icc (0 : ℝ) Real.pi, ‖γ₂ t - 1‖ < ‖(1 : ℂ)‖ := fun t ht ↦ by
    rw [norm_one]
    exact lt_of_lt_of_le (hγ₂_ball t ht) ((min_le_right _ _).trans (by norm_num))
  have hγ₂_cont : ContinuousOn γ₂ (Icc (0 : ℝ) Real.pi) :=
    continuousOn_D_semicircle hV₁ hV₂ hR_pos fun t ht ↦
      (hR₃ _ (mem_upperClosed.mp (upperSemicircle_mem_upperClosed hR_pos.le ht))
        (by rw [norm_upperSemicircle hR_pos.le]; exact hR_ge₃)).2
  have hγ₂_ne : ∀ t ∈ Icc (0 : ℝ) Real.pi, γ₂ t ≠ 0 := fun t ht h0 ↦ by
    have hlt := hpert t ht
    rw [h0, zero_sub, norm_neg] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨Φ_R, hΦR⟩ := exists_hasContinuousPhaseOn_of_continuousOn Real.pi_pos.le hγ₂_cont hγ₂_ne
  have hΦ₁ : HasContinuousPhaseOn (fun _ : ℝ ↦ (1 : ℂ)) (fun _ : ℝ ↦ (0 : ℝ)) 0 Real.pi := by
    rw [hasContinuousPhaseOn_iff]
    exact ⟨continuousOn_const, fun _ _ ↦ by simp⟩
  have hdiff := phase_variation_sub_eq_arg_sub_arg_of_norm_sub_lt Real.pi_pos.le
    continuousOn_const hγ₂_cont hpert hΦ₁ hΦR
  simp only [sub_self, sub_zero, div_one] at hdiff
  have harg_pi : |Complex.arg (γ₂ Real.pi)| < δ / 2 := by
    have hdist : dist (γ₂ Real.pi) 1 < ρ := by
      rw [Complex.dist_eq]
      exact lt_of_lt_of_le (hγ₂_ball Real.pi (right_mem_Icc.mpr Real.pi_pos.le)) (min_le_left _ _)
    simpa [Real.dist_eq, Complex.arg_one] using hρ_arg hdist
  have harg_0 : |Complex.arg (γ₂ 0)| < δ / 2 := by
    have hdist : dist (γ₂ 0) 1 < ρ := by
      rw [Complex.dist_eq]
      exact lt_of_lt_of_le (hγ₂_ball 0 (left_mem_Icc.mpr Real.pi_pos.le)) (min_le_left _ _)
    simpa [Real.dist_eq, Complex.arg_one] using hρ_arg hdist
  refine ⟨R, hR_gt, hη_lt, Φ_R, hΦR, ?_⟩
  rw [hdiff]
  calc |Complex.arg (γ₂ Real.pi) - Complex.arg (γ₂ 0)|
      ≤ |Complex.arg (γ₂ Real.pi)| + |Complex.arg (γ₂ 0)| := abs_sub _ _
    _ < δ / 2 + δ / 2 := add_lt_add harg_pi harg_0
    _ = δ := add_halves δ

private lemma exists_small_semicircle_phase_close {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂)
    {ε_max δ : ℝ} (hε_max : 0 < ε_max) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ε_max ∧
      |scatteringPhaseShift a b c d V₁ V₂ ε - scatteringPhaseShift a b c d V₁ V₂ 0| < δ ∧
      ∃ Φ_ε : ℝ → ℝ,
        HasContinuousPhaseOn
          (fun t ↦ faddeevPerturbationDet a b c d V₁ V₂ ((ε : ℂ) * Complex.exp (I * (t : ℂ))))
          Φ_ε 0 Real.pi ∧
        |(Φ_ε 0 - Φ_ε Real.pi) -
          ((faddeevPoleOrder a b c d : ℝ) - (faddeevZeroOrder a b c d V₁ V₂ : ℝ)) * Real.pi| <
          δ := by
  set m : ℤ := faddeevZeroOrder a b c d V₁ V₂ - faddeevPoleOrder a b c d
  obtain ⟨C₀, hC₀, hasymp⟩ := faddeevPerturbationDet_low_energy_asymp hdet hV₁ hV₂
  have hC₀_pos : 0 < ‖C₀‖ := norm_pos_iff.mpr hC₀
  have h1_slit : (1 : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one)
  obtain ⟨ρ, hρ_pos, hρ_arg⟩ :=
    Metric.continuousAt_iff.mp (Complex.continuousAt_arg h1_slit) (δ / 2) (half_pos hδ)
  set ρ' : ℝ := min (ρ / 2) (1 / 2)
  have hρ'_pos : 0 < ρ' := lt_min (half_pos hρ_pos) (by norm_num)
  have hscaled : 0 < ρ' * ‖C₀‖ := mul_pos hρ'_pos hC₀_pos
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (isLittleO_iff.mp hasymp hscaled))
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp
      ((tendsto_scatteringPhaseShift_nhdsGT_zero hdet hV₁ hV₂).eventually
        (Metric.ball_mem_nhds (scatteringPhaseShift a b c d V₁ V₂ 0) hδ)))
  obtain ⟨ε₃, hε₃, hlo₃⟩ := exists_low_energy_no_zero hdet hV₁ hV₂
  set ε : ℝ := min (min ε_max ε₁) (min ε₂ ε₃) / 2
  have hε_pos : 0 < ε := half_pos (lt_min (lt_min hε_max hε₁) (lt_min hε₂ hε₃))
  have hε_lt_max : ε < ε_max := by
    have h1 : ε < min (min ε_max ε₁) (min ε₂ ε₃) := half_lt_self (by positivity)
    exact lt_of_lt_of_le h1 ((min_le_left _ _).trans (min_le_left _ _))
  have hε_lt₁ : ε < ε₁ := by
    have h1 : ε < min (min ε_max ε₁) (min ε₂ ε₃) := half_lt_self (by positivity)
    exact lt_of_lt_of_le h1 ((min_le_left _ _).trans (min_le_right _ _))
  have hε_lt₂ : ε < ε₂ := by
    have h1 : ε < min (min ε_max ε₁) (min ε₂ ε₃) := half_lt_self (by positivity)
    exact lt_of_lt_of_le h1 ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt₃ : ε < ε₃ := by
    have h1 : ε < min (min ε_max ε₁) (min ε₂ ε₃) := half_lt_self (by positivity)
    exact lt_of_lt_of_le h1 ((min_le_right _ _).trans (min_le_right _ _))
  have hη_lt : |scatteringPhaseShift a b c d V₁ V₂ ε -
    scatteringPhaseShift a b c d V₁ V₂ 0| < δ := by
    have h := hball₂ (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt₂) hε_pos
    rwa [Real.dist_eq] at h
  let γ₁ : ℝ → ℂ := fun t ↦ C₀ * ((ε : ℂ) * Complex.exp (I * (t : ℂ))) ^ m
  let γ₂ : ℝ → ℂ := fun t ↦ faddeevPerturbationDet a b c d V₁ V₂
    ((ε : ℂ) * Complex.exp (I * (t : ℂ)))
  have hγ₁_ne : ∀ t : ℝ, γ₁ t ≠ 0 := fun t ↦
    mul_ne_zero hC₀ (zpow_ne_zero m (mul_ne_zero (Complex.ofReal_ne_zero.mpr hε_pos.ne')
      (Complex.exp_ne_zero _)))
  have hγ₁_cont : ContinuousOn γ₁ (Icc (0 : ℝ) Real.pi) :=
    continuousOn_const.mul (((continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).continuousOn).zpow₀ m
        fun t _ ↦ Or.inl (mul_ne_zero (Complex.ofReal_ne_zero.mpr hε_pos.ne')
          (Complex.exp_ne_zero _)))
  have hγ₂_cont : ContinuousOn γ₂ (Icc (0 : ℝ) Real.pi) :=
    continuousOn_D_semicircle hV₁ hV₂ hε_pos fun t ht ↦
      (hlo₃ _ (mem_upperClosed.mp (upperSemicircle_mem_upperClosed hε_pos.le ht))
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hε_pos.ne') (Complex.exp_ne_zero _))
        (by rw [norm_upperSemicircle hε_pos.le]; exact hε_lt₃)).2
  have hratio_ball : ∀ t ∈ Icc (0 : ℝ) Real.pi, ‖γ₂ t / γ₁ t - 1‖ ≤ ρ' := fun t ht ↦ by
    set z : ℂ := (ε : ℂ) * Complex.exp (I * (t : ℂ))
    have hz_ne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hε_pos.ne')
      (Complex.exp_ne_zero _)
    have hz_ucp : z ∈ upperClosedPunct :=
      mem_upperClosedPunct.mpr ⟨mem_upperClosed.mp (upperSemicircle_mem_upperClosed hε_pos.le ht),
        hz_ne⟩
    have hz_dist : dist z 0 < ε₁ := by
      rw [dist_zero_right, norm_upperSemicircle hε_pos.le]; exact hε_lt₁
    have hbd := hball₁ hz_dist hz_ucp
    have hden_pos : 0 < ‖γ₁ t‖ := norm_pos_iff.mpr (hγ₁_ne t)
    rw [show γ₂ t / γ₁ t - 1 = (γ₂ t - γ₁ t) / γ₁ t by field_simp [hγ₁_ne t], norm_div,
      div_le_iff₀ hden_pos]
    simpa only [γ₁, γ₂, norm_mul, mul_assoc] using hbd
  have hpert : ∀ t ∈ Icc (0 : ℝ) Real.pi, ‖γ₂ t - γ₁ t‖ < ‖γ₁ t‖ := fun t ht ↦ by
    have hden_pos : 0 < ‖γ₁ t‖ := norm_pos_iff.mpr (hγ₁_ne t)
    have h1 := hratio_ball t ht
    rw [show γ₂ t / γ₁ t - 1 = (γ₂ t - γ₁ t) / γ₁ t by field_simp [hγ₁_ne t], norm_div,
      div_le_iff₀ hden_pos] at h1
    have hρ'_lt : ρ' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    nlinarith
  have hγ₂_ne : ∀ t ∈ Icc (0 : ℝ) Real.pi, γ₂ t ≠ 0 := fun t ht h0 ↦ by
    have hlt := hpert t ht
    rw [h0, zero_sub, norm_neg] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨Φ_ε, hΦε⟩ := exists_hasContinuousPhaseOn_of_continuousOn Real.pi_pos.le hγ₂_cont hγ₂_ne
  let Φ₁ : ℝ → ℝ := fun t ↦ Complex.arg C₀ + (m : ℝ) * t
  have hΦ₁ : HasContinuousPhaseOn γ₁ Φ₁ 0 Real.pi := by
    rw [hasContinuousPhaseOn_iff]
    refine ⟨continuousOn_const.add (continuousOn_const.mul continuousOn_id), fun t _ ↦ ?_⟩
    have hpow : ((ε : ℂ) * Complex.exp (I * (t : ℂ))) ^ m =
        ((ε ^ m : ℝ) : ℂ) * Complex.exp (I * (((m : ℝ) * t : ℝ) : ℂ)) := by
      rw [mul_zpow, ← Complex.exp_int_mul]
      push_cast
      congr 2
      ring
    have hnorm : (‖γ₁ t‖ : ℂ) = (‖C₀‖ : ℂ) * ((ε ^ m : ℝ) : ℂ) := by
      dsimp [γ₁]
      rw [hpow, norm_mul, norm_mul, Complex.norm_of_nonneg (zpow_pos hε_pos m).le,
        mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
      push_cast; rfl
    have hC₀_p : C₀ = (‖C₀‖ : ℂ) * Complex.exp (I * (Complex.arg C₀ : ℂ)) := by
      rw [mul_comm I, Complex.norm_mul_exp_arg_mul_I]
    rw [hnorm]
    dsimp [γ₁, Φ₁]
    rw [hpow]
    conv_lhs => rw [hC₀_p]
    push_cast
    rw [mul_add, Complex.exp_add]
    ring
  have hdiff := phase_variation_sub_eq_arg_sub_arg_of_norm_sub_lt Real.pi_pos.le
    hγ₁_cont hγ₂_cont hpert hΦ₁ hΦε
  have hΦ₁_var : Φ₁ Real.pi - Φ₁ 0 = (m : ℝ) * Real.pi := by
    dsimp [Φ₁]; ring
  have hratio_lt : ∀ t ∈ Icc (0 : ℝ) Real.pi, dist (γ₂ t / γ₁ t) 1 < ρ := fun t ht ↦ by
    rw [Complex.dist_eq]
    exact lt_of_le_of_lt ((hratio_ball t ht).trans (min_le_left _ _)) (half_lt_self hρ_pos)
  have harg_pi : |Complex.arg (γ₂ Real.pi / γ₁ Real.pi)| < δ / 2 := by
    have h1 := hρ_arg (hratio_lt Real.pi (right_mem_Icc.mpr Real.pi_pos.le))
    simpa [Real.dist_eq, Complex.arg_one] using h1
  have harg_0 : |Complex.arg (γ₂ 0 / γ₁ 0)| < δ / 2 := by
    have h1 := hρ_arg (hratio_lt 0 (left_mem_Icc.mpr Real.pi_pos.le))
    simpa [Real.dist_eq, Complex.arg_one] using h1
  refine ⟨ε, hε_pos, hε_lt_max, hη_lt, Φ_ε, hΦε, ?_⟩
  have hm_cast : ((faddeevPoleOrder a b c d : ℝ) - (faddeevZeroOrder a b c d V₁ V₂ : ℝ)) =
      -(m : ℝ) := by
    dsimp [m]; push_cast; ring
  have heq_err : (Φ_ε 0 - Φ_ε Real.pi) -
      ((faddeevPoleOrder a b c d : ℝ) - (faddeevZeroOrder a b c d V₁ V₂ : ℝ)) * Real.pi =
      -(Complex.arg (γ₂ Real.pi / γ₁ Real.pi) - Complex.arg (γ₂ 0 / γ₁ 0)) := by
    rw [hm_cast]
    linarith [hdiff, hΦ₁_var]
  rw [heq_err, abs_neg]
  calc |Complex.arg (γ₂ Real.pi / γ₁ Real.pi) - Complex.arg (γ₂ 0 / γ₁ 0)|
      ≤ |Complex.arg (γ₂ Real.pi / γ₁ Real.pi)| + |Complex.arg (γ₂ 0 / γ₁ 0)| := abs_sub _ _
    _ < δ / 2 + δ / 2 := add_lt_add harg_pi harg_0
    _ = δ := add_halves δ

/-- **Theorem 1.2 (Sharp Repaired Levinson's Formula)**:
for any real Faddeev potentials `V_1, V_2` and real point-interaction parameters satisfying
`a d - b c = -1`, the scattering phase shift `\eta = scatteringPhaseShift a b c d V_1 V_2`,
the negative eigenvalue count `N = negEigenvalueCount ϕ a b c d V_1 V_2`, the free negative
eigenvalue count `N_0 = freeNegEigenvalueCount ϕ a b c d`, the free pole order
`P = faddeevPoleOrder a b c d`, and the zero order `X = faddeevZeroOrder a b c d V_1 V_2` satisfy
`0 - \eta(0) = \pi (N - N_0 - (P - X) / 2)`. -/
theorem levinson_formula {ϕ a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    0 - scatteringPhaseShift a b c d V₁ V₂ 0 =
      Real.pi * ((negEigenvalueCount ϕ a b c d V₁ V₂ : ℝ) -
        (freeNegEigenvalueCount ϕ a b c d : ℝ) -
        ((faddeevPoleOrder a b c d : ℝ) - (faddeevZeroOrder a b c d V₁ V₂ : ℝ)) / 2) := by
  set η := scatteringPhaseShift a b c d V₁ V₂
  set N := negEigenvalueCount ϕ a b c d V₁ V₂
  set N₀ := freeNegEigenvalueCount ϕ a b c d
  set P := faddeevPoleOrder a b c d
  set X := faddeevZeroOrder a b c d V₁ V₂
  suffices hmain :
      2 * Real.pi * ((N : ℝ) - (N₀ : ℝ)) = 2 * (0 - η 0) + ((P : ℝ) - (X : ℝ)) * Real.pi by
    linarith
  have hfin_N := finite_uhp_faddeevCharNum_zeros hdet hV₁ hV₂
  have hfin_P := finite_uhp_faddeevCharNum_zeros hdet
    isFaddeevPotential_zero isFaddeevPotential_zero
  set Z_N : Finset ℂ := hfin_N.toFinset
  set Z_P : Finset ℂ := hfin_P.toFinset
  have hZN_card : Z_N.card = N := card_uhp_faddeevCharNum_zeros_eq ϕ hdet hV₁ hV₂
  have hZP_card : Z_P.card = N₀ := by
    dsimp [N₀]
    rw [freeNegEigenvalueCount_def]
    exact card_uhp_faddeevCharNum_zeros_eq ϕ hdet isFaddeevPotential_zero isFaddeevPotential_zero
  obtain ⟨ε₁, hε₁, hlo⟩ := exists_low_energy_no_zero hdet hV₁ hV₂
  obtain ⟨R₁, hR₁, hhi⟩ := exists_high_energy_no_zero hdet hV₁ hV₂
  obtain ⟨ε₁₀, hε₁₀, hlo₀⟩ := exists_low_energy_no_zero hdet
    isFaddeevPotential_zero isFaddeevPotential_zero
  obtain ⟨R₁₀, hR₁₀, hhi₀⟩ := exists_high_energy_no_zero hdet
    isFaddeevPotential_zero isFaddeevPotential_zero
  set ε_max : ℝ := min ε₁ ε₁₀
  set R_min : ℝ := max (max R₁ R₁₀) ε_max
  have hε_max : 0 < ε_max := lt_min hε₁ hε₁₀
  have hR_min : 0 < R_min := lt_of_lt_of_le hε_max (le_max_right _ _)
  have hP_eq : faddeevCharNum a b c d 0 0 = freeDenom a b c d :=
    funext fun ζ ↦ charNumN_faddeevJost_zero_pot a b c d ζ
  have hN_cont : ContinuousOn (faddeevCharNum a b c d V₁ V₂) {ζ : ℂ | 0 ≤ ζ.im} := by
    simpa only [upperClosed_def] using continuousOn_faddeevCharNum a b c d hV₁ hV₂
  have hclose : ∀ δ > 0,
      |2 * Real.pi * ((N : ℝ) - (N₀ : ℝ)) -
        (2 * (0 - η 0) + ((P : ℝ) - (X : ℝ)) * Real.pi)| < δ := by
    intro δ hδ
    obtain ⟨R, hR_gt, hηR, Φ_R, hΦR, hΦR_lt⟩ :=
      exists_large_semicircle_phase_small hdet hV₁ hV₂ hR_min (show 0 < δ / 8 by positivity)
    obtain ⟨ε, hε_pos, hε_lt, hηε, Φ_ε, hΦε, hΦε_lt⟩ :=
      exists_small_semicircle_phase_close hdet hV₁ hV₂ hε_max (show 0 < δ / 8 by positivity)
    have hεR : ε < R := lt_trans hε_lt (lt_of_le_of_lt (le_max_right _ _) hR_gt)
    have harg := indented_semicircle_argument_principle
      (D := faddeevPerturbationDet a b c d V₁ V₂)
      (N := faddeevCharNum a b c d V₁ V₂)
      (P_den := freeDenom a b c d)
      (Z_N := Z_N) (Z_P := Z_P) (ε := ε) (R := R) (η := η) (Φ_R := Φ_R) (Φ_ε := Φ_ε)
      (differentiableOn_faddeevCharNum_uhp a b c d hV₁ hV₂)
      (differentiable_freeDenom a b c d).differentiableOn
      hN_cont
      (differentiable_freeDenom a b c d).continuous.continuousOn
      (fun ζ _ _ ↦ faddeevPerturbationDet_def a b c d V₁ V₂ ζ)
      (fun k hk ↦ ⟨charNumN_faddeevJost_real_ne_zero hdet hV₁ hV₂ hk,
        freeDenom_real_ne_zero hdet hk⟩)
      (fun z hz ↦ by
        have hmem : 0 < z.im ∧ faddeevCharNum a b c d V₁ V₂ z = 0 :=
          hfin_N.mem_toFinset.mp hz
        exact ⟨hmem.1, hmem.2,
          (uhp_zero_re_eq_zero_and_deriv_ne_zero hdet hV₁ hV₂ hmem.1 hmem.2).2⟩)
      (fun z hz h0 ↦ hfin_N.mem_toFinset.mpr ⟨hz, h0⟩)
      (fun z hz ↦ by
        have hmem : 0 < z.im ∧ faddeevCharNum a b c d 0 0 z = 0 :=
          hfin_P.mem_toFinset.mp hz
        have hderiv := (uhp_zero_re_eq_zero_and_deriv_ne_zero hdet
          isFaddeevPotential_zero isFaddeevPotential_zero hmem.1 hmem.2).2
        rw [hP_eq] at hmem hderiv
        exact ⟨hmem.1, hmem.2, hderiv⟩)
      (fun z hz h0 ↦ hfin_P.mem_toFinset.mpr ⟨hz, by rwa [hP_eq]⟩)
      (fun k _ ↦ faddeevPerturbationDet_neg_real a b c d hV₁ hV₂ k)
      hε_pos hεR
      (fun z hz ↦ by
        have hmem : 0 < z.im ∧ faddeevCharNum a b c d V₁ V₂ z = 0 :=
          hfin_N.mem_toFinset.mp hz
        have hne : z ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hmem; exact lt_irrefl 0 hmem.1
        refine ⟨?_, ?_⟩
        · by_contra hle
          push Not at hle
          exact (hlo z hmem.1.le hne (lt_of_le_of_lt hle (lt_of_lt_of_le hε_lt
            (min_le_left _ _)))).1 hmem.2
        · by_contra hge
          push Not at hge
          exact (hhi z hmem.1.le (le_trans ((le_max_left _ _).trans (le_max_left _ _))
            (hR_gt.le.trans hge))).1 hmem.2)
      (fun z hz ↦ by
        have hmem : 0 < z.im ∧ faddeevCharNum a b c d 0 0 z = 0 :=
          hfin_P.mem_toFinset.mp hz
        have hne : z ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hmem; exact lt_irrefl 0 hmem.1
        refine ⟨?_, ?_⟩
        · by_contra hle
          push Not at hle
          exact (hlo₀ z hmem.1.le hne (lt_of_le_of_lt hle (lt_of_lt_of_le hε_lt
            (min_le_right _ _)))).1 hmem.2
        · by_contra hge
          push Not at hge
          exact (hhi₀ z hmem.1.le (le_trans ((le_max_right _ _).trans (le_max_left _ _))
            (hR_gt.le.trans hge))).1 hmem.2)
      (continuousOn_scatteringPhaseShift hdet hV₁ hV₂)
      (fun _ hk ↦ scatteringPhaseShift_polar hdet hV₁ hV₂ hk)
      hΦR hΦε
    rw [hZN_card, hZP_card] at harg
    have hsplit : 2 * Real.pi * ((N : ℝ) - (N₀ : ℝ)) -
        (2 * (0 - η 0) + ((P : ℝ) - (X : ℝ)) * Real.pi) =
        2 * η R - 2 * (η ε - η 0) + (Φ_R Real.pi - Φ_R 0) +
        ((Φ_ε 0 - Φ_ε Real.pi) - ((P : ℝ) - (X : ℝ)) * Real.pi) := by
      linarith [harg]
    rw [hsplit]
    have h1 : |2 * η R| < δ / 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h2 : |2 * (η ε - η 0)| < δ / 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h3 : |2 * η R - 2 * (η ε - η 0)| ≤ |2 * η R| + |2 * (η ε - η 0)| := abs_sub _ _
    have h4 : |2 * η R - 2 * (η ε - η 0) + (Φ_R Real.pi - Φ_R 0)| ≤
        |2 * η R - 2 * (η ε - η 0)| + |Φ_R Real.pi - Φ_R 0| := abs_add_le _ _
    have h5 : |2 * η R - 2 * (η ε - η 0) + (Φ_R Real.pi - Φ_R 0) +
        ((Φ_ε 0 - Φ_ε Real.pi) - ((P : ℝ) - (X : ℝ)) * Real.pi)| ≤
        |2 * η R - 2 * (η ε - η 0) + (Φ_R Real.pi - Φ_R 0)| +
        |(Φ_ε 0 - Φ_ε Real.pi) - ((P : ℝ) - (X : ℝ)) * Real.pi| := abs_add_le _ _
    linarith
  by_contra hne
  have hpos : 0 < |2 * Real.pi * ((N : ℝ) - (N₀ : ℝ)) -
      (2 * (0 - η 0) + ((P : ℝ) - (X : ℝ)) * Real.pi)| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  exact lt_irrefl _ (hclose _ hpos)

/-- **Theorem 1.2 (explicit four-case Levinson's formula)**: the sharp repaired
Levinson formula specialized to the four zero/nonzero regimes of `w_1(0)` and `w_2(0)` with
explicit orders `Q, R, S, T` and `P = faddeevPoleOrder a b c d`. -/
theorem levinson_formula_cases {ϕ a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    let η := scatteringPhaseShift a b c d V₁ V₂
    let N := negEigenvalueCount ϕ a b c d V₁ V₂
    let N₀ := freeNegEigenvalueCount ϕ a b c d
    let P := faddeevPoleOrder a b c d
    let w₁₀ := faddeevJost V₁ 0 0
    let w₂₀ := faddeevJost V₂ 0 0
    (w₁₀ ≠ 0 ∧ w₂₀ ≠ 0 →
      0 - η 0 = Real.pi * ((N : ℝ) - (N₀ : ℝ) -
        ((P : ℝ) - (faddeevZeroOrderQ a b c d V₁ V₂ : ℝ)) / 2)) ∧
    (w₁₀ = 0 ∧ w₂₀ ≠ 0 →
      0 - η 0 = Real.pi * ((N : ℝ) - (N₀ : ℝ) -
        ((P : ℝ) - (faddeevZeroOrderR a b V₁ V₂ : ℝ)) / 2)) ∧
    (w₁₀ ≠ 0 ∧ w₂₀ = 0 →
      0 - η 0 = Real.pi * ((N : ℝ) - (N₀ : ℝ) -
        ((P : ℝ) - (faddeevZeroOrderS b d V₁ V₂ : ℝ)) / 2)) ∧
    (w₁₀ = 0 ∧ w₂₀ = 0 →
      0 - η 0 = Real.pi * ((N : ℝ) - (N₀ : ℝ) -
        ((P : ℝ) - (faddeevZeroOrderT a b c d V₁ V₂ : ℝ)) / 2)) := by
  have hbase := levinson_formula (ϕ := ϕ) hdet hV₁ hV₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩; simpa only [faddeevZeroOrder_eq_Q h1 h2] using hbase
  · rintro ⟨h1, h2⟩; simpa only [faddeevZeroOrder_eq_R h1 h2] using hbase
  · rintro ⟨h1, h2⟩; simpa only [faddeevZeroOrder_eq_S h1 h2] using hbase
  · rintro ⟨h1, h2⟩; simpa only [faddeevZeroOrder_eq_T h1 h2] using hbase

/-- **Verbatim Theorem 1.2 corollary when `N_0 = 0`**: whenever the free operator
`H_0^{\mathcal{A}}` has no negative eigenvalues (e.g., for Kirchhoff or repulsive
`\delta`-interactions), the printed Levinson formula holds verbatim:
`0 - \eta(0) = \pi (N - (P - X) / 2)`. -/
theorem levinson_formula_of_freeNegEigenvalueCount_zero {ϕ a b c d : ℝ}
    (hdet : a * d - b * c = -1) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂)
    (hN₀ : freeNegEigenvalueCount ϕ a b c d = 0) :
    0 - scatteringPhaseShift a b c d V₁ V₂ 0 =
      Real.pi * ((negEigenvalueCount ϕ a b c d V₁ V₂ : ℝ) -
        ((faddeevPoleOrder a b c d : ℝ) - (faddeevZeroOrder a b c d V₁ V₂ : ℝ)) / 2) := by
  have h := levinson_formula (ϕ := ϕ) hdet hV₁ hV₂
  rw [hN₀] at h
  simpa using h

/-! ### Section 6: Case-1 Source Disproof for Theorem 1.2 and Non-Degenerate Witness -/

/-- **Case-1 Source Disproof for Theorem 1.2 (`\label{lea}`, `main.tex:228-241`)**:
for the attractive `\delta`-interaction (`\phi = 0`, `a = 1`, `b = 0`, `c = -2`, `d = -1`,
satisfying `a d - b c = -1` and `\phi \in [-\pi/2, \pi/2]`) and zero Faddeev potentials
`V_1 = V_2 = 0`, the unperturbed operator `H_0^{\mathcal{A}}` has a negative bound state at
`\lambda = -1`, so `N = N_0 = 1`, `w_j(0) = 1 \neq 0`, `P = X = 0`, and `\eta \equiv 0`,
refuting the printed formula `\eta(\infty) - \eta(0) = \pi (N - (P - Q) / 2)` (whose right-hand
side is `\pi \neq 0`), while the repaired formula with `N - N_0` holds identically. -/
theorem erratum_thm12_missing_free_bound_states_disproof :
    (1 : ℝ) * (-1) - 0 * (-2) = -1 ∧
    (0 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
    IsFaddeevPotential 0 ∧
    negEigenvalueCount 0 1 0 (-2) (-1) 0 0 = 1 ∧
    freeNegEigenvalueCount 0 1 0 (-2) (-1) = 1 ∧
    faddeevJost 0 0 0 = 1 ∧
    faddeevJost 0 0 0 ≠ 0 ∧
    faddeevPoleOrder 1 0 (-2) (-1) = 0 ∧
    faddeevZeroOrder 1 0 (-2) (-1) 0 0 = 0 ∧
    scatteringPhaseShift 1 0 (-2) (-1) 0 0 0 = 0 ∧
    0 - scatteringPhaseShift 1 0 (-2) (-1) 0 0 0 ≠
      Real.pi * ((1 : ℝ) - ((0 : ℝ) - 0) / 2) := by
  have hdet : (1 : ℝ) * (-1) - 0 * (-2) = -1 := by norm_num
  have hzero_set : {ζ : ℂ | 0 < ζ.im ∧ freeDenom 1 0 (-2) (-1) ζ = 0} = {I} := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, h0⟩
      rw [freeDenom_def] at h0
      have hlin : (2 : ℂ) * I * ζ + 2 = 0 := by
        push_cast at h0
        linear_combination h0
      have hIζ : I * ζ = -1 := by
        apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
        linear_combination hlin
      apply mul_left_cancel₀ I_ne_zero
      rw [hIζ, I_mul_I]
    · rintro rfl
      refine ⟨by simp, ?_⟩
      rw [freeDenom_def]
      push_cast
      linear_combination 2 * I_sq
  have hN₀ : freeNegEigenvalueCount 0 1 0 (-2) (-1) = 1 := by
    rw [← (finite_freeDenom_uhp_zeros 0 hdet).2, hzero_set]
    simp
  have hN : negEigenvalueCount 0 1 0 (-2) (-1) 0 0 = 1 := by
    rwa [← freeNegEigenvalueCount_def]
  have hw0 : faddeevJost 0 0 0 = 1 := by simp
  have hP0 : faddeevPoleOrder 1 0 (-2) (-1) = 0 := by
    rw [faddeevPoleOrder_def]; norm_num
  have hX0 : faddeevZeroOrder 1 0 (-2) (-1) 0 0 = 0 := by
    rw [faddeevZeroOrder_def]
    simp only [faddeevJost_zero_pot, faddeevJostDeriv_zero_pot, ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, ne_eq, one_ne_zero, not_false_eq_true, and_self, ↓reduceIte,
      charFuncL_def]
    norm_num
  have hD_one : ∀ k : ℝ, 0 < k → faddeevPerturbationDet 1 0 (-2) (-1) 0 0 (k : ℂ) = 1 := by
    intro k hk
    rw [faddeevPerturbationDet_def, charNumN_faddeevJost_zero_pot]
    exact div_self (freeDenom_real_ne_zero hdet hk.ne')
  have hη_pos : ∀ k : ℝ, 0 < k → scatteringPhaseShift 1 0 (-2) (-1) 0 0 k = 0 := fun k hk ↦
    (scatteringPhaseShift_unique hdet isFaddeevPotential_zero isFaddeevPotential_zero
      (η := fun _ ↦ (0 : ℝ)) continuousOn_const
      (fun t ht ↦ by rw [hD_one t ht]; simp) tendsto_const_nhds k hk).symm
  have hη0 : scatteringPhaseShift 1 0 (-2) (-1) 0 0 0 = 0 := by
    have hlim₁ := tendsto_scatteringPhaseShift_nhdsGT_zero hdet
      isFaddeevPotential_zero isFaddeevPotential_zero
    have hlim₂ : Tendsto (scatteringPhaseShift 1 0 (-2) (-1) 0 0) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun k hk ↦
        (hη_pos k hk).symm)
    exact tendsto_nhds_unique hlim₁ hlim₂
  refine ⟨hdet, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, isFaddeevPotential_zero,
    hN, hN₀, hw0, by rw [hw0]; exact one_ne_zero, hP0, hX0, hη0, ?_⟩
  rw [hη0]
  intro heq
  linarith [Real.pi_pos]

/-- **Non-degenerate Joint Non-Vacuity Witness**: the nonzero compactly supported step potential
`V_1 = V_2 = \mathbf{1}_{(0, 1]}` and repulsive `\delta`-interaction parameters
`(\phi, a, b, c, d) = (0, 1, 0, 1, -1)` jointly inhabit all hypotheses of Lemma 3.1 and
Theorem 1.2 with `V_1 \neq 0`, `V_2 \neq 0`, and `N_0 = 0`. -/
theorem exists_nondegenerate_faddeev_levinson :
    ∃ (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ),
      a * d - b * c = -1 ∧
      ϕ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      IsFaddeevPotential V₁ ∧ IsFaddeevPotential V₂ ∧
      V₁ ≠ 0 ∧ V₂ ≠ 0 ∧
      freeNegEigenvalueCount ϕ a b c d = 0 ∧
      0 - scatteringPhaseShift a b c d V₁ V₂ 0 =
        Real.pi * ((negEigenvalueCount ϕ a b c d V₁ V₂ : ℝ) -
          ((faddeevPoleOrder a b c d : ℝ) - (faddeevZeroOrder a b c d V₁ V₂ : ℝ)) / 2) := by
  let V : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hV_fad : IsFaddeevPotential V := by
    rw [isFaddeevPotential_iff]
    refine ⟨aestronglyMeasurable_const.indicator measurableSet_Ioc, ?_⟩
    have hdom_univ : Integrable ((Ioc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (2 : ℝ))) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (C := (2 : ℝ)) (hs := measure_Ioc_lt_top.ne))
    have hdom : IntegrableOn ((Ioc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (2 : ℝ)))
        (Ioi (0 : ℝ)) volume :=
      hdom_univ.integrableOn
    have hV_meas : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))) :=
      aestronglyMeasurable_const.indicator measurableSet_Ioc
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (1 + x) * |V x|)
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((continuous_const.add continuous_id).aestronglyMeasurable).mul
        (continuous_abs.comp_aestronglyMeasurable hV_meas)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    by_cases hx : x ∈ Ioc (0 : ℝ) 1
    · simp only [V, Set.indicator_of_mem hx, abs_one, mul_one, Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]
    · simp [V, Set.indicator_of_notMem hx]
  have hV_ne : V ≠ 0 := by
    intro h0
    have hhalf := congr_fun h0 (1 / 2)
    have hmem : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    simp only [V, Set.indicator_of_mem hmem, Pi.zero_apply] at hhalf
    norm_num at hhalf
  have hdet : (1 : ℝ) * (-1) - 0 * 1 = -1 := by norm_num
  have hN₀ : freeNegEigenvalueCount 0 1 0 1 (-1) = 0 :=
    freeNegEigenvalueCount_delta_eq_zero 0 (by norm_num)
  exact ⟨0, 1, 0, 1, -1, V, V, hdet,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    hV_fad, hV_fad, hV_ne, hV_ne, hN₀,
    levinson_formula_of_freeNegEigenvalueCount_zero hdet hV_fad hV_fad hN₀⟩

end Papers.arxiv_2301_11388
