module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "A generalized nonstandard
   finite difference method for a class of autonomous dynamical systems and its applications",
   arXiv:2311.15641 (v1), https://arxiv.org/abs/2311.15641v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15641.Stability

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Conservation Law Preservation and Dynamic Consistency for Generalized NSFD Schemes

This module formalizes conservation-law preservation and the overall dynamic consistency summary
for the generalized nonstandard finite difference (NSFD) scheme and its `m = 0` nonstandard Euler
specialization from `arXiv:2311.15641v1` (`Hoang-BookChapter_Finalform.tex`, Subsections 3.3–3.5)
under standard Lean axioms:

1. **Direct conservation law (DCL)**: unconditional conservation of `totalPop` along `nsfdStep`
   iterates and implicit `IsNSFDStep` transitions.
2. **Generalized conservation law (GCL) recurrence and exact denominator**: `phiStar`, `gclStep`,
   `mGCL`, `phiE`, monotone geometric convergence for `m ≥ mGCL`, and exactness for `φ = phiE`.
3. **GCL and sub-conservation law (SCL) preservation**: `PreservesGCLAt`, `PreservesGCL`,
   asymptotic consistency and pole characterization of `phiE`, and `SatisfiesSCL` preservation.
4. **Nonstandard Euler conservation and threshold conflicts**: `phiGCL`, DCL/GCL preservation, and
   conflicts between `phiStar b₁` and `phiP α` / `phiS f`.
5. **Dynamic consistency summary**: unified positivity, LAS, DCL, and GCL dynamic consistency of
   `nsfdStep`.

## Main declarations

* `Papers.arxiv_2311_15641.PreservesDCL`, `Papers.arxiv_2311_15641.nsfd_preservesDCL`,
  `Papers.arxiv_2311_15641.isNSFDStep_totalPop_eq`.
* `Papers.arxiv_2311_15641.phiStar`, `Papers.arxiv_2311_15641.gclStep`,
  `Papers.arxiv_2311_15641.mGCL`, `Papers.arxiv_2311_15641.phiE`,
  `Papers.arxiv_2311_15641.gclStep_tendsto_and_monotone`,
  `Papers.arxiv_2311_15641.gclStep_exact_iff_eq_phiE`.
* `Papers.arxiv_2311_15641.PreservesGCLAt`, `Papers.arxiv_2311_15641.PreservesGCL`,
  `Papers.arxiv_2311_15641.nsfd_preservesGCL_of_ge_mGCL`,
  `Papers.arxiv_2311_15641.nsfd_preservesGCLAt_phiE`,
  `Papers.arxiv_2311_15641.nsfd_preservesGCL_phiE_of_le`.
* `Papers.arxiv_2311_15641.phiE_asymptotic`, `Papers.arxiv_2311_15641.phiE_pole_iff`,
  `Papers.arxiv_2311_15641.phiE_remark_pole_counterexample`,
  `Papers.arxiv_2311_15641.nsfd_preservesSCL`.
* `Papers.arxiv_2311_15641.phiGCL`, `Papers.arxiv_2311_15641.nonstandardEuler_preservesDCL`,
  `Papers.arxiv_2311_15641.nonstandardEuler_preservesGCL`,
  `Papers.arxiv_2311_15641.remark_phiStar_conflicts_phiP`,
  `Papers.arxiv_2311_15641.remark_phiStar_conflicts_phiS`.
* `Papers.arxiv_2311_15641.nsfd_dynamic_consistency`,
  `Papers.arxiv_2311_15641.nsfd_simultaneous_dynamic_consistencyOn`,
  `Papers.arxiv_2311_15641.positivity_las_conservation_independent`.

## Source correspondence

* `Hoang-BookChapter_Finalform.tex` (`arXiv:2311.15641v1`):
  - `\label{lemma4.6}` (lines 571–585): `PreservesDCL`, `nsfd_preservesDCL`,
    `isNSFDStep_totalPop_eq`.
  - `\label{eq:25}`, `\label{lemma4.7}`
    (lines 586–650): `phiStar`, `phiStar_exact_gcl_step`, `gclStep`,
    `totalPop_nsfdStep_of_satisfiesGCL`, `mGCL`, `phiE`, `gclStep_tendsto_and_monotone`,
    `phiE_one_add_mul_and_renorm`, `gclStep_phiE_iterate`, `gclStep_exact_iff_eq_phiE`.
  - `\label{theorem4.8}` and Remarks (lines 653–667): `PreservesGCLAt`, `PreservesGCL`,
    `nsfd_preservesGCL_of_ge_mGCL`, `nsfd_preservesGCLAt_phiE`, `nsfd_preservesGCL_phiE_of_le`,
    `phiE_asymptotic`, `phiE_pole_iff`, `phiE_remark_pole_counterexample`, `nsfd_preservesSCL`.
  - `\label{theorem4.10}` and Remark (lines 671–709): `nsfd_dynamic_consistency`,
    `nsfd_simultaneous_dynamic_consistencyOn`, `positivity_las_conservation_independent`.
  - `\label{eq:30}`, Corollary and Remark (lines 749–773):
    `phiGCL`, `nonstandardEuler_preservesDCL`, `nonstandardEuler_phiStar_exact`,
    `nonstandardEuler_preservesGCL`, `remark_phiStar_conflicts_phiP`,
    `remark_phiStar_conflicts_phiS`.

## Formalization Notes

In the Remark following Theorem 3.10 (`Hoang-BookChapter_Finalform.tex`, line 662,
`arXiv:2311.15641v1`), when `b₁ < m`, `1 - m φ*(Δt) = 0` holds iff
`Δt = ln(m / (m - b₁)) / b₁ > 0` (`phiE_pole_iff`), rather than `-ln(m - b₁) / b₁`
(`phiE_remark_pole_counterexample`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_15641

open Asymptotics Filter Set Topology
open scoped ENNReal

section ConservationPreservation

variable {n : ℕ}

/-! ### 1. Direct Conservation Law Preservation -/

private lemma subPop_add (S : Finset (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    subPop S (x + y) = subPop S x + subPop S y := by
  simp only [subPop_apply, PiLp.add_apply, Finset.sum_add_distrib]

private lemma subPop_smul (S : Finset (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    subPop S (c • x) = c * subPop S x := by
  simp only [subPop_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma subPop_nsfdStep_const_of_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {S : Finset (Fin n)}
    (hzero : ∀ y : EuclideanSpace ℝ (Fin n), subPop S (f y) = 0)
    (m : ℝ) (phi : ℝ → ℝ) (dt : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    subPop S ((nsfdStep f m phi dt)^[k] y₀) = subPop S y₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', nsfdStep_apply, subPop_add, subPop_smul,
      hzero ((nsfdStep f m phi dt)^[k] y₀), mul_zero, add_zero, ih]

/-- A discrete scheme `scheme Δt : ℝⁿ → ℝⁿ` **preserves the direct conservation law (DCL)** if
`P_T((scheme Δt)^[k] y₀) = P_T(y₀)` for all `Δt > 0`, `y₀ ∈ ℝⁿ`, and `k ∈ ℕ`. -/
def PreservesDCL (scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ dt > 0, ∀ y₀ : EuclideanSpace ℝ (Fin n), ∀ k : ℕ, totalPop ((scheme dt)^[k] y₀) = totalPop y₀

theorem preservesDCL_def (scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    PreservesDCL scheme = (∀ dt > 0, ∀ y₀ : EuclideanSpace ℝ (Fin n), ∀ k : ℕ,
      totalPop ((scheme dt)^[k] y₀) = totalPop y₀) := by rfl

@[simp, grind =]
theorem preservesDCL_iff {scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    PreservesDCL scheme ↔ ∀ dt > 0, ∀ y₀ : EuclideanSpace ℝ (Fin n), ∀ k : ℕ,
      totalPop ((scheme dt)^[k] y₀) = totalPop y₀ := by exact Iff.rfl

/-- Under `SatisfiesDCL f`, `nsfdStep` conserves `totalPop` for all `m`, `φ`, and `Δt ∈ ℝ`. -/
theorem totalPop_nsfdStep_of_satisfiesDCL
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hdcl : SatisfiesDCL f)
    (m : ℝ) (phi : ℝ → ℝ) (dt : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    totalPop ((nsfdStep f m phi dt)^[k] y₀) = totalPop y₀ := by
  rw [← subPop_univ, ← subPop_univ]
  exact subPop_nsfdStep_const_of_zero
    (fun y ↦ by rw [subPop_univ]; exact satisfiesDCL_iff.mp hdcl y) m phi dt y₀ k

/-- **DCL preservation of the generalized NSFD scheme**: under `SatisfiesDCL f`, `nsfdStep f m φ`
preserves the DCL for all `m ∈ ℝ` and all functions `φ : ℝ → ℝ`. -/
theorem nsfd_preservesDCL {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hdcl : SatisfiesDCL f) (m : ℝ) (phi : ℝ → ℝ) : PreservesDCL (nsfdStep f m phi) :=
  fun dt _ y₀ k ↦ totalPop_nsfdStep_of_satisfiesDCL hdcl m phi dt y₀ k

/-- **Implicit NSFD DCL step invariance**: under `SatisfiesDCL f`, `φ(Δt) ≠ 0`, and
`1 + m φ(Δt) ≠ 0`, any implicit step `IsNSFDStep f m φ Δt y_k y_{k+1}` conserves `totalPop`. -/
theorem isNSFDStep_totalPop_eq {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : ℝ} {phi : ℝ → ℝ} {dt : ℝ} {yk yk1 : EuclideanSpace ℝ (Fin n)}
    (hdcl : SatisfiesDCL f) (hphi : phi dt ≠ 0) (hden : 1 + m * phi dt ≠ 0)
    (hstep : IsNSFDStep f m phi dt yk yk1) : totalPop yk1 = totalPop yk := by
  rw [(isNSFDStep_iff_eq_nsfdStep hphi hden).mp hstep]
  simpa only [Function.iterate_one] using totalPop_nsfdStep_of_satisfiesDCL hdcl m phi dt yk 1

/-! ### 2. Exact GCL Denominator, Discrete GCL Recurrence, and Monotone/Exact Dynamics -/

/-- Exact Mickens denominator `φ*(Δt) = (1 - exp(-b₁ Δt)) / b₁` for `dP_T/dt = a₁ - b₁ P_T`. -/
noncomputable def phiStar (b₁ dt : ℝ) : ℝ := expDenominator b₁ dt

theorem phiStar_def (b₁ dt : ℝ) : phiStar b₁ dt = expDenominator b₁ dt := by rfl

@[simp]
theorem phiStar_apply (b₁ dt : ℝ) : phiStar b₁ dt = (1 - Real.exp (-b₁ * dt)) / b₁ := by
  rw [phiStar_def, expDenominator_apply]

/-- For `b₁ > 0`, `phiStar b₁` is an asymptotic denominator strictly bounded by `b₁⁻¹` on
`(0, ∞)`. -/
theorem isAsymptoticDenominator_phiStar {b₁ : ℝ} (hb₁ : 0 < b₁) :
    IsAsymptoticDenominator (phiStar b₁) ∧ ∀ dt > 0, phiStar b₁ dt < b₁⁻¹ := by
  rw [funext (phiStar_def b₁)]
  exact isAsymptoticDenominator_expDenominator hb₁

/-- **Exact finite difference property of `phiStar`**: for `b₁ > 0` and
`P(t) = a₁ / b₁ + (P₀ - a₁ / b₁) exp(-b₁ t)`, the `phiStar b₁ Δt` divided difference equals
`a₁ - b₁ P(k Δt)` for `Δt > 0`, and iterating the explicit step matches `P(k Δt)`. -/
theorem phiStar_exact_gcl_step (a₁ : ℝ) {b₁ : ℝ} (hb₁ : 0 < b₁) (dt P₀ : ℝ) (k : ℕ) :
    let P : ℝ → ℝ := fun t ↦ a₁ / b₁ + (P₀ - a₁ / b₁) * Real.exp (-b₁ * t)
    (0 < dt → (P ((k + 1 : ℕ) * dt) - P (k * dt)) / phiStar b₁ dt = a₁ - b₁ * P (k * dt)) ∧
      (fun p ↦ p + phiStar b₁ dt * (a₁ - b₁ * p))^[k] P₀ = P (k * dt) := by
  intro P
  have hstep : ∀ t : ℝ, P (t + dt) = P t + phiStar b₁ dt * (a₁ - b₁ * P t) := fun t ↦ by
    dsimp only [P]
    rw [phiStar_apply, mul_add, Real.exp_add]
    have hb : b₁ ≠ 0 := hb₁.ne'
    field_simp
    ring
  refine ⟨fun hdt ↦ ?_, ?_⟩
  · have hp_pos : 0 < phiStar b₁ dt := isPositiveDenominator_iff.mp
      (isAsymptoticDenominator_iff.mp (isAsymptoticDenominator_phiStar hb₁).1).1 dt hdt
    have htime : ((k + 1 : ℕ) : ℝ) * dt = (k : ℝ) * dt + dt := by push_cast; ring
    rw [htime, hstep ((k : ℝ) * dt), add_sub_cancel_left, mul_div_cancel_left₀ _ hp_pos.ne']
  · induction k with
    | zero => dsimp only [P]; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have htime : ((k + 1 : ℕ) : ℝ) * dt = (k : ℝ) * dt + dt := by push_cast; ring
      rw [htime, hstep ((k : ℝ) * dt)]

/-- Scalar discrete GCL step `P ↦ P + (φ(Δt) / (1 + m φ(Δt))) (a₁ - b₁ P)` induced by
`nsfdStep`. -/
noncomputable def gclStep (a₁ b₁ m : ℝ) (phi : ℝ → ℝ) (dt P : ℝ) : ℝ :=
  P + renormDenominator m phi dt * (a₁ - b₁ * P)

theorem gclStep_def (a₁ b₁ m : ℝ) (phi : ℝ → ℝ) (dt P : ℝ) :
    gclStep a₁ b₁ m phi dt P = P + renormDenominator m phi dt * (a₁ - b₁ * P) := by rfl

@[simp]
theorem gclStep_apply (a₁ b₁ m : ℝ) (phi : ℝ → ℝ) (dt P : ℝ) :
    gclStep a₁ b₁ m phi dt P = P + phi dt / (1 + m * phi dt) * (a₁ - b₁ * P) := by
  rw [gclStep_def, renormDenominator_apply]

private lemma subPop_nsfdStep_iterate_eq_gclStep
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {S : Finset (Fin n)} {a₁ b₁ : ℝ}
    (hsum : ∀ y : EuclideanSpace ℝ (Fin n), subPop S (f y) = a₁ - b₁ * subPop S y)
    (m : ℝ) (phi : ℝ → ℝ) (dt : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    subPop S ((nsfdStep f m phi dt)^[k] y₀) = (gclStep a₁ b₁ m phi dt)^[k] (subPop S y₀) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', nsfdStep_apply, subPop_add,
      subPop_smul, hsum ((nsfdStep f m phi dt)^[k] y₀), ih, gclStep_apply]

/-- Under `SatisfiesGCL f a₁ b₁`, `totalPop` along `nsfdStep` iterates follows `gclStep`. -/
theorem totalPop_nsfdStep_of_satisfiesGCL
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {a₁ b₁ : ℝ}
    (hgcl : SatisfiesGCL f a₁ b₁) (m : ℝ) (phi : ℝ → ℝ) (dt : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    totalPop ((nsfdStep f m phi dt)^[k] y₀) = (gclStep a₁ b₁ m phi dt)^[k] (totalPop y₀) := by
  obtain ⟨_, _, hsum⟩ := satisfiesGCL_iff.mp hgcl
  rw [← subPop_univ, ← subPop_univ]
  exact subPop_nsfdStep_iterate_eq_gclStep
    (fun y ↦ by rw [subPop_univ, subPop_univ]; exact hsum y) m phi dt y₀ k

/-- GCL preservation threshold `m_GCL := b₁`. -/
def mGCL (b₁ : ℝ) : ℝ := b₁

theorem mGCL_def (b₁ : ℝ) : mGCL b₁ = b₁ := by rfl

@[simp]
theorem mGCL_apply (b₁ : ℝ) : mGCL b₁ = b₁ := by rfl

/-- Exact GCL denominator `φ_E(Δt) := φ*(Δt) / (1 - m φ*(Δt))` for the generalized NSFD scheme. -/
noncomputable def phiE (b₁ m dt : ℝ) : ℝ := phiStar b₁ dt / (1 - m * phiStar b₁ dt)

theorem phiE_def (b₁ m dt : ℝ) : phiE b₁ m dt = phiStar b₁ dt / (1 - m * phiStar b₁ dt) := by rfl

@[simp]
theorem phiE_apply (b₁ m dt : ℝ) :
    phiE b₁ m dt =
      (1 - Real.exp (-b₁ * dt)) / b₁ / (1 - m * ((1 - Real.exp (-b₁ * dt)) / b₁)) := by
  rw [phiE_def, phiStar_apply]

private lemma gclStep_contraction_tendsto_and_monotone (a₁ : ℝ) {b₁ Φ : ℝ}
    (hb₁ : 0 < b₁) (hΦ_pos : 0 < Φ) (hbΦ_lt : b₁ * Φ < 1) (P₀ : ℝ) :
    let step : ℝ → ℝ := fun P ↦ P + Φ * (a₁ - b₁ * P)
    (∀ k : ℕ, step^[k] P₀ = a₁ / b₁ + (1 - b₁ * Φ) ^ k * (P₀ - a₁ / b₁)) ∧
      Tendsto (fun k : ℕ ↦ step^[k] P₀) atTop (𝓝 (a₁ / b₁)) ∧
      ((P₀ ≤ a₁ / b₁ → Monotone (fun k : ℕ ↦ step^[k] P₀)) ∧
        (a₁ / b₁ ≤ P₀ → Antitone (fun k : ℕ ↦ step^[k] P₀))) ∧
      (Monotone (fun k : ℕ ↦ step^[k] P₀) ∨ Antitone (fun k : ℕ ↦ step^[k] P₀)) := by
  intro step
  set r : ℝ := 1 - b₁ * Φ
  have hr_pos : 0 < r := sub_pos.mpr hbΦ_lt
  have hr_lt : r < 1 := by linarith [mul_pos hb₁ hΦ_pos]
  have hclosed : ∀ k : ℕ, step^[k] P₀ = a₁ / b₁ + r ^ k * (P₀ - a₁ / b₁) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      dsimp only [step, r]
      have hb : b₁ ≠ 0 := hb₁.ne'
      field_simp; ring
  have htendsto : Tendsto (fun k : ℕ ↦ step^[k] P₀) atTop (𝓝 (a₁ / b₁)) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt
    have hlim : Tendsto (fun k : ℕ ↦ a₁ / b₁ + r ^ k * (P₀ - a₁ / b₁)) atTop (𝓝 (a₁ / b₁)) := by
      simpa only [zero_mul, add_zero] using
        tendsto_const_nhds.add (hpow.mul_const (P₀ - a₁ / b₁))
    exact hlim.congr (fun k ↦ (hclosed k).symm)
  have hmono_le : P₀ ≤ a₁ / b₁ → Monotone (fun k : ℕ ↦ step^[k] P₀) := fun hle i j hij ↦ by
    change step^[i] P₀ ≤ step^[j] P₀
    rw [hclosed i, hclosed j]; nlinarith [pow_le_pow_of_le_one hr_pos.le hr_lt.le hij]
  have hanti_ge : a₁ / b₁ ≤ P₀ → Antitone (fun k : ℕ ↦ step^[k] P₀) := fun hge i j hij ↦ by
    change step^[j] P₀ ≤ step^[i] P₀
    rw [hclosed i, hclosed j]; nlinarith [pow_le_pow_of_le_one hr_pos.le hr_lt.le hij]
  exact ⟨hclosed, htendsto, ⟨hmono_le, hanti_ge⟩, (le_total P₀ (a₁ / b₁)).imp hmono_le hanti_ge⟩

/-- **Monotone geometric convergence of `gclStep` for `m ≥ m_GCL`**: if `b₁ > 0`, `φ` is a
positive denominator function, and `m ≥ m_GCL := b₁`, then for all `Δt > 0` and `P₀ ∈ ℝ`,
`(gclStep a₁ b₁ m φ Δt)^[k] P₀` satisfies the geometric closed form, converges to `a₁ / b₁`, and
is monotone (`P₀ ≤ a₁ / b₁`) or antitone (`a₁ / b₁ ≤ P₀`). -/
theorem gclStep_tendsto_and_monotone (a₁ : ℝ) {b₁ m : ℝ} {phi : ℝ → ℝ}
    (hb₁ : 0 < b₁) (hphi : IsPositiveDenominator phi) (hm : mGCL b₁ ≤ m)
    {dt : ℝ} (hdt : 0 < dt) (P₀ : ℝ) :
    let seq : ℕ → ℝ := fun k ↦ (gclStep a₁ b₁ m phi dt)^[k] P₀
    (∀ k : ℕ, seq k =
        a₁ / b₁ + (1 - b₁ * renormDenominator m phi dt) ^ k * (P₀ - a₁ / b₁)) ∧
      Tendsto seq atTop (𝓝 (a₁ / b₁)) ∧
      ((P₀ ≤ a₁ / b₁ → Monotone seq) ∧ (a₁ / b₁ ≤ P₀ → Antitone seq)) ∧
      (Monotone seq ∨ Antitone seq) := by
  have hm' : b₁ ≤ m := by rwa [mGCL_apply] at hm
  have hp : 0 < phi dt := isPositiveDenominator_iff.mp hphi dt hdt
  have hm_pos : 0 < m := hb₁.trans_le hm'
  have hden_pos : 0 < 1 + m * phi dt := by positivity
  have hΦ_pos : 0 < renormDenominator m phi dt := by
    rw [renormDenominator_apply]; exact div_pos hp hden_pos
  have hbΦ_lt : b₁ * renormDenominator m phi dt < 1 := by
    rw [renormDenominator_apply, mul_div_assoc', div_lt_one hden_pos]
    linarith [mul_le_mul_of_nonneg_right hm' hp.le]
  rw [show gclStep a₁ b₁ m phi dt = fun P ↦ P + renormDenominator m phi dt * (a₁ - b₁ * P) from
    funext (gclStep_def a₁ b₁ m phi dt)]
  exact gclStep_contraction_tendsto_and_monotone a₁ hb₁ hΦ_pos hbΦ_lt P₀

/-- Algebraic renormalization identities for `phiE` whenever `1 - m φ*(Δt) ≠ 0`. -/
theorem phiE_one_add_mul_and_renorm {b₁ m dt : ℝ} (hden : 1 - m * phiStar b₁ dt ≠ 0) :
    1 + m * phiE b₁ m dt = (1 - m * phiStar b₁ dt)⁻¹ ∧
      1 + m * phiE b₁ m dt ≠ 0 ∧
      renormDenominator m (phiE b₁ m) dt = phiStar b₁ dt := by
  have h1 : 1 + m * phiE b₁ m dt = (1 - m * phiStar b₁ dt)⁻¹ := by
    rw [phiE_def, inv_eq_one_div]
    apply mul_right_cancel₀ hden
    rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]; ring
  refine ⟨h1, h1 ▸ inv_ne_zero hden, ?_⟩
  rw [renormDenominator_apply, h1, phiE_def, div_inv_eq_mul, div_mul_cancel₀ _ hden]

/-- When `b₁ > 0` and `1 - m φ*(Δt) ≠ 0`, `gclStep` with `φ = phiE b₁ m` reproduces the exact
continuous-time GCL trajectory `a₁ / b₁ + (P₀ - a₁ / b₁) exp(-b₁ k Δt)`. -/
theorem gclStep_phiE_iterate (a₁ : ℝ) {b₁ m dt : ℝ} (hb₁ : 0 < b₁)
    (hden : 1 - m * phiStar b₁ dt ≠ 0) (P₀ : ℝ) (k : ℕ) :
    (gclStep a₁ b₁ m (phiE b₁ m) dt)^[k] P₀ =
      a₁ / b₁ + (P₀ - a₁ / b₁) * Real.exp (-b₁ * (k * dt)) := by
  obtain ⟨_, _, hren⟩ := phiE_one_add_mul_and_renorm hden
  rw [show gclStep a₁ b₁ m (phiE b₁ m) dt = fun p ↦ p + phiStar b₁ dt * (a₁ - b₁ * p) from
    funext fun p ↦ by rw [gclStep_def, hren]]
  exact (phiStar_exact_gcl_step a₁ hb₁ dt P₀ k).2

/-- **Characterization of exact single-step GCL discretization**: for `a₁ > 0`, `1 + m φ(Δt) ≠ 0`,
and `1 - m φ*(Δt) ≠ 0`, `gclStep` matches the exact GCL step iff `φ(Δt) = φ_E(b₁, m, Δt)`. -/
theorem gclStep_exact_iff_eq_phiE {a₁ : ℝ} (ha₁ : 0 < a₁) (b₁ : ℝ) {m : ℝ}
    {phi : ℝ → ℝ} {dt : ℝ} (hden1 : 1 + m * phi dt ≠ 0)
    (hden2 : 1 - m * phiStar b₁ dt ≠ 0) :
    (∀ P₀ : ℝ, gclStep a₁ b₁ m phi dt P₀ = P₀ + phiStar b₁ dt * (a₁ - b₁ * P₀)) ↔
      phi dt = phiE b₁ m dt := by
  refine ⟨fun hexact ↦ ?_, fun hphiE P₀ ↦ ?_⟩
  · have h0 := hexact 0
    rw [gclStep_def, mul_zero, sub_zero, zero_add, zero_add] at h0
    have hren : renormDenominator m phi dt = phiStar b₁ dt := mul_right_cancel₀ ha₁.ne' h0
    rw [renormDenominator_apply] at hren
    rw [phiE_def, eq_div_iff hden2]
    linear_combination (div_eq_iff hden1).mp hren
  · obtain ⟨_, _, hren⟩ := phiE_one_add_mul_and_renorm hden2
    rw [gclStep_def, renormDenominator_apply, hphiE]
    rw [renormDenominator_apply] at hren
    rw [hren]

/-- **Characterization of exact multi-step GCL trajectory matching**: for `a₁, b₁ > 0`,
`1 + m φ(Δt) ≠ 0`, and `1 - m φ*(Δt) ≠ 0`, `gclStep` reproduces the exact GCL ODE trajectory iff
`φ(Δt) = φ_E(b₁, m, Δt)`. -/
theorem gclStep_exact_trajectory_iff_eq_phiE {a₁ b₁ m : ℝ} {phi : ℝ → ℝ} {dt : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (hden1 : 1 + m * phi dt ≠ 0)
    (hden2 : 1 - m * phiStar b₁ dt ≠ 0) :
    (∀ P₀ : ℝ, ∀ k : ℕ, (gclStep a₁ b₁ m phi dt)^[k] P₀ =
        a₁ / b₁ + (P₀ - a₁ / b₁) * Real.exp (-b₁ * (k * dt))) ↔
      phi dt = phiE b₁ m dt := by
  refine ⟨fun htraj ↦ (gclStep_exact_iff_eq_phiE ha₁ b₁ hden1 hden2).mp fun P₀ ↦ ?_,
    fun hphiE P₀ k ↦ ?_⟩
  · have h1 := htraj P₀ 1
    have hexact1 := (phiStar_exact_gcl_step a₁ hb₁ dt P₀ 1).2
    simp only [Function.iterate_one] at h1 hexact1
    exact h1.trans hexact1.symm
  · rw [show gclStep a₁ b₁ m phi dt = gclStep a₁ b₁ m (phiE b₁ m) dt from
      funext fun p ↦ by rw [gclStep_apply, gclStep_apply, hphiE]]
    exact gclStep_phiE_iterate a₁ hb₁ hden2 P₀ k

/-! ### 3. Generalized Conservation Law Preservation for the NSFD Scheme -/

/-- Step-size-pointwise GCL preservation at `Δt`: for every `y₀ ∈ ℝⁿ`,
`P_T((scheme Δt)^[k] y₀)` converges monotonically to `a₁ / b₁`. -/
def PreservesGCLAt (a₁ b₁ : ℝ)
    (scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (dt : ℝ) : Prop :=
  ∀ y₀ : EuclideanSpace ℝ (Fin n),
    Tendsto (fun k : ℕ ↦ totalPop ((scheme dt)^[k] y₀)) atTop (𝓝 (a₁ / b₁)) ∧
      (Monotone (fun k : ℕ ↦ totalPop ((scheme dt)^[k] y₀)) ∨
        Antitone (fun k : ℕ ↦ totalPop ((scheme dt)^[k] y₀)))

theorem preservesGCLAt_def (a₁ b₁ : ℝ)
    (scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (dt : ℝ) :
    PreservesGCLAt a₁ b₁ scheme dt = (∀ y₀ : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k : ℕ ↦ totalPop ((scheme dt)^[k] y₀)) atTop (𝓝 (a₁ / b₁)) ∧
        (Monotone (fun k : ℕ ↦ totalPop ((scheme dt)^[k] y₀)) ∨
          Antitone (fun k : ℕ ↦ totalPop ((scheme dt)^[k] y₀)))) := by rfl

@[simp, grind =]
theorem preservesGCLAt_iff {a₁ b₁ : ℝ}
    {scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {dt : ℝ} :
    PreservesGCLAt a₁ b₁ scheme dt ↔ ∀ y₀ : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k : ℕ ↦ totalPop ((scheme dt)^[k] y₀)) atTop (𝓝 (a₁ / b₁)) ∧
        (Monotone (fun k : ℕ ↦ totalPop ((scheme dt)^[k] y₀)) ∨
          Antitone (fun k : ℕ ↦ totalPop ((scheme dt)^[k] y₀))) := by exact Iff.rfl

/-- **GCL preservation** across all positive step sizes `Δt > 0`. -/
def PreservesGCL (a₁ b₁ : ℝ)
    (scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ dt > 0, PreservesGCLAt a₁ b₁ scheme dt

theorem preservesGCL_def (a₁ b₁ : ℝ)
    (scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    PreservesGCL a₁ b₁ scheme = (∀ dt > 0, PreservesGCLAt a₁ b₁ scheme dt) := by rfl

@[simp, grind =]
theorem preservesGCL_iff {a₁ b₁ : ℝ}
    {scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    PreservesGCL a₁ b₁ scheme ↔ ∀ dt > 0, ∀ y₀ : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k : ℕ ↦ totalPop ((scheme dt)^[k] y₀)) atTop (𝓝 (a₁ / b₁)) ∧
        (Monotone (fun k : ℕ ↦ totalPop ((scheme dt)^[k] y₀)) ∨
          Antitone (fun k : ℕ ↦ totalPop ((scheme dt)^[k] y₀))) := by exact Iff.rfl

private lemma phiE_gclStep_tendsto_and_monotone (a₁ : ℝ) {b₁ m dt : ℝ}
    (hb₁ : 0 < b₁) (hdt : 0 < dt) (hden : 1 - m * phiStar b₁ dt ≠ 0) (P₀ : ℝ) :
    let seq : ℕ → ℝ := fun k ↦ (gclStep a₁ b₁ m (phiE b₁ m) dt)^[k] P₀
    Tendsto seq atTop (𝓝 (a₁ / b₁)) ∧ (Monotone seq ∨ Antitone seq) := by
  obtain ⟨_, _, hren⟩ := phiE_one_add_mul_and_renorm hden
  obtain ⟨hasymp, hlt⟩ := isAsymptoticDenominator_phiStar hb₁
  have hp : 0 < phiStar b₁ dt :=
    isPositiveDenominator_iff.mp (isAsymptoticDenominator_iff.mp hasymp).1 dt hdt
  have hb_lt : b₁ * phiStar b₁ dt < 1 := by
    simpa only [mul_inv_cancel₀ hb₁.ne'] using mul_lt_mul_of_pos_left (hlt dt hdt) hb₁
  rw [show gclStep a₁ b₁ m (phiE b₁ m) dt = fun P ↦ P + phiStar b₁ dt * (a₁ - b₁ * P) from
    funext fun P ↦ by rw [gclStep_def, hren]]
  obtain ⟨_, htendsto, _, hmono⟩ :=
    gclStep_contraction_tendsto_and_monotone a₁ hb₁ hp hb_lt P₀
  exact ⟨htendsto, hmono⟩

/-- **GCL preservation of the NSFD scheme — threshold branch (`m ≥ m_GCL`)**: under
`SatisfiesGCL f a₁ b₁`, `IsPositiveDenominator φ`, and `m ≥ m_GCL := b₁`, `nsfdStep f m φ`
preserves the GCL for all `Δt > 0`. -/
theorem nsfd_preservesGCL_of_ge_mGCL
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {a₁ b₁ m : ℝ}
    {phi : ℝ → ℝ} (hgcl : SatisfiesGCL f a₁ b₁) (hphi : IsPositiveDenominator phi)
    (hm : mGCL b₁ ≤ m) : PreservesGCL a₁ b₁ (nsfdStep f m phi) := by
  obtain ⟨_, hb₁, _⟩ := satisfiesGCL_iff.mp hgcl
  rw [preservesGCL_iff]
  intro dt hdt y₀
  rw [funext (totalPop_nsfdStep_of_satisfiesGCL hgcl m phi dt y₀)]
  obtain ⟨_, htendsto, _, hmono⟩ :=
    gclStep_tendsto_and_monotone a₁ hb₁ hphi hm hdt (totalPop y₀)
  exact ⟨htendsto, hmono⟩

/-- **GCL preservation of the NSFD scheme — exact denominator branch (`φ = φ_E`)**: at any
`Δt > 0` with `1 - m φ*(Δt) ≠ 0`, `nsfdStep f m (phiE b₁ m)` preserves the GCL at `Δt`. -/
theorem nsfd_preservesGCLAt_phiE
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {a₁ b₁ m dt : ℝ}
    (hgcl : SatisfiesGCL f a₁ b₁) (hdt : 0 < dt) (hden : 1 - m * phiStar b₁ dt ≠ 0) :
    PreservesGCLAt a₁ b₁ (nsfdStep f m (phiE b₁ m)) dt := by
  obtain ⟨_, hb₁, _⟩ := satisfiesGCL_iff.mp hgcl
  rw [preservesGCLAt_iff]
  intro y₀
  rw [funext (totalPop_nsfdStep_of_satisfiesGCL hgcl m (phiE b₁ m) dt y₀)]
  exact phiE_gclStep_tendsto_and_monotone a₁ hb₁ hdt hden (totalPop y₀)

private lemma one_sub_mul_phiStar_pos_of_le {b₁ m dt : ℝ}
    (hb₁ : 0 < b₁) (hm : m ≤ b₁) (hdt : 0 < dt) : 0 < 1 - m * phiStar b₁ dt := by
  obtain ⟨hasymp, hlt⟩ := isAsymptoticDenominator_phiStar hb₁
  have hp : 0 < phiStar b₁ dt :=
    isPositiveDenominator_iff.mp (isAsymptoticDenominator_iff.mp hasymp).1 dt hdt
  have hb_lt : b₁ * phiStar b₁ dt < 1 := by
    simpa only [mul_inv_cancel₀ hb₁.ne'] using mul_lt_mul_of_pos_left (hlt dt hdt) hb₁
  linarith [mul_le_mul_of_nonneg_right hm hp.le]

/-- When `m ≤ b₁`, `1 - m φ*(Δt) > 0` for all `Δt > 0`, so `nsfdStep f m (phiE b₁ m)` globally
preserves the GCL across all positive step sizes. -/
theorem nsfd_preservesGCL_phiE_of_le
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {a₁ b₁ m : ℝ}
    (hgcl : SatisfiesGCL f a₁ b₁) (hm : m ≤ b₁) :
    PreservesGCL a₁ b₁ (nsfdStep f m (phiE b₁ m)) := by
  obtain ⟨_, hb₁, _⟩ := satisfiesGCL_iff.mp hgcl
  rw [preservesGCL_def]
  intro dt hdt
  exact nsfd_preservesGCLAt_phiE hgcl hdt (one_sub_mul_phiStar_pos_of_le hb₁ hm hdt).ne'

/-! ### 4. Asymptotic Consistency and Pole Analysis of `phiE` -/

/-- **Asymptotic consistency and global positivity domain of `phiE`**: for `b₁ > 0` and any
`m ∈ ℝ`, `φ_E(b₁, m, Δt) = Δt + O(Δt²)` as `Δt → 0⁺`; when `m ≤ b₁`, `1 - m φ*(Δt) > 0` on
`(0, ∞)` and `IsAsymptoticDenominator (phiE b₁ m)` holds. -/
theorem phiE_asymptotic {b₁ : ℝ} (hb₁ : 0 < b₁) (m : ℝ) :
    (fun dt : ℝ ↦ phiE b₁ m dt - dt) =O[𝓝[>] (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 2) ∧
      (m ≤ b₁ →
        (∀ dt > 0, 0 < 1 - m * phiStar b₁ dt) ∧ IsAsymptoticDenominator (phiE b₁ m)) := by
  have hphiStar := (isAsymptoticDenominator_phiStar hb₁).1
  have hbigO : (fun dt : ℝ ↦ phiE b₁ m dt - dt) =O[𝓝[>] (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 2) := by
    rw [show phiE b₁ m = renormDenominator (-m) (phiStar b₁) from
      funext fun dt ↦ by rw [phiE_def, renormDenominator_apply]; ring]
    exact (renormDenominator_asymptotic hphiStar (-m)).1
  refine ⟨hbigO, fun hm ↦ ?_⟩
  have hden_pos : ∀ dt > 0, 0 < 1 - m * phiStar b₁ dt :=
    fun dt hdt ↦ one_sub_mul_phiStar_pos_of_le hb₁ hm hdt
  refine ⟨hden_pos, isAsymptoticDenominator_iff.mpr
    ⟨isPositiveDenominator_iff.mpr fun dt hdt ↦ ?_, hbigO⟩⟩
  rw [phiE_def]
  exact div_pos (isPositiveDenominator_iff.mp (isAsymptoticDenominator_iff.mp hphiStar).1 dt hdt)
    (hden_pos dt hdt)

/-- **Sharp pole characterization of `phiE` when `b₁ < m`**: for `0 < b₁ < m`, `1 - m φ*(Δt) = 0`
holds iff `Δt = ln(m / (m - b₁)) / b₁ > 0`. -/
theorem phiE_pole_iff {b₁ m : ℝ} (hb₁ : 0 < b₁) (hm : b₁ < m) :
    0 < Real.log (m / (m - b₁)) / b₁ ∧
      ∀ dt : ℝ, 1 - m * phiStar b₁ dt = 0 ↔ dt = Real.log (m / (m - b₁)) / b₁ := by
  have hm_pos : 0 < m := hb₁.trans hm
  have hdiff_pos : 0 < m - b₁ := sub_pos.mpr hm
  have hquot_gt : 1 < m / (m - b₁) := (one_lt_div hdiff_pos).mpr (by linarith)
  refine ⟨div_pos (Real.log_pos hquot_gt) hb₁, fun dt ↦ ⟨fun hzero ↦ ?_, fun hdt_eq ↦ ?_⟩⟩
  · rw [phiStar_apply] at hzero
    have hmul : b₁ - m * (1 - Real.exp (-b₁ * dt)) = 0 := by
      have h := congrArg (fun x ↦ x * b₁) hzero
      simpa only [sub_mul, one_mul, zero_mul, mul_div_assoc', div_mul_cancel₀ _ hb₁.ne'] using h
    have hexp_eq : Real.exp (-b₁ * dt) = (m - b₁) / m := by
      rw [eq_div_iff hm_pos.ne']; linear_combination hmul
    have hlog := congrArg Real.log hexp_eq
    rw [Real.log_exp, (inv_div m (m - b₁)).symm, Real.log_inv] at hlog
    rw [eq_div_iff hb₁.ne']; linarith
  · rw [hdt_eq, phiStar_apply]
    have harg : -b₁ * (Real.log (m / (m - b₁)) / b₁) = Real.log ((m - b₁) / m) := by
      rw [neg_mul, mul_div_cancel₀ _ hb₁.ne', ← Real.log_inv, inv_div]
    rw [harg, Real.exp_log (div_pos hdiff_pos hm_pos)]
    have hb : b₁ ≠ 0 := hb₁.ne'
    have hm0 : m ≠ 0 := hm_pos.ne'
    field_simp; ring

/-- **Counterexample to the unnormalized pole formula `-ln(m - b₁) / b₁`**: on `y' = 1 - y`
(`Fin 1`), which is smooth and satisfies `(C1)` (`α = 1`), `(C2)`, and GCL (`a₁ = 1`, `b₁ = 1`),
taking `m = 3 > b₁` and `Δt₀ = ln(3/2) > 0` gives `Δt₀ ≠ -ln(m - b₁) / b₁` (`= -ln 2 < 0`) while
`1 - m φ*(Δt₀) = 0`. -/
theorem phiE_remark_pole_counterexample :
    let ones1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun y ↦ ones1 - y
    let b₁ : ℝ := 1
    let m : ℝ := 3
    let dt₀ : ℝ := Real.log (3 / 2)
    ContDiff ℝ (⊤ : ℕ∞) f ∧ SatisfiesConditionC1 f 1 ∧ SatisfiesConditionC2 f ∧
      SatisfiesGCL f 1 b₁ ∧ b₁ < m ∧ 0 < dt₀ ∧ -Real.log (m - b₁) / b₁ < 0 ∧
      dt₀ ≠ -Real.log (m - b₁) / b₁ ∧ 1 - m * phiStar b₁ dt₀ = 0 := by
  intro ones1 f b₁ m dt₀
  have hones_zero : ones1 0 = 1 := by simp [ones1]
  have hc1 : SatisfiesConditionC1 f 1 := by
    rw [satisfiesConditionC1_iff]; intro y _ i; rw [Fin.eq_zero i]
    simp only [f, PiLp.sub_apply, hones_zero]; linarith
  have heq_set : equilibriumSet f = {ones1} := by
    ext y; rw [mem_equilibriumSet_iff, mem_singleton_iff]; dsimp only [f]
    rw [sub_eq_zero, eq_comm]
  have hc2 : SatisfiesConditionC2 f := by
    rw [satisfiesConditionC2_iff, heq_set]
    refine ⟨finite_singleton ones1, fun y hy ↦ ?_⟩
    rw [mem_singleton_iff.mp hy]
    have hfderiv : HasFDerivAt f
        (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) ones1 := by
      have h0 := (hasFDerivAt_const (𝕜 := ℝ) ones1 ones1).sub (hasFDerivAt_id (𝕜 := ℝ) ones1)
      rw [zero_sub] at h0
      exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact ODE.isHyperbolicEquilibrium_of_hasFDerivAt (sub_self ones1) hfderiv
      ContinuousLinearMap.isSpectrallyHyperbolic_neg_id
  have hgcl : SatisfiesGCL f 1 b₁ := by
    rw [satisfiesGCL_iff]; refine ⟨one_pos, one_pos, fun y ↦ ?_⟩
    simp only [totalPop_apply, Fin.sum_univ_one, f, b₁, PiLp.sub_apply, hones_zero, one_mul]
  have hbm : b₁ < m := by norm_num [b₁, m]
  obtain ⟨hpole_pos, hpole_iff⟩ := phiE_pole_iff (show 0 < b₁ by norm_num [b₁]) hbm
  have hdt_eq : dt₀ = Real.log (m / (m - b₁)) / b₁ := by dsimp only [dt₀, m, b₁]; norm_num
  have hdt_pos : 0 < dt₀ := hdt_eq ▸ hpole_pos
  have hwrong_neg : -Real.log (m - b₁) / b₁ < 0 := by
    dsimp only [m, b₁]; rw [div_one, Left.neg_neg_iff]; exact Real.log_pos (by norm_num)
  exact ⟨contDiff_const.sub contDiff_id, hc1, hc2, hgcl, hbm, hdt_pos, hwrong_neg,
    ne_of_gt (hwrong_neg.trans hdt_pos), (hpole_iff dt₀).mpr hdt_eq⟩

/-! ### 5. Sub-Conservation Law Preservation -/

/-- **Sub-conservation law (SCL) preservation for the generalized NSFD scheme**: under
`SatisfiesSCL f S`, either `subPop S` is conserved along all `nsfdStep` iterates, or `subPop S`
converges monotonically to `a₁ / b₁` under `(IsPositiveDenominator φ ∧ m ≥ m_GCL)` or
`(φ = phiE b₁ m ∧ 1 - m φ*(Δt) ≠ 0)`. -/
theorem nsfd_preservesSCL
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {S : Finset (Fin n)}
    (hscl : SatisfiesSCL f S) :
    (∀ (m : ℝ) (phi : ℝ → ℝ) (dt : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ),
        subPop S ((nsfdStep f m phi dt)^[k] y₀) = subPop S y₀) ∨
      ∃ a₁ b₁ : ℝ, 0 < a₁ ∧ 0 < b₁ ∧
        ∀ (m : ℝ) (phi : ℝ → ℝ) {dt : ℝ}, 0 < dt →
          ((IsPositiveDenominator phi ∧ mGCL b₁ ≤ m) ∨
            (phi = phiE b₁ m ∧ 1 - m * phiStar b₁ dt ≠ 0)) →
          ∀ y₀ : EuclideanSpace ℝ (Fin n),
            Tendsto (fun k : ℕ ↦ subPop S ((nsfdStep f m phi dt)^[k] y₀)) atTop (𝓝 (a₁ / b₁)) ∧
              (Monotone (fun k : ℕ ↦ subPop S ((nsfdStep f m phi dt)^[k] y₀)) ∨
                Antitone (fun k : ℕ ↦ subPop S ((nsfdStep f m phi dt)^[k] y₀))) := by
  obtain ⟨_, hbranch⟩ := satisfiesSCL_iff.mp hscl
  rcases hbranch with hzero | ⟨a₁, b₁, ha₁, hb₁, hsum⟩
  · exact Or.inl (subPop_nsfdStep_const_of_zero hzero)
  · refine Or.inr ⟨a₁, b₁, ha₁, hb₁, fun m phi {dt} hdt hcond y₀ ↦ ?_⟩
    rw [funext (subPop_nsfdStep_iterate_eq_gclStep hsum m phi dt y₀)]
    rcases hcond with ⟨hphi, hm⟩ | ⟨rfl, hden⟩
    · obtain ⟨_, htendsto, _, hmono⟩ :=
        gclStep_tendsto_and_monotone a₁ hb₁ hphi hm hdt (subPop S y₀)
      exact ⟨htendsto, hmono⟩
    · exact phiE_gclStep_tendsto_and_monotone a₁ hb₁ hdt hden (subPop S y₀)

/-! ### 6. Nonstandard Euler Conservation Laws and Positivity Conflict -/

/-- Nonstandard Euler GCL step-size upper bound `φ_GCL := b₁⁻¹`. -/
noncomputable def phiGCL (b₁ : ℝ) : ℝ := b₁⁻¹

theorem phiGCL_def (b₁ : ℝ) : phiGCL b₁ = b₁⁻¹ := by rfl

@[simp]
theorem phiGCL_apply (b₁ : ℝ) : phiGCL b₁ = b₁⁻¹ := by rfl

/-- **Unconditional DCL preservation for the nonstandard Euler scheme**. -/
theorem nonstandardEuler_preservesDCL
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hdcl : SatisfiesDCL f) (phi : ℝ → ℝ) : PreservesDCL (nonstandardEulerStep f phi) := by
  rw [show nonstandardEulerStep f phi = nsfdStep f 0 phi from
    funext fun dt ↦ funext fun y ↦ (nsfdStep_zero f phi dt y).symm]
  exact nsfd_preservesDCL hdcl 0 phi

/-- **Exact GCL trajectory matching of `nonstandardEulerStep` with `phiStar`**. -/
theorem nonstandardEuler_phiStar_exact
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {a₁ b₁ : ℝ}
    (hgcl : SatisfiesGCL f a₁ b₁) (dt : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    totalPop ((nonstandardEulerStep f (phiStar b₁) dt)^[k] y₀) =
      a₁ / b₁ + (totalPop y₀ - a₁ / b₁) * Real.exp (-b₁ * (k * dt)) := by
  obtain ⟨_, hb₁, _⟩ := satisfiesGCL_iff.mp hgcl
  have heq : nonstandardEulerStep f (phiStar b₁) dt = nsfdStep f 0 (phiE b₁ 0) dt := by
    funext y
    rw [← nsfdStep_zero, show phiE b₁ 0 = phiStar b₁ from
      funext fun τ ↦ by rw [phiE_def, zero_mul, sub_zero, div_one]]
  rw [heq, totalPop_nsfdStep_of_satisfiesGCL hgcl 0 (phiE b₁ 0) dt y₀ k]
  exact gclStep_phiE_iterate a₁ hb₁ (by norm_num) (totalPop y₀) k

/-- **GCL preservation for the nonstandard Euler scheme**: under `SatisfiesGCL f a₁ b₁` and
`IsPositiveDenominator φ`, if either `∀ Δt > 0, φ(Δt) < φ_GCL := b₁⁻¹` or `φ = phiStar b₁`, then
`nonstandardEulerStep f φ` preserves the GCL. -/
theorem nonstandardEuler_preservesGCL
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {a₁ b₁ : ℝ} {phi : ℝ → ℝ}
    (hgcl : SatisfiesGCL f a₁ b₁) (hphi : IsPositiveDenominator phi)
    (hcond : (∀ dt > 0, phi dt < phiGCL b₁) ∨ phi = phiStar b₁) :
    PreservesGCL a₁ b₁ (nonstandardEulerStep f phi) := by
  obtain ⟨_, hb₁, _⟩ := satisfiesGCL_iff.mp hgcl
  have hlt : ∀ dt > 0, phi dt < b₁⁻¹ := by
    rcases hcond with hbound | rfl
    · exact fun dt hdt ↦ by simpa only [phiGCL_apply] using hbound dt hdt
    · exact (isAsymptoticDenominator_phiStar hb₁).2
  rw [preservesGCL_iff]
  intro dt hdt y₀
  have hp : 0 < phi dt := isPositiveDenominator_iff.mp hphi dt hdt
  have hbphi_lt : b₁ * phi dt < 1 := by
    simpa only [mul_inv_cancel₀ hb₁.ne'] using mul_lt_mul_of_pos_left (hlt dt hdt) hb₁
  rw [show nonstandardEulerStep f phi dt = nsfdStep f 0 phi dt from
      funext fun y ↦ (nsfdStep_zero f phi dt y).symm,
    funext (totalPop_nsfdStep_of_satisfiesGCL hgcl 0 phi dt y₀),
    show gclStep a₁ b₁ 0 phi dt = fun P ↦ P + phi dt * (a₁ - b₁ * P) from
      funext fun P ↦ by rw [gclStep_apply, zero_mul, add_zero, div_one]]
  obtain ⟨_, htendsto, _, hmono⟩ :=
    gclStep_contraction_tendsto_and_monotone a₁ hb₁ hp hbphi_lt (totalPop y₀)
  exact ⟨htendsto, hmono⟩

/-- **Conflict between exact GCL denominator `phiStar b₁` and positivity bound `phiP α`**:
for `0 < b₁ < α`, there exists `Δt > 0` violating `ENNReal.ofReal (phiStar b₁ Δt) < phiP α`. -/
theorem remark_phiStar_conflicts_phiP {b₁ α : ℝ} (hb₁ : 0 < b₁) (hbα : b₁ < α) :
    ∃ dt > 0, ¬ (ENNReal.ofReal (phiStar b₁ dt) < phiP α) := by
  have hα : 0 < α := hb₁.trans hbα
  obtain ⟨hdt_pos, hpole⟩ := phiE_pole_iff hb₁ hbα
  refine ⟨Real.log (α / (α - b₁)) / b₁, hdt_pos, ?_⟩
  rw [ofReal_lt_phiP_iff]; push Not
  refine ⟨hα, ?_⟩
  have hzero : 1 - α * phiStar b₁ (Real.log (α / (α - b₁)) / b₁) = 0 := (hpole _).mpr rfl
  have heq : phiStar b₁ (Real.log (α / (α - b₁)) / b₁) = α⁻¹ := by
    apply mul_left_cancel₀ hα.ne'
    rw [mul_inv_cancel₀ hα.ne']
    linarith
  exact heq.ge

/-- **Conflict between exact GCL denominator `phiStar b₁` and stability bound `phiS f`**:
when `SatisfiesConditionC2 f`, `C¹` regularity holds at equilibria, `(lasSpectrum f).Nonempty`,
and `0 < b₁ < mS f`, there exists `Δt > 0` violating `ENNReal.ofReal (phiStar b₁ Δt) < phiS f`. -/
theorem remark_phiStar_conflicts_phiS
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {b₁ : ℝ}
    (hc2 : SatisfiesConditionC2 f) (hf_c1 : ∀ y ∈ equilibriumSet f, ContDiffAt ℝ 1 f y)
    (hne : (lasSpectrum f).Nonempty) (hb₁ : 0 < b₁) (hbm : b₁ < mS f) :
    ∃ dt > 0, ¬ (ENNReal.ofReal (phiStar b₁ dt) < phiS f) := by
  have hmS_pos : 0 < mS f := hb₁.trans hbm
  obtain ⟨hdt_pos, hpole⟩ := phiE_pole_iff hb₁ hbm
  refine ⟨Real.log (mS f / (mS f - b₁)) / b₁, hdt_pos, ?_⟩
  rw [phiS_eq_ofReal_inv_mS hc2 hf_c1 hne]
  have hzero : 1 - mS f * phiStar b₁ (Real.log (mS f / (mS f - b₁)) / b₁) = 0 :=
    (hpole _).mpr rfl
  have heq : phiStar b₁ (Real.log (mS f / (mS f - b₁)) / b₁) = (mS f)⁻¹ := by
    apply mul_left_cancel₀ hmS_pos.ne'
    rw [mul_inv_cancel₀ hmS_pos.ne']
    linarith
  rw [heq]
  exact lt_irrefl _

/-- **Dynamic Consistency of the Generalized NSFD Scheme**: unified summary of positivity, LAS,
DCL, and GCL preservation for `nsfdStep f m φ`. -/
theorem nsfd_dynamic_consistency
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α a₁ b₁ m : ℝ) (phi : ℝ → ℝ) :
    (SatisfiesConditionC1 f α → IsPositiveDenominator phi → mP α ≤ m →
      PreservesPositivity (nsfdStep f m phi)) ∧
    (SatisfiesConditionC2 f → (∀ y ∈ equilibriumSet f, ContDiffAt ℝ 1 f y) →
      IsPositiveDenominator phi → mS f ≤ m →
      PreservesLAS f (nsfdStep f m phi)) ∧
    (SatisfiesDCL f → PreservesDCL (nsfdStep f m phi)) ∧
    (SatisfiesGCL f a₁ b₁ →
      (IsPositiveDenominator phi → mGCL b₁ ≤ m → PreservesGCL a₁ b₁ (nsfdStep f m phi)) ∧
      (∀ dt > 0, 1 - m * phiStar b₁ dt ≠ 0 →
        PreservesGCLAt a₁ b₁ (nsfdStep f m (phiE b₁ m)) dt)) :=
  ⟨fun hc1 hphi hm ↦ nsfd_preservesPositivity hc1 hphi hm,
   fun hc2 hf_c1 hphi hm ↦ nsfd_preservesLAS hc2 hf_c1 hphi hm,
   fun hdcl ↦ nsfd_preservesDCL hdcl m phi,
   fun hgcl ↦ ⟨fun hphi hm ↦ nsfd_preservesGCL_of_ge_mGCL hgcl hphi hm,
     fun _ hdt hden ↦ nsfd_preservesGCLAt_phiE hgcl hdt hden⟩⟩

/-- **Simultaneous Positivity, LAS on `Ω`, and GCL Preservation** (including with the standard
denominator `φ = id`): whenever `m ≥ max(max(m_P, m_S(Ω)), m_GCL)`. -/
theorem nsfd_simultaneous_dynamic_consistencyOn
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α a₁ b₁ m : ℝ} {phi : ℝ → ℝ}
    (hc1 : SatisfiesConditionC1 f α) (hc2 : SatisfiesConditionC2On f Ω)
    (hf_c1 : ∀ y ∈ equilibriumSetOn f Ω, ContDiffAt ℝ 1 f y)
    (hgcl : SatisfiesGCL f a₁ b₁) (hphi : IsPositiveDenominator phi)
    (hm : max (max (mP α) (mSOn f Ω)) (mGCL b₁) ≤ m) :
    PreservesPositivity (nsfdStep f m phi) ∧
      PreservesLASOn f Ω (nsfdStep f m phi) ∧
      PreservesGCL a₁ b₁ (nsfdStep f m phi) := by
  have hm12 : max (mP α) (mSOn f Ω) ≤ m := (le_max_left _ _).trans hm
  exact ⟨nsfd_preservesPositivity hc1 hphi ((le_max_left _ _).trans hm12),
    nsfd_preservesLASOn hc2 hf_c1 hphi ((le_max_right _ _).trans hm12),
    nsfd_preservesGCL_of_ge_mGCL hgcl hphi ((le_max_right _ _).trans hm)⟩

/-- **Independence of positivity, LAS, and conservation laws** (Remark following Theorem 3.10,
`Hoang-BookChapter_Finalform.tex`, line 703): explicit planar linear/affine witnesses on
`EuclideanSpace ℝ (Fin 2)` separate all three properties:
1. `f₁(x, y) = (-x, -2y)` satisfies `(C1)` (orthant invariance), `(C2)`, and LAS at `0`, yet fails
   both DCL and GCL;
2. `f₂(x, y) = (-x + y, x - y)` satisfies `(C1)` and DCL, yet has no LAS equilibrium (and fails
   `(C2)`);
3. `f₃(x, y) = (-x - y, -y)` satisfies `(C2)` and LAS at `0`, yet fails `(C1)` and orthant
   positive invariance;
4. `f₄(x, y) = (-1, 1)` satisfies DCL, yet fails `(C1)` and orthant positive invariance. -/
theorem positivity_las_conservation_independent :
    let f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![-(u 0), -2 * u 1]
    let f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![-(u 0) + u 1, u 0 - u 1]
    let f₃ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![-(u 0) - u 1, -(u 1)]
    let f₄ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![(-1 : ℝ), 1]
    (HasConditionC1 f₁ ∧ SatisfiesConditionC2 f₁ ∧ 0 ∈ stableEquilibriumSet f₁ ∧
        ¬ SatisfiesDCL f₁ ∧ ∀ a₁ b₁, ¬ SatisfiesGCL f₁ a₁ b₁) ∧
      (HasConditionC1 f₂ ∧ SatisfiesDCL f₂ ∧
        ¬ SatisfiesConditionC2 f₂ ∧ stableEquilibriumSet f₂ = ∅) ∧
      (SatisfiesConditionC2 f₃ ∧ 0 ∈ stableEquilibriumSet f₃ ∧
        ¬ HasConditionC1 f₃ ∧ ¬ ODE.IsPositivelyInvariant f₃ (ODE.nonnegOrthant (Fin 2))) ∧
      (SatisfiesDCL f₄ ∧
        ¬ HasConditionC1 f₄ ∧ ¬ ODE.IsPositivelyInvariant f₄ (ODE.nonnegOrthant (Fin 2))) := by
  intro f₁ f₂ f₃ f₄
  have hchar2 : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ),
      Polynomial.aeval z M.charpoly =
        (z - (M 0 0 : ℂ)) * (z - (M 1 1 : ℂ)) - (M 0 1 * M 1 0 : ℂ) := fun M z ↦ by
    have haeval : Polynomial.aeval z M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval z := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [haeval, Matrix.eval_charpoly, Matrix.det_fin_two]
    simp [Matrix.sub_apply, Matrix.scalar_apply]
  have hf1_c1 : HasConditionC1 f₁ :=
    hasConditionC1_iff.mpr ⟨2, satisfiesConditionC1_iff.mpr fun u hu i ↦ by
      fin_cases i
      · simp [f₁]; linarith [hu 0]
      · simp [f₁]⟩
  have hf1_eq : equilibriumSet f₁ = {0} := by
    ext u; rw [mem_equilibriumSet_iff, mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by ext i; fin_cases i <;> simp [f₁, h]⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [f₁] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := !![(-1 : ℝ), 0; 0, -2]
  have hf1_deriv : HasFDerivAt f₁ (Matrix.toEuclideanCLM (𝕜 := ℝ) M₁) 0 := by
    have hlin : f₁ = ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) M₁) := funext fun u ↦ by
      ext i; fin_cases i <;> simp [f₁, M₁, Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    rw [hlin]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M₁).hasFDerivAt
  have hf1_las : ODE.IsLocallyAsymptoticallyStable f₁ 0 :=
    continuousIndirectLyapunov_las (by ext i; fin_cases i <;> simp [f₁]) hf1_deriv fun z hz ↦ by
      rw [mem_eigenvalueSet_iff, hchar2 M₁ z] at hz
      have hfac : (z + 1) * (z + 2) = 0 := by simpa [M₁] using hz
      rcases mul_eq_zero.mp hfac with h1 | h2
      · rw [add_eq_zero_iff_eq_neg.mp h1]; norm_num
      · rw [add_eq_zero_iff_eq_neg.mp h2]; norm_num
  have hf1_c2 : SatisfiesConditionC2 f₁ := by
    rw [satisfiesConditionC2_iff, hf1_eq]
    refine ⟨finite_singleton 0, fun y hy ↦ ?_⟩
    rw [mem_singleton_iff.mp hy]
    exact ODE.isHyperbolicEquilibrium_of_hasFDerivAt_isHurwitzStable
      (by ext i; fin_cases i <;> simp [f₁]) hf1_deriv
      ((Matrix.isHurwitzStable_toEuclideanCLM_iff M₁).mpr (Matrix.isHurwitzStable_iff.mpr
        fun z hz ↦ by
          have hfac : (z + 1) * (z + 2) = 0 := by simpa [hchar2 M₁ z, M₁] using hz
          rcases mul_eq_zero.mp hfac with h1 | h2
          · rw [add_eq_zero_iff_eq_neg.mp h1]; norm_num
          · rw [add_eq_zero_iff_eq_neg.mp h2]; norm_num))
  have hf1_ndcl : ¬ SatisfiesDCL f₁ := fun h ↦ by
    have h0 := (satisfiesDCL_iff.mp h) (WithLp.toLp 2 ![1, 0])
    simp [totalPop_apply, Fin.sum_univ_two, f₁] at h0
  have hf1_ngcl : ∀ a₁ b₁, ¬ SatisfiesGCL f₁ a₁ b₁ := fun a₁ b₁ h ↦ by
    obtain ⟨ha₁, _, hsum⟩ := satisfiesGCL_iff.mp h
    have h0 := hsum 0
    simp [totalPop_apply, Fin.sum_univ_two, f₁] at h0
    linarith
  have hf2_c1 : HasConditionC1 f₂ :=
    hasConditionC1_iff.mpr ⟨1, satisfiesConditionC1_iff.mpr fun u hu i ↦ by
      fin_cases i <;> simp [f₂]
      · linarith [hu 1]
      · linarith [hu 0]⟩
  have hf2_dcl : SatisfiesDCL f₂ := satisfiesDCL_iff.mpr fun u ↦ by
    simp [totalPop_apply, Fin.sum_univ_two, f₂]
  have hf2_nc2 : ¬ SatisfiesConditionC2 f₂ := fun hc2 ↦ by
    have hsub : (fun c : ℝ ↦ (WithLp.toLp 2 ![c, c] : EuclideanSpace ℝ (Fin 2))) '' univ ⊆
        equilibriumSet f₂ := by
      rintro _ ⟨c, _, rfl⟩
      rw [mem_equilibriumSet_iff]
      ext i; fin_cases i <;> simp [f₂]
    have hfin := ((satisfiesConditionC2_iff.mp hc2).1.subset hsub).of_finite_image
      (fun a _ b _ hab ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
        simpa using this)
    exact Set.infinite_univ hfin
  have hf2_nstab : stableEquilibriumSet f₂ = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro ystar hy
    rcases mem_stableEquilibriumSet_iff.mp hy with ⟨hf0, _, r, hr, hattr⟩
    have hy_eq : ystar 0 = ystar 1 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hf0
      simp only [f₂, PiLp.zero_apply, Matrix.cons_val_zero] at h0
      linarith
    let δ : ℝ := r / 4
    have hδ : 0 < δ := by positivity
    let dvec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![δ, δ]
    let x₀ : EuclideanSpace ℝ (Fin 2) := ystar + dvec
    have hx0_norm : ‖x₀ - ystar‖ < r := by
      rw [show x₀ - ystar = dvec by simp [x₀], PiLp.norm_eq_of_L2]
      have hsq : ∑ i : Fin 2, ‖dvec i‖ ^ 2 < r ^ 2 := by
        simp only [Fin.sum_univ_two, dvec, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        dsimp [δ]; nlinarith [sq_pos_of_pos hr]
      rw [Real.sqrt_lt' hr]
      exact hsq
    have hconst : ODE.IsGlobalForwardODESol f₂ univ x₀ (fun _ ↦ x₀) := by
      refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
      have hfx : f₂ x₀ = 0 := by
        ext i; fin_cases i <;> simp [f₂, x₀, dvec, hy_eq]
      rw [hfx]
      exact (hasDerivAt_const t x₀).hasDerivWithinAt
    have hlim := hattr (fun _ ↦ x₀) hconst hx0_norm
    have hlim' : Tendsto (fun _ : ℝ ↦ x₀) atTop (𝓝 x₀) := tendsto_const_nhds
    have heq := tendsto_nhds_unique hlim hlim'
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp only [x₀, dvec, PiLp.add_apply, Matrix.cons_val_zero] at h0
    linarith
  have hf3_eq : equilibriumSet f₃ = {0} := by
    ext u; rw [mem_equilibriumSet_iff, mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by ext i; fin_cases i <;> simp [f₃, h]⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [f₃] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  let M₃ : Matrix (Fin 2) (Fin 2) ℝ := !![(-1 : ℝ), -1; 0, -1]
  have hf3_deriv : HasFDerivAt f₃ (Matrix.toEuclideanCLM (𝕜 := ℝ) M₃) 0 := by
    have hlin : f₃ = ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) M₃) := funext fun u ↦ by
      ext i; fin_cases i <;> simp [f₃, M₃, Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]; ring
    rw [hlin]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M₃).hasFDerivAt
  have hf3_hurw : ∀ z ∈ eigenvalueSet M₃, z.re < 0 := fun z hz ↦ by
    rw [mem_eigenvalueSet_iff, hchar2 M₃ z] at hz
    have hfac : (z + 1) * (z + 1) = 0 := by simpa [M₃] using hz
    rcases mul_eq_zero.mp hfac with h1 | h1 <;>
      · rw [add_eq_zero_iff_eq_neg.mp h1]; norm_num
  have hf3_las : ODE.IsLocallyAsymptoticallyStable f₃ 0 :=
    continuousIndirectLyapunov_las (by ext i; fin_cases i <;> simp [f₃]) hf3_deriv hf3_hurw
  have hf3_c2 : SatisfiesConditionC2 f₃ := by
    rw [satisfiesConditionC2_iff, hf3_eq]
    refine ⟨finite_singleton 0, fun y hy ↦ ?_⟩
    rw [mem_singleton_iff.mp hy]
    exact ODE.isHyperbolicEquilibrium_of_hasFDerivAt_isHurwitzStable
      (by ext i; fin_cases i <;> simp [f₃]) hf3_deriv
      ((Matrix.isHurwitzStable_toEuclideanCLM_iff M₃).mpr
        (Matrix.isHurwitzStable_iff.mpr fun z hz ↦ hf3_hurw z (mem_eigenvalueSet_iff.mpr hz)))
  have hf3_nc1 : ¬ HasConditionC1 f₃ := fun h ↦ by
    obtain ⟨α, hα⟩ := hasConditionC1_iff.mp h
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hy : y ∈ ODE.nonnegOrthant (Fin 2) := fun i ↦ by fin_cases i <;> norm_num [y]
    have h0 := (satisfiesConditionC1_iff.mp hα) y hy 0
    simp [f₃, y] at h0
    linarith
  have hf3_ninv : ¬ ODE.IsPositivelyInvariant f₃ (ODE.nonnegOrthant (Fin 2)) := fun hinv ↦ by
    let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      WithLp.toLp 2 ![-t * Real.exp (-t), Real.exp (-t)]
    have hx0 : x 0 ∈ ODE.nonnegOrthant (Fin 2) := fun i ↦ by fin_cases i <;> simp [x]
    have hx_sol : ODE.IsGlobalForwardODESol f₃ univ (x 0) x := by
      refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp.congr_deriv (by simp)
      have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
      have hfirst : HasDerivAt (fun s : ℝ ↦ -s * Real.exp (-s))
          (t * Real.exp (-t) - Real.exp (-t)) t :=
        (hneg.mul hexp).congr_deriv (by ring)
      have hpi : HasDerivAt (fun s : ℝ ↦ ![-s * Real.exp (-s), Real.exp (-s)])
          ![t * Real.exp (-t) - Real.exp (-t), -Real.exp (-t)] t := by
        rw [hasDerivAt_pi]
        intro i; fin_cases i
        · simpa using hfirst
        · simpa using hexp
      have hd := (e.symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp_hasDerivAt
        t hpi
      refine hd.hasDerivWithinAt.congr_deriv ?_
      ext i; fin_cases i <;> simp [x, f₃, e]
    have hx1 := hinv x hx_sol hx0 1 zero_le_one 0
    simp only [x, Matrix.cons_val_zero, neg_mul, one_mul] at hx1
    linarith [Real.exp_pos (-1 : ℝ)]
  have hf4_dcl : SatisfiesDCL f₄ := satisfiesDCL_iff.mpr fun _ ↦ by
    simp [totalPop_apply, Fin.sum_univ_two, f₄]
  have hf4_nc1 : ¬ HasConditionC1 f₄ := fun h ↦ by
    obtain ⟨α, hα⟩ := hasConditionC1_iff.mp h
    have h0 := (satisfiesConditionC1_iff.mp hα) 0 (ODE.zero_mem_nonnegOrthant (Fin 2)) 0
    simp [f₄] at h0
    linarith
  have hf4_ninv : ¬ ODE.IsPositivelyInvariant f₄ (ODE.nonnegOrthant (Fin 2)) := fun hinv ↦ by
    let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![-t, t]
    have hx0 : x 0 ∈ ODE.nonnegOrthant (Fin 2) := fun i ↦ by fin_cases i <;> simp [x]
    have hx_sol : ODE.IsGlobalForwardODESol f₄ univ (x 0) x := by
      refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
      have hpi : HasDerivAt (fun s : ℝ ↦ ![-s, s]) ![(-1 : ℝ), 1] t := by
        rw [hasDerivAt_pi]
        intro i; fin_cases i
        · simpa using (hasDerivAt_id' t).fun_neg
        · simpa using hasDerivAt_id' t
      have hd := (e.symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp_hasDerivAt
        t hpi
      refine hd.hasDerivWithinAt.congr_deriv ?_
      ext i; fin_cases i <;> simp [f₄, e]
    have hx1 := hinv x hx_sol hx0 1 zero_le_one 0
    simp only [x, Matrix.cons_val_zero] at hx1
    linarith
  exact ⟨⟨hf1_c1, hf1_c2, mem_stableEquilibriumSet_iff.mpr
      ⟨by ext i; fin_cases i <;> simp [f₁], hf1_las⟩, hf1_ndcl, hf1_ngcl⟩,
    ⟨hf2_c1, hf2_dcl, hf2_nc2, hf2_nstab⟩,
    ⟨hf3_c2, mem_stableEquilibriumSet_iff.mpr
      ⟨by ext i; fin_cases i <;> simp [f₃], hf3_las⟩, hf3_nc1, hf3_ninv⟩,
    ⟨hf4_dcl, hf4_nc1, hf4_ninv⟩⟩

end ConservationPreservation

end Papers.arxiv_2311_15641
