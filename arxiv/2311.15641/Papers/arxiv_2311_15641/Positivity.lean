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

public import Papers.arxiv_2311_15641.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Generalized NSFD Scheme, Denominator Renormalization, and Positivity Preservation

This module formalizes the nonstandard denominator functions, the implicit and explicit
generalized nonstandard finite difference (NSFD) schemes, denominator renormalization, local
first-order consistency, global first-order finite-horizon convergence, and positivity preservation
for both the generalized NSFD scheme and its `m = 0` nonstandard Euler specialization from
`arXiv:2311.15641v1` (`Hoang-BookChapter_Finalform.tex`, Subsections 2.4, 3.1, and 3.5) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_15641.IsPositiveDenominator`,
  `Papers.arxiv_2311_15641.IsAsymptoticDenominator`,
  `Papers.arxiv_2311_15641.expDenominator`,
  `Papers.arxiv_2311_15641.isAsymptoticDenominator_expDenominator`.
* `Papers.arxiv_2311_15641.PreservesPositivity`, `Papers.arxiv_2311_15641.IsNSFDStep`,
  `Papers.arxiv_2311_15641.nsfdStep`, `Papers.arxiv_2311_15641.isNSFDStep_iff_eq_nsfdStep`.
* `Papers.arxiv_2311_15641.mP`, `Papers.arxiv_2311_15641.nsfd_preservesPositivity`.
* `Papers.arxiv_2311_15641.renormDenominator`,
  `Papers.arxiv_2311_15641.nsfdStep_eq_euler_renormDenominator`,
  `Papers.arxiv_2311_15641.renormDenominator_asymptotic`,
  `Papers.arxiv_2311_15641.nsfdStep_consistent_first_order`,
  `Papers.arxiv_2311_15641.nsfdStep_convergent_order_one`.
* `Papers.arxiv_2311_15641.nonstandardEulerStep`, `Papers.arxiv_2311_15641.phiP`,
  `Papers.arxiv_2311_15641.nonstandardEuler_preservesPositivity`,
  `Papers.arxiv_2311_15641.nonstandardEulerStep_convergent_order_one`.

## Source correspondence

* `Hoang-BookChapter_Finalform.tex` (`arXiv:2311.15641v1`):
  - Subsection 2.4 (lines 279–300): `IsPositiveDenominator`, `IsAsymptoticDenominator`,
    `expDenominator`, `PreservesPositivity`.
  - `\label{eq:16}`, `\label{eq:18}` (lines 435–447): `IsNSFDStep`, `nsfdStep`,
    `nsfdStep_eq_quotient`, `isNSFDStep_iff_eq_nsfdStep`.
  - `\label{lemma4.1}`, `\label{eq:12}` (lines 456–473): `mP`, `nsfd_preservesPositivity`.
  - `\label{Remark3.4new}`, consistency/convergence remarks (lines 477–491, 770, 822):
    `renormDenominator`, `nsfdStep_eq_euler_renormDenominator`, `renormDenominator_asymptotic`,
    `nsfdStep_consistent_first_order`, `nsfdStep_convergent_order_one`,
    `nonstandardEulerStep_convergent_order_one`.
  - `\label{eq:16.1}`, `\label{eq:NE1}` (lines 714–737):
    `nonstandardEulerStep`, `nsfdStep_zero`, `phiP`, `ofReal_lt_phiP_iff`,
    `nonstandardEuler_preservesPositivity`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_15641

open Asymptotics Filter Set Topology
open scoped ENNReal

section NSFDScheme

variable {n : ℕ}

/-- A step-size function `φ : ℝ → ℝ` is a **positive denominator function** if `φ(Δt) > 0` for
every positive step size `Δt > 0`. -/
def IsPositiveDenominator (phi : ℝ → ℝ) : Prop :=
  ∀ dt > 0, 0 < phi dt

theorem isPositiveDenominator_def (phi : ℝ → ℝ) :
    IsPositiveDenominator phi = (∀ dt > 0, 0 < phi dt) := by rfl

@[simp, grind =]
theorem isPositiveDenominator_iff {phi : ℝ → ℝ} :
    IsPositiveDenominator phi ↔ ∀ dt > 0, 0 < phi dt := by exact Iff.rfl

/-- A function `φ : ℝ → ℝ` is a **nonstandard asymptotic denominator function** if `φ(Δt) > 0` for
all `Δt > 0` and `φ(Δt) = Δt + O(Δt²)` as `Δt → 0⁺`. -/
def IsAsymptoticDenominator (phi : ℝ → ℝ) : Prop :=
  IsPositiveDenominator phi ∧
    (fun dt : ℝ ↦ phi dt - dt) =O[𝓝[>] (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 2)

theorem isAsymptoticDenominator_def (phi : ℝ → ℝ) :
    IsAsymptoticDenominator phi = (IsPositiveDenominator phi ∧
      (fun dt : ℝ ↦ phi dt - dt) =O[𝓝[>] (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 2)) := by rfl

@[simp, grind =]
theorem isAsymptoticDenominator_iff {phi : ℝ → ℝ} :
    IsAsymptoticDenominator phi ↔ IsPositiveDenominator phi ∧
      (fun dt : ℝ ↦ phi dt - dt) =O[𝓝[>] (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 2) := by exact Iff.rfl

/-- The standard denominator `φ(Δt) = Δt` satisfies `IsAsymptoticDenominator`. -/
theorem isAsymptoticDenominator_id : IsAsymptoticDenominator id := by
  refine ⟨fun dt hdt ↦ hdt, ?_⟩
  simpa only [id_eq, sub_self] using (isBigO_zero (fun dt : ℝ ↦ dt ^ 2) (𝓝[>] (0 : ℝ)))

/-- Mickens exponential denominator function `φ(Δt) = (1 - exp(-τ Δt)) / τ`. -/
noncomputable def expDenominator (τ dt : ℝ) : ℝ :=
  (1 - Real.exp (-τ * dt)) / τ

theorem expDenominator_def (τ dt : ℝ) :
    expDenominator τ dt = (1 - Real.exp (-τ * dt)) / τ := by rfl

@[simp]
theorem expDenominator_apply (τ dt : ℝ) :
    expDenominator τ dt = (1 - Real.exp (-τ * dt)) / τ := by rfl

/-- For every `τ > 0`, `expDenominator τ` satisfies `0 < expDenominator τ Δt < τ⁻¹` on `(0, ∞)`
and `IsAsymptoticDenominator (expDenominator τ)`. -/
theorem isAsymptoticDenominator_expDenominator {τ : ℝ} (hτ : 0 < τ) :
    IsAsymptoticDenominator (expDenominator τ) ∧
      ∀ dt > 0, expDenominator τ dt < τ⁻¹ := by
  have hpos : IsPositiveDenominator (expDenominator τ) := fun dt hdt ↦ by
    have hexp : Real.exp (-τ * dt) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    exact div_pos (sub_pos.mpr hexp) hτ
  have hlt : ∀ dt > 0, expDenominator τ dt < τ⁻¹ := fun dt _ ↦ by
    rw [expDenominator_apply, inv_eq_one_div]
    exact div_lt_div_of_pos_right (by linarith [Real.exp_pos (-τ * dt)]) hτ
  refine ⟨⟨hpos, ?_⟩, hlt⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨τ, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hτ)] with dt hdt
  have hdt_pos : 0 < dt := hdt.1
  have hx_le1 : -τ * dt ≤ 1 := by nlinarith
  have hx_ge : -1 ≤ -τ * dt := by
    have hmul : τ * dt < τ * τ⁻¹ := mul_lt_mul_of_pos_left hdt.2 hτ
    rw [mul_inv_cancel₀ hτ.ne'] at hmul
    linarith
  have hquad :=
    Real.abs_exp_sub_one_sub_id_le (x := -τ * dt) (abs_le.mpr ⟨hx_ge, hx_le1⟩)
  have hrew : expDenominator τ dt - dt = -(Real.exp (-τ * dt) - 1 - (-τ * dt)) / τ := by
    apply mul_right_cancel₀ hτ.ne'
    rw [expDenominator_apply, sub_mul, div_mul_cancel₀ _ hτ.ne', div_mul_cancel₀ _ hτ.ne']
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hrew, abs_div, abs_neg, abs_of_pos hτ, abs_sq]
  calc |Real.exp (-τ * dt) - 1 - (-τ * dt)| / τ
      ≤ ((-τ * dt) ^ 2) / τ := div_le_div_of_nonneg_right hquad hτ.le
    _ = τ * dt ^ 2 := by rw [div_eq_iff hτ.ne']; ring

/-- A step-size-parameterized discrete scheme `scheme Δt : ℝⁿ → ℝⁿ` **preserves positivity** if
`ℝⁿ₊` is forward-invariant for all step sizes `Δt > 0`. -/
def PreservesPositivity
    (scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ dt > 0, ∀ y₀ ∈ ODE.nonnegOrthant (Fin n), ∀ k : ℕ,
    (scheme dt)^[k] y₀ ∈ ODE.nonnegOrthant (Fin n)

theorem preservesPositivity_def
    (scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    PreservesPositivity scheme = (∀ dt > 0, ∀ y₀ ∈ ODE.nonnegOrthant (Fin n), ∀ k : ℕ,
      (scheme dt)^[k] y₀ ∈ ODE.nonnegOrthant (Fin n)) := by rfl

@[simp, grind =]
theorem preservesPositivity_iff
    {scheme : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    PreservesPositivity scheme ↔ ∀ dt > 0, ∀ y₀ ∈ ODE.nonnegOrthant (Fin n), ∀ k : ℕ,
      (scheme dt)^[k] y₀ ∈ ODE.nonnegOrthant (Fin n) := by exact Iff.rfl

/-- **Implicit NSFD relation**: `(y_{k+1} - y_k) / φ(Δt) = f(y_k) + m y_k - m y_{k+1}`. -/
def IsNSFDStep (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (m : ℝ) (phi : ℝ → ℝ) (dt : ℝ) (yk yk1 : EuclideanSpace ℝ (Fin n)) : Prop :=
  (phi dt)⁻¹ • (yk1 - yk) = f yk + m • yk - m • yk1

theorem isNSFDStep_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (m : ℝ) (phi : ℝ → ℝ) (dt : ℝ) (yk yk1 : EuclideanSpace ℝ (Fin n)) :
    IsNSFDStep f m phi dt yk yk1 =
      ((phi dt)⁻¹ • (yk1 - yk) = f yk + m • yk - m • yk1) := by rfl

@[simp, grind =]
theorem isNSFDStep_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : ℝ} {phi : ℝ → ℝ} {dt : ℝ} {yk yk1 : EuclideanSpace ℝ (Fin n)} :
    IsNSFDStep f m phi dt yk yk1 ↔
      (phi dt)⁻¹ • (yk1 - yk) = f yk + m • yk - m • yk1 := by exact Iff.rfl

/-- **Explicit NSFD step map**: `y ↦ y + (φ(Δt) / (1 + m φ(Δt))) f(y)`. -/
noncomputable def nsfdStep (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (m : ℝ) (phi : ℝ → ℝ) (dt : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  y + (phi dt / (1 + m * phi dt)) • f y

theorem nsfdStep_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (m : ℝ) (phi : ℝ → ℝ) (dt : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    nsfdStep f m phi dt y = y + (phi dt / (1 + m * phi dt)) • f y := by rfl

@[simp]
theorem nsfdStep_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (m : ℝ) (phi : ℝ → ℝ) (dt : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    nsfdStep f m phi dt y = y + (phi dt / (1 + m * phi dt)) • f y := by rfl

theorem nsfdStep_apply_coord (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (m : ℝ) (phi : ℝ → ℝ) (dt : ℝ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    nsfdStep f m phi dt y i = y i + (phi dt / (1 + m * phi dt)) * f y i := by rfl

/-- Quotient form `(y_k + φ f(y_k) + φ m y_k) / (1 + m φ)` of `nsfdStep` when `1 + m φ(Δt) ≠ 0`. -/
theorem nsfdStep_eq_quotient {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : ℝ} {phi : ℝ → ℝ} {dt : ℝ} (hden : 1 + m * phi dt ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    nsfdStep f m phi dt y =
      (1 + m * phi dt)⁻¹ • (y + phi dt • f y + (phi dt * m) • y) := by
  ext i
  simp only [nsfdStep_apply_coord, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, inv_eq_one_div]
  apply mul_right_cancel₀ hden
  rw [one_div_mul_eq_div, add_mul, mul_right_comm (phi dt / _), div_mul_cancel₀ _ hden,
    div_mul_cancel₀ _ hden]
  ring

/-- Equivalence between the implicit NSFD step `IsNSFDStep` and the explicit map `nsfdStep` when
`φ(Δt) ≠ 0` and `1 + m φ(Δt) ≠ 0`. -/
theorem isNSFDStep_iff_eq_nsfdStep {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : ℝ} {phi : ℝ → ℝ} {dt : ℝ} (hphi : phi dt ≠ 0) (hden : 1 + m * phi dt ≠ 0)
    {yk yk1 : EuclideanSpace ℝ (Fin n)} :
    IsNSFDStep f m phi dt yk yk1 ↔ yk1 = nsfdStep f m phi dt yk := by
  rw [isNSFDStep_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) h
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul, inv_eq_one_div,
      one_div_mul_eq_div, nsfdStep_apply_coord] at hi ⊢
    have hi' : yk1 i - yk i = (f yk i + m * yk i - m * yk1 i) * phi dt :=
      (div_eq_iff hphi).mp hi
    apply mul_right_cancel₀ hden
    rw [add_mul, mul_right_comm (phi dt / _), div_mul_cancel₀ _ hden]
    linear_combination hi'
  · subst h
    ext i
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul, inv_eq_one_div,
      one_div_mul_eq_div, nsfdStep_apply_coord, add_sub_cancel_left]
    rw [div_eq_iff hphi, div_mul_eq_mul_div]
    have hq : phi dt * f yk i / (1 + m * phi dt) * (1 + m * phi dt) = phi dt * f yk i :=
      div_mul_cancel₀ _ hden
    linear_combination hq

/-- Positivity threshold parameter `m_P := max(α, 0)`. -/
def mP (α : ℝ) : ℝ := max α 0

theorem mP_def (α : ℝ) : mP α = max α 0 := by rfl

@[simp]
theorem mP_apply (α : ℝ) : mP α = max α 0 := by rfl

/-- **Positivity preservation of the NSFD scheme**: if `f` satisfies Condition `(C1)` with `α`,
`φ` is a positive denominator function, and `m ≥ m_P := max(α, 0)`, then `nsfdStep f m φ`
preserves `ℝⁿ₊` for all `Δt > 0`. -/
theorem nsfd_preservesPositivity {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α m : ℝ} {phi : ℝ → ℝ} (hc1 : SatisfiesConditionC1 f α) (hphi : IsPositiveDenominator phi)
    (hm : mP α ≤ m) :
    PreservesPositivity (nsfdStep f m phi) := by
  have hm_nonneg : 0 ≤ m := (le_max_right α 0).trans hm
  have hm_ge_α : α ≤ m := (le_max_left α 0).trans hm
  intro dt hdt y₀ hy₀ k
  have hp : 0 < phi dt := hphi dt hdt
  have hden : 0 < 1 + m * phi dt := by positivity
  induction k with
  | zero => exact hy₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set yk := (nsfdStep f m phi dt)^[k] y₀
    rw [nsfdStep_eq_quotient hden.ne']
    intro i
    have hyki : 0 ≤ yk i := ih i
    have hfk : 0 ≤ f yk i + m * yk i := by
      have hc := satisfiesConditionC1_iff.mp hc1 yk ih i
      nlinarith
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have hnum : 0 ≤ yk i + phi dt * f yk i + phi dt * m * yk i := by
      have : yk i + phi dt * f yk i + phi dt * m * yk i =
          yk i + phi dt * (f yk i + m * yk i) := by ring
      rw [this]; positivity
    exact mul_nonneg (inv_nonneg.mpr hden.le) hnum

/-- Renormalized denominator `Φ(Δt) = φ(Δt) / (1 + m φ(Δt))`. -/
noncomputable def renormDenominator (m : ℝ) (phi : ℝ → ℝ) (dt : ℝ) : ℝ :=
  phi dt / (1 + m * phi dt)

theorem renormDenominator_def (m : ℝ) (phi : ℝ → ℝ) (dt : ℝ) :
    renormDenominator m phi dt = phi dt / (1 + m * phi dt) := by rfl

@[simp]
theorem renormDenominator_apply (m : ℝ) (phi : ℝ → ℝ) (dt : ℝ) :
    renormDenominator m phi dt = phi dt / (1 + m * phi dt) := by rfl

/-- **Nonstandard Euler step map** (`m = 0` specialization): `y ↦ y + φ(Δt) f(y)`. -/
def nonstandardEulerStep (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (phi : ℝ → ℝ) (dt : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  y + phi dt • f y

theorem nonstandardEulerStep_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (phi : ℝ → ℝ) (dt : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    nonstandardEulerStep f phi dt y = y + phi dt • f y := by rfl

@[simp]
theorem nonstandardEulerStep_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (phi : ℝ → ℝ) (dt : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    nonstandardEulerStep f phi dt y = y + phi dt • f y := by rfl

theorem nsfdStep_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (phi : ℝ → ℝ) (dt : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    nsfdStep f 0 phi dt y = nonstandardEulerStep f phi dt y := by
  simp [nsfdStep, nonstandardEulerStep]

/-- Denominator renormalization identity: `nsfdStep f m φ Δt = nonstandardEulerStep f (Φ_m) Δt`. -/
theorem nsfdStep_eq_euler_renormDenominator
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (m : ℝ) (phi : ℝ → ℝ) (dt : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    nsfdStep f m phi dt y = nonstandardEulerStep f (renormDenominator m phi) dt y := by rfl

/-- If `φ` satisfies `IsAsymptoticDenominator`, then for every `m ∈ ℝ`,
`renormDenominator m φ Δt = Δt + O(Δt²)` as `Δt → 0⁺`, and when `0 ≤ m`,
`IsAsymptoticDenominator (renormDenominator m φ)` holds globally on `(0, ∞)`. -/
theorem renormDenominator_asymptotic {phi : ℝ → ℝ} (hphi : IsAsymptoticDenominator phi) (m : ℝ) :
    (fun dt : ℝ ↦ renormDenominator m phi dt - dt) =O[𝓝[>] (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 2) ∧
      (0 ≤ m → IsAsymptoticDenominator (renormDenominator m phi)) := by
  rcases hphi with ⟨hpos, hO⟩
  obtain ⟨C, hC_pos, hC⟩ := hO.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  have hsmall : ∀ᶠ dt in 𝓝[>] (0 : ℝ),
      0 < dt ∧ dt ≤ 1 ∧ ‖phi dt - dt‖ ≤ C * ‖dt ^ 2‖ ∧ (1 / 2 : ℝ) ≤ 1 + m * phi dt := by
    have hbound : 0 < min (1 : ℝ) (1 / (2 * (|m| * (1 + C) + 1))) := by positivity
    filter_upwards [hC, Ioo_mem_nhdsGT hbound] with dt hCdt hdt
    have hdt_pos : 0 < dt := hdt.1
    have hdt_le1 : dt ≤ 1 := hdt.2.le.trans (min_le_left _ _)
    have hdt_lt : dt < 1 / (2 * (|m| * (1 + C) + 1)) := hdt.2.trans_le (min_le_right _ _)
    have habs : |phi dt - dt| ≤ C * dt ^ 2 := by simpa [Real.norm_eq_abs, abs_sq] using hCdt
    have hphi_le : phi dt ≤ (1 + C) * dt := by
      have h1 : phi dt - dt ≤ C * dt ^ 2 := (abs_le.mp habs).2
      have h2 : C * dt ^ 2 ≤ C * dt := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hdt_pos.le hdt_le1) hC_pos.le
      linarith
    have hmphi : |m * phi dt| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (hpos dt hdt_pos)]
      have h1 : |m| * phi dt ≤ |m| * ((1 + C) * dt) :=
        mul_le_mul_of_nonneg_left hphi_le (abs_nonneg m)
      have hd : 0 < 2 * (|m| * (1 + C) + 1) := by positivity
      have h2 : dt * (2 * (|m| * (1 + C) + 1)) < 1 := (lt_div_iff₀ hd).mp hdt_lt
      nlinarith [abs_nonneg m]
    exact ⟨hdt_pos, hdt_le1, hCdt, by linarith [(abs_le.mp hmphi).1]⟩
  have hbigO : (fun dt : ℝ ↦ renormDenominator m phi dt - dt) =O[𝓝[>] (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * (C + |m| * (1 + C)), ?_⟩
    filter_upwards [hsmall] with dt ⟨hdt_pos, hdt_le1, hCdt, hden_ge⟩
    have hden_pos : 0 < 1 + m * phi dt := by linarith
    have habs_diff : |phi dt - dt| ≤ C * dt ^ 2 := by
      simpa [Real.norm_eq_abs, abs_sq] using hCdt
    have hphi_le : phi dt ≤ (1 + C) * dt := by
      have h1 : phi dt - dt ≤ C * dt ^ 2 := (abs_le.mp habs_diff).2
      have h2 : C * dt ^ 2 ≤ C * dt := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hdt_pos.le hdt_le1) hC_pos.le
      linarith
    have hrew : renormDenominator m phi dt - dt =
        (phi dt - dt - m * dt * phi dt) / (1 + m * phi dt) := by
      apply mul_right_cancel₀ hden_pos.ne'
      rw [renormDenominator_apply, sub_mul, div_mul_cancel₀ _ hden_pos.ne',
        div_mul_cancel₀ _ hden_pos.ne']
      ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hrew, abs_div, abs_of_pos hden_pos, abs_sq]
    have hnum : |phi dt - dt - m * dt * phi dt| ≤ (C + |m| * (1 + C)) * dt ^ 2 := by
      have htri : |phi dt - dt - m * dt * phi dt| ≤ |phi dt - dt| + |m * dt * phi dt| := by
        simpa [sub_eq_add_neg] using abs_add_le (phi dt - dt) (-(m * dt * phi dt))
      have hmul : |m * dt * phi dt| ≤ |m| * (1 + C) * dt ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos hdt_pos, abs_of_pos (hpos dt hdt_pos)]
        have : dt * phi dt ≤ dt * ((1 + C) * dt) :=
          mul_le_mul_of_nonneg_left hphi_le hdt_pos.le
        nlinarith [abs_nonneg m]
      linarith
    calc |phi dt - dt - m * dt * phi dt| / (1 + m * phi dt)
        ≤ ((C + |m| * (1 + C)) * dt ^ 2) / (1 / 2) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hden_ge
      _ = 2 * (C + |m| * (1 + C)) * dt ^ 2 := by ring
  refine ⟨hbigO, fun hm ↦ ⟨fun dt hdt ↦ ?_, hbigO⟩⟩
  have hp : 0 < phi dt := hpos dt hdt
  exact div_pos hp (by positivity)

/-- First-order consistency of `nsfdStep`: for any `φ` satisfying `IsAsymptoticDenominator`,
`m ∈ ℝ`, and `y ∈ ℝⁿ`, `(nsfdStep f m φ Δt y - y) / Δt → f(y)` as `Δt → 0⁺`. -/
theorem nsfdStep_consistent_first_order
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {phi : ℝ → ℝ}
    (hphi : IsAsymptoticDenominator phi) (m : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun dt : ℝ ↦ dt⁻¹ • (nsfdStep f m phi dt y - y)) (𝓝[>] (0 : ℝ)) (𝓝 (f y)) := by
  obtain ⟨hO, -⟩ := renormDenominator_asymptotic hphi m
  obtain ⟨C, hC_pos, hC⟩ := hO.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  have hscalar : Tendsto (fun dt : ℝ ↦ renormDenominator m phi dt / dt) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hC, Ioo_mem_nhdsGT (div_pos hε hC_pos)] with dt hCdt hdt
    have hdt_pos : 0 < dt := hdt.1
    have habs : |renormDenominator m phi dt - dt| ≤ C * dt ^ 2 := by
      simpa [Real.norm_eq_abs, abs_sq] using hCdt
    rw [Real.dist_eq, div_sub_one hdt_pos.ne', abs_div, abs_of_pos hdt_pos]
    calc |renormDenominator m phi dt - dt| / dt
        ≤ (C * dt ^ 2) / dt := div_le_div_of_nonneg_right habs hdt_pos.le
      _ = C * dt := by rw [div_eq_iff hdt_pos.ne']; ring
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hdt.2 hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  have hsmul : Tendsto (fun dt : ℝ ↦ (renormDenominator m phi dt / dt) • f y)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) • f y)) :=
    hscalar.smul_const (f y)
  rw [one_smul] at hsmul
  refine hsmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dt (_ : 0 < dt)
  simp only [nsfdStep_apply, add_sub_cancel_left, smul_smul, renormDenominator_apply,
    div_eq_inv_mul, mul_comm dt⁻¹]

/-- Extended-nonnegative-real positivity step-size bound `φ_P := ∞` (`α ≤ 0`) or `α⁻¹` (`α > 0`). -/
noncomputable def phiP (α : ℝ) : ℝ≥0∞ :=
  if α ≤ 0 then ⊤ else ENNReal.ofReal α⁻¹

theorem phiP_def (α : ℝ) : phiP α = if α ≤ 0 then ⊤ else ENNReal.ofReal α⁻¹ := by rfl

/-- Characterization of `ENNReal.ofReal x < phiP α`. -/
theorem ofReal_lt_phiP_iff {α x : ℝ} :
    ENNReal.ofReal x < phiP α ↔ (0 < α → x < α⁻¹) := by
  rw [phiP_def]
  split_ifs with hα
  · simp [ENNReal.ofReal_lt_top, not_lt_of_ge hα]
  · push Not at hα
    rw [ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hα)]
    exact ⟨fun h _ ↦ h, fun h ↦ h hα⟩

/-- **Positivity preservation of the nonstandard Euler scheme**: if `f` satisfies Condition `(C1)`
with `α`, `φ` is a positive denominator function, and `φ(Δt) < φ_P` for all `Δt > 0`, then
`nonstandardEulerStep f φ` preserves `ℝⁿ₊` for all `Δt > 0`. -/
theorem nonstandardEuler_preservesPositivity
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ} {phi : ℝ → ℝ}
    (hc1 : SatisfiesConditionC1 f α) (hphi : IsPositiveDenominator phi)
    (hbound : ∀ dt > 0, ENNReal.ofReal (phi dt) < phiP α) :
    PreservesPositivity (nonstandardEulerStep f phi) := by
  intro dt hdt y₀ hy₀ k
  have hp : 0 < phi dt := hphi dt hdt
  have hlt := ofReal_lt_phiP_iff.mp (hbound dt hdt)
  induction k with
  | zero => exact hy₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set yk := (nonstandardEulerStep f phi dt)^[k] y₀
    intro i
    simp only [nonstandardEulerStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hyki : 0 ≤ yk i := ih i
    have hc := satisfiesConditionC1_iff.mp hc1 yk ih i
    rcases le_or_gt α 0 with hα | hα
    · have hf_nonneg : 0 ≤ f yk i := by nlinarith
      nlinarith
    · have hp_lt : phi dt * α < α⁻¹ * α := mul_lt_mul_of_pos_right (hlt hα) hα
      rw [inv_mul_cancel₀ hα.ne'] at hp_lt
      nlinarith

/-- **First-order finite-horizon convergence of the generalized NSFD scheme**: if `U` is an open
set on which `f` is `C¹` (`ContDiffOn ℝ 1 f U`), `y` is a forward ODE solution of `y' = f(y)` on
`[0, T]` valued in `U` (`ODE.IsLocalForwardODESol f U y₀ T y`), and `φ` satisfies
`IsAsymptoticDenominator φ`, then for every `m ∈ ℝ` there exists `C ≥ 0` such that eventually as
`Δt → 0⁺`, for every step index `k : ℕ` with `k Δt ≤ T`,
`‖(nsfdStep f m φ Δt)^[k] y₀ - y(k Δt)‖ ≤ C Δt`. -/
theorem nsfdStep_convergent_order_one
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {y₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy : ODE.IsLocalForwardODESol f U y₀ T y)
    {phi : ℝ → ℝ} (hphi : IsAsymptoticDenominator phi) (m : ℝ) :
    ∃ C ≥ 0, ∀ᶠ dt in 𝓝[>] (0 : ℝ), ∀ k : ℕ, (k : ℝ) * dt ≤ T →
      ‖(nsfdStep f m phi dt)^[k] y₀ - y ((k : ℝ) * dt)‖ ≤ C * dt := by
  have hT : 0 ≤ T := hy.nonneg
  have hy0 : y 0 = y₀ := hy.apply_zero
  have hy_cont : ContinuousOn y (Icc 0 T) := hy.continuousOn
  rcases hy with ⟨_, _, hyU, hy_deriv⟩
  let K : Set (EuclideanSpace ℝ (Fin n)) := y '' Icc 0 T
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hy_cont
  have hKU : K ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hyU t ht
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hU hKU
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  let W : Set (EuclideanSpace ℝ (Fin n)) := Metric.cthickening r K
  have hW_compact : IsCompact W := hK.cthickening
  have hW_sub_U : W ⊆ U :=
    (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) K).trans hthick
  have hf_diff : ∀ x ∈ U, DifferentiableAt ℝ f x := fun x hx ↦
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  obtain ⟨L₀, hL₀⟩ :=
    (hW_compact.image_of_continuousOn
      ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hW_sub_U)).isBounded.subset_closedBall 0
  let L : ℝ := max L₀ 0
  have hL : 0 ≤ L := le_max_right L₀ 0
  have hL_bound : ∀ x ∈ W, ‖fderiv ℝ f x‖ ≤ L := fun x hx ↦ by
    have hx' := hL₀ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx'
    exact hx'.trans (le_max_left L₀ 0)
  obtain ⟨M₀, hM₀⟩ :=
    (hK.image_of_continuousOn (hf.continuousOn.mono hKU)).isBounded.subset_closedBall 0
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right M₀ 0
  have hM_bound : ∀ t ∈ Icc 0 T, ‖f (y t)‖ ≤ M := fun t ht ↦ by
    have ht' := hM₀ ⟨y t, ⟨t, ht, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at ht'
    exact ht'.trans (le_max_left M₀ 0)
  have hf_lip_ball : ∀ t ∈ Icc 0 T, ∀ z ∈ Metric.closedBall (y t) r,
      ‖f z - f (y t)‖ ≤ L * ‖z - y t‖ := fun t ht z hz ↦ by
    have hball_W : Metric.closedBall (y t) r ⊆ W :=
      Metric.closedBall_subset_cthickening (show y t ∈ K from ⟨t, ht, rfl⟩) r
    exact (convex_closedBall (y t) r).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ hf_diff x (hW_sub_U (hball_W hx)))
      (fun x hx ↦ hL_bound x (hball_W hx)) (Metric.mem_closedBall_self hr.le) hz
  obtain ⟨hO, -⟩ := renormDenominator_asymptotic hphi m
  obtain ⟨CΦ, hCΦ_pos, hCΦ⟩ := hO.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hCΦ
  let A : ℝ := 2 * L
  have hA : 0 ≤ A := by positivity
  let D : ℝ := (CΦ + L) * M
  have hD : 0 ≤ D := by positivity
  let C : ℝ := T * D * Real.exp (A * T)
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨C, hC_nonneg, ?_⟩
  let η : ℝ := min (min (1 / (CΦ + 1)) (r / (M + 1))) (r / (C + 1))
  have hη : 0 < η := by positivity
  filter_upwards [hCΦ, Ioo_mem_nhdsGT hη] with dt hCΦ_dt hdt_Ioo
  have hdt : 0 < dt := hdt_Ioo.1
  have hdt_lt_CΦ : dt < 1 / (CΦ + 1) :=
    hdt_Ioo.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hdt_lt_M : dt < r / (M + 1) :=
    hdt_Ioo.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hdt_lt_C : dt < r / (C + 1) := hdt_Ioo.2.trans_le (min_le_right _ _)
  have hCΦ_dt_le1 : CΦ * dt ≤ 1 := by
    have h1 : dt * (CΦ + 1) < 1 := (lt_div_iff₀ (by positivity)).mp hdt_lt_CΦ
    nlinarith
  have hMdt_le : M * dt ≤ r := by
    have h1 : dt * (M + 1) < r := (lt_div_iff₀ (by positivity)).mp hdt_lt_M
    nlinarith
  have hCdt_le : C * dt ≤ r := by
    have h1 : dt * (C + 1) < r := (lt_div_iff₀ (by positivity)).mp hdt_lt_C
    nlinarith
  set Φ := renormDenominator m phi dt
  have hΦ_diff : |Φ - dt| ≤ CΦ * dt ^ 2 := by
    simpa [Φ, Real.norm_eq_abs, abs_sq] using hCΦ_dt
  have hΦ_nonneg : 0 ≤ Φ := by
    have h1 : dt - Φ ≤ CΦ * dt ^ 2 := by linarith [(abs_le.mp hΦ_diff).1]
    have h2 : CΦ * dt ^ 2 ≤ dt := by nlinarith
    linarith
  have hΦ_le : Φ ≤ 2 * dt := by
    have h1 : Φ - dt ≤ CΦ * dt ^ 2 := (abs_le.mp hΦ_diff).2
    have h2 : CΦ * dt ^ 2 ≤ dt := by nlinarith
    linarith
  have hB_le_C : ∀ k : ℕ, (k : ℝ) * dt ≤ T →
      (k : ℝ) * D * Real.exp (A * (k : ℝ) * dt) * dt ^ 2 ≤ C * dt := fun k hk ↦ by
    have hexp : Real.exp (A * (k : ℝ) * dt) ≤ Real.exp (A * T) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hprod : ((k : ℝ) * dt) * Real.exp (A * (k : ℝ) * dt) ≤ T * Real.exp (A * T) :=
      mul_le_mul hk hexp (Real.exp_nonneg _) hT
    calc (k : ℝ) * D * Real.exp (A * (k : ℝ) * dt) * dt ^ 2
        = D * (((k : ℝ) * dt) * Real.exp (A * (k : ℝ) * dt)) * dt := by ring
      _ ≤ D * (T * Real.exp (A * T)) * dt :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hD) hdt.le
      _ = C * dt := by dsimp [C]; ring
  suffices hind : ∀ k : ℕ, (k : ℝ) * dt ≤ T →
      ‖(nsfdStep f m phi dt)^[k] y₀ - y ((k : ℝ) * dt)‖ ≤
        (k : ℝ) * D * Real.exp (A * (k : ℝ) * dt) * dt ^ 2 by
    exact fun k hk ↦ (hind k hk).trans (hB_le_C k hk)
  intro k
  induction k with
  | zero =>
    intro _
    simp [hy0]
  | succ k ih =>
    intro hk1
    have hk : (k : ℝ) * dt ≤ T := by
      push_cast at hk1
      linarith
    have hek_B : ‖(nsfdStep f m phi dt)^[k] y₀ - y ((k : ℝ) * dt)‖ ≤
        (k : ℝ) * D * Real.exp (A * (k : ℝ) * dt) * dt ^ 2 := ih hk
    have hek_r : ‖(nsfdStep f m phi dt)^[k] y₀ - y ((k : ℝ) * dt)‖ ≤ r :=
      hek_B.trans ((hB_le_C k hk).trans hCdt_le)
    set tk : ℝ := (k : ℝ) * dt
    set tk1 : ℝ := ((k + 1 : ℕ) : ℝ) * dt
    have htk_eq : tk1 = tk + dt := by dsimp [tk, tk1]; push_cast; ring
    have htk_nonneg : 0 ≤ tk := by positivity
    have htk_Icc : tk ∈ Icc 0 T := ⟨htk_nonneg, hk⟩
    have hsub_Icc : Icc tk tk1 ⊆ Icc 0 T :=
      Icc_subset_Icc htk_nonneg hk1
    have hy_lip_step : ∀ s ∈ Icc tk tk1, ‖y s - y tk‖ ≤ M * dt := fun s hs ↦ by
      have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (f := y)
        (f' := fun τ ↦ f (y τ)) (C := M) (a := tk) (b := tk1)
        (fun τ hτ ↦ (hy_deriv τ (hsub_Icc hτ)).mono hsub_Icc)
        (fun τ hτ ↦ hM_bound τ (hsub_Icc (Ico_subset_Icc_self hτ))) s hs
      have hlen : s - tk ≤ dt := by linarith [hs.2, htk_eq]
      exact hseg.trans (mul_le_mul_of_nonneg_left hlen hM)
    let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ y s - (s - tk) • f (y tk)
    have hg_bound : ∀ s ∈ Ico tk tk1, ‖f (y s) - f (y tk)‖ ≤ L * M * dt := fun s hs ↦ by
      have hs_Icc : s ∈ Icc tk tk1 := Ico_subset_Icc_self hs
      have hys_ball : y s ∈ Metric.closedBall (y tk) r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (hy_lip_step s hs_Icc).trans hMdt_le
      calc ‖f (y s) - f (y tk)‖
          ≤ L * ‖y s - y tk‖ := hf_lip_ball tk htk_Icc (y s) hys_ball
        _ ≤ L * (M * dt) := mul_le_mul_of_nonneg_left (hy_lip_step s hs_Icc) hL
        _ = L * M * dt := by ring
    have hrem : ‖y tk1 - y tk - dt • f (y tk)‖ ≤ L * M * dt ^ 2 := by
      have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
        (f' := fun s ↦ f (y s) - f (y tk)) (C := L * M * dt) (a := tk) (b := tk1)
        (fun s hs ↦ by
          have hy_s := (hy_deriv s (hsub_Icc hs)).mono hsub_Icc
          have hlin_s :=
            ((((hasDerivAt_id s).sub_const tk).smul_const (f (y tk))).congr_deriv
              (one_smul ℝ (f (y tk)))).hasDerivWithinAt (s := Icc tk tk1)
          exact hy_s.sub hlin_s)
        hg_bound tk1 ⟨by linarith [htk_eq], le_rfl⟩
      have hgsub : g tk1 - g tk = y tk1 - y tk - dt • f (y tk) := by
        dsimp [g]
        rw [sub_self, zero_smul, sub_zero, show tk1 - tk = dt by linarith [htk_eq]]
        abel
      rw [hgsub, show tk1 - tk = dt by linarith [htk_eq]] at hseg
      exact hseg.trans_eq (by ring)
    set yk := (nsfdStep f m phi dt)^[k] y₀
    have hyk_ball : yk ∈ Metric.closedBall (y tk) r := by
      rwa [Metric.mem_closedBall, dist_eq_norm]
    have hf_yk : ‖f yk - f (y tk)‖ ≤ L * ‖yk - y tk‖ :=
      hf_lip_ball tk htk_Icc yk hyk_ball
    rw [Function.iterate_succ_apply']
    change ‖nsfdStep f m phi dt yk - y tk1‖ ≤ _
    have hdecomp : nsfdStep f m phi dt yk - y tk1 =
        ((yk - y tk) + Φ • (f yk - f (y tk))) +
          ((Φ - dt) • f (y tk) - (y tk1 - y tk - dt • f (y tk))) := by
      rw [nsfdStep_apply, ← renormDenominator_def]
      change (yk + Φ • f yk) - y tk1 = _
      rw [smul_sub, sub_smul]
      abel
    have h1 : ‖Φ • (f yk - f (y tk))‖ ≤ A * dt * ‖yk - y tk‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hΦ_nonneg]
      calc Φ * ‖f yk - f (y tk)‖
          ≤ (2 * dt) * (L * ‖yk - y tk‖) :=
            mul_le_mul hΦ_le hf_yk (norm_nonneg _) (by positivity)
        _ = A * dt * ‖yk - y tk‖ := by dsimp [A]; ring
    have h2 : ‖(Φ - dt) • f (y tk)‖ ≤ CΦ * M * dt ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |Φ - dt| * ‖f (y tk)‖
          ≤ (CΦ * dt ^ 2) * M :=
            mul_le_mul hΦ_diff (hM_bound tk htk_Icc) (norm_nonneg _) (by positivity)
        _ = CΦ * M * dt ^ 2 := by ring
    have hstep : ‖nsfdStep f m phi dt yk - y tk1‖ ≤
        (1 + A * dt) * ‖yk - y tk‖ + D * dt ^ 2 := by
      rw [hdecomp]
      calc ‖((yk - y tk) + Φ • (f yk - f (y tk))) +
              ((Φ - dt) • f (y tk) - (y tk1 - y tk - dt • f (y tk)))‖
          ≤ ‖(yk - y tk) + Φ • (f yk - f (y tk))‖ +
              ‖(Φ - dt) • f (y tk) - (y tk1 - y tk - dt • f (y tk))‖ := norm_add_le _ _
        _ ≤ (‖yk - y tk‖ + ‖Φ • (f yk - f (y tk))‖) +
              (‖(Φ - dt) • f (y tk)‖ + ‖y tk1 - y tk - dt • f (y tk)‖) :=
            add_le_add (norm_add_le _ _) (norm_sub_le _ _)
        _ ≤ (‖yk - y tk‖ + A * dt * ‖yk - y tk‖) + (CΦ * M * dt ^ 2 + L * M * dt ^ 2) :=
            add_le_add (add_le_add le_rfl h1) (add_le_add h2 hrem)
        _ = (1 + A * dt) * ‖yk - y tk‖ + D * dt ^ 2 := by dsimp [D]; ring
    have hexp_step : 1 + A * dt ≤ Real.exp (A * dt) := by
      linarith [Real.add_one_le_exp (A * dt)]
    have hexp_one : 1 ≤ Real.exp (A * ((k + 1 : ℕ) : ℝ) * dt) :=
      Real.one_le_exp (by positivity)
    have hexp_mul : Real.exp (A * dt) * Real.exp (A * (k : ℝ) * dt) =
        Real.exp (A * ((k + 1 : ℕ) : ℝ) * dt) := by
      rw [← Real.exp_add]
      congr 1
      push_cast; ring
    calc ‖nsfdStep f m phi dt yk - y tk1‖
        ≤ (1 + A * dt) * ‖yk - y tk‖ + D * dt ^ 2 := hstep
      _ ≤ Real.exp (A * dt) * ((k : ℝ) * D * Real.exp (A * (k : ℝ) * dt) * dt ^ 2) +
            1 * (D * dt ^ 2) := by
          refine add_le_add (mul_le_mul hexp_step hek_B (norm_nonneg _) (Real.exp_nonneg _)) ?_
          rw [one_mul]
      _ ≤ Real.exp (A * dt) * ((k : ℝ) * D * Real.exp (A * (k : ℝ) * dt) * dt ^ 2) +
            Real.exp (A * ((k + 1 : ℕ) : ℝ) * dt) * (D * dt ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hexp_one (by positivity))
      _ = (k : ℝ) * D * (Real.exp (A * dt) * Real.exp (A * (k : ℝ) * dt)) * dt ^ 2 +
            D * Real.exp (A * ((k + 1 : ℕ) : ℝ) * dt) * dt ^ 2 := by ring
      _ = ((k + 1 : ℕ) : ℝ) * D * Real.exp (A * ((k + 1 : ℕ) : ℝ) * dt) * dt ^ 2 := by
          rw [hexp_mul]; push_cast; ring

/-- **First-order finite-horizon convergence of the nonstandard Euler scheme**: `m = 0`
specialization of `nsfdStep_convergent_order_one`. -/
theorem nonstandardEulerStep_convergent_order_one
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {y₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy : ODE.IsLocalForwardODESol f U y₀ T y)
    {phi : ℝ → ℝ} (hphi : IsAsymptoticDenominator phi) :
    ∃ C ≥ 0, ∀ᶠ dt in 𝓝[>] (0 : ℝ), ∀ k : ℕ, (k : ℝ) * dt ≤ T →
      ‖(nonstandardEulerStep f phi dt)^[k] y₀ - y ((k : ℝ) * dt)‖ ≤ C * dt := by
  have heq : ∀ dt, nonstandardEulerStep f phi dt = nsfdStep f 0 phi dt := fun dt ↦
    funext fun z ↦ (nsfdStep_zero f phi dt z).symm
  simp_rw [heq]
  exact nsfdStep_convergent_order_one hU hf hy hphi 0

end NSFDScheme

end Papers.arxiv_2311_15641
