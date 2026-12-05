module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "Nonstandard finite
   difference methods preserving general quadratic Lyapunov functions", arXiv:2312.01471v1,
   https://arxiv.org/abs/2312.01471. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01471.Defs
public import PaperLib.Analysis.ODE.BarbashinKrasovskii

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Positivity Preservation for Quadratic-Lyapunov NSFD Schemes

This module formalizes Section 4 of `arXiv:2312.01471v1`
(`HoangMT_NSFD_LyapunovFunctions.tex`), establishing positivity
preservation of the nonstandard finite difference (NSFD) discretization on the nonnegative orthant
$\mathbb{R}_+^n = \{y \in \mathbb{R}^n \mid \forall i,\, y_i \ge 0\}$ under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2312.01471».IsInwardOnNonnegOrthant`: inward-pointing boundary condition
  $y \in \mathbb{R}_+^n \land y_i = 0 \implies f_i(y) \ge 0$, together with equivalence to the
  explicit coordinatewise zero-substitution form (`isInwardOnNonnegOrthant_iff_coordZero`).
- `Papers.«arxiv-2312.01471».isPositivelyInvariant_nonnegOrthant_iff`,
  `Papers.«arxiv-2312.01471».isPositivelyInvariant_nonnegOrthant_implies_coordZero`,
  `Papers.«arxiv-2312.01471».coord_pos_of_inward_of_neg`: necessary and sufficient boundary
  characterization of positive invariance of $\mathbb{R}_+^n$ (with inward boundary implication
  `isPositivelyInvariant_nonnegOrthant_implies_inward`) and the strict positivity
  consequence $f_i(y) < 0 \implies y_i > 0$.
- `Papers.«arxiv-2312.01471».rhs_add_mul_tau_nonneg_of_tauStar_le`,
  `Papers.«arxiv-2312.01471».nsfdStep_coord_nonneg_iff`,
  `Papers.«arxiv-2312.01471».nsfdStep_coord_nonneg_of_tauStar_le`: coordinatewise positivity
  criterion $f_i(y) + y_i \tau(y) \ge 0$ when $\tau(y) \ge \tau_i^*(y)$.
- `Papers.«arxiv-2312.01471».nsfdStep_mem_nonnegOrthant_of_tauStar_le`,
  `Papers.«arxiv-2312.01471».nsfdTrajectory_mem_nonnegOrthant_of_tauStar_le`,
  `Papers.«arxiv-2312.01471».nsfdTrajectory_mem_nonnegOrthant_of_isPositivelyInvariant`,
  `Papers.«arxiv-2312.01471».nsfdTrajectory_mem_nonnegOrthant_of_isPositivelyInvariant_coupled`,
  `Papers.«arxiv-2312.01471».mem_nonnegOrthant_of_isNsfdImplicitStep_of_tauStar_le`: one-step,
  trajectory, and implicit-step orthant invariance theorems (Theorem 4.1 / `MainTheorem2`).
- `Papers.«arxiv-2312.01471».exists_pos_step_nsfdStep_coord_neg_of_lt_tauStar`,
  `Papers.«arxiv-2312.01471».twoCompartmentMarkovField_positivity_and_sharpness`: necessity and
  sharpness witnesses showing that violating $\tau(y) \ge \tau_i^*(y)$ breaks positivity at
  sufficiently large step sizes.

## Source correspondence

- `\eqref{eq:17}`–`\eqref{eq:18}` (L531–540): nonnegative orthant $\mathbb{R}_+^n$ and inward
  boundary condition (`IsInwardOnNonnegOrthant`, `isPositivelyInvariant_nonnegOrthant_iff`,
  `isPositivelyInvariant_nonnegOrthant_implies_coordZero`, `coord_pos_of_inward_of_neg`).
- Theorem 4.1 (`\label{MainTheorem2}`, `\eqref{eq:19}`–`\eqref{eq:20}`, L542–577): coordinatewise
  positivity criterion (`rhs_add_mul_tau_nonneg_of_tauStar_le`,
  `nsfdStep_coord_nonneg_of_tauStar_le`), general orthant invariance
  (`nsfdStep_mem_nonnegOrthant_of_tauStar_le`, `nsfdTrajectory_mem_nonnegOrthant_of_tauStar_le`),
  and coupled `MainTheorem2` statement (`nsfdTrajectory_mem_nonnegOrthant_of_isPositivelyInvariant`,
  `nsfdTrajectory_mem_nonnegOrthant_of_isPositivelyInvariant_coupled`).
-/

public section

namespace Papers.arxiv_2312_01471

/-! ### Orthant invariance characterization -/

/-- A vector field $f : \mathbb{R}^n \to \mathbb{R}^n$ satisfies the inward-pointing boundary
condition on the nonnegative orthant $\mathbb{R}_+^n$ if $y \in \mathbb{R}_+^n$ and $y_i = 0$
imply $f_i(y) \ge 0$. -/
def IsInwardOnNonnegOrthant {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, y i = 0 → 0 ≤ f y i

/-- Definitional unfolding of `IsInwardOnNonnegOrthant`. -/
theorem isInwardOnNonnegOrthant_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsInwardOnNonnegOrthant f =
      (∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, y i = 0 → 0 ≤ f y i) := by
  rfl

/-- Characterization of `IsInwardOnNonnegOrthant`. -/
@[simp, grind =]
theorem isInwardOnNonnegOrthant_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsInwardOnNonnegOrthant f ↔
      ∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, y i = 0 → 0 ≤ f y i := by
  rfl

/-- Equivalence between `IsInwardOnNonnegOrthant` and the explicit coordinate-zero boundary form
$f_i(y_1, \dots, y_{i-1}, 0, y_{i+1}, \dots, y_n) \ge 0$ for all $y \in \mathbb{R}_+^n$. -/
theorem isInwardOnNonnegOrthant_iff_coordZero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsInwardOnNonnegOrthant f ↔
      ∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n,
        0 ≤ f (WithLp.toLp 2 (Function.update (fun j ↦ y j) i 0)) i := by
  rw [isInwardOnNonnegOrthant_iff]
  constructor
  · intro h y hy i
    let y0 : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (Function.update (fun j ↦ y j) i 0)
    have hy0_mem : y0 ∈ ODE.nonnegOrthant (Fin n) := by
      rw [ODE.mem_nonnegOrthant_iff]
      intro j
      change 0 ≤ Function.update (fun k ↦ y k) i 0 j
      by_cases hj : j = i
      · subst hj
        simp
      · rw [Function.update_of_ne hj]
        exact ODE.mem_nonnegOrthant_iff.mp hy j
    have hy0_i : y0 i = 0 := by
      change Function.update (fun k ↦ y k) i 0 i = 0
      simp
    exact h y0 hy0_mem i hy0_i
  · intro h y hy i hyi
    have heq : WithLp.toLp 2 (Function.update (fun j ↦ y j) i 0) = y := by
      ext j
      change Function.update (fun k ↦ y k) i 0 j = y j
      by_cases hj : j = i
      · subst hj
        simp [hyi]
      · rw [Function.update_of_ne hj]
    simpa only [heq] using h y hy i

/-- Necessary and sufficient condition for $\mathbb{R}_+^n$ to be positively invariant for a
locally Lipschitz autonomous ODE system admitting global forward solutions from $\mathbb{R}_+^n$.
-/
theorem isPositivelyInvariant_nonnegOrthant_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LocallyLipschitzOn Set.univ f)
    (hex : ∀ y₀ ∈ ODE.nonnegOrthant (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f Set.univ y₀ x) :
    ODE.IsPositivelyInvariant f (ODE.nonnegOrthant (Fin n)) ↔
      ∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, y i = 0 → 0 ≤ f y i :=
  ODE.isPositivelyInvariant_nonnegOrthant_iff_of_exists_global hf hex

/-- Equivalent formulation of `isPositivelyInvariant_nonnegOrthant_iff` via
`IsInwardOnNonnegOrthant`. -/
theorem isPositivelyInvariant_nonnegOrthant_iff_isInward {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LocallyLipschitzOn Set.univ f)
    (hex : ∀ y₀ ∈ ODE.nonnegOrthant (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f Set.univ y₀ x) :
    ODE.IsPositivelyInvariant f (ODE.nonnegOrthant (Fin n)) ↔ IsInwardOnNonnegOrthant f :=
  (isPositivelyInvariant_nonnegOrthant_iff hf hex).trans isInwardOnNonnegOrthant_iff.symm

/-- Necessary and sufficient condition for positive invariance of $\mathbb{R}_+^n$ in the explicit
`Function.update` coordinate-zero form. -/
theorem isPositivelyInvariant_nonnegOrthant_iff_coordZero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LocallyLipschitzOn Set.univ f)
    (hex : ∀ y₀ ∈ ODE.nonnegOrthant (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f Set.univ y₀ x) :
    ODE.IsPositivelyInvariant f (ODE.nonnegOrthant (Fin n)) ↔
      ∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n,
        0 ≤ f (WithLp.toLp 2 (Function.update (fun j ↦ y j) i 0)) i :=
  (isPositivelyInvariant_nonnegOrthant_iff_isInward hf hex).trans
    isInwardOnNonnegOrthant_iff_coordZero

/-- Necessary inward boundary condition for positive invariance of $\mathbb{R}_+^n$ without
Lipschitz regularity, assuming global forward ODE existence from $\mathbb{R}_+^n$. -/
theorem isPositivelyInvariant_nonnegOrthant_implies_inward {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hex : ∀ y₀ ∈ ODE.nonnegOrthant (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f Set.univ y₀ x)
    (hinv : ODE.IsPositivelyInvariant f (ODE.nonnegOrthant (Fin n))) :
    ∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, y i = 0 → 0 ≤ f y i :=
  ODE.isPositivelyInvariant_nonnegOrthant_implies_inward hex hinv

/-- Necessary coordinate-zero boundary inequality for positive invariance of $\mathbb{R}_+^n$
without Lipschitz regularity, expressed via `Function.update`. -/
theorem isPositivelyInvariant_nonnegOrthant_implies_coordZero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hex : ∀ y₀ ∈ ODE.nonnegOrthant (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f Set.univ y₀ x)
    (hinv : ODE.IsPositivelyInvariant f (ODE.nonnegOrthant (Fin n))) :
    ∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n,
      0 ≤ f (WithLp.toLp 2 (Function.update (fun j ↦ y j) i 0)) i :=
  isInwardOnNonnegOrthant_iff_coordZero.mp
    (isInwardOnNonnegOrthant_iff.mpr
      (isPositivelyInvariant_nonnegOrthant_implies_inward hex hinv))

/-- Under the inward boundary condition on $\mathbb{R}_+^n$, if $y \in \mathbb{R}_+^n$ satisfies
$f_i(y) < 0$, then necessarily $y_i > 0$. -/
theorem coord_pos_of_inward_of_neg {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ODE.nonnegOrthant (Fin n))
    (hinward : ∀ z ∈ ODE.nonnegOrthant (Fin n), ∀ j : Fin n, z j = 0 → 0 ≤ f z j)
    {i : Fin n} (hneg : f y i < 0) :
    0 < y i := by
  refine lt_of_le_of_ne (ODE.mem_nonnegOrthant_iff.mp hy i) ?_
  intro hzero
  exact hneg.not_ge (hinward y hy i hzero.symm)

/-- Under positive invariance of $\mathbb{R}_+^n$ (with global forward existence), if
$y \in \mathbb{R}_+^n$ satisfies $f_i(y) < 0$, then necessarily $y_i > 0$. -/
theorem coord_pos_of_isPositivelyInvariant_of_neg {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hex : ∀ y₀ ∈ ODE.nonnegOrthant (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f Set.univ y₀ x)
    (hinv : ODE.IsPositivelyInvariant f (ODE.nonnegOrthant (Fin n)))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ODE.nonnegOrthant (Fin n))
    {i : Fin n} (hneg : f y i < 0) :
    0 < y i :=
  coord_pos_of_inward_of_neg hy (isPositivelyInvariant_nonnegOrthant_implies_inward hex hinv) hneg

/-! ### Coordinatewise positivity criterion -/

/-- The positivity inequality $f_i(y) + y_i \tau(y) \ge 0$ holds whenever $y \in \mathbb{R}_+^n$,
$f$ is inward on $\mathbb{R}_+^n$, and $\tau_i^*(y) \le \tau(y)$. -/
theorem rhs_add_mul_tau_nonneg_of_tauStar_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hy : y ∈ ODE.nonnegOrthant (Fin n))
    (hinward : ∀ z ∈ ODE.nonnegOrthant (Fin n), ∀ j : Fin n, z j = 0 → 0 ≤ f z j)
    (hτ : tauStar f y i ≤ τ y) :
    0 ≤ f y i + y i * τ y := by
  have hτ_nonneg : 0 ≤ τ y := (tauStar_nonneg_of_mem_nonnegOrthant f hy i).trans hτ
  have hyi_nonneg : 0 ≤ y i := ODE.mem_nonnegOrthant_iff.mp hy i
  by_cases hf : 0 ≤ f y i
  · exact add_nonneg hf (mul_nonneg hyi_nonneg hτ_nonneg)
  · have hf_neg : f y i < 0 := lt_of_not_ge hf
    have hyi_pos : 0 < y i := coord_pos_of_inward_of_neg hy hinward hf_neg
    have hdiv : -f y i / y i ≤ τ y := (tauStar_of_neg hf_neg) ▸ hτ
    have hmul : -f y i ≤ τ y * y i := (div_le_iff₀ hyi_pos).mp hdiv
    linarith

/-- Equivalence for coordinatewise nonnegativity of an NSFD step when $\phi(\Delta t) > 0$ and
$\tau(y) \ge 0$. -/
theorem nsfdStep_coord_nonneg_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (φ : ℝ → ℝ)
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) {Δt : ℝ} {y : EuclideanSpace ℝ (Fin n)} (i : Fin n)
    (hφ : 0 < φ Δt) (hτ : 0 ≤ τ y) :
    0 ≤ nsfdStep f φ τ Δt y i ↔ 0 ≤ y i + φ Δt * (f y i + y i * τ y) := by
  have hden : 0 < 1 + φ Δt * τ y := one_add_mul_tau_pos hφ hτ
  rw [nsfdStep_apply_eq_div f φ τ Δt y hden.ne' i, le_div_iff₀ hden, zero_mul]

/-- Coordinatewise positivity of the NSFD update `nsfdStep` whenever $y \in \mathbb{R}_+^n$,
$f$ is inward on $\mathbb{R}_+^n$, $\phi(\Delta t) > 0$, and $\tau_i^*(y) \le \tau(y)$. -/
theorem nsfdStep_coord_nonneg_of_tauStar_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ} {y : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hy : y ∈ ODE.nonnegOrthant (Fin n))
    (hinward : ∀ z ∈ ODE.nonnegOrthant (Fin n), ∀ j : Fin n, z j = 0 → 0 ≤ f z j)
    (hφ : 0 < φ Δt) (hτ : tauStar f y i ≤ τ y) :
    0 ≤ nsfdStep f φ τ Δt y i := by
  have hτ_nonneg : 0 ≤ τ y := (tauStar_nonneg_of_mem_nonnegOrthant f hy i).trans hτ
  rw [nsfdStep_coord_nonneg_iff f φ τ i hφ hτ_nonneg]
  exact add_nonneg (ODE.mem_nonnegOrthant_iff.mp hy i)
    (mul_nonneg hφ.le (rhs_add_mul_tau_nonneg_of_tauStar_le hy hinward hτ))

/-! ### Orthant invariance of explicit and implicit NSFD schemes (Theorem 4.1) -/

/-- One-step orthant invariance of `nsfdStep` from a single state $y \in \mathbb{R}_+^n$ under the
coordinatewise threshold $\tau_i^*(y) \le \tau(y)$ (valid for all dimensions $n \in \mathbb{N}$).
-/
theorem nsfdStep_mem_nonnegOrthant_of_tauStar_le_at {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hinward : ∀ z ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, z i = 0 → 0 ≤ f z i)
    (hτ : ∀ i : Fin n, tauStar f y i ≤ τ y) (hφ : 0 < φ Δt)
    (hy : y ∈ ODE.nonnegOrthant (Fin n)) :
    nsfdStep f φ τ Δt y ∈ ODE.nonnegOrthant (Fin n) := by
  rw [ODE.mem_nonnegOrthant_iff]
  exact fun i ↦ nsfdStep_coord_nonneg_of_tauStar_le hy hinward hφ (hτ i)

/-- One-step orthant invariance of `nsfdStep` when $\tau_i^*(y) \le \tau(y)$ for all
$y \in \mathbb{R}_+^n$ and $i \in \mathrm{Fin}\,n$ (without `[NeZero n]`). -/
theorem nsfdStep_mem_nonnegOrthant_of_tauStar_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hinward : ∀ z ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, z i = 0 → 0 ≤ f z i)
    (hτ : ∀ z ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, tauStar f z i ≤ τ z)
    (hφ : 0 < φ Δt) (hy : y ∈ ODE.nonnegOrthant (Fin n)) :
    nsfdStep f φ τ Δt y ∈ ODE.nonnegOrthant (Fin n) :=
  nsfdStep_mem_nonnegOrthant_of_tauStar_le_at hinward (hτ y hy) hφ hy

/-- The one-step map `nsfdStep f φ τ Δt` maps `ODE.nonnegOrthant (Fin n)` into itself under
`IsInwardOnNonnegOrthant` and `tauStar f y i ≤ τ y`. -/
theorem mapsTo_nsfdStep_nonnegOrthant_of_tauStar_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ}
    (hinward : ∀ z ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, z i = 0 → 0 ≤ f z i)
    (hτ : ∀ z ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, tauStar f z i ≤ τ z)
    (hφ : 0 < φ Δt) :
    Set.MapsTo (nsfdStep f φ τ Δt) (ODE.nonnegOrthant (Fin n)) (ODE.nonnegOrthant (Fin n)) :=
  fun _ hy ↦ nsfdStep_mem_nonnegOrthant_of_tauStar_le hinward hτ hφ hy

/-- Positivity preservation along the entire discrete NSFD trajectory when $f$ is inward on
$\mathbb{R}_+^n$ and $\tau_i^*(y) \le \tau(y)$ on $\mathbb{R}_+^n$ (without `[NeZero n]`). -/
theorem nsfdTrajectory_mem_nonnegOrthant_of_tauStar_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ} {y₀ : EuclideanSpace ℝ (Fin n)}
    (hinward : ∀ z ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, z i = 0 → 0 ≤ f z i)
    (hτ : ∀ z ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, tauStar f z i ≤ τ z)
    (hφ : 0 < φ Δt) (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin n)) (k : ℕ) :
    nsfdTrajectory f φ τ Δt y₀ k ∈ ODE.nonnegOrthant (Fin n) := by
  induction k with
  | zero =>
      rw [nsfdTrajectory_zero]
      exact hy₀
  | succ k ih =>
      rw [nsfdTrajectory_succ]
      exact nsfdStep_mem_nonnegOrthant_of_tauStar_le hinward hτ hφ ih

/-- Positivity preservation along `nsfdTrajectory` for an admissible NSFD denominator
$\phi$ and arbitrary step size $\Delta t > 0$ (without `[NeZero n]`). -/
theorem nsfdTrajectory_mem_nonnegOrthant_of_tauStar_le_of_isNsfdDenominator {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ} {y₀ : EuclideanSpace ℝ (Fin n)}
    (hinward : ∀ z ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, z i = 0 → 0 ≤ f z i)
    (hτ : ∀ z ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, tauStar f z i ≤ τ z)
    (hφ : NumericalAnalysis.IsNsfdDenominator φ) (hΔt : 0 < Δt)
    (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin n)) (k : ℕ) :
    nsfdTrajectory f φ τ Δt y₀ k ∈ ODE.nonnegOrthant (Fin n) :=
  nsfdTrajectory_mem_nonnegOrthant_of_tauStar_le hinward hτ (hφ.pos hΔt) hy₀ k

/-- Under positive invariance of $\mathbb{R}_+^n$ and $\max_i \tau_i^*(y) \le \tau(y)$, the
one-step NSFD map preserves `ODE.nonnegOrthant (Fin n)`. -/
theorem mapsTo_nsfdStep_nonnegOrthant_of_isPositivelyInvariant {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ}
    (hex : ∀ y₀ ∈ ODE.nonnegOrthant (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f Set.univ y₀ x)
    (hinv : ODE.IsPositivelyInvariant f (ODE.nonnegOrthant (Fin n)))
    (hτ : ∀ y ∈ ODE.nonnegOrthant (Fin n), tauStarMax f y ≤ τ y)
    (hφ : 0 < φ Δt) :
    Set.MapsTo (nsfdStep f φ τ Δt) (ODE.nonnegOrthant (Fin n)) (ODE.nonnegOrthant (Fin n)) :=
  mapsTo_nsfdStep_nonnegOrthant_of_tauStar_le
    (isPositivelyInvariant_nonnegOrthant_implies_inward hex hinv)
    (fun y hy i ↦ (tauStar_le_tauStarMax f y i).trans (hτ y hy)) hφ

/-- **Theorem 4.1 (`MainTheorem2`, direct `tauStarMax` form)**: if $\mathbb{R}_+^n$ is positively
invariant for $\dot{y} = f(y)$ and $\tau(y) \ge \max_i \tau_i^*(y)$ on $\mathbb{R}_+^n$, then
every discrete NSFD trajectory starting in $\mathbb{R}_+^n$ remains in $\mathbb{R}_+^n$ for all
$k \in \mathbb{N}$ and all $\phi(\Delta t) > 0$. -/
theorem nsfdTrajectory_mem_nonnegOrthant_of_isPositivelyInvariant {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ} {y₀ : EuclideanSpace ℝ (Fin n)}
    (hex : ∀ y₀ ∈ ODE.nonnegOrthant (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f Set.univ y₀ x)
    (hinv : ODE.IsPositivelyInvariant f (ODE.nonnegOrthant (Fin n)))
    (hτ : ∀ y ∈ ODE.nonnegOrthant (Fin n), tauStarMax f y ≤ τ y)
    (hφ : 0 < φ Δt) (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin n)) :
    ∀ k : ℕ, nsfdTrajectory f φ τ Δt y₀ k ∈ ODE.nonnegOrthant (Fin n) :=
  nsfdTrajectory_mem_nonnegOrthant_of_tauStar_le
    (isPositivelyInvariant_nonnegOrthant_implies_inward hex hinv)
    (fun y hy i ↦ (tauStar_le_tauStarMax f y i).trans (hτ y hy)) hφ hy₀

/-- **Theorem 4.1 (`MainTheorem2`, intermediate bound $\tau_P$ form)**: if $\mathbb{R}_+^n$ is
positively invariant and $\max_i \tau_i^*(y) \le \tau_P(y) \le \tau(y)$ on $\mathbb{R}_+^n$, then
the NSFD trajectory preserves $\mathbb{R}_+^n$ for all $\phi(\Delta t) > 0$. -/
theorem nsfdTrajectory_mem_nonnegOrthant_of_isPositivelyInvariant_tauP {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τP τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ} {y₀ : EuclideanSpace ℝ (Fin n)}
    (hex : ∀ y₀ ∈ ODE.nonnegOrthant (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f Set.univ y₀ x)
    (hinv : ODE.IsPositivelyInvariant f (ODE.nonnegOrthant (Fin n)))
    (hτP : ∀ y ∈ ODE.nonnegOrthant (Fin n), tauStarMax f y ≤ τP y)
    (hτ : ∀ y ∈ ODE.nonnegOrthant (Fin n), τP y ≤ τ y)
    (hφ : 0 < φ Δt) (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin n)) :
    ∀ k : ℕ, nsfdTrajectory f φ τ Δt y₀ k ∈ ODE.nonnegOrthant (Fin n) :=
  nsfdTrajectory_mem_nonnegOrthant_of_isPositivelyInvariant hex hinv
    (fun y hy ↦ (hτP y hy).trans (hτ y hy)) hφ hy₀

/-- **Theorem 4.1 (`MainTheorem2`, coupled coordinate-weight form)**: given coordinate upper bounds
$\tau_i^*(y) \le \tau_i(y)$, a uniform upper bound $\max_i \tau_i(y) \le \tau_P(y)$, and
$\tau_P(y) \le \tau(y)$ on $\mathbb{R}_+^n$, the NSFD trajectory preserves $\mathbb{R}_+^n$ for
all $\phi(\Delta t) > 0$. -/
theorem nsfdTrajectory_mem_nonnegOrthant_of_isPositivelyInvariant_coupled {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τᵢ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {τP τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ} {y₀ : EuclideanSpace ℝ (Fin n)}
    (hex : ∀ y₀ ∈ ODE.nonnegOrthant (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f Set.univ y₀ x)
    (hinv : ODE.IsPositivelyInvariant f (ODE.nonnegOrthant (Fin n)))
    (hτᵢ : ∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, tauStar f y i ≤ τᵢ i y)
    (hτP : ∀ y ∈ ODE.nonnegOrthant (Fin n),
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ τᵢ i y) ≤ τP y)
    (hτ : ∀ y ∈ ODE.nonnegOrthant (Fin n), τP y ≤ τ y)
    (hφ : 0 < φ Δt) (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin n)) :
    ∀ k : ℕ, nsfdTrajectory f φ τ Δt y₀ k ∈ ODE.nonnegOrthant (Fin n) := by
  refine nsfdTrajectory_mem_nonnegOrthant_of_tauStar_le
    (isPositivelyInvariant_nonnegOrthant_implies_inward hex hinv) ?_ hφ hy₀
  intro y hy i
  have hle_sup : τᵢ i y ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ τᵢ j y) :=
    Finset.le_sup' (fun j ↦ τᵢ j y) (Finset.mem_univ i)
  exact ((hτᵢ y hy i).trans hle_sup).trans ((hτP y hy).trans (hτ y hy))

/-- **Theorem 4.1 (`MainTheorem2`, admissible NSFD denominator form)**: under positive invariance
of $\mathbb{R}_+^n$ and $\tau(y) \ge \max_i \tau_i^*(y)$ on $\mathbb{R}_+^n$, every admissible
NSFD denominator $\phi$ yields a positivity-preserving trajectory for all step sizes $\Delta t > 0$.
-/
theorem nsfdTrajectory_mem_nonnegOrthant_of_isPositivelyInvariant_of_isNsfdDenominator
    {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ} {y₀ : EuclideanSpace ℝ (Fin n)}
    (hex : ∀ y₀ ∈ ODE.nonnegOrthant (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f Set.univ y₀ x)
    (hinv : ODE.IsPositivelyInvariant f (ODE.nonnegOrthant (Fin n)))
    (hτ : ∀ y ∈ ODE.nonnegOrthant (Fin n), tauStarMax f y ≤ τ y)
    (hφ : NumericalAnalysis.IsNsfdDenominator φ) (hΔt : 0 < Δt)
    (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin n)) :
    ∀ k : ℕ, nsfdTrajectory f φ τ Δt y₀ k ∈ ODE.nonnegOrthant (Fin n) :=
  nsfdTrajectory_mem_nonnegOrthant_of_isPositivelyInvariant hex hinv hτ (hφ.pos hΔt) hy₀

/-- Implicit-step positivity preservation: any solution $y_{\mathrm{next}}$ of the implicit NSFD
difference equation `IsNsfdImplicitStep` from $y \in \mathbb{R}_+^n$ lies in $\mathbb{R}_+^n$
when $f$ is inward on $\mathbb{R}_+^n$, $\phi(\Delta t) > 0$, and $\tau_i^*(y) \le \tau(y)$. -/
theorem mem_nonnegOrthant_of_isNsfdImplicitStep_of_tauStar_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ} {y yNext : EuclideanSpace ℝ (Fin n)}
    (hinward : ∀ z ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, z i = 0 → 0 ≤ f z i)
    (hτ : ∀ i : Fin n, tauStar f y i ≤ τ y) (hφ : 0 < φ Δt)
    (hy : y ∈ ODE.nonnegOrthant (Fin n))
    (hstep : IsNsfdImplicitStep f φ τ Δt y yNext) :
    yNext ∈ ODE.nonnegOrthant (Fin n) := by
  rw [ODE.mem_nonnegOrthant_iff]
  intro i
  have hτ_nonneg : 0 ≤ τ y := (tauStar_nonneg_of_mem_nonnegOrthant f hy i).trans (hτ i)
  rw [(isNsfdImplicitStep_iff_eq_nsfdStep_of_pos hφ hτ_nonneg).mp hstep]
  exact nsfdStep_coord_nonneg_of_tauStar_le hy hinward hφ (hτ i)

/-- Implicit-step positivity preservation under positive invariance of $\mathbb{R}_+^n$ and
$\max_i \tau_i^*(y) \le \tau(y)$. -/
theorem mem_nonnegOrthant_of_isNsfdImplicitStep_of_isPositivelyInvariant {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ} {y yNext : EuclideanSpace ℝ (Fin n)}
    (hex : ∀ y₀ ∈ ODE.nonnegOrthant (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f Set.univ y₀ x)
    (hinv : ODE.IsPositivelyInvariant f (ODE.nonnegOrthant (Fin n)))
    (hτ : ∀ y ∈ ODE.nonnegOrthant (Fin n), tauStarMax f y ≤ τ y)
    (hφ : 0 < φ Δt) (hy : y ∈ ODE.nonnegOrthant (Fin n))
    (hstep : IsNsfdImplicitStep f φ τ Δt y yNext) :
    yNext ∈ ODE.nonnegOrthant (Fin n) :=
  mem_nonnegOrthant_of_isNsfdImplicitStep_of_tauStar_le
    (isPositivelyInvariant_nonnegOrthant_implies_inward hex hinv)
    (fun i ↦ (tauStar_le_tauStarMax f y i).trans (hτ y hy)) hφ hy hstep

/-! ### Sharpness and non-vacuity witnesses -/

/-- Exact step-size threshold showing sharpness of $\tau_i^*(y) \le \tau(y)$: if $y_i \ge 0$,
$\tau(y) \ge 0$, $f_i(y) < 0$, and $\tau(y) < \tau_i^*(y)$, then $f_i(y) + y_i \tau(y) < 0$ and
every step size $\Delta t > y_i / -(f_i(y) + y_i \tau(y))$ produces a strictly negative $i$-th
coordinate for `nsfdStep f id τ Δt y`. -/
theorem nsfdStep_coord_neg_of_lt_tauStar_of_gt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)} {i : Fin n} {Δt : ℝ}
    (hyi : 0 ≤ y i) (hτ_nonneg : 0 ≤ τ y) (hf_neg : f y i < 0)
    (hτ_lt : τ y < tauStar f y i)
    (hΔt : y i / -(f y i + y i * τ y) < Δt) :
    nsfdStep f id τ Δt y i < 0 := by
  have hyi_pos : 0 < y i := by
    refine lt_of_le_of_ne hyi ?_
    intro hzero
    have hstar : tauStar f y i = 0 := by
      rw [tauStar_of_neg hf_neg, ← hzero, div_zero]
    linarith
  have htau_eq : tauStar f y i = -f y i / y i := tauStar_of_neg hf_neg
  have hmul : τ y * y i < -f y i := (lt_div_iff₀ hyi_pos).mp (htau_eq ▸ hτ_lt)
  have hneg_c : 0 < -(f y i + y i * τ y) := by linarith
  have hΔt_pos : 0 < Δt := lt_of_le_of_lt (div_nonneg hyi hneg_c.le) hΔt
  have hden : 0 < 1 + id Δt * τ y := one_add_mul_tau_pos hΔt_pos hτ_nonneg
  have hnum_lt : y i < Δt * -(f y i + y i * τ y) := (div_lt_iff₀ hneg_c).mp hΔt
  have hnum_neg : y i + id Δt * (f y i + y i * τ y) < 0 := by
    change y i + Δt * (f y i + y i * τ y) < 0
    linarith
  rw [nsfdStep_apply_eq_div f id τ Δt y hden.ne' i]
  exact div_neg_of_neg_of_pos hnum_neg hden

/-- Necessity of the critical positivity threshold $\tau_i^*(y)$: whenever $y_i \ge 0$,
$\tau(y) \ge 0$, $f_i(y) < 0$, and $\tau(y) < \tau_i^*(y)$, there exists a positive step size
$\Delta t > 0$ such that `nsfdStep f id τ Δt y i < 0`. -/
theorem exists_pos_step_nsfdStep_coord_neg_of_lt_tauStar {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hyi : 0 ≤ y i) (hτ_nonneg : 0 ≤ τ y) (hf_neg : f y i < 0)
    (hτ_lt : τ y < tauStar f y i) :
    ∃ Δt > 0, nsfdStep f id τ Δt y i < 0 := by
  have hyi_pos : 0 < y i := by
    refine lt_of_le_of_ne hyi ?_
    intro hzero
    have hstar : tauStar f y i = 0 := by
      rw [tauStar_of_neg hf_neg, ← hzero, div_zero]
    linarith
  have hmul : τ y * y i < -f y i := (lt_div_iff₀ hyi_pos).mp ((tauStar_of_neg hf_neg) ▸ hτ_lt)
  have hneg_c : 0 < -(f y i + y i * τ y) := by linarith
  let Δt : ℝ := (y i + 1) / -(f y i + y i * τ y)
  have hΔt_pos : 0 < Δt := div_pos (by linarith) hneg_c
  have hΔt_gt : y i / -(f y i + y i * τ y) < Δt := div_lt_div_of_pos_right (by linarith) hneg_c
  exact ⟨Δt, hΔt_pos, nsfdStep_coord_neg_of_lt_tauStar_of_gt hyi hτ_nonneg hf_neg hτ_lt hΔt_gt⟩

private noncomputable def twoCompartmentSolFrom (y₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    ((y₀ 0 + y₀ 1) + (y₀ 0 - y₀ 1) * Real.exp (-2 * t)) / 2,
    ((y₀ 0 + y₀ 1) - (y₀ 0 - y₀ 1) * Real.exp (-2 * t)) / 2]

private lemma twoCompartmentSolFrom_zero (y₀ : EuclideanSpace ℝ (Fin 2)) :
    twoCompartmentSolFrom y₀ 0 = y₀ := by
  ext i
  fin_cases i
  · change ((y₀ 0 + y₀ 1) + (y₀ 0 - y₀ 1) * Real.exp (-2 * 0)) / 2 = y₀ 0
    simp
  · change ((y₀ 0 + y₀ 1) - (y₀ 0 - y₀ 1) * Real.exp (-2 * 0)) / 2 = y₀ 1
    simp

private lemma hasDerivAt_twoCompartmentSolFrom (y₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (twoCompartmentSolFrom y₀)
      (ODE.twoCompartmentMarkovField (twoCompartmentSolFrom y₀ t)) t := by
  have hd_lin : HasDerivAt (fun s : ℝ ↦ (-2 : ℝ) * s) (-2) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2 : ℝ)
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    simpa only [mul_comm (Real.exp (-2 * t)) (-2 : ℝ)] using hd_lin.exp
  have hd_diff : HasDerivAt (fun s : ℝ ↦ (y₀ 0 - y₀ 1) * Real.exp (-2 * s))
      (-2 * ((y₀ 0 - y₀ 1) * Real.exp (-2 * t))) t := by
    convert hd_exp.const_mul (y₀ 0 - y₀ 1) using 1
    ring
  have hpi : HasDerivAt
      (fun s : ℝ ↦ ![
        ((y₀ 0 + y₀ 1) + (y₀ 0 - y₀ 1) * Real.exp (-2 * s)) / 2,
        ((y₀ 0 + y₀ 1) - (y₀ 0 - y₀ 1) * Real.exp (-2 * s)) / 2])
      ![-(twoCompartmentSolFrom y₀ t 0) + twoCompartmentSolFrom y₀ t 1,
        twoCompartmentSolFrom y₀ t 0 - twoCompartmentSolFrom y₀ t 1] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt
        (fun s : ℝ ↦ ((y₀ 0 + y₀ 1) + (y₀ 0 - y₀ 1) * Real.exp (-2 * s)) / 2)
        (-(twoCompartmentSolFrom y₀ t 0) + twoCompartmentSolFrom y₀ t 1) t
      convert ((hasDerivAt_const t (y₀ 0 + y₀ 1)).add hd_diff).div_const 2 using 1
      dsimp only [twoCompartmentSolFrom]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · change HasDerivAt
        (fun s : ℝ ↦ ((y₀ 0 + y₀ 1) - (y₀ 0 - y₀ 1) * Real.exp (-2 * s)) / 2)
        (twoCompartmentSolFrom y₀ t 0 - twoCompartmentSolFrom y₀ t 1) t
      convert ((hasDerivAt_const t (y₀ 0 + y₀ 1)).sub hd_diff).div_const 2 using 1
      dsimp only [twoCompartmentSolFrom]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi

/-- Positive invariance of `ODE.nonnegOrthant (Fin 2)` under `ODE.twoCompartmentMarkovField`,
certified via `isPositivelyInvariant_nonnegOrthant_iff`. -/
theorem isPositivelyInvariant_twoCompartmentMarkovField :
    ODE.IsPositivelyInvariant ODE.twoCompartmentMarkovField (ODE.nonnegOrthant (Fin 2)) := by
  refine (isPositivelyInvariant_nonnegOrthant_iff
    ODE.lipschitzWith_twoCompartmentMarkovField.locallyLipschitz.locallyLipschitzOn
    (fun y₀ _ ↦ ⟨twoCompartmentSolFrom y₀, twoCompartmentSolFrom_zero y₀,
      fun _ _ ↦ Set.mem_univ _,
      fun t _ ↦ (hasDerivAt_twoCompartmentSolFrom y₀ t).hasDerivWithinAt⟩)).mpr ?_
  intro y hy i hyi
  exact ODE.twoCompartmentMarkovField_inward hy i hyi

/-- **Non-vacuity and sharpness witness for Section 4**: for `ODE.twoCompartmentMarkovField`,
(1) `nsfdTrajectory` with `τ = tauStarMax ODE.twoCompartmentMarkovField` preserves
`ODE.nonnegOrthant (Fin 2)` for every initial state in `ODE.nonnegOrthant (Fin 2)` and every
positive step size; and (2) at $y_0 = (1, 0)^T$, $\tau_0^*(y_0) = 1$, whereas taking the
sub-threshold weight $\tau(y) = 1/2$ with step size $\Delta t = 4$ yields
`nsfdStep ODE.twoCompartmentMarkovField id (fun _ ↦ 1 / 2) 4 y₀ ∉ ODE.nonnegOrthant (Fin 2)`. -/
theorem twoCompartmentMarkovField_positivity_and_sharpness :
    (∀ y₀ ∈ ODE.nonnegOrthant (Fin 2), ∀ Δt > 0, ∀ k : ℕ,
      nsfdTrajectory ODE.twoCompartmentMarkovField id
        (tauStarMax ODE.twoCompartmentMarkovField) Δt y₀ k ∈ ODE.nonnegOrthant (Fin 2)) ∧
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    y₀ ∈ ODE.nonnegOrthant (Fin 2) ∧
      tauStarMax ODE.twoCompartmentMarkovField y₀ = 1 ∧
      nsfdStep ODE.twoCompartmentMarkovField id (fun _ ↦ (1 / 2 : ℝ)) 4 y₀ ∉
        ODE.nonnegOrthant (Fin 2) := by
  refine ⟨fun y₀ hy₀ Δt hΔt k ↦ ?_, ?_⟩
  · exact nsfdTrajectory_mem_nonnegOrthant_of_isPositivelyInvariant
      (fun z _ ↦ ⟨twoCompartmentSolFrom z, twoCompartmentSolFrom_zero z,
        fun _ _ ↦ Set.mem_univ _,
        fun t _ ↦ (hasDerivAt_twoCompartmentSolFrom z t).hasDerivWithinAt⟩)
      isPositivelyInvariant_twoCompartmentMarkovField
      (fun _ _ ↦ le_rfl) hΔt hy₀ k
  · dsimp only
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin 2) := by
      rw [ODE.mem_nonnegOrthant_iff]
      intro i
      fin_cases i <;> norm_num [y₀]
    have hf0 : ODE.twoCompartmentMarkovField y₀ 0 = -1 := by
      rw [ODE.twoCompartmentMarkovField_apply_zero]
      change -(1 : ℝ) + 0 = -1
      ring
    have hf1 : ODE.twoCompartmentMarkovField y₀ 1 = 1 := by
      rw [ODE.twoCompartmentMarkovField_apply_one]
      change (1 : ℝ) - 0 = 1
      ring
    have htau0 : tauStar ODE.twoCompartmentMarkovField y₀ 0 = 1 := by
      rw [tauStar_of_neg (by linarith), hf0]
      change -(-1 : ℝ) / 1 = 1
      norm_num
    have htau1 : tauStar ODE.twoCompartmentMarkovField y₀ 1 = 0 :=
      tauStar_of_nonneg (by linarith)
    have hmax : tauStarMax ODE.twoCompartmentMarkovField y₀ = 1 :=
      le_antisymm
        (tauStarMax_le_iff.mpr (Fin.forall_fin_two.mpr ⟨htau0.le, htau1.le.trans zero_le_one⟩))
        (htau0.symm.trans_le (tauStar_le_tauStarMax ODE.twoCompartmentMarkovField y₀ 0))
    have hneg : nsfdStep ODE.twoCompartmentMarkovField id (fun _ ↦ (1 / 2 : ℝ)) 4 y₀ 0 < 0 := by
      rw [nsfdStep_apply, hf0]
      change (1 : ℝ) + 4 * (-1) / (1 + 4 * (1 / 2)) < 0
      norm_num
    refine ⟨hy₀, hmax, fun hmem ↦ ?_⟩
    exact hneg.not_ge (ODE.mem_nonnegOrthant_iff.mp hmem 0)

end Papers.arxiv_2312_01471
