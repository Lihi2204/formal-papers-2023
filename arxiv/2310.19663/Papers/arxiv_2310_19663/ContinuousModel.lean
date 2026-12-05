module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dianming Hou, Zhonghua Qiao, Lili Ju, "A
   linear doubly stabilized Crank-Nicolson scheme for the Allen-Cahn equation with a general
   mobility", arXiv:2310.19663 (v1), https://arxiv.org/abs/2310.19663. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous Allen–Cahn Model, Regularity, and Energy Dissipation Law

Continuous mathematical foundations for the linear doubly stabilized Crank–Nicolson scheme for the
2D Allen–Cahn equation with general mobility $M(\phi) > 0$ on $\Omega = (0, L_\Omega)^2$:

$$\frac{\partial \phi}{\partial t} = -M(\phi)\big(-\varepsilon^2 \Delta \phi + F'(\phi)\big),
  \qquad F(\phi) = \frac{1}{4}(1 - \phi^2)^2.$$

## Main declarations

- Double-well potential & reaction: `Papers.arxiv_2310_19663.doubleWell`,
  `Papers.arxiv_2310_19663.doubleWellDeriv`,
  `Papers.arxiv_2310_19663.doubleWellSecondDeriv`,
  `Papers.arxiv_2310_19663.allenCahnReaction`,
  `Papers.arxiv_2310_19663.hasDerivAt_doubleWell`,
  `Papers.arxiv_2310_19663.hasDerivAt_doubleWellDeriv`,
  `Papers.arxiv_2310_19663.hasDerivAt_doubleWellSecondDeriv`,
  `Papers.arxiv_2310_19663.doubleWell_sub_le_mul_sub`,
  `Papers.arxiv_2310_19663.sub_mul_le_doubleWell_sub`,
  `Papers.arxiv_2310_19663.doubleWell_sub_le_mul_sub_of_mem_Icc`,
  `Papers.arxiv_2310_19663.abs_doubleWellDeriv_sub_le`,
  `Papers.arxiv_2310_19663.abs_doubleWellDeriv_le_one`.
- Continuous Allen–Cahn PDE and regularity:
  `Papers.arxiv_2310_19663.continuousFreeEnergy`,
  `Papers.arxiv_2310_19663.continuousFreeEnergy_def`,
  `Papers.arxiv_2310_19663.laplacianWithinφ`,
  `Papers.arxiv_2310_19663.laplacianWithinφ_def`,
  `Papers.arxiv_2310_19663.IsAllenCahnSolution`,
  `Papers.arxiv_2310_19663.IsAllenCahnSolution.swap_xy`,
  `Papers.arxiv_2310_19663.IsAllenCahnSolution.neg_sol`,
  `Papers.arxiv_2310_19663.IsAllenCahnSolution.exists_deriv_t_bound`,
  `Papers.arxiv_2310_19663.HasSection3Regularity`,
  `Papers.arxiv_2310_19663.HasSection3Regularity.of_contDiffOn_four`,
  `Papers.arxiv_2310_19663.IsAllenCahnSolution.boundary_third_deriv_eq_zero`,
  `Papers.arxiv_2310_19663.IsAllenCahnSolution.exists_derivative_bounds`.
- Continuous energy dissipation law:
  `Papers.arxiv_2310_19663.hasDerivWithinAt_continuousFreeEnergy`,
  `Papers.arxiv_2310_19663.continuousEnergyDissipation`,
  `Papers.arxiv_2310_19663.derivWithin_continuousFreeEnergy_eq`,
  `Papers.arxiv_2310_19663.isAllenCahnSolution_const_one`.

## Source correspondence

- `CN-AC-older-version.tex` (`arXiv:2310.19663v1`):
  - Section 1, Equations (1.1)–(1.3):
    Allen–Cahn equation with general mobility, double-well potential $F(\phi)$, free energy
    $E(\phi)$, and continuous energy dissipation law
    $\frac{d}{dt}E(\phi) = -\int_\Omega M(\phi)\mu^2\,d\mathbf{x} \le 0$.
  - Section 3.1–3.2, Equations (3.11), (3.16), (3.25), and (3.42): double-well potential
    inequalities, space–time derivative bounds (`HasSection3Regularity`), and vanishing boundary
    third normal derivatives.

## Formalization Notes

See `README.md#formalization-notes` (`arXiv:2310.19663v1`): Item 1 documents the additional
mixed space–time regularity ($\partial_t^2 \Delta \phi \in L^\infty$) implicitly used in
Eqs. (3.11) and (3.25) beyond
$W^{3,\infty}(0,T; L^\infty(\Omega)) \cap L^\infty(0,T; W^{4,\infty}(\Omega))$.
`HasSection3Regularity` captures the exact regularity required without imposing unassumed
$\partial_t^4 \phi$.
-/

@[expose] public section

namespace Papers.arxiv_2310_19663

open scoped Topology Interval

/-! ### Double-Well Potential and Allen–Cahn Reaction -/

/-- The Ginzburg–Landau double-well potential `F(ρ) = (1 - ρ ^ 2) ^ 2 / 4`. -/
noncomputable def doubleWell (ρ : ℝ) : ℝ := (1 - ρ ^ 2) ^ 2 / 4

/-- First derivative `F'(ρ) = ρ ^ 3 - ρ` of the double-well potential. -/
def doubleWellDeriv (ρ : ℝ) : ℝ := ρ ^ 3 - ρ

/-- Second derivative `F''(ρ) = 3 * ρ ^ 2 - 1` of the double-well potential. -/
def doubleWellSecondDeriv (ρ : ℝ) : ℝ := 3 * ρ ^ 2 - 1

/-- Nonlinear Allen–Cahn reaction term `f(ρ) = M(ρ) * F'(ρ)`. -/
def allenCahnReaction (mob : ℝ → ℝ) (ρ : ℝ) : ℝ := mob ρ * doubleWellDeriv ρ

lemma doubleWell_def (ρ : ℝ) : doubleWell ρ = (1 - ρ ^ 2) ^ 2 / 4 := rfl
lemma doubleWellDeriv_def (ρ : ℝ) : doubleWellDeriv ρ = ρ ^ 3 - ρ := rfl
lemma doubleWellSecondDeriv_def (ρ : ℝ) : doubleWellSecondDeriv ρ = 3 * ρ ^ 2 - 1 := rfl
lemma allenCahnReaction_def (mob : ℝ → ℝ) (ρ : ℝ) :
    allenCahnReaction mob ρ = mob ρ * doubleWellDeriv ρ := rfl

@[simp, grind =] lemma doubleWell_one : doubleWell 1 = 0 := by rw [doubleWell_def]; norm_num
@[grind =] lemma doubleWell_neg_one : doubleWell (-1) = 0 := by rw [doubleWell_def]; norm_num
@[simp, grind =] lemma doubleWell_zero : doubleWell 0 = 1 / 4 := by rw [doubleWell_def]; norm_num
@[simp, grind =] lemma doubleWell_neg (ρ : ℝ) : doubleWell (-ρ) = doubleWell ρ := by
  simp only [doubleWell_def, neg_sq]
lemma doubleWell_nonneg (ρ : ℝ) : 0 ≤ doubleWell ρ := by rw [doubleWell_def]; positivity
@[simp, grind =] lemma doubleWellDeriv_one : doubleWellDeriv 1 = 0 := by
  rw [doubleWellDeriv_def]; norm_num
@[grind =] lemma doubleWellDeriv_neg_one : doubleWellDeriv (-1) = 0 := by
  rw [doubleWellDeriv_def]; norm_num
@[simp, grind =] lemma doubleWellDeriv_zero : doubleWellDeriv 0 = 0 := by
  rw [doubleWellDeriv_def]; norm_num
@[simp, grind =] lemma doubleWellDeriv_neg (ρ : ℝ) :
    doubleWellDeriv (-ρ) = -doubleWellDeriv ρ := by
  rw [doubleWellDeriv_def, doubleWellDeriv_def]; ring
@[simp, grind =] lemma doubleWellSecondDeriv_one : doubleWellSecondDeriv 1 = 2 := by
  rw [doubleWellSecondDeriv_def]; norm_num
@[simp, grind =] lemma doubleWellSecondDeriv_neg_one : doubleWellSecondDeriv (-1) = 2 := by
  rw [doubleWellSecondDeriv_def]; norm_num
@[simp, grind =] lemma doubleWellSecondDeriv_zero : doubleWellSecondDeriv 0 = -1 := by
  rw [doubleWellSecondDeriv_def]; norm_num
@[simp, grind =] lemma allenCahnReaction_one (mob : ℝ → ℝ) : allenCahnReaction mob 1 = 0 := by
  rw [allenCahnReaction_def, doubleWellDeriv_one, mul_zero]
@[simp, grind =] lemma allenCahnReaction_neg_one (mob : ℝ → ℝ) :
    allenCahnReaction mob (-1) = 0 := by
  rw [allenCahnReaction_def, doubleWellDeriv_neg_one, mul_zero]
@[simp, grind =] lemma allenCahnReaction_zero (mob : ℝ → ℝ) : allenCahnReaction mob 0 = 0 := by
  rw [allenCahnReaction_def, doubleWellDeriv_zero, mul_zero]

/-- `doubleWell` has derivative `doubleWellDeriv ρ` at every `ρ : ℝ`. -/
theorem hasDerivAt_doubleWell (ρ : ℝ) : HasDerivAt doubleWell (doubleWellDeriv ρ) ρ := by
  rw [show doubleWell = fun x : ℝ ↦ (1 - x ^ 2) ^ 2 / 4 from funext doubleWell_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * ρ) ρ := by
    convert (hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_pow 2 ρ) using 1; simp
  convert (h1.pow 2).div_const 4 using 1; rw [doubleWellDeriv_def]; norm_num; ring

/-- `doubleWellDeriv` has derivative `doubleWellSecondDeriv ρ` at every `ρ : ℝ`. -/
theorem hasDerivAt_doubleWellDeriv (ρ : ℝ) :
    HasDerivAt doubleWellDeriv (doubleWellSecondDeriv ρ) ρ := by
  rw [show doubleWellDeriv = fun x : ℝ ↦ x ^ 3 - x from funext doubleWellDeriv_def]
  convert (hasDerivAt_pow 3 ρ).sub (hasDerivAt_id ρ) using 1
  · rfl
  · rw [doubleWellSecondDeriv_def]; norm_num

/-- `doubleWellSecondDeriv` has derivative `6 * ρ` at every `ρ : ℝ`. -/
theorem hasDerivAt_doubleWellSecondDeriv (ρ : ℝ) :
    HasDerivAt doubleWellSecondDeriv (6 * ρ) ρ := by
  rw [show doubleWellSecondDeriv = fun x : ℝ ↦ 3 * x ^ 2 - 1 from funext doubleWellSecondDeriv_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (3 * (2 * ρ)) ρ := by
    convert (hasDerivAt_pow 2 ρ).const_mul 3 using 1; norm_num
  convert h1.sub (hasDerivAt_const ρ (1 : ℝ)) using 1; ring

private lemma contDiff_doubleWell : ContDiff ℝ ⊤ doubleWell := by
  rw [show doubleWell = fun x : ℝ ↦ (1 - x ^ 2) ^ 2 / 4 from funext doubleWell_def]; fun_prop

private lemma contDiff_doubleWellDeriv : ContDiff ℝ ⊤ doubleWellDeriv := by
  rw [show doubleWellDeriv = fun x : ℝ ↦ x ^ 3 - x from funext doubleWellDeriv_def]; fun_prop

/-- Quadratic upper bound for the double-well potential increment relative to `doubleWellDeriv a`:
`F(a) - F(b) ≤ F'(a) (a - b) + (a - b)^2 / 2` for all `a, b : ℝ`. -/
theorem doubleWell_sub_le_mul_sub (a b : ℝ) :
    doubleWell a - doubleWell b ≤ doubleWellDeriv a * (a - b) + (a - b) ^ 2 / 2 := by
  rw [doubleWell_def, doubleWell_def, doubleWellDeriv_def]
  linarith [show 0 ≤ (a - b) ^ 2 * (2 * a ^ 2 + (a + b) ^ 2) / 4 by positivity,
    show (a ^ 3 - a) * (a - b) + (a - b) ^ 2 / 2 - ((1 - a ^ 2) ^ 2 / 4 - (1 - b ^ 2) ^ 2 / 4) =
      (a - b) ^ 2 * (2 * a ^ 2 + (a + b) ^ 2) / 4 by ring]

/-- Quadratic lower bound for the double-well potential increment relative to `doubleWellDeriv b`:
`F'(b) (a - b) - (a - b)^2 / 2 ≤ F(a) - F(b)` for all `a, b : ℝ`. -/
theorem sub_mul_le_doubleWell_sub (a b : ℝ) :
    doubleWellDeriv b * (a - b) - (a - b) ^ 2 / 2 ≤ doubleWell a - doubleWell b := by
  linarith [doubleWell_sub_le_mul_sub b a,
    show doubleWellDeriv b * (b - a) = -(doubleWellDeriv b * (a - b)) by ring,
    show (b - a) ^ 2 / 2 = (a - b) ^ 2 / 2 by ring]

/-- Quadratic upper bound for the double-well potential increment on `[-1, 1]` relative to
`doubleWellDeriv b`: `F(a) - F(b) ≤ F'(b) (a - b) + (a - b)^2` for `a, b ∈ [-1, 1]`. -/
theorem doubleWell_sub_le_mul_sub_of_mem_Icc {a b : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    doubleWell a - doubleWell b ≤ doubleWellDeriv b * (a - b) + (a - b) ^ 2 := by
  rw [doubleWell_def, doubleWell_def, doubleWellDeriv_def]
  have hpos : 0 ≤ 6 - a ^ 2 - 2 * a * b - 3 * b ^ 2 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  linarith [show 0 ≤ (a - b) ^ 2 * (6 - a ^ 2 - 2 * a * b - 3 * b ^ 2) / 4 by positivity,
    show (b ^ 3 - b) * (a - b) + (a - b) ^ 2 - ((1 - a ^ 2) ^ 2 / 4 - (1 - b ^ 2) ^ 2 / 4) =
      (a - b) ^ 2 * (6 - a ^ 2 - 2 * a * b - 3 * b ^ 2) / 4 by ring]

/-- Lipschitz bound `|F'(a) - F'(b)| ≤ 2 * |a - b|` on `[-1, 1]`. -/
theorem abs_doubleWellDeriv_sub_le {a b : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    |doubleWellDeriv a - doubleWellDeriv b| ≤ 2 * |a - b| := by
  rw [doubleWellDeriv_def, doubleWellDeriv_def,
    show (a ^ 3 - a) - (b ^ 3 - b) = (a - b) * (a ^ 2 + a * b + b ^ 2 - 1) by ring,
    abs_mul, mul_comm 2 |a - b|]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [sq_nonneg (a + b / 2), sq_nonneg b,
    show a ^ 2 + a * b + b ^ 2 = (a + b / 2) ^ 2 + 3 * b ^ 2 / 4 by ring],
    by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩) (abs_nonneg _)

/-- Uniform bound `|F'(ρ)| ≤ 1` for `ρ ∈ [-1, 1]`. -/
theorem abs_doubleWellDeriv_le_one {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    |doubleWellDeriv ρ| ≤ 1 := by
  have h4 : 27 * (doubleWellDeriv ρ) ^ 2 ≤ 27 := by
    rw [doubleWellDeriv_def]
    have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
    linarith [mul_nonneg (sq_nonneg (1 - 3 * ρ ^ 2)) (by linarith : 0 ≤ 4 - 3 * ρ ^ 2),
      show 4 - 27 * (ρ ^ 3 - ρ) ^ 2 = (1 - 3 * ρ ^ 2) ^ 2 * (4 - 3 * ρ ^ 2) by ring]
  exact (abs_le_of_sq_le_sq' (by rw [sq_abs]; linarith) (by norm_num)).2

/-! ### Continuous Free Energy and Allen–Cahn PDE Solutions -/

/-- Continuous Ginzburg–Landau free energy functional
`E(u) = ∫_0^{LΩ} ∫_0^{LΩ} ((ε^2 / 2) (|∂_x u|^2 + |∂_y u|^2) + F(u)) dy dx`. -/
noncomputable def continuousFreeEnergy (LΩ ε : ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ,
    (ε ^ 2 / 2) * (derivWithin (fun ξ ↦ u (ξ, y)) (Set.Icc 0 LΩ) x ^ 2 +
      derivWithin (fun η ↦ u (x, η)) (Set.Icc 0 LΩ) y ^ 2) +
    doubleWell (u (x, y))

lemma continuousFreeEnergy_def (LΩ ε : ℝ) (u : ℝ × ℝ → ℝ) :
    continuousFreeEnergy LΩ ε u =
      ∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ,
        (ε ^ 2 / 2) * (derivWithin (fun ξ ↦ u (ξ, y)) (Set.Icc 0 LΩ) x ^ 2 +
          derivWithin (fun η ↦ u (x, η)) (Set.Icc 0 LΩ) y ^ 2) +
        doubleWell (u (x, y)) := rfl

/-- Spatial Laplacian `Δ φ = ∂_x^2 φ + ∂_y^2 φ` evaluated within `[0, LΩ]^2`. -/
noncomputable def laplacianWithinφ (φ : ℝ × ℝ × ℝ → ℝ) (LΩ x y t : ℝ) : ℝ :=
  iteratedDerivWithin 2 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x +
    iteratedDerivWithin 2 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y

lemma laplacianWithinφ_def (φ : ℝ × ℝ × ℝ → ℝ) (LΩ x y t : ℝ) :
    laplacianWithinφ φ LΩ x y t =
      iteratedDerivWithin 2 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x +
        iteratedDerivWithin 2 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y := rfl

/-- Classical $C^2$ solution to the 2D Allen–Cahn equation with general mobility `mob` on
`[0, LΩ] × [0, LΩ] × [0, T]`, subject to homogeneous Neumann boundary conditions on all four
edges. -/
structure IsAllenCahnSolution (LΩ T ε : ℝ) (mob : ℝ → ℝ) (φ : ℝ × ℝ × ℝ → ℝ) : Prop where
  LΩ_pos : 0 < LΩ
  T_pos : 0 < T
  eps_pos : 0 < ε
  contDiff : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ φ (p.1, p.2.1, p.2.2))
    (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ ×ˢ Set.Icc 0 T)
  pde : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
    derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t =
      -mob (φ (x, y, t)) *
        (-ε ^ 2 * laplacianWithinφ φ LΩ x y t + doubleWellDeriv (φ (x, y, t)))
  neumann_left : ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
    derivWithin (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) 0 = 0
  neumann_right : ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
    derivWithin (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) LΩ = 0
  neumann_bottom : ∀ x ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
    derivWithin (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) 0 = 0
  neumann_top : ∀ x ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
    derivWithin (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) LΩ = 0

/-- Error-analysis regularity for Section 3 on `[0, LΩ]^2 × [0, T]`: joint `C^3` space–time
regularity (without imposing unassumed fourth-order time derivatives `∂_t^4 φ`), coordinate-slice
`C^4` spatial regularity with uniform bounds on `∂_x^4 φ, ∂_y^4 φ`, and `C^2` temporal regularity
of the spatial Laplacian `Δ φ` with a uniform bound on `∂_t^2 Δ φ`. -/
structure HasSection3Regularity (LΩ T : ℝ) (φ : ℝ × ℝ × ℝ → ℝ) : Prop where
  contDiff_three : ContDiffOn ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ φ (p.1, p.2.1, p.2.2))
    (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ ×ˢ Set.Icc 0 T)
  contDiff_x_four : ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
    ContDiffOn ℝ 4 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ)
  contDiff_y_four : ∀ x ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
    ContDiffOn ℝ 4 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ)
  contDiff_lap_t : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ,
    ContDiffOn ℝ 2 (fun s ↦ laplacianWithinφ φ LΩ x y s) (Set.Icc 0 T)
  bdd_x_four : ∃ Mx4 : ℝ, 0 ≤ Mx4 ∧
    ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x| ≤ Mx4
  bdd_y_four : ∃ My4 : ℝ, 0 ≤ My4 ∧
    ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y| ≤ My4
  bdd_lap_t2 : ∃ Mt2Lap : ℝ, 0 ≤ Mt2Lap ∧
    ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun s ↦ laplacianWithinφ φ LΩ x y s) (Set.Icc 0 T) t| ≤ Mt2Lap

namespace IsAllenCahnSolution

/-- Spatial coordinate swap `(x, y, t) ↦ φ(y, x, t)` preserves `IsAllenCahnSolution`. -/
theorem swap_xy {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) :
    IsAllenCahnSolution LΩ T ε mob (fun p ↦ φ (p.2.1, p.1, p.2.2)) where
  LΩ_pos := hφ.LΩ_pos; T_pos := hφ.T_pos; eps_pos := hφ.eps_pos
  contDiff := by
    let sw : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
      { toFun := fun p ↦ (p.2.1, p.1, p.2.2), map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, cont := by fun_prop }
    exact hφ.contDiff.comp sw.contDiff.contDiffOn fun ⟨x, y, t⟩ ⟨hx, hy, ht⟩ ↦ ⟨hy, hx, ht⟩
  pde := fun x hx y hy t ht ↦ by
    have hlap : laplacianWithinφ (fun p ↦ φ (p.2.1, p.1, p.2.2)) LΩ x y t =
        laplacianWithinφ φ LΩ y x t := by simp only [laplacianWithinφ, add_comm]
    rw [hlap]; exact hφ.pde y hy x hx t ht
  neumann_left := fun y hy t ht ↦ hφ.neumann_bottom y hy t ht
  neumann_right := fun y hy t ht ↦ hφ.neumann_top y hy t ht
  neumann_bottom := fun x hx t ht ↦ hφ.neumann_left x hx t ht
  neumann_top := fun x hx t ht ↦ hφ.neumann_right x hx t ht

/-- Sign reflection `φ ↦ -φ` transforms an `IsAllenCahnSolution` for mobility `mob` into an
`IsAllenCahnSolution` for the reflected mobility `fun ρ ↦ mob (-ρ)`. -/
theorem neg_sol {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) :
    IsAllenCahnSolution LΩ T ε (fun ρ ↦ mob (-ρ)) (fun p ↦ -φ p) where
  LΩ_pos := hφ.LΩ_pos; T_pos := hφ.T_pos; eps_pos := hφ.eps_pos
  contDiff := hφ.contDiff.neg
  pde := fun x hx y hy t ht ↦ by
    have hdt : derivWithin (fun s ↦ -φ (x, y, s)) (Set.Icc 0 T) t =
        -derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t := derivWithin.fun_neg
    have hlap : laplacianWithinφ (fun p ↦ -φ p) LΩ x y t = -laplacianWithinφ φ LΩ x y t := by
      dsimp only [laplacianWithinφ]
      rw [iteratedDerivWithin_fun_neg (f := fun ξ ↦ φ (ξ, y, t)),
        iteratedDerivWithin_fun_neg (f := fun η ↦ φ (x, η, t))]
      ring
    rw [hdt, hlap, neg_neg, doubleWellDeriv_neg, hφ.pde x hx y hy t ht]; ring
  neumann_left := fun y hy t ht ↦ by
    rw [derivWithin.fun_neg, hφ.neumann_left y hy t ht, neg_zero]
  neumann_right := fun y hy t ht ↦ by
    rw [derivWithin.fun_neg, hφ.neumann_right y hy t ht, neg_zero]
  neumann_bottom := fun x hx t ht ↦ by
    rw [derivWithin.fun_neg, hφ.neumann_bottom x hx t ht, neg_zero]
  neumann_top := fun x hx t ht ↦ by
    rw [derivWithin.fun_neg, hφ.neumann_top x hx t ht, neg_zero]

end IsAllenCahnSolution

/-! #### Box Calculus Helpers for `C^n` Functions on `[0, LΩ]^2 × [0, T]` -/

section BoxCalculus

private abbrev Box3 (LΩ T : ℝ) : Set (ℝ × ℝ × ℝ) := Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ ×ˢ Set.Icc 0 T

private def e₁ : ℝ × ℝ × ℝ := (1, 0, 0)
private def e₂ : ℝ × ℝ × ℝ := (0, 1, 0)
private def e₃ : ℝ × ℝ × ℝ := (0, 0, 1)

private lemma uniqueDiffOn_box {LΩ T : ℝ} (hLΩ : 0 < LΩ) (hT : 0 < T) :
    UniqueDiffOn ℝ (Box3 LΩ T) :=
  (uniqueDiffOn_Icc hLΩ).prod ((uniqueDiffOn_Icc hLΩ).prod (uniqueDiffOn_Icc hT))

private lemma subset_closure_interior_box {LΩ T : ℝ} (hLΩ : 0 < LΩ) (hT : 0 < T) :
    Box3 LΩ T ⊆ closure (interior (Box3 LΩ T)) := by
  dsimp only [Box3]
  rw [interior_prod_eq, interior_prod_eq, interior_Icc, interior_Icc,
    closure_prod_eq, closure_prod_eq, closure_Ioo hLΩ.ne, closure_Ioo hT.ne]

private noncomputable def affineLine (p₀ v : ℝ × ℝ × ℝ) : ℝ →ᴬ[ℝ] (ℝ × ℝ × ℝ) where
  toFun s := p₀ + s • v
  linear := ContinuousLinearMap.toLinearMap (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v)
  map_vadd' p s := by ext <;> simp <;> ring
  cont := by fun_prop

private lemma affineLine_contLinear_one (p₀ v : ℝ × ℝ × ℝ) :
    (affineLine p₀ v).contLinear 1 = v := by
  change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) 1 = v; simp

private lemma mapsTo_affineX {LΩ T y t : ℝ} (hy : y ∈ Set.Icc 0 LΩ) (ht : t ∈ Set.Icc 0 T) :
    Set.MapsTo (affineLine (0, y, t) e₁) (Set.Icc 0 LΩ) (Box3 LΩ T) := fun ξ hξ ↦ by
  have heq : affineLine (0, y, t) e₁ ξ = (ξ, y, t) := by ext <;> simp [affineLine, e₁]
  rw [heq]; exact ⟨hξ, hy, ht⟩

private lemma mapsTo_affineY {LΩ T x t : ℝ} (hx : x ∈ Set.Icc 0 LΩ) (ht : t ∈ Set.Icc 0 T) :
    Set.MapsTo (affineLine (x, 0, t) e₂) (Set.Icc 0 LΩ) (Box3 LΩ T) := fun η hη ↦ by
  have heq : affineLine (x, 0, t) e₂ η = (x, η, t) := by ext <;> simp [affineLine, e₂]
  rw [heq]; exact ⟨hx, hη, ht⟩

private lemma mapsTo_affineT {LΩ T x y : ℝ} (hx : x ∈ Set.Icc 0 LΩ) (hy : y ∈ Set.Icc 0 LΩ) :
    Set.MapsTo (affineLine (x, y, 0) e₃) (Set.Icc 0 T) (Box3 LΩ T) := fun s hs ↦ by
  have heq : affineLine (x, y, 0) e₃ s = (x, y, s) := by ext <;> simp [affineLine, e₃]
  rw [heq]; exact ⟨hx, hy, hs⟩

private lemma iteratedDerivWithin_comp_affine {f : (ℝ × ℝ × ℝ) → ℝ} {S : Set (ℝ × ℝ × ℝ)}
    {I : Set ℝ} {n k : ℕ} (hf : ContDiffOn ℝ n f S) (hS : UniqueDiffOn ℝ S)
    (hI : UniqueDiffOn ℝ I) (g : ℝ →ᴬ[ℝ] (ℝ × ℝ × ℝ)) (hmaps : Set.MapsTo g I S)
    (hk : k ≤ n) {t : ℝ} (ht : t ∈ I) :
    iteratedDerivWithin k (f ∘ g) I t =
      iteratedFDerivWithin ℝ k f S (g t) (fun _ ↦ g.contLinear 1) := by
  have hft := (hf.of_le (Nat.cast_le.2 hk)).ftaylorSeriesWithin hS
  have heq := ((hft.comp_continuousAffineMap g).mono hmaps).eq_iteratedFDerivWithin_of_uniqueDiffOn
    le_rfl hI ht
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, ← heq]; rfl

private lemma hasDerivWithinAt_iteratedFDerivWithin_comp_affine
    {f : (ℝ × ℝ × ℝ) → ℝ} {S : Set (ℝ × ℝ × ℝ)} {I : Set ℝ} {n k : ℕ}
    (hf : ContDiffOn ℝ n f S) (hS : UniqueDiffOn ℝ S) (hk : k + 1 ≤ n)
    (w : Fin k → (ℝ × ℝ × ℝ)) (g : ℝ →ᴬ[ℝ] (ℝ × ℝ × ℝ))
    (hmaps : Set.MapsTo g I S) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun r ↦ iteratedFDerivWithin ℝ k f S (g r) w)
      (iteratedFDerivWithin ℝ (k + 1) f S (g t) (Fin.cons (g.contLinear 1) w)) I t := by
  have hft := (hf.of_le (Nat.cast_le.2 hk)).ftaylorSeriesWithin hS
  have hfderiv := hft.fderivWithin k (Nat.cast_lt.2 (lt_add_one k)) (g t) (hmaps ht)
  let ev : ((ℝ × ℝ × ℝ) [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ × ℝ) ℝ w
  exact ((ev.hasFDerivAt.comp_hasFDerivWithinAt (g t) hfderiv).comp t
    g.hasFDerivAt.hasFDerivWithinAt hmaps).hasDerivWithinAt

private lemma secondDerivWithin_iteratedFDerivWithin_comp_affine
    {f : (ℝ × ℝ × ℝ) → ℝ} {S : Set (ℝ × ℝ × ℝ)} {I : Set ℝ} {n k : ℕ}
    (hf : ContDiffOn ℝ n f S) (hS : UniqueDiffOn ℝ S) (hI : UniqueDiffOn ℝ I)
    (hk : k + 2 ≤ n) (w : Fin k → (ℝ × ℝ × ℝ)) (g : ℝ →ᴬ[ℝ] (ℝ × ℝ × ℝ))
    (hmaps : Set.MapsTo g I S) {t : ℝ} (ht : t ∈ I) :
    iteratedDerivWithin 2 (fun r ↦ iteratedFDerivWithin ℝ k f S (g r) w) I t =
      iteratedFDerivWithin ℝ (k + 2) f S (g t)
        (Fin.cons (g.contLinear 1) (Fin.cons (g.contLinear 1) w)) := by
  have hd1 : Set.EqOn (derivWithin (fun r ↦ iteratedFDerivWithin ℝ k f S (g r) w) I)
      (fun r ↦ iteratedFDerivWithin ℝ (k + 1) f S (g r) (Fin.cons (g.contLinear 1) w)) I :=
    fun r hr ↦ (hasDerivWithinAt_iteratedFDerivWithin_comp_affine hf hS (by omega)
      w g hmaps hr).derivWithin (hI r hr)
  rw [iteratedDerivWithin_succ', iteratedDerivWithin_one, derivWithin_congr hd1 (hd1 ht)]
  exact (hasDerivWithinAt_iteratedFDerivWithin_comp_affine hf hS hk
    (Fin.cons (g.contLinear 1) w) g hmaps ht).derivWithin (hI t ht)

private lemma continuousOn_iteratedFDerivWithin_apply {f : (ℝ × ℝ × ℝ) → ℝ}
    {S : Set (ℝ × ℝ × ℝ)} {n k : ℕ} (hf : ContDiffOn ℝ n f S) (hS : UniqueDiffOn ℝ S)
    (hk : k ≤ n) (w : Fin k → (ℝ × ℝ × ℝ)) :
    ContinuousOn (fun q ↦ iteratedFDerivWithin ℝ k f S q w) S :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ × ℝ) ℝ w).continuous.comp_continuousOn
    (hf.continuousOn_iteratedFDerivWithin (Nat.cast_le.2 hk) hS)

private lemma iteratedFDerivWithin_two_symm {f : (ℝ × ℝ × ℝ) → ℝ} {S : Set (ℝ × ℝ × ℝ)}
    (hf : ContDiffOn ℝ 2 f S) (hS : UniqueDiffOn ℝ S) (hclos : S ⊆ closure (interior S))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ S) (u v : ℝ × ℝ × ℝ) :
    iteratedFDerivWithin ℝ 2 f S p ![u, v] = iteratedFDerivWithin ℝ 2 f S p ![v, u] := by
  rw [iteratedFDerivWithin_two_apply' f hS hp, iteratedFDerivWithin_two_apply' f hS hp]
  exact (hf p hp).isSymmSndFDerivWithinAt (by simp) hS (hclos hp) hp u v

private lemma iteratedFDerivWithin_three_symm_left {f : (ℝ × ℝ × ℝ) → ℝ} {S : Set (ℝ × ℝ × ℝ)}
    (hf : ContDiffOn ℝ 3 f S) (hS : UniqueDiffOn ℝ S) (hclos : S ⊆ closure (interior S))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ S) (u v w : ℝ × ℝ × ℝ) :
    iteratedFDerivWithin ℝ 3 f S p ![u, v, w] = iteratedFDerivWithin ℝ 3 f S p ![v, u, w] := by
  let g : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ iteratedFDerivWithin ℝ 1 f S q ![w]
  let ev1 : ((ℝ × ℝ × ℝ) [×1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ × ℝ × ℝ) ℝ ![w]
  have hg_cd : ContDiffOn ℝ 2 g S := fun q hq ↦
    ((hf q hq).iteratedFDerivWithin_right hS (by norm_num) hq).continuousLinearMap_comp ev1
  have hft1 := (hf.of_le (Nat.cast_le.2 (by norm_num : 2 ≤ 3))).ftaylorSeriesWithin hS
  have hfd_eq : ∀ q ∈ S, fderivWithin ℝ g S q =
      ev1.comp (ContinuousMultilinearMap.curryLeft (iteratedFDerivWithin ℝ 2 f S q)) :=
    fun q hq ↦ (ev1.hasFDerivAt.comp_hasFDerivWithinAt q
      (hft1.fderivWithin 1 (by norm_num) q hq)).fderivWithin (hS q hq)
  have hfderiv2 := (hf.ftaylorSeriesWithin hS).fderivWithin 2 (by norm_num) p hp
  have hg_ft1 := (hg_cd.ftaylorSeriesWithin hS).fderivWithin 1 (by norm_num) p hp
  have step : ∀ a b : ℝ × ℝ × ℝ,
      iteratedFDerivWithin ℝ 2 g S p ![a, b] = iteratedFDerivWithin ℝ 3 f S p ![a, b, w] := by
    intro a b
    let ev2 : ((ℝ × ℝ × ℝ) [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ × ℝ × ℝ) ℝ ![b, w]
    let evb : ((ℝ × ℝ × ℝ) [×1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ × ℝ × ℝ) ℝ ![b]
    have hcongr : Set.EqOn (fun q ↦ fderivWithin ℝ g S q b)
        (fun q ↦ iteratedFDerivWithin ℝ 2 f S q ![b, w]) S := fun q hq ↦ by
      dsimp only; rw [hfd_eq q hq]; rfl
    have hcb : Set.EqOn (fun q ↦ fderivWithin ℝ g S q b)
        (fun q ↦ iteratedFDerivWithin ℝ 1 g S q ![b]) S := fun q hq ↦ by
      dsimp only; rw [iteratedFDerivWithin_one_apply (hS q hq)]; rfl
    have hd_g := (ev2.hasFDerivAt.comp_hasFDerivWithinAt p hfderiv2).congr hcongr (hcongr hp)
    have hd_g' := (evb.hasFDerivAt.comp_hasFDerivWithinAt p hg_ft1).congr hcb (hcb hp)
    have happ := DFunLike.congr_fun ((hS p hp).eq hd_g hd_g') a
    dsimp only [ev2, evb] at happ
    simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
      ContinuousMultilinearMap.curryLeft_apply] at happ
    rw [show Fin.cons a ![b, w] = ![a, b, w] by funext i; fin_cases i <;> rfl,
      show Fin.cons a ![b] = ![a, b] by funext i; fin_cases i <;> rfl] at happ
    exact happ.symm
  rw [← step u v, ← step v u, iteratedFDerivWithin_two_symm hg_cd hS hclos hp u v]

private lemma iteratedFDerivWithin_three_symm_right {f : (ℝ × ℝ × ℝ) → ℝ} {S : Set (ℝ × ℝ × ℝ)}
    (hf : ContDiffOn ℝ 3 f S) (hS : UniqueDiffOn ℝ S) (hclos : S ⊆ closure (interior S))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ S) (z u v : ℝ × ℝ × ℝ) :
    iteratedFDerivWithin ℝ 3 f S p ![z, u, v] = iteratedFDerivWithin ℝ 3 f S p ![z, v, u] := by
  have hcongr : Set.EqOn (fun q ↦ iteratedFDerivWithin ℝ 2 f S q ![u, v])
      (fun q ↦ iteratedFDerivWithin ℝ 2 f S q ![v, u]) S :=
    fun q hq ↦ iteratedFDerivWithin_two_symm
      (hf.of_le (Nat.cast_le.2 (by norm_num : 2 ≤ 3))) hS hclos hq u v
  have hfderiv2 := (hf.ftaylorSeriesWithin hS).fderivWithin 2 (by norm_num) p hp
  let ev1 : ((ℝ × ℝ × ℝ) [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ × ℝ × ℝ) ℝ ![u, v]
  let ev2 : ((ℝ × ℝ × ℝ) [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ × ℝ × ℝ) ℝ ![v, u]
  have hd1 := ev1.hasFDerivAt.comp_hasFDerivWithinAt p hfderiv2
  have hd2 := (ev2.hasFDerivAt.comp_hasFDerivWithinAt p hfderiv2).congr hcongr (hcongr hp)
  have happ := DFunLike.congr_fun ((hS p hp).eq hd1 hd2) z
  dsimp only [ev1, ev2] at happ
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
    ContinuousMultilinearMap.curryLeft_apply] at happ
  rw [show Fin.cons z ![u, v] = ![z, u, v] by funext i; fin_cases i <;> rfl,
    show Fin.cons z ![v, u] = ![z, v, u] by funext i; fin_cases i <;> rfl] at happ
  exact happ

private lemma iteratedDerivWithin_affine_const {φ : (ℝ × ℝ × ℝ) → ℝ} {LΩ T : ℝ} {n : ℕ}
    (hφ : ContDiffOn ℝ n φ (Box3 LΩ T)) (hLΩ : 0 < LΩ) (hT : 0 < T)
    {I : Set ℝ} (hI : UniqueDiffOn ℝ I) (p₀ v : ℝ × ℝ × ℝ)
    (hmaps : Set.MapsTo (affineLine p₀ v) I (Box3 LΩ T)) (k : ℕ) (hk : k ≤ n)
    {t : ℝ} (ht : t ∈ I) :
    iteratedDerivWithin k (fun s ↦ φ (affineLine p₀ v s)) I t =
      iteratedFDerivWithin ℝ k φ (Box3 LΩ T) (affineLine p₀ v t) (fun _ ↦ v) := by
  have hcomp : (fun s ↦ φ (affineLine p₀ v s)) = φ ∘ affineLine p₀ v := rfl
  rw [hcomp, iteratedDerivWithin_comp_affine hφ (uniqueDiffOn_box hLΩ hT) hI
    (affineLine p₀ v) hmaps hk ht, affineLine_contLinear_one]

private lemma derivWithin_x_eq {φ : (ℝ × ℝ × ℝ) → ℝ} {LΩ T : ℝ} {n : ℕ}
    (hφ : ContDiffOn ℝ n φ (Box3 LΩ T)) (hn : 1 ≤ n) (hLΩ : 0 < LΩ) (hT : 0 < T)
    {x y t : ℝ} (hx : x ∈ Set.Icc 0 LΩ) (hy : y ∈ Set.Icc 0 LΩ) (ht : t ∈ Set.Icc 0 T) :
    derivWithin (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x =
      iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T) (x, y, t) ![e₁] := by
  rw [← iteratedDerivWithin_one]
  have h := iteratedDerivWithin_affine_const hφ hLΩ hT (uniqueDiffOn_Icc hLΩ) (0, y, t) e₁
    (mapsTo_affineX hy ht) 1 hn hx
  have heq : ∀ ξ, affineLine (0, y, t) e₁ ξ = (ξ, y, t) := fun ξ ↦ by ext <;> simp [affineLine, e₁]
  simpa [heq, show (fun _ : Fin 1 ↦ e₁) = ![e₁] by funext i; fin_cases i; rfl] using h

private lemma derivWithin_y_eq {φ : (ℝ × ℝ × ℝ) → ℝ} {LΩ T : ℝ} {n : ℕ}
    (hφ : ContDiffOn ℝ n φ (Box3 LΩ T)) (hn : 1 ≤ n) (hLΩ : 0 < LΩ) (hT : 0 < T)
    {x y t : ℝ} (hx : x ∈ Set.Icc 0 LΩ) (hy : y ∈ Set.Icc 0 LΩ) (ht : t ∈ Set.Icc 0 T) :
    derivWithin (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y =
      iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T) (x, y, t) ![e₂] := by
  rw [← iteratedDerivWithin_one]
  have h := iteratedDerivWithin_affine_const hφ hLΩ hT (uniqueDiffOn_Icc hLΩ) (x, 0, t) e₂
    (mapsTo_affineY hx ht) 1 hn hy
  have heq : ∀ η, affineLine (x, 0, t) e₂ η = (x, η, t) := fun η ↦ by ext <;> simp [affineLine, e₂]
  simpa [heq, show (fun _ : Fin 1 ↦ e₂) = ![e₂] by funext i; fin_cases i; rfl] using h

private lemma derivWithin_t_eq {φ : (ℝ × ℝ × ℝ) → ℝ} {LΩ T : ℝ} {n : ℕ}
    (hφ : ContDiffOn ℝ n φ (Box3 LΩ T)) (hn : 1 ≤ n) (hLΩ : 0 < LΩ) (hT : 0 < T)
    {x y t : ℝ} (hx : x ∈ Set.Icc 0 LΩ) (hy : y ∈ Set.Icc 0 LΩ) (ht : t ∈ Set.Icc 0 T) :
    derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t =
      iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T) (x, y, t) ![e₃] := by
  rw [← iteratedDerivWithin_one]
  have h := iteratedDerivWithin_affine_const hφ hLΩ hT (uniqueDiffOn_Icc hT) (x, y, 0) e₃
    (mapsTo_affineT hx hy) 1 hn ht
  have heq : ∀ s, affineLine (x, y, 0) e₃ s = (x, y, s) := fun s ↦ by ext <;> simp [affineLine, e₃]
  simpa [heq, show (fun _ : Fin 1 ↦ e₃) = ![e₃] by funext i; fin_cases i; rfl] using h

private lemma laplacianWithinφ_eq {φ : (ℝ × ℝ × ℝ) → ℝ} {LΩ T : ℝ} {n : ℕ}
    (hφ : ContDiffOn ℝ n φ (Box3 LΩ T)) (hn : 2 ≤ n) (hLΩ : 0 < LΩ) (hT : 0 < T)
    {x y t : ℝ} (hx : x ∈ Set.Icc 0 LΩ) (hy : y ∈ Set.Icc 0 LΩ) (ht : t ∈ Set.Icc 0 T) :
    laplacianWithinφ φ LΩ x y t =
      iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (x, y, t) ![e₁, e₁] +
        iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (x, y, t) ![e₂, e₂] := by
  have h1 := iteratedDerivWithin_affine_const hφ hLΩ hT (uniqueDiffOn_Icc hLΩ) (0, y, t) e₁
    (mapsTo_affineX hy ht) 2 hn hx
  have h2 := iteratedDerivWithin_affine_const hφ hLΩ hT (uniqueDiffOn_Icc hLΩ) (x, 0, t) e₂
    (mapsTo_affineY hx ht) 2 hn hy
  have heqx : ∀ ξ, affineLine (0, y, t) e₁ ξ = (ξ, y, t) := fun ξ ↦ by ext <;> simp [affineLine, e₁]
  have heqy : ∀ η, affineLine (x, 0, t) e₂ η = (x, η, t) := fun η ↦ by ext <;> simp [affineLine, e₂]
  simp only [heqx, heqy,
    show (fun _ : Fin 2 ↦ e₁) = ![e₁, e₁] by funext i; fin_cases i <;> rfl,
    show (fun _ : Fin 2 ↦ e₂) = ![e₂, e₂] by funext i; fin_cases i <;> rfl] at h1 h2
  rw [laplacianWithinφ, h1, h2]

private lemma exists_nonneg_bound_on_box {LΩ T : ℝ} {g : (ℝ × ℝ × ℝ) → ℝ}
    (hg : ContinuousOn g (Box3 LΩ T)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Box3 LΩ T, |g p| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).bddAbove_image hg.abs
  exact ⟨max M 0, le_max_right M 0, fun p hp ↦
    le_trans (hM (Set.mem_image_of_mem _ hp)) (le_max_left M 0)⟩

end BoxCalculus

/-- Compactness bound on the temporal derivative `∂_t φ` along any classical
`IsAllenCahnSolution` on `[0, LΩ]^2 × [0, T]`. -/
theorem IsAllenCahnSolution.exists_deriv_t_bound
    {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsAllenCahnSolution LΩ T ε mob φ) :
    ∃ Mt : ℝ, 0 ≤ Mt ∧ ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt := by
  have hS := uniqueDiffOn_box hφ.LΩ_pos hφ.T_pos
  obtain ⟨Mt, hMt_nn, hMt⟩ := exists_nonneg_bound_on_box
    (continuousOn_iteratedFDerivWithin_apply hφ.contDiff hS (by norm_num) ![e₃])
  refine ⟨Mt, hMt_nn, fun x hx y hy t ht ↦ ?_⟩
  rw [derivWithin_t_eq hφ.contDiff (by norm_num) hφ.LΩ_pos hφ.T_pos hx hy ht]
  exact hMt (x, y, t) ⟨hx, hy, ht⟩

/-! ### Boundary Third Normal Derivatives and Section 3 Regularity Bounds -/

private lemma boundary_third_deriv_x_edge {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ)
    (hcd3 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ φ (p.1, p.2.1, p.2.2)) (Box3 LΩ T))
    (hmbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |φ (x, y, t)| ≤ 1)
    (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1) 1))
    (hmob_pos : ∀ ρ ∈ Set.Icc (-1) 1, 0 < mob ρ) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc 0 LΩ)
    (hneum : ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x₀ = 0)
    {y t : ℝ} (hy : y ∈ Set.Icc 0 LΩ) (ht : t ∈ Set.Icc 0 T) :
    iteratedDerivWithin 3 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x₀ = 0 := by
  have hS := uniqueDiffOn_box hφ.LΩ_pos hφ.T_pos
  have hclos := subset_closure_interior_box hφ.LΩ_pos hφ.T_pos
  have hp : (x₀, y, t) ∈ Box3 LΩ T := ⟨hx₀, hy, ht⟩
  have heq_t : ∀ r, affineLine (x₀, y, 0) e₃ r = (x₀, y, r) := fun r ↦ by
    ext <;> simp [affineLine, e₃]
  have heq_x : ∀ ξ, affineLine (0, y, t) e₁ ξ = (ξ, y, t) := fun ξ ↦ by
    ext <;> simp [affineLine, e₁]
  have heq_y : ∀ η, affineLine (x₀, 0, t) e₂ η = (x₀, η, t) := fun η ↦ by
    ext <;> simp [affineLine, e₂]
  have h_tx : iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (x₀, y, t) ![e₃, e₁] = 0 := by
    have hd1 := hasDerivWithinAt_iteratedFDerivWithin_comp_affine hcd3 hS
      (by norm_num) ![e₁] (affineLine (x₀, y, 0) e₃) (mapsTo_affineT hx₀ hy) ht
    have hfin : Fin.cons ((affineLine (x₀, y, 0) e₃).contLinear 1) ![e₁] = ![e₃, e₁] := by
      rw [affineLine_contLinear_one]; funext i; fin_cases i <;> rfl
    rw [heq_t, hfin] at hd1
    have hzero : Set.EqOn (fun r ↦ iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T)
        (affineLine (x₀, y, 0) e₃ r) ![e₁]) (fun _ ↦ 0) (Set.Icc 0 T) := fun r hr ↦ by
      dsimp only; rw [heq_t, ← derivWithin_x_eq hcd3 (by norm_num) hφ.LΩ_pos hφ.T_pos hx₀ hy hr]
      exact hneum y hy r hr
    have hzero' : HasFDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (ContinuousLinearMap.toSpanSingleton ℝ
        (iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (x₀, y, t) ![e₃, e₁])) (Set.Icc 0 T) t :=
      hd1.congr hzero.symm (hzero.symm ht)
    simpa using DFunLike.congr_fun ((uniqueDiffOn_Icc hφ.T_pos t ht).eq hzero'
      (hasDerivWithinAt_const t (Set.Icc 0 T) 0).hasFDerivWithinAt) 1
  have h_xt : iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (x₀, y, t) ![e₁, e₃] = 0 := by
    rw [iteratedFDerivWithin_two_symm (hcd3.of_le (by norm_num)) hS hclos hp e₁ e₃, h_tx]
  have h_yyx : iteratedFDerivWithin ℝ 3 φ (Box3 LΩ T) (x₀, y, t) ![e₂, e₂, e₁] = 0 := by
    have hd2 := secondDerivWithin_iteratedFDerivWithin_comp_affine hcd3 hS
      (uniqueDiffOn_Icc hφ.LΩ_pos) (by norm_num) ![e₁] (affineLine (x₀, 0, t) e₂)
      (mapsTo_affineY hx₀ ht) hy
    have hfin2 : Fin.cons ((affineLine (x₀, 0, t) e₂).contLinear 1)
        (Fin.cons ((affineLine (x₀, 0, t) e₂).contLinear 1) ![e₁]) = ![e₂, e₂, e₁] := by
      rw [affineLine_contLinear_one]; funext i; fin_cases i <;> rfl
    rw [heq_y, hfin2] at hd2
    have hcongr_y : Set.EqOn (fun η ↦ iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T)
        (affineLine (x₀, 0, t) e₂ η) ![e₁]) (fun _ ↦ 0) (Set.Icc 0 LΩ) := fun η hη ↦ by
      dsimp only; rw [heq_y, ← derivWithin_x_eq hcd3 (by norm_num) hφ.LΩ_pos hφ.T_pos hx₀ hη ht]
      exact hneum η hη t ht
    rw [← hd2, iteratedDerivWithin_congr hcongr_y hy]; simp
  have h_xyy : iteratedFDerivWithin ℝ 3 φ (Box3 LΩ T) (x₀, y, t) ![e₁, e₂, e₂] = 0 := by
    rw [iteratedFDerivWithin_three_symm_left hcd3 hS hclos hp e₁ e₂ e₂,
      iteratedFDerivWithin_three_symm_right hcd3 hS hclos hp e₂ e₁ e₂, h_yyx]
  have hx_deriv_zero : HasDerivWithinAt (fun ξ ↦ φ (ξ, y, t)) 0 (Set.Icc 0 LΩ) x₀ := by
    have hd := hasDerivWithinAt_iteratedFDerivWithin_comp_affine hcd3 hS
      (by norm_num) ![] (affineLine (0, y, t) e₁) (mapsTo_affineX hy ht) hx₀
    have hfin : Fin.cons ((affineLine (0, y, t) e₁).contLinear 1) ![] = ![e₁] := by
      rw [affineLine_contLinear_one]; funext i; fin_cases i; rfl
    have hfun : (fun r ↦ iteratedFDerivWithin ℝ 0 φ (Box3 LΩ T) (affineLine (0, y, t) e₁ r) ![]) =
        fun ξ ↦ φ (ξ, y, t) := by ext ξ; simp [heq_x]
    rwa [hfun, heq_x, hfin, ← derivWithin_x_eq hcd3 (by norm_num) hφ.LΩ_pos hφ.T_pos hx₀ hy ht,
      hneum y hy t ht] at hd
  have hmob_deriv : HasDerivWithinAt (fun ξ ↦ -mob (φ (ξ, y, t))) 0 (Set.Icc 0 LΩ) x₀ := by
    have hdiff_m : DifferentiableWithinAt ℝ mob (Set.Icc (-1 : ℝ) 1) (φ (x₀, y, t)) :=
      (hmob_diff.differentiableOn one_ne_zero) _ (abs_le.1 (hmbp x₀ hx₀ y hy t ht))
    have hm_comp : HasDerivWithinAt (fun ξ ↦ mob (φ (ξ, y, t))) 0 (Set.Icc 0 LΩ) x₀ := by
      simpa only [Function.comp_def, mul_zero] using hdiff_m.hasDerivWithinAt.comp x₀
        hx_deriv_zero (fun ξ hξ ↦ abs_le.1 (hmbp ξ hξ y hy t ht))
    convert hm_comp.const_mul (-1 : ℝ) using 1 <;> [ext ξ; skip] <;> ring
  have hder_x : ∀ {k : ℕ} (hk : k + 1 ≤ 3) (w : Fin k → ℝ × ℝ × ℝ), HasDerivWithinAt
      (fun ξ ↦ iteratedFDerivWithin ℝ k φ (Box3 LΩ T) (affineLine (0, y, t) e₁ ξ) w)
      (iteratedFDerivWithin ℝ (k + 1) φ (Box3 LΩ T) (x₀, y, t) (Fin.cons e₁ w))
      (Set.Icc 0 LΩ) x₀ := fun hk w ↦ by
    have hd := hasDerivWithinAt_iteratedFDerivWithin_comp_affine hcd3 hS hk w
      (affineLine (0, y, t) e₁) (mapsTo_affineX hy ht) hx₀
    rwa [heq_x, affineLine_contLinear_one] at hd
  have hxx_deriv : HasDerivWithinAt
      (fun ξ ↦ iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (affineLine (0, y, t) e₁ ξ) ![e₁, e₁])
      (iteratedFDerivWithin ℝ 3 φ (Box3 LΩ T) (x₀, y, t) ![e₁, e₁, e₁]) (Set.Icc 0 LΩ) x₀ := by
    simpa only [show Fin.cons e₁ ![e₁, e₁] = ![e₁, e₁, e₁] by funext i; fin_cases i <;> rfl]
      using hder_x (by norm_num) ![e₁, e₁]
  have hyy_deriv : HasDerivWithinAt
      (fun ξ ↦ iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (affineLine (0, y, t) e₁ ξ) ![e₂, e₂])
      0 (Set.Icc 0 LΩ) x₀ := by
    simpa only [show Fin.cons e₁ ![e₂, e₂] = ![e₁, e₂, e₂] by funext i; fin_cases i <;> rfl,
      h_xyy] using hder_x (by norm_num) ![e₂, e₂]
  have hF'_deriv :
      HasDerivWithinAt (fun ξ ↦ doubleWellDeriv (φ (ξ, y, t))) 0 (Set.Icc 0 LΩ) x₀ := by
    simpa only [Function.comp_def, mul_zero] using
      (hasDerivAt_doubleWellDeriv (φ (x₀, y, t))).comp_hasDerivWithinAt x₀ hx_deriv_zero
  have hrhs_deriv : HasDerivWithinAt (fun ξ ↦ -mob (φ (ξ, y, t)) *
        (-ε ^ 2 * (iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (affineLine (0, y, t) e₁ ξ) ![e₁, e₁] +
          iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (affineLine (0, y, t) e₁ ξ) ![e₂, e₂]) +
          doubleWellDeriv (φ (ξ, y, t)))) (ε ^ 2 * mob (φ (x₀, y, t)) *
        iteratedFDerivWithin ℝ 3 φ (Box3 LΩ T) (x₀, y, t) ![e₁, e₁, e₁]) (Set.Icc 0 LΩ) x₀ := by
    convert hmob_deriv.mul (((hxx_deriv.add hyy_deriv).const_mul (-ε ^ 2)).add hF'_deriv) using 1
    ring
  have hlhs_deriv : HasDerivWithinAt (fun ξ ↦ iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T)
        (affineLine (0, y, t) e₁ ξ) ![e₃]) 0 (Set.Icc 0 LΩ) x₀ := by
    simpa only [show Fin.cons e₁ ![e₃] = ![e₁, e₃] by funext i; fin_cases i <;> rfl, h_xt]
      using hder_x (by norm_num) ![e₃]
  have hpde_eq : Set.EqOn
      (fun ξ ↦ iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T) (affineLine (0, y, t) e₁ ξ) ![e₃])
      (fun ξ ↦ -mob (φ (ξ, y, t)) *
        (-ε ^ 2 * (iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (affineLine (0, y, t) e₁ ξ) ![e₁, e₁] +
          iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (affineLine (0, y, t) e₁ ξ) ![e₂, e₂]) +
          doubleWellDeriv (φ (ξ, y, t)))) (Set.Icc 0 LΩ) := fun ξ hξ ↦ by
    dsimp only; rw [heq_x, ← derivWithin_t_eq hcd3 (by norm_num) hφ.LΩ_pos hφ.T_pos hξ hy ht,
      ← laplacianWithinφ_eq hcd3 (by norm_num) hφ.LΩ_pos hφ.T_pos hξ hy ht]
    exact hφ.pde ξ hξ y hy t ht
  have hlhs' : HasFDerivWithinAt (fun ξ ↦ -mob (φ (ξ, y, t)) *
        (-ε ^ 2 * (iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (affineLine (0, y, t) e₁ ξ) ![e₁, e₁] +
          iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (affineLine (0, y, t) e₁ ξ) ![e₂, e₂]) +
          doubleWellDeriv (φ (ξ, y, t))))
      (ContinuousLinearMap.toSpanSingleton ℝ 0) (Set.Icc 0 LΩ) x₀ :=
    hlhs_deriv.congr hpde_eq.symm (hpde_eq.symm hx₀)
  have hzero_eq : (0 : ℝ) = ε ^ 2 * mob (φ (x₀, y, t)) *
      iteratedFDerivWithin ℝ 3 φ (Box3 LΩ T) (x₀, y, t) ![e₁, e₁, e₁] := by
    simpa using DFunLike.congr_fun
      ((uniqueDiffOn_Icc hφ.LΩ_pos x₀ hx₀).eq hlhs' hrhs_deriv.hasFDerivWithinAt) 1
  have hx3 := iteratedDerivWithin_affine_const hcd3 hφ.LΩ_pos hφ.T_pos
    (uniqueDiffOn_Icc hφ.LΩ_pos) (0, y, t) e₁ (mapsTo_affineX hy ht) 3 le_rfl hx₀
  simp only [heq_x, show (fun _ : Fin 3 ↦ e₁) = ![e₁, e₁, e₁] by funext i; fin_cases i <;> rfl]
    at hx3
  rw [hx3]
  rcases mul_eq_zero.1 hzero_eq.symm with h12 | h3
  · exact absurd h12 (mul_ne_zero (pow_ne_zero 2 hφ.eps_pos.ne')
      (hmob_pos (φ (x₀, y, t)) (abs_le.1 (hmbp x₀ hx₀ y hy t ht))).ne')
  · exact h3

/-- Along an `IsAllenCahnSolution` with joint `C^3` space–time regularity, full-time bound
`|φ| ≤ 1`, and `C^1` strictly positive mobility on `[-1, 1]`, the third normal spatial derivatives
vanish identically on all four edges of `[0, LΩ] × [0, LΩ]`. -/
theorem IsAllenCahnSolution.boundary_third_deriv_eq_zero
    {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ)
    (hcd3 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ φ (p.1, p.2.1, p.2.2))
      (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ ×ˢ Set.Icc 0 T))
    (hmbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |φ (x, y, t)| ≤ 1)
    (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1) 1))
    (hmob_pos : ∀ ρ ∈ Set.Icc (-1) 1, 0 < mob ρ) :
    (∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      iteratedDerivWithin 3 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) 0 = 0) ∧
    (∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      iteratedDerivWithin 3 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) LΩ = 0) ∧
    (∀ x ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      iteratedDerivWithin 3 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) 0 = 0) ∧
    (∀ x ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      iteratedDerivWithin 3 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) LΩ = 0) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 LΩ := Set.left_mem_Icc.2 hφ.LΩ_pos.le
  have hL : LΩ ∈ Set.Icc 0 LΩ := Set.right_mem_Icc.2 hφ.LΩ_pos.le
  have hcd3_sw : ContDiffOn ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ φ (p.2.1, p.1, p.2.2)) (Box3 LΩ T) := by
    let sw : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
      { toFun := fun p ↦ (p.2.1, p.1, p.2.2), map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, cont := by fun_prop }
    exact hcd3.comp sw.contDiff.contDiffOn fun ⟨x, y, t⟩ ⟨hx, hy, ht⟩ ↦ ⟨hy, hx, ht⟩
  have hmbp_sw : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |φ (y, x, t)| ≤ 1 := fun x hx y hy t ht ↦ hmbp y hy x hx t ht
  exact ⟨fun y hy t ht ↦
      boundary_third_deriv_x_edge hφ hcd3 hmbp hmob_diff hmob_pos h0 hφ.neumann_left hy ht,
    fun y hy t ht ↦
      boundary_third_deriv_x_edge hφ hcd3 hmbp hmob_diff hmob_pos hL hφ.neumann_right hy ht,
    fun x hx t ht ↦ boundary_third_deriv_x_edge hφ.swap_xy hcd3_sw hmbp_sw hmob_diff hmob_pos
      h0 hφ.swap_xy.neumann_left hx ht,
    fun x hx t ht ↦ boundary_third_deriv_x_edge hφ.swap_xy hcd3_sw hmbp_sw hmob_diff hmob_pos
      hL hφ.swap_xy.neumann_right hx ht⟩

private lemma secondDerivWithin_t_secondSpace
    {φ : (ℝ × ℝ × ℝ) → ℝ} {LΩ T : ℝ} (hφ : ContDiffOn ℝ 4 φ (Box3 LΩ T))
    (hLΩ : 0 < LΩ) (hT : 0 < T) (v : ℝ × ℝ × ℝ) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 LΩ) (hy : y ∈ Set.Icc 0 LΩ) :
    ContDiffOn ℝ 2
        (fun s ↦ iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (affineLine (x, y, 0) e₃ s) ![v, v])
        (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 2
          (fun s ↦ iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (affineLine (x, y, 0) e₃ s) ![v, v])
          (Set.Icc 0 T) t =
        iteratedFDerivWithin ℝ 4 φ (Box3 LΩ T) (x, y, t) ![e₃, e₃, v, v] := by
  have hS := uniqueDiffOn_box hLΩ hT
  let ev : ((ℝ × ℝ × ℝ) [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ × ℝ × ℝ) ℝ ![v, v]
  have hline_cd : ContDiffOn ℝ 2 (affineLine (x, y, 0) e₃) (Set.Icc 0 T) := by
    have hfn : (affineLine (x, y, 0) e₃ : ℝ → ℝ × ℝ × ℝ) = fun r ↦ (x, y, r) := by
      ext r <;> simp [affineLine, e₃]
    rw [hfn]; fun_prop
  refine ⟨fun s hs ↦ (((hφ _ (mapsTo_affineT hx hy hs)).iteratedFDerivWithin_right
    hS (by norm_num) (mapsTo_affineT hx hy hs)).continuousLinearMap_comp ev).comp s
    (hline_cd s hs) (mapsTo_affineT hx hy), fun t ht ↦ ?_⟩
  have hd := secondDerivWithin_iteratedFDerivWithin_comp_affine hφ hS (uniqueDiffOn_Icc hT)
    (by norm_num) ![v, v] (affineLine (x, y, 0) e₃) (mapsTo_affineT hx hy) ht
  have heqt : affineLine (x, y, 0) e₃ t = (x, y, t) := by ext <;> simp [affineLine, e₃]
  have hfin : Fin.cons ((affineLine (x, y, 0) e₃).contLinear 1)
      (Fin.cons ((affineLine (x, y, 0) e₃).contLinear 1) ![v, v]) = ![e₃, e₃, v, v] := by
    rw [affineLine_contLinear_one]; funext i; fin_cases i <;> rfl
  rwa [heqt, hfin] at hd

/-- Any joint `C^4` space–time function on `[0, LΩ]^2 × [0, T]` satisfies
`HasSection3Regularity LΩ T φ`. -/
theorem HasSection3Regularity.of_contDiffOn_four {LΩ T : ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hLΩ : 0 < LΩ) (hT : 0 < T)
    (hφ : ContDiffOn ℝ 4 (fun p : ℝ × ℝ × ℝ ↦ φ (p.1, p.2.1, p.2.2))
      (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ ×ˢ Set.Icc 0 T)) :
    HasSection3Regularity LΩ T φ := by
  have hS := uniqueDiffOn_box hLΩ hT
  have heqt : ∀ x y s, affineLine (x, y, 0) e₃ s = (x, y, s) := fun x y s ↦ by
    ext <;> simp [affineLine, e₃]
  have heqx : ∀ y t ξ, affineLine (0, y, t) e₁ ξ = (ξ, y, t) := fun y t ξ ↦ by
    ext <;> simp [affineLine, e₁]
  have heqy : ∀ x t η, affineLine (x, 0, t) e₂ η = (x, η, t) := fun x t η ↦ by
    ext <;> simp [affineLine, e₂]
  obtain ⟨Mx4, hMx4_nn, hMx4⟩ := exists_nonneg_bound_on_box
    (continuousOn_iteratedFDerivWithin_apply hφ hS (by norm_num) ![e₁, e₁, e₁, e₁])
  obtain ⟨My4, hMy4_nn, hMy4⟩ := exists_nonneg_bound_on_box
    (continuousOn_iteratedFDerivWithin_apply hφ hS (by norm_num) ![e₂, e₂, e₂, e₂])
  obtain ⟨Mt2Lap, hMt2Lap_nn, hMt2Lap⟩ := exists_nonneg_bound_on_box
    ((continuousOn_iteratedFDerivWithin_apply hφ hS (by norm_num) ![e₃, e₃, e₁, e₁]).add
      (continuousOn_iteratedFDerivWithin_apply hφ hS (by norm_num) ![e₃, e₃, e₂, e₂]))
  refine ⟨hφ.of_le (by norm_num),
    fun y hy t ht ↦ hφ.comp (f := fun ξ : ℝ ↦ (ξ, y, t)) (by fun_prop) fun ξ hξ ↦ ⟨hξ, hy, ht⟩,
    fun x hx t ht ↦ hφ.comp (f := fun η : ℝ ↦ (x, η, t)) (by fun_prop) fun η hη ↦ ⟨hx, hη, ht⟩,
    fun x hx y hy ↦ ?_, ⟨Mx4, hMx4_nn, fun x hx y hy t ht ↦ ?_⟩,
    ⟨My4, hMy4_nn, fun x hx y hy t ht ↦ ?_⟩, ⟨Mt2Lap, hMt2Lap_nn, fun x hx y hy t ht ↦ ?_⟩⟩
  · obtain ⟨hf1_cd, _⟩ := secondDerivWithin_t_secondSpace hφ hLΩ hT e₁ hx hy
    obtain ⟨hf2_cd, _⟩ := secondDerivWithin_t_secondSpace hφ hLΩ hT e₂ hx hy
    refine (hf1_cd.add hf2_cd).congr fun s hs ↦ ?_
    simp only [heqt]
    exact laplacianWithinφ_eq hφ (by norm_num) hLΩ hT hx hy hs
  · have hx4_eq := iteratedDerivWithin_affine_const hφ hLΩ hT (uniqueDiffOn_Icc hLΩ) (0, y, t) e₁
      (mapsTo_affineX hy ht) 4 le_rfl hx
    simp only [heqx, show (fun _ : Fin 4 ↦ e₁) = ![e₁, e₁, e₁, e₁] by funext i; fin_cases i <;> rfl]
      at hx4_eq
    rw [hx4_eq]; exact hMx4 (x, y, t) ⟨hx, hy, ht⟩
  · have hy4_eq := iteratedDerivWithin_affine_const hφ hLΩ hT (uniqueDiffOn_Icc hLΩ) (x, 0, t) e₂
      (mapsTo_affineY hx ht) 4 le_rfl hy
    simp only [heqy, show (fun _ : Fin 4 ↦ e₂) = ![e₂, e₂, e₂, e₂] by funext i; fin_cases i <;> rfl]
      at hy4_eq
    rw [hy4_eq]; exact hMy4 (x, y, t) ⟨hx, hy, ht⟩
  · obtain ⟨hf1_cd, hd1⟩ := secondDerivWithin_t_secondSpace hφ hLΩ hT e₁ hx hy
    obtain ⟨hf2_cd, hd2⟩ := secondDerivWithin_t_secondSpace hφ hLΩ hT e₂ hx hy
    have hcongr_lap : Set.EqOn (fun s ↦ laplacianWithinφ φ LΩ x y s)
        ((fun s ↦ iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (affineLine (x, y, 0) e₃ s) ![e₁, e₁]) +
          fun s ↦ iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (affineLine (x, y, 0) e₃ s) ![e₂, e₂])
        (Set.Icc 0 T) := fun s hs ↦ by
      simp only [Pi.add_apply, heqt]
      exact laplacianWithinφ_eq hφ (by norm_num) hLΩ hT hx hy hs
    rw [iteratedDerivWithin_congr hcongr_lap ht,
      iteratedDerivWithin_add ht (uniqueDiffOn_Icc hT) (hf1_cd t ht) (hf2_cd t ht),
      hd1 t ht, hd2 t ht]
    exact hMt2Lap (x, y, t) ⟨hx, hy, ht⟩

/-- Compactness bounds on all space–time derivatives appearing in the Section 3 numerical error
analysis under `HasSection3Regularity LΩ T φ` (without imposing `∂_t^4 φ`). -/
theorem IsAllenCahnSolution.exists_derivative_bounds
    {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsAllenCahnSolution LΩ T ε mob φ)
    (hreg : HasSection3Regularity LΩ T φ) :
    ∃ Mt1 Mt2 Mt3 Mx2 My2 Mx4 My4 Mt2Lap : ℝ,
      0 ≤ Mt1 ∧ 0 ≤ Mt2 ∧ 0 ≤ Mt3 ∧ 0 ≤ Mx2 ∧ 0 ≤ My2 ∧ 0 ≤ Mx4 ∧ 0 ≤ My4 ∧ 0 ≤ Mt2Lap ∧
      ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
        |derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt1 ∧
        |iteratedDerivWithin 2 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt2 ∧
        |iteratedDerivWithin 3 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt3 ∧
        |iteratedDerivWithin 2 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x| ≤ Mx2 ∧
        |iteratedDerivWithin 2 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y| ≤ My2 ∧
        |iteratedDerivWithin 4 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x| ≤ Mx4 ∧
        |iteratedDerivWithin 4 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y| ≤ My4 ∧
        |iteratedDerivWithin 2 (fun s ↦ laplacianWithinφ φ LΩ x y s) (Set.Icc 0 T) t| ≤ Mt2Lap := by
  have hS := uniqueDiffOn_box hφ.LΩ_pos hφ.T_pos
  have hcd3 := hreg.contDiff_three
  obtain ⟨Mt1, hMt1_nn, hMt1⟩ := exists_nonneg_bound_on_box
    (continuousOn_iteratedFDerivWithin_apply hcd3 hS (by norm_num) ![e₃])
  obtain ⟨Mt2, hMt2_nn, hMt2⟩ := exists_nonneg_bound_on_box
    (continuousOn_iteratedFDerivWithin_apply hcd3 hS (by norm_num) ![e₃, e₃])
  obtain ⟨Mt3, hMt3_nn, hMt3⟩ := exists_nonneg_bound_on_box
    (continuousOn_iteratedFDerivWithin_apply hcd3 hS (by norm_num) ![e₃, e₃, e₃])
  obtain ⟨Mx2, hMx2_nn, hMx2⟩ := exists_nonneg_bound_on_box
    (continuousOn_iteratedFDerivWithin_apply hcd3 hS (by norm_num) ![e₁, e₁])
  obtain ⟨My2, hMy2_nn, hMy2⟩ := exists_nonneg_bound_on_box
    (continuousOn_iteratedFDerivWithin_apply hcd3 hS (by norm_num) ![e₂, e₂])
  obtain ⟨Mx4, hMx4_nn, hMx4⟩ := hreg.bdd_x_four
  obtain ⟨My4, hMy4_nn, hMy4⟩ := hreg.bdd_y_four
  obtain ⟨Mt2Lap, hMt2Lap_nn, hMt2Lap⟩ := hreg.bdd_lap_t2
  refine ⟨Mt1, Mt2, Mt3, Mx2, My2, Mx4, My4, Mt2Lap, hMt1_nn, hMt2_nn, hMt3_nn, hMx2_nn, hMy2_nn,
    hMx4_nn, hMy4_nn, hMt2Lap_nn, fun x hx y hy t ht ↦ ?_⟩
  have hp : (x, y, t) ∈ Box3 LΩ T := ⟨hx, hy, ht⟩
  have heqt : ∀ s, affineLine (x, y, 0) e₃ s = (x, y, s) := fun s ↦ by
    ext <;> simp [affineLine, e₃]
  have heqx : ∀ ξ, affineLine (0, y, t) e₁ ξ = (ξ, y, t) := fun ξ ↦ by
    ext <;> simp [affineLine, e₁]
  have heqy : ∀ η, affineLine (x, 0, t) e₂ η = (x, η, t) := fun η ↦ by
    ext <;> simp [affineLine, e₂]
  have ht2_eq := iteratedDerivWithin_affine_const hcd3 hφ.LΩ_pos hφ.T_pos
    (uniqueDiffOn_Icc hφ.T_pos) (x, y, 0) e₃ (mapsTo_affineT hx hy) 2 (by norm_num) ht
  have ht3_eq := iteratedDerivWithin_affine_const hcd3 hφ.LΩ_pos hφ.T_pos
    (uniqueDiffOn_Icc hφ.T_pos) (x, y, 0) e₃ (mapsTo_affineT hx hy) 3 le_rfl ht
  have hx2_eq := iteratedDerivWithin_affine_const hcd3 hφ.LΩ_pos hφ.T_pos
    (uniqueDiffOn_Icc hφ.LΩ_pos) (0, y, t) e₁ (mapsTo_affineX hy ht) 2 (by norm_num) hx
  have hy2_eq := iteratedDerivWithin_affine_const hcd3 hφ.LΩ_pos hφ.T_pos
    (uniqueDiffOn_Icc hφ.LΩ_pos) (x, 0, t) e₂ (mapsTo_affineY hx ht) 2 (by norm_num) hy
  simp only [heqt, heqx, heqy,
    show (fun _ : Fin 2 ↦ e₃) = ![e₃, e₃] by funext i; fin_cases i <;> rfl,
    show (fun _ : Fin 3 ↦ e₃) = ![e₃, e₃, e₃] by funext i; fin_cases i <;> rfl,
    show (fun _ : Fin 2 ↦ e₁) = ![e₁, e₁] by funext i; fin_cases i <;> rfl,
    show (fun _ : Fin 2 ↦ e₂) = ![e₂, e₂] by funext i; fin_cases i <;> rfl]
    at ht2_eq ht3_eq hx2_eq hy2_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, hMx4 x hx y hy t ht, hMy4 x hx y hy t ht, hMt2Lap x hx y hy t ht⟩
  · rw [derivWithin_t_eq hcd3 (by norm_num) hφ.LΩ_pos hφ.T_pos hx hy ht]; exact hMt1 _ hp
  · rw [ht2_eq]; exact hMt2 _ hp
  · rw [ht3_eq]; exact hMt3 _ hp
  · rw [hx2_eq]; exact hMx2 _ hp
  · rw [hy2_eq]; exact hMy2 _ hp

/-! ### Continuous Energy Dissipation Law -/

private lemma continuousOn_intervalIntegral_of_continuousOn_prod {g : ℝ → ℝ → ℝ} {LΩ : ℝ}
    (hLΩ : 0 ≤ LΩ) (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ)) :
    ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..LΩ, g x y) (Set.Icc 0 LΩ) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hg.abs
  intro x₀ hx₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ C) ?_ ?_
    intervalIntegrable_const ?_
  · refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_; rw [Set.uIoc_of_le hLΩ]
    have hgx : ContinuousOn (fun y ↦ g x y) (Set.Icc 0 LΩ) :=
      hg.comp (f := fun y : ℝ ↦ (x, y)) (by fun_prop) fun y hy ↦ Set.mk_mem_prod hx hy
    exact (hgx.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · refine eventually_nhdsWithin_of_forall fun x hx ↦ Filter.Eventually.of_forall fun y hy ↦ ?_
    rw [Set.uIoc_of_le hLΩ] at hy; rw [Real.norm_eq_abs]
    exact hC (Set.mem_image_of_mem _ (Set.mk_mem_prod hx (Set.Ioc_subset_Icc_self hy)))
  · refine Filter.Eventually.of_forall fun y hy ↦ ?_; rw [Set.uIoc_of_le hLΩ] at hy
    exact (hg (x₀, y) (Set.mk_mem_prod hx₀ (Set.Ioc_subset_Icc_self hy))).comp
      (f := fun x : ℝ ↦ (x, y)) (by fun_prop) fun x hx ↦
        Set.mk_mem_prod hx (Set.Ioc_subset_Icc_self hy)

private lemma intervalIntegral_swap_of_continuousOn {g : ℝ → ℝ → ℝ} {LΩ : ℝ} (hLΩ : 0 ≤ LΩ)
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ)) :
    (∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ, g x y) =
      ∫ y in (0 : ℝ)..LΩ, ∫ x in (0 : ℝ)..LΩ, g x y := by
  simp_rw [intervalIntegral.integral_of_le hLΩ]
  have hint : MeasureTheory.Integrable (Function.uncurry g)
      ((MeasureTheory.volume.restrict (Set.Ioc 0 LΩ)).prod
        (MeasureTheory.volume.restrict (Set.Ioc 0 LΩ))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma hasDerivWithinAt_intervalIntegral_of_deriv_le
    {F F' : ℝ → ℝ → ℝ} {LΩ T t₀ B : ℝ} (hLΩ : 0 ≤ LΩ) (ht₀ : t₀ ∈ Set.Icc 0 T)
    (hF_cont : ∀ t ∈ Set.Icc 0 T, ContinuousOn (F t) (Set.Icc 0 LΩ))
    (hF'_cont : ContinuousOn (F' t₀) (Set.Icc 0 LΩ))
    (h_diff : ∀ x ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ F s x) (F' t x) (Set.Icc 0 T) t)
    (h_bound : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 LΩ, |F' t x| ≤ B) :
    HasDerivWithinAt (fun t ↦ ∫ x in (0 : ℝ)..LΩ, F t x)
      (∫ x in (0 : ℝ)..LΩ, F' t₀ x) (Set.Icc 0 T) t₀ := by
  have hlip : ∀ x ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |F t x - F t₀ x| ≤ B * |t - t₀| := by
    intro x hx t ht
    simpa only [Real.norm_eq_abs, mul_comm] using
      (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ h_diff x hx s hs) (fun s hs ↦ h_bound s hs x hx) ht₀ ht
  let G : ℝ → ℝ → ℝ := fun t x ↦ (t - t₀)⁻¹ * (F t x - F t₀ x) - F' t₀ x
  have hG_meas : ∀ᶠ t in 𝓝[Set.Icc 0 T \ {t₀}] t₀,
      MeasureTheory.AEStronglyMeasurable (G t) (MeasureTheory.volume.restrict (Set.Ioc 0 LΩ)) :=
    eventually_nhdsWithin_of_forall fun t ht ↦
      ((((hF_cont t ht.1).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc).sub (((hF_cont t₀ ht₀).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc) |>.const_mul _).sub
        ((hF'_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  have hG_bound : ∀ᶠ t in 𝓝[Set.Icc 0 T \ {t₀}] t₀,
      ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioc 0 LΩ), ‖G t x‖ ≤ B + |F' t₀ x| := by
    refine eventually_nhdsWithin_of_forall fun t ht ↦ (MeasureTheory.ae_restrict_iff'
      measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |(t - t₀)⁻¹ * (F t x - F t₀ x) - F' t₀ x|
        ≤ |(t - t₀)⁻¹ * (F t x - F t₀ x)| + |F' t₀ x| := abs_sub _ _
      _ = |t - t₀|⁻¹ * |F t x - F t₀ x| + |F' t₀ x| := by rw [abs_mul, abs_inv]
      _ ≤ B + |F' t₀ x| := by
          gcongr; rw [inv_mul_le_iff₀ (abs_pos.2 (sub_ne_zero.2 ht.2)), mul_comm]
          exact hlip x (Set.Ioc_subset_Icc_self hx) t ht.1
  have hbound_int : MeasureTheory.Integrable (fun x ↦ B + |F' t₀ x|)
      (MeasureTheory.volume.restrict (Set.Ioc 0 LΩ)) :=
    (MeasureTheory.integrableOn_const (by simp)).add
      (hF'_cont.abs.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hG_lim : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioc 0 LΩ),
      Filter.Tendsto (fun t ↦ G t x) (𝓝[Set.Icc 0 T \ {t₀}] t₀) (𝓝 0) := by
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun x hx ↦ ?_)
    have hG_eq : (fun t ↦ G t x) = fun t ↦ slope (fun s ↦ F s x) t₀ t - F' t₀ x := by
      ext t; simp [G, slope_def_field, mul_comm, div_eq_mul_inv]
    rw [hG_eq]
    simpa only [sub_self] using (hasDerivWithinAt_iff_tendsto_slope.1
      (h_diff x (Set.Ioc_subset_Icc_self hx) t₀ ht₀)).sub_const (F' t₀ x)
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ B + |F' t₀ x|) hG_meas hG_bound hbound_int hG_lim
  simp only [MeasureTheory.integral_zero] at htend
  have hF'_int : MeasureTheory.Integrable (F' t₀) (MeasureTheory.volume.restrict (Set.Ioc 0 LΩ)) :=
    hF'_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have htend_sub : Filter.Tendsto
      (fun t ↦ slope (fun s ↦ ∫ x in (0 : ℝ)..LΩ, F s x) t₀ t - ∫ x in (0 : ℝ)..LΩ, F' t₀ x)
      (𝓝[Set.Icc 0 T \ {t₀}] t₀) (𝓝 0) := by
    refine htend.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have hFt_int : MeasureTheory.Integrable (F t)
        (MeasureTheory.volume.restrict (Set.Ioc 0 LΩ)) :=
      (hF_cont t ht.1).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hFt0_int : MeasureTheory.Integrable (F t₀)
        (MeasureTheory.volume.restrict (Set.Ioc 0 LΩ)) :=
      (hF_cont t₀ ht₀).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hmul : MeasureTheory.Integrable (fun a ↦ (t - t₀)⁻¹ * (F t a - F t₀ a))
        (MeasureTheory.volume.restrict (Set.Ioc 0 LΩ)) :=
      (hFt_int.sub hFt0_int).const_mul (t - t₀)⁻¹
    simp only [G, slope_def_field, div_eq_mul_inv, mul_comm _ (t - t₀)⁻¹,
      intervalIntegral.integral_of_le hLΩ]
    rw [MeasureTheory.integral_sub hmul hF'_int, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub hFt_int hFt0_int]
  exact hasDerivWithinAt_iff_tendsto_slope.2 (tendsto_sub_nhds_zero_iff.1 htend_sub)

private lemma ibp_space_time_mixed {φ : (ℝ × ℝ × ℝ) → ℝ} {LΩ T : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Box3 LΩ T)) (hLΩ : 0 < LΩ) (hT : 0 < T)
    (g : ℝ →ᴬ[ℝ] (ℝ × ℝ × ℝ)) (hmaps : Set.MapsTo g (Set.Icc 0 LΩ) (Box3 LΩ T))
    (h0 : iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T) (g 0) ![g.contLinear 1] = 0)
    (hL : iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T) (g LΩ) ![g.contLinear 1] = 0) :
    (∫ s in (0 : ℝ)..LΩ, iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T) (g s) ![g.contLinear 1] *
        iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (g s) ![e₃, g.contLinear 1]) =
      -∫ s in (0 : ℝ)..LΩ,
        iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (g s) ![g.contLinear 1, g.contLinear 1] *
          iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T) (g s) ![e₃] := by
  have hS := uniqueDiffOn_box hLΩ hT
  have hclos := subset_closure_interior_box hLΩ hT
  set v := g.contLinear 1
  have hu_d : ∀ s ∈ [[(0 : ℝ), LΩ]],
      HasDerivWithinAt (fun r ↦ iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T) (g r) ![v])
        (iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (g s) ![v, v]) [[(0 : ℝ), LΩ]] s := by
    intro s hs; rw [Set.uIcc_of_le hLΩ.le] at hs ⊢
    have hd := hasDerivWithinAt_iteratedFDerivWithin_comp_affine hφ hS (by norm_num) ![v] g hmaps hs
    rwa [show Fin.cons v ![v] = ![v, v] by funext i; fin_cases i <;> rfl] at hd
  have hv_d : ∀ s ∈ [[(0 : ℝ), LΩ]],
      HasDerivWithinAt (fun r ↦ iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T) (g r) ![e₃])
        (iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (g s) ![e₃, v]) [[(0 : ℝ), LΩ]] s := by
    intro s hs; rw [Set.uIcc_of_le hLΩ.le] at hs ⊢
    have hd := hasDerivWithinAt_iteratedFDerivWithin_comp_affine hφ hS
      (by norm_num) ![e₃] g hmaps hs
    rwa [show Fin.cons v ![e₃] = ![v, e₃] by funext i; fin_cases i <;> rfl,
      iteratedFDerivWithin_two_symm hφ hS hclos (hmaps hs) v e₃] at hd
  have hu'_int : IntervalIntegrable (fun s ↦ iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (g s) ![v, v])
      MeasureTheory.volume 0 LΩ := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hLΩ.le]
    exact (continuousOn_iteratedFDerivWithin_apply hφ hS (by norm_num) ![v, v]).comp
      g.continuous.continuousOn hmaps
  have hv'_int : IntervalIntegrable (fun s ↦ iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (g s) ![e₃, v])
      MeasureTheory.volume 0 LΩ := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hLΩ.le]
    exact (continuousOn_iteratedFDerivWithin_apply hφ hS (by norm_num) ![e₃, v]).comp
      g.continuous.continuousOn hmaps
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hu_d hv_d hu'_int hv'_int, hL, h0]
  ring

private lemma integral_energy_deriv_algebra {LΩ ε : ℝ} (hLΩ : 0 < LΩ)
    {ux uy ut utx uty uxx uyy F'φ rhs : ℝ → ℝ → ℝ}
    (hcont_ux : ContinuousOn (fun p : ℝ × ℝ ↦ ux p.1 p.2) (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ))
    (hcont_uy : ContinuousOn (fun p : ℝ × ℝ ↦ uy p.1 p.2) (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ))
    (hcont_ut : ContinuousOn (fun p : ℝ × ℝ ↦ ut p.1 p.2) (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ))
    (hcont_utx : ContinuousOn (fun p : ℝ × ℝ ↦ utx p.1 p.2) (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ))
    (hcont_uty : ContinuousOn (fun p : ℝ × ℝ ↦ uty p.1 p.2) (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ))
    (hcont_uxx : ContinuousOn (fun p : ℝ × ℝ ↦ uxx p.1 p.2) (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ))
    (hcont_uyy : ContinuousOn (fun p : ℝ × ℝ ↦ uyy p.1 p.2) (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ))
    (hcont_F' : ContinuousOn (fun p : ℝ × ℝ ↦ F'φ p.1 p.2) (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ))
    (hibp_x : ∀ y ∈ Set.Icc 0 LΩ,
      (∫ x in (0 : ℝ)..LΩ, ux x y * utx x y) = -∫ x in (0 : ℝ)..LΩ, uxx x y * ut x y)
    (hibp_y : ∀ x ∈ Set.Icc 0 LΩ,
      (∫ y in (0 : ℝ)..LΩ, uy x y * uty x y) = -∫ y in (0 : ℝ)..LΩ, uyy x y * ut x y)
    (hpde : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ,
      (-ε ^ 2 * (uxx x y + uyy x y) + F'φ x y) * ut x y = -rhs x y) :
    (∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ,
        ε ^ 2 * (ux x y * utx x y + uy x y * uty x y) + F'φ x y * ut x y) =
      -∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ, rhs x y := by
  have hint_out : ∀ {f g : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ) →
      ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ) →
      IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..LΩ, f x y * g x y) MeasureTheory.volume 0 LΩ :=
    fun hf hg ↦ by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hLΩ.le]
      exact continuousOn_intervalIntegral_of_continuousOn_prod hLΩ.le (hf.mul hg)
  have hint_in : ∀ {f g : ℝ → ℝ → ℝ} (x : ℝ), x ∈ Set.Icc 0 LΩ →
      ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ) →
      ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ) →
      IntervalIntegrable (fun y ↦ f x y * g x y) MeasureTheory.volume 0 LΩ := fun x hx hf hg ↦ by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hLΩ.le]
    exact (hf.mul hg).comp (f := fun y : ℝ ↦ (x, y)) (by fun_prop) fun y hy ↦ Set.mk_mem_prod hx hy
  have hsplit : (∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ,
        ε ^ 2 * (ux x y * utx x y + uy x y * uty x y) + F'φ x y * ut x y) =
      ε ^ 2 * ((∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ, ux x y * utx x y) +
        (∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ, uy x y * uty x y)) +
      ∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ, F'φ x y * ut x y := by
    have hin : Set.EqOn
        (fun x ↦ ∫ y in (0 : ℝ)..LΩ,
          ε ^ 2 * (ux x y * utx x y + uy x y * uty x y) + F'φ x y * ut x y)
        (fun x ↦ ε ^ 2 * ((∫ y in (0 : ℝ)..LΩ, ux x y * utx x y) +
          (∫ y in (0 : ℝ)..LΩ, uy x y * uty x y)) +
          ∫ y in (0 : ℝ)..LΩ, F'φ x y * ut x y) [[(0 : ℝ), LΩ]] := by
      rw [Set.uIcc_of_le hLΩ.le]; intro x hx; dsimp only
      have h12 := (hint_in x hx hcont_ux hcont_utx).add (hint_in x hx hcont_uy hcont_uty)
      rw [intervalIntegral.integral_add (h12.const_mul (ε ^ 2))
          (hint_in x hx hcont_F' hcont_ut),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          (hint_in x hx hcont_ux hcont_utx) (hint_in x hx hcont_uy hcont_uty)]
    rw [intervalIntegral.integral_congr hin, intervalIntegral.integral_add
        (((hint_out hcont_ux hcont_utx).add (hint_out hcont_uy hcont_uty)).const_mul (ε ^ 2))
        (hint_out hcont_F' hcont_ut), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint_out hcont_ux hcont_utx) (hint_out hcont_uy hcont_uty)]
  have hterm_x : (∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ, ux x y * utx x y) =
      -∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ, uxx x y * ut x y := by
    rw [intervalIntegral_swap_of_continuousOn hLΩ.le (hcont_ux.mul hcont_utx)]
    have hc : Set.EqOn (fun y ↦ ∫ x in (0 : ℝ)..LΩ, ux x y * utx x y)
        (fun y ↦ -∫ x in (0 : ℝ)..LΩ, uxx x y * ut x y) [[(0 : ℝ), LΩ]] := by
      rw [Set.uIcc_of_le hLΩ.le]; exact hibp_x
    have hsw : ContinuousOn (fun p : ℝ × ℝ ↦ uxx p.2 p.1 * ut p.2 p.1)
        (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ) :=
      (hcont_uxx.mul hcont_ut).comp (f := fun p : ℝ × ℝ ↦ (p.2, p.1))
        (by fun_prop) fun p hp ↦ ⟨hp.2, hp.1⟩
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_neg,
      intervalIntegral_swap_of_continuousOn hLΩ.le hsw]
  have hterm_y : (∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ, uy x y * uty x y) =
      -∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ, uyy x y * ut x y := by
    have hc : Set.EqOn (fun x ↦ ∫ y in (0 : ℝ)..LΩ, uy x y * uty x y)
        (fun x ↦ -∫ y in (0 : ℝ)..LΩ, uyy x y * ut x y) [[(0 : ℝ), LΩ]] := by
      rw [Set.uIcc_of_le hLΩ.le]; exact hibp_y
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_neg]
  have ha := hint_out hcont_uxx hcont_ut
  have hb := hint_out hcont_uyy hcont_ut
  have hc := hint_out hcont_F' hcont_ut
  have hrhs_eq : (∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ, rhs x y) =
      ε ^ 2 * ((∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ, uxx x y * ut x y) +
        (∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ, uyy x y * ut x y)) -
      ∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ, F'φ x y * ut x y := by
    have hin : Set.EqOn (fun x ↦ ∫ y in (0 : ℝ)..LΩ, rhs x y)
        (fun x ↦ ε ^ 2 * ((∫ y in (0 : ℝ)..LΩ, uxx x y * ut x y) +
          (∫ y in (0 : ℝ)..LΩ, uyy x y * ut x y)) -
          ∫ y in (0 : ℝ)..LΩ, F'φ x y * ut x y) [[(0 : ℝ), LΩ]] := by
      rw [Set.uIcc_of_le hLΩ.le]; intro x hx; dsimp only
      have h1 := hint_in x hx hcont_uxx hcont_ut
      have h2 := hint_in x hx hcont_uyy hcont_ut
      have h3 := hint_in x hx hcont_F' hcont_ut
      have hcongr : Set.EqOn (rhs x)
          (fun y ↦ ε ^ 2 * (uxx x y * ut x y + uyy x y * ut x y) - F'φ x y * ut x y)
          [[(0 : ℝ), LΩ]] := by
        rw [Set.uIcc_of_le hLΩ.le]; intro y hy; linarith [hpde x hx y hy]
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_sub ((h1.add h2).const_mul (ε ^ 2)) h3,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2]
    rw [intervalIntegral.integral_congr hin,
      intervalIntegral.integral_sub ((ha.add hb).const_mul (ε ^ 2)) hc,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add ha hb]
  rw [hsplit, hterm_x, hterm_y, hrhs_eq]; ring

/-- Time derivative of `continuousFreeEnergy LΩ ε (fun p ↦ φ (p.1, p.2, s))` along an
`IsAllenCahnSolution` at any `t ∈ [0, T]`. -/
theorem hasDerivWithinAt_continuousFreeEnergy
    {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ continuousFreeEnergy LΩ ε (fun p ↦ φ (p.1, p.2, s)))
      (-∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ,
        mob (φ (x, y, t)) *
          (-ε ^ 2 * laplacianWithinφ φ LΩ x y t + doubleWellDeriv (φ (x, y, t))) ^ 2)
      (Set.Icc 0 T) t := by
  have hS := uniqueDiffOn_box hφ.LΩ_pos hφ.T_pos
  let ux : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T) q ![e₁]
  let uy : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T) q ![e₂]
  let ut : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T) q ![e₃]
  let utx : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) q ![e₃, e₁]
  let uty : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) q ![e₃, e₂]
  let uxx : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) q ![e₁, e₁]
  let uyy : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) q ![e₂, e₂]
  let E_loc : ℝ → ℝ → ℝ → ℝ :=
    fun s x y ↦ (ε ^ 2 / 2) * (ux (x, y, s) ^ 2 + uy (x, y, s) ^ 2) + doubleWell (φ (x, y, s))
  let dE_loc : ℝ → ℝ → ℝ → ℝ := fun s x y ↦
    ε ^ 2 * (ux (x, y, s) * utx (x, y, s) + uy (x, y, s) * uty (x, y, s)) +
      doubleWellDeriv (φ (x, y, s)) * ut (x, y, s)
  have hcont_φ : ContinuousOn φ (Box3 LΩ T) := hφ.contDiff.continuousOn
  have hcont_ux := continuousOn_iteratedFDerivWithin_apply hφ.contDiff hS (by norm_num) ![e₁]
  have hcont_uy := continuousOn_iteratedFDerivWithin_apply hφ.contDiff hS (by norm_num) ![e₂]
  have hcont_ut := continuousOn_iteratedFDerivWithin_apply hφ.contDiff hS (by norm_num) ![e₃]
  have hcont_utx := continuousOn_iteratedFDerivWithin_apply hφ.contDiff hS (by norm_num) ![e₃, e₁]
  have hcont_uty := continuousOn_iteratedFDerivWithin_apply hφ.contDiff hS (by norm_num) ![e₃, e₂]
  have hcont_uxx := continuousOn_iteratedFDerivWithin_apply hφ.contDiff hS (by norm_num) ![e₁, e₁]
  have hcont_uyy := continuousOn_iteratedFDerivWithin_apply hφ.contDiff hS (by norm_num) ![e₂, e₂]
  have hF'_cont_box : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ doubleWellDeriv (φ q)) (Box3 LΩ T) :=
    contDiff_doubleWellDeriv.continuous.comp_continuousOn hcont_φ
  have hcont_dE_box : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ ε ^ 2 * (ux q * utx q + uy q * uty q) + doubleWellDeriv (φ q) * ut q)
      (Box3 LΩ T) :=
    (continuousOn_const.mul ((hcont_ux.mul hcont_utx).add (hcont_uy.mul hcont_uty))).add
      (hF'_cont_box.mul hcont_ut)
  obtain ⟨B, _, hB⟩ := exists_nonneg_bound_on_box hcont_dE_box
  have hdiff_loc : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ E_loc r x y) (dE_loc s x y) (Set.Icc 0 T) s := by
    intro x hx y hy s hs
    have heq_s : ∀ r, affineLine (x, y, 0) e₃ r = (x, y, r) := fun r ↦ by
      ext <;> simp [affineLine, e₃]
    have hd1 : ∀ v : ℝ × ℝ × ℝ, HasDerivWithinAt
        (fun r ↦ iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T) (x, y, r) ![v])
        (iteratedFDerivWithin ℝ 2 φ (Box3 LΩ T) (x, y, s) ![e₃, v]) (Set.Icc 0 T) s := fun v ↦ by
      have hd := hasDerivWithinAt_iteratedFDerivWithin_comp_affine hφ.contDiff hS
        (by norm_num) ![v] (affineLine (x, y, 0) e₃) (mapsTo_affineT hx hy) hs
      have hfin : Fin.cons ((affineLine (x, y, 0) e₃).contLinear 1) ![v] = ![e₃, v] := by
        rw [affineLine_contLinear_one]; funext i; fin_cases i <;> rfl
      simpa only [heq_s, hfin] using hd
    have hφ_d : HasDerivWithinAt (fun r ↦ φ (x, y, r)) (ut (x, y, s)) (Set.Icc 0 T) s := by
      have hd := hasDerivWithinAt_iteratedFDerivWithin_comp_affine hφ.contDiff hS
        (by norm_num) ![] (affineLine (x, y, 0) e₃) (mapsTo_affineT hx hy) hs
      have hfin : Fin.cons ((affineLine (x, y, 0) e₃).contLinear 1) ![] = ![e₃] := by
        rw [affineLine_contLinear_one]; funext i; fin_cases i; rfl
      have hfun : (fun r ↦ iteratedFDerivWithin ℝ 0 φ (Box3 LΩ T) (affineLine (x, y, 0) e₃ r) ![]) =
          fun r ↦ φ (x, y, r) := by ext r; simp [heq_s]
      rwa [hfun, heq_s, hfin] at hd
    have hgrad_d : HasDerivWithinAt
        (fun r ↦ (ε ^ 2 / 2) * (ux (x, y, r) ^ 2 + uy (x, y, r) ^ 2))
        (ε ^ 2 * (ux (x, y, s) * utx (x, y, s) + uy (x, y, s) * uty (x, y, s)))
        (Set.Icc 0 T) s := by
      convert (((hd1 e₁).pow 2).add ((hd1 e₂).pow 2)).const_mul (ε ^ 2 / 2) using 1; ring
    have hwell_d : HasDerivWithinAt (fun r ↦ doubleWell (φ (x, y, r)))
        (doubleWellDeriv (φ (x, y, s)) * ut (x, y, s)) (Set.Icc 0 T) s := by
      simpa only [Function.comp_def] using
        (hasDerivAt_doubleWell (φ (x, y, s))).comp_hasDerivWithinAt s hφ_d
    exact hgrad_d.add hwell_d
  let Iy : ℝ → ℝ → ℝ := fun s x ↦ ∫ y in (0 : ℝ)..LΩ, E_loc s x y
  let dIy : ℝ → ℝ → ℝ := fun s x ↦ ∫ y in (0 : ℝ)..LΩ, dE_loc s x y
  have hIy_diff : ∀ x ∈ Set.Icc 0 LΩ, ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ Iy r x) (dIy s x) (Set.Icc 0 T) s := by
    intro x hx s hs
    have hcont_y : ∀ r ∈ Set.Icc 0 T, ContinuousOn (E_loc r x) (Set.Icc 0 LΩ) := by
      intro r hr
      have hmap : ContinuousOn (fun y ↦ (x, y, r)) (Set.Icc 0 LΩ) := by fun_prop
      have hmaps : Set.MapsTo (fun y ↦ (x, y, r)) (Set.Icc 0 LΩ) (Box3 LΩ T) :=
        fun y hy ↦ ⟨hx, hy, hr⟩
      exact (continuousOn_const.mul (((hcont_ux.comp hmap hmaps).pow 2).add
        ((hcont_uy.comp hmap hmaps).pow 2))).add
        (contDiff_doubleWell.continuous.comp_continuousOn (hcont_φ.comp hmap hmaps))
    exact hasDerivWithinAt_intervalIntegral_of_deriv_le hφ.LΩ_pos.le hs hcont_y
      (hcont_dE_box.comp (by fun_prop) fun y hy ↦ ⟨hx, hy, hs⟩)
      (fun y hy r hr ↦ hdiff_loc x hx y hy r hr) (fun r hr y hy ↦ hB (x, y, r) ⟨hx, hy, hr⟩)
  have hcont_Iy : ∀ s ∈ Set.Icc 0 T, ContinuousOn (Iy s) (Set.Icc 0 LΩ) := by
    intro s hs
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2, s)) (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ) := by
      fun_prop
    have hmaps : Set.MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.2, s))
        (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ) (Box3 LΩ T) := fun p hp ↦ ⟨hp.1, hp.2, hs⟩
    exact continuousOn_intervalIntegral_of_continuousOn_prod hφ.LΩ_pos.le
      ((continuousOn_const.mul (((hcont_ux.comp hmap hmaps).pow 2).add
        ((hcont_uy.comp hmap hmaps).pow 2))).add
        (contDiff_doubleWell.continuous.comp_continuousOn (hcont_φ.comp hmap hmaps)))
  have hdIy_bound : ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 LΩ, |dIy s x| ≤ B * LΩ := by
    intro s hs x hx; rw [← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := LΩ)
      (C := B) (f := dE_loc s x) fun y hy ↦ by
        rw [Set.uIoc_of_le hφ.LΩ_pos.le] at hy; rw [Real.norm_eq_abs]
        exact hB (x, y, s) ⟨hx, Set.Ioc_subset_Icc_self hy, hs⟩
    simpa [Real.norm_eq_abs, abs_of_pos hφ.LΩ_pos] using hle
  have houter := hasDerivWithinAt_intervalIntegral_of_deriv_le hφ.LΩ_pos.le ht hcont_Iy
    (continuousOn_intervalIntegral_of_continuousOn_prod hφ.LΩ_pos.le
      (hcont_dE_box.comp
        (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2, t))
          (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ))
        fun p hp ↦ ⟨hp.1, hp.2, ht⟩))
    hIy_diff hdIy_bound
  have hE_congr : Set.EqOn (fun s ↦ continuousFreeEnergy LΩ ε (fun p ↦ φ (p.1, p.2, s)))
      (fun s ↦ ∫ x in (0 : ℝ)..LΩ, Iy s x) (Set.Icc 0 T) := by
    intro s hs; simp only [continuousFreeEnergy, Iy, E_loc]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hφ.LΩ_pos.le] at hx
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hφ.LΩ_pos.le] at hy
    rw [derivWithin_x_eq hφ.contDiff (by norm_num) hφ.LΩ_pos hφ.T_pos hx hy hs,
      derivWithin_y_eq hφ.contDiff (by norm_num) hφ.LΩ_pos hφ.T_pos hx hy hs]
  have hderiv_raw := houter.congr hE_congr (hE_congr ht)
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 LΩ := Set.left_mem_Icc.2 hφ.LΩ_pos.le
  have hL_mem : LΩ ∈ Set.Icc 0 LΩ := Set.right_mem_Icc.2 hφ.LΩ_pos.le
  have hslice : ∀ {f : (ℝ × ℝ × ℝ) → ℝ}, ContinuousOn f (Box3 LΩ T) →
      ContinuousOn (fun p : ℝ × ℝ ↦ f (p.1, p.2, t)) (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ) := fun hf ↦
    hf.comp
      (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2, t))
        (Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ))
      fun p hp ↦ ⟨hp.1, hp.2, ht⟩
  have h_ibp_x : ∀ y ∈ Set.Icc 0 LΩ, (∫ x in (0 : ℝ)..LΩ, ux (x, y, t) * utx (x, y, t)) =
      -∫ x in (0 : ℝ)..LΩ, uxx (x, y, t) * ut (x, y, t) := fun y hy ↦ by
    have heq_x : ∀ x, affineLine (0, y, t) e₁ x = (x, y, t) := fun x ↦ by
      ext <;> simp [affineLine, e₁]
    have h0' : iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T)
        (affineLine (0, y, t) e₁ 0) ![(affineLine (0, y, t) e₁).contLinear 1] = 0 := by
      rw [heq_x, affineLine_contLinear_one,
        ← derivWithin_x_eq hφ.contDiff (by norm_num) hφ.LΩ_pos hφ.T_pos h0_mem hy ht]
      exact hφ.neumann_left y hy t ht
    have hL' : iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T)
        (affineLine (0, y, t) e₁ LΩ) ![(affineLine (0, y, t) e₁).contLinear 1] = 0 := by
      rw [heq_x, affineLine_contLinear_one,
        ← derivWithin_x_eq hφ.contDiff (by norm_num) hφ.LΩ_pos hφ.T_pos hL_mem hy ht]
      exact hφ.neumann_right y hy t ht
    simpa only [heq_x, affineLine_contLinear_one] using ibp_space_time_mixed hφ.contDiff hφ.LΩ_pos
      hφ.T_pos (affineLine (0, y, t) e₁) (mapsTo_affineX hy ht) h0' hL'
  have h_ibp_y : ∀ x ∈ Set.Icc 0 LΩ, (∫ y in (0 : ℝ)..LΩ, uy (x, y, t) * uty (x, y, t)) =
      -∫ y in (0 : ℝ)..LΩ, uyy (x, y, t) * ut (x, y, t) := fun x hx ↦ by
    have heq_y : ∀ y, affineLine (x, 0, t) e₂ y = (x, y, t) := fun y ↦ by
      ext <;> simp [affineLine, e₂]
    have h0' : iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T)
        (affineLine (x, 0, t) e₂ 0) ![(affineLine (x, 0, t) e₂).contLinear 1] = 0 := by
      rw [heq_y, affineLine_contLinear_one,
        ← derivWithin_y_eq hφ.contDiff (by norm_num) hφ.LΩ_pos hφ.T_pos hx h0_mem ht]
      exact hφ.neumann_bottom x hx t ht
    have hL' : iteratedFDerivWithin ℝ 1 φ (Box3 LΩ T)
        (affineLine (x, 0, t) e₂ LΩ) ![(affineLine (x, 0, t) e₂).contLinear 1] = 0 := by
      rw [heq_y, affineLine_contLinear_one,
        ← derivWithin_y_eq hφ.contDiff (by norm_num) hφ.LΩ_pos hφ.T_pos hx hL_mem ht]
      exact hφ.neumann_top x hx t ht
    simpa only [heq_y, affineLine_contLinear_one] using ibp_space_time_mixed hφ.contDiff hφ.LΩ_pos
      hφ.T_pos (affineLine (x, 0, t) e₂) (mapsTo_affineY hx ht) h0' hL'
  have hval_eq := integral_energy_deriv_algebra hφ.LΩ_pos
    (ux := fun x y ↦ ux (x, y, t)) (uy := fun x y ↦ uy (x, y, t))
    (ut := fun x y ↦ ut (x, y, t)) (utx := fun x y ↦ utx (x, y, t))
    (uty := fun x y ↦ uty (x, y, t)) (uxx := fun x y ↦ uxx (x, y, t))
    (uyy := fun x y ↦ uyy (x, y, t)) (F'φ := fun x y ↦ doubleWellDeriv (φ (x, y, t)))
    (rhs := fun x y ↦ mob (φ (x, y, t)) *
      (-ε ^ 2 * laplacianWithinφ φ LΩ x y t + doubleWellDeriv (φ (x, y, t))) ^ 2)
    (hslice hcont_ux) (hslice hcont_uy) (hslice hcont_ut) (hslice hcont_utx)
    (hslice hcont_uty) (hslice hcont_uxx) (hslice hcont_uyy) (hslice hF'_cont_box)
    h_ibp_x h_ibp_y fun x hx y hy ↦ by
      have hlap : uxx (x, y, t) + uyy (x, y, t) = laplacianWithinφ φ LΩ x y t :=
        (laplacianWithinφ_eq hφ.contDiff (by norm_num) hφ.LΩ_pos hφ.T_pos hx hy ht).symm
      have hut : ut (x, y, t) = derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t :=
        (derivWithin_t_eq hφ.contDiff (by norm_num) hφ.LΩ_pos hφ.T_pos hx hy ht).symm
      rw [hlap, hut, hφ.pde x hx y hy t ht]; ring
  rwa [hval_eq] at hderiv_raw

/-- Continuous energy dissipation law: along an `IsAllenCahnSolution` with non-negative mobility
`0 ≤ mob (φ(x, y, t))`, the free energy time derivative equals
`-∫_0^{LΩ} ∫_0^{LΩ} M(φ) (-ε^2 Δ φ + F'(φ))^2 dy dx ≤ 0`. -/
theorem continuousEnergyDissipation
    {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hmob : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, 0 ≤ mob (φ (x, y, t))) :
    HasDerivWithinAt (fun s ↦ continuousFreeEnergy LΩ ε (fun p ↦ φ (p.1, p.2, s)))
      (-∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ,
        mob (φ (x, y, t)) *
          (-ε ^ 2 * laplacianWithinφ φ LΩ x y t + doubleWellDeriv (φ (x, y, t))) ^ 2)
      (Set.Icc 0 T) t ∧
      -∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ,
        mob (φ (x, y, t)) *
          (-ε ^ 2 * laplacianWithinφ φ LΩ x y t + doubleWellDeriv (φ (x, y, t))) ^ 2 ≤ 0 := by
  refine ⟨hasDerivWithinAt_continuousFreeEnergy hφ ht, ?_⟩
  rw [neg_nonpos]
  exact intervalIntegral.integral_nonneg hφ.LΩ_pos.le fun x hx ↦
    intervalIntegral.integral_nonneg hφ.LΩ_pos.le fun y hy ↦
      mul_nonneg (hmob x hx y hy) (sq_nonneg _)

/-- `derivWithin` form of the continuous energy dissipation identity on `[0, T]`. -/
theorem derivWithin_continuousFreeEnergy_eq
    {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    derivWithin (fun s ↦ continuousFreeEnergy LΩ ε (fun p ↦ φ (p.1, p.2, s))) (Set.Icc 0 T) t =
      -∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ,
        mob (φ (x, y, t)) *
          (-ε ^ 2 * laplacianWithinφ φ LΩ x y t + doubleWellDeriv (φ (x, y, t))) ^ 2 :=
  (hasDerivWithinAt_continuousFreeEnergy hφ ht).derivWithin (uniqueDiffOn_Icc hφ.T_pos t ht)

/-- Constant phase field `φ(x, y, t) = 1` is an exact `IsAllenCahnSolution` for any positive
parameters `LΩ, T, ε` and any mobility function `mob`. -/
theorem isAllenCahnSolution_const_one {LΩ T ε : ℝ} (hLΩ : 0 < LΩ) (hT : 0 < T)
    (hε : 0 < ε) (mob : ℝ → ℝ) : IsAllenCahnSolution LΩ T ε mob (fun _ ↦ 1) where
  LΩ_pos := hLΩ; T_pos := hT; eps_pos := hε; contDiff := contDiffOn_const
  pde := fun _ _ _ _ _ _ ↦ by simp [laplacianWithinφ, iteratedDerivWithin_const]
  neumann_left := fun _ _ _ _ ↦ by simp
  neumann_right := fun _ _ _ _ ↦ by simp
  neumann_bottom := fun _ _ _ _ ↦ by simp
  neumann_top := fun _ _ _ _ ↦ by simp

end Papers.arxiv_2310_19663
