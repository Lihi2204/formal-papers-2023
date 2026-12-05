module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Jelbart, Christian Kuehn, "A Formal
   Geometric Blow-up Method for Pattern Forming Systems", arXiv:2302.06343 (v1),
   https://arxiv.org/abs/2302.06343. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2302_06343.MultipleScales

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dynamic Hopf Bifurcation and Fredholm Orthogonality in the Brusselator

Formalization of Section 3.2 (`\label{sub:case_iv_dynamic_Hopf_bifurcation}`, model `(M2)`) and the
critical eigenvectors and Fredholm orthogonality of Section 5.2 (`\eqref{eq:solvability_b_1}`) of
Samuel Jelbart and Christian Kuehn, *A Formal Geometric Blow-up Method for Pattern Forming Systems*
(`arXiv:2302.06343v1`), in arbitrary spatial dimension `n ≥ 1`, under standard Lean axioms. The
multiple-scales hierarchy, Theorem 5.5, complex Ginzburg--Landau chart specializations, and Remark
5.7 are formalized in `Papers.arxiv_2302_06343.BrusselatorModulation`.

## Main declarations

- `Papers.arxiv_2302_06343.brusselatorReaction`, `brusselatorConstMat`, `brusselatorNonlin`,
  `brusselatorPDE`: translated reaction-diffusion Brusselator in `PatternPDE n 2 2` (`n ≥ 1`).
- `Papers.arxiv_2302_06343.brusselatorSigma`, `brusselatorKappa`,
  `brusselator_eigenMatrix_charpoly`, `brusselator_kappa_pos_at_hopf`,
  `isStaticBifurcationType_brusselator`, `isDynamicBifurcationType_brusselator`: dispersion
  polynomial, Turing instability exclusion, and dynamic Hopf bifurcation at `ξc = 0`, `ωc = a`.
- `Papers.arxiv_2302_06343.brusselatorPhi`, `brusselatorPhiStar`, `brusselatorPair`,
  `brusselator_fredholm_orthog`: critical/adjoint eigenvectors and Fredholm orthogonality.

## Source correspondence

- `\eqref{eq:dynamic_b_1}`--`\eqref{eq:static_b_2}` (`arXiv_version.tex` L515--602):
  `brusselatorPDE`, `brusselatorSigma`, `brusselatorKappa`, `brusselator_eigenMatrix_charpoly`,
  `brusselator_kappa_pos_at_hopf`, `brusselator_threshold_lt_one`,
  `isStaticBifurcationType_brusselator`, `isDynamicBifurcationType_brusselator`.
- `\eqref{eq:solvability_b_1}` and critical eigenvectors (L1637--1691): `brusselatorPhi`,
  `brusselatorPhiStar`, `brusselatorPair`, `brusselator_fredholm_orthog`.

## Formalization Notes

- `\eqref{eq:dynamic_b_1}` (`arXiv_version.tex` L517) and `\eqref{eq:static_b_1}` (L526) print the
  first kinetics term as `a - (b + 1) ũ + ũ^2` while claiming on L530 a unique steady state
  `(ũ*, ṽ*) = (a, b / a)`. Evaluating `a - (b + 1) a + a^2` gives `a (a - b) ≠ 0` whenever `a ≠ 0`
  and `b ≠ a` (`brusselator_printed_u_sq_not_steady`); the standard autocatalytic term `ũ^2 ṽ`
  gives `(a, b / a)` (`brusselator_standard_unique_steady`) and matches `\eqref{eq:dynamic_b_2}`
  (`brusselator_translation_algebra`).
- Line 581 writes `ξ_±(δ) = ± ((1 + a^2) / (d₁ + d₂)) δ + O(δ^2)`; solving `σ(ξ, b) = 0` at
  `b = (1 + a^2)(1 + δ^2)` yields `ξ_±(δ) = ± √((1 + a^2) / (d₁ + d₂)) δ`
  (`brusselatorNeutralPlus_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2302_06343

open Filter Finset Metric Polynomial Set Topology
open scoped ContDiff

/-! ### Section 3.2: Brusselator Kinetics, Translation Algebra, and `PatternPDE` -/

section SteadyStateAndPDE

/-- The expression `a - (b + 1) ũ + ũ^2` evaluates at `ũ = a` to `a (a - b)`, which is nonzero
whenever `a ≠ 0` and `b ≠ a` (and in particular at `b = 1 + a^2`). -/
theorem brusselator_printed_u_sq_not_steady {a b : ℝ} (ha : a ≠ 0) (hba : b ≠ a) :
    a - (b + 1) * a + a ^ 2 = a * (a - b) ∧ a - (b + 1) * a + a ^ 2 ≠ 0 ∧
      a - (1 + a ^ 2 + 1) * a + a ^ 2 ≠ 0 := by
  refine ⟨by ring, ?_, ?_⟩
  · rw [show a - (b + 1) * a + a ^ 2 = a * (a - b) by ring]
    exact mul_ne_zero ha (sub_ne_zero.mpr hba.symm)
  · rw [show a - (1 + a ^ 2 + 1) * a + a ^ 2 = -a * ((a - 1 / 2) ^ 2 + 3 / 4) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr ha) (by positivity)

/-- Standard Brusselator kinetics `a - (b + 1) ũ + ũ^2 ṽ = 0`, `b ũ - ũ^2 ṽ = 0` admit the
unique homogeneous steady state `(ũ, ṽ) = (a, b / a)` when `a ≠ 0`. -/
theorem brusselator_standard_unique_steady {a b u v : ℝ} (ha : a ≠ 0) :
    (a - (b + 1) * u + u ^ 2 * v = 0 ∧ b * u - u ^ 2 * v = 0) ↔ u = a ∧ v = b / a := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, by rintro ⟨rfl, rfl⟩; constructor <;> · field_simp [ha]; ring⟩
  have hu : u = a := by linarith
  subst hu; refine ⟨rfl, ?_⟩
  have hv : u * (u * v) = u * b := by linarith
  rw [eq_div_iff ha, mul_comm]; exact mul_left_cancel₀ ha hv

/-- Nonlinear Brusselator reaction scalar `f(u, v, μ)`. -/
noncomputable def brusselatorReaction (a u v μ : ℝ) : ℝ :=
  ((1 + a ^ 2) * (1 + μ) / a) * u ^ 2 + 2 * a * u * v + u ^ 2 * v

/-- Definitional unfolding of `brusselatorReaction`. -/
theorem brusselatorReaction_def (a u v μ : ℝ) :
    brusselatorReaction a u v μ =
      ((1 + a ^ 2) * (1 + μ) / a) * u ^ 2 + 2 * a * u * v + u ^ 2 * v := rfl

@[simp] theorem brusselatorReaction_zero (a μ : ℝ) : brusselatorReaction a 0 0 μ = 0 := by
  simp [brusselatorReaction]

/-- Exact coordinate translation from standard Brusselator kinetics at `ũ = u + a`,
`ṽ = v + b / a`, and `b = (1 + a^2)(1 + μ)` under parameter drift `ḃ = (1 + a^2) ε`. -/
theorem brusselator_translation_algebra {a u v μ ε : ℝ} (ha : a ≠ 0) :
    let b := (1 + a ^ 2) * (1 + μ)
    let uTilde := u + a
    let vTilde := v + b / a
    a - (b + 1) * uTilde + uTilde ^ 2 * vTilde =
        a ^ 2 * u + a ^ 2 * v + (1 + a ^ 2) * u * μ + brusselatorReaction a u v μ ∧
      b * uTilde - uTilde ^ 2 * vTilde - (1 + a ^ 2) * ε / a =
        -(1 + a ^ 2) * u - a ^ 2 * v - (1 + a ^ 2) * u * μ -
          brusselatorReaction a u v μ - ε * (1 + a ^ 2) / a := by
  dsimp only; rw [brusselatorReaction]; constructor <;> · field_simp [ha]; ring

/-- Constant `2 × 2` matrix `M` of the translated Brusselator. -/
def brusselatorConstMat (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![a ^ 2, a ^ 2], ![-(1 + a ^ 2), -a ^ 2]]

theorem brusselatorConstMat_def (a : ℝ) :
    brusselatorConstMat a = Matrix.of ![![a ^ 2, a ^ 2], ![-(1 + a ^ 2), -a ^ 2]] := rfl

/-- Nonlinearity `N(u, μ, ε)` of the translated dynamic Brusselator. -/
noncomputable def brusselatorNonlin (n : ℕ) (a : ℝ)
    (u : TauCeti.CoordinateSpace n → Fin 2 → ℝ) (μ ε : ℝ)
    (x : TauCeti.CoordinateSpace n) : Fin 2 → ℝ :=
  ![(1 + a ^ 2) * u x 0 * μ + brusselatorReaction a (u x 0) (u x 1) μ,
    -(1 + a ^ 2) * u x 0 * μ - brusselatorReaction a (u x 0) (u x 1) μ - ε * (1 + a ^ 2) / a]

/-- Translated dynamic Brusselator reaction-diffusion system in arbitrary spatial dimension
`n ≥ 1`. -/
noncomputable def brusselatorPDE (n : ℕ) (hn : 1 ≤ n) (d₁ d₂ a : ℝ) : PatternPDE n 2 2 where
  unboundedDim := n
  unboundedDim_pos := hn
  unboundedDim_le := le_rfl
  constMat := brusselatorConstMat a
  diffOp := diagLaplacianOp n ![d₁, d₂]
  nonlin := brusselatorNonlin n a
  nonlin_zero μ := by ext x j; fin_cases j <;> simp [brusselatorNonlin]

@[simp] theorem brusselatorPDE_unboundedDim (n : ℕ) (hn : 1 ≤ n) (d₁ d₂ a : ℝ) :
    (brusselatorPDE n hn d₁ d₂ a).unboundedDim = n := rfl

@[simp] theorem brusselatorPDE_constMat (n : ℕ) (hn : 1 ≤ n) (d₁ d₂ a : ℝ) :
    (brusselatorPDE n hn d₁ d₂ a).constMat = brusselatorConstMat a := rfl

@[simp] theorem brusselatorPDE_diffOp (n : ℕ) (hn : 1 ≤ n) (d₁ d₂ a : ℝ) :
    (brusselatorPDE n hn d₁ d₂ a).diffOp = diagLaplacianOp n ![d₁, d₂] := rfl

@[simp] theorem brusselatorPDE_nonlin (n : ℕ) (hn : 1 ≤ n) (d₁ d₂ a : ℝ) :
    (brusselatorPDE n hn d₁ d₂ a).nonlin = brusselatorNonlin n a := rfl

end SteadyStateAndPDE

/-! ### Section 3.2: Dispersion Relation, Turing Exclusion, and Dynamic Hopf Bifurcation -/

section DispersionAndDynamicHopf

/-- Trace-negated dispersion coefficient `σ(ξ, b) = 1 + a^2 - b + (d₁ + d₂) ξ^2`. -/
def brusselatorSigma (d₁ d₂ a ξ b : ℝ) : ℝ := 1 + a ^ 2 - b + (d₁ + d₂) * ξ ^ 2

/-- Determinant dispersion coefficient `κ(ξ, b) = a^2 + (a^2 d₁ + (1 - b) d₂) ξ^2 + d₁ d₂ ξ^4`. -/
def brusselatorKappa (d₁ d₂ a ξ b : ℝ) : ℝ :=
  a ^ 2 + (a ^ 2 * d₁ + (1 - b) * d₂) * ξ ^ 2 + d₁ * d₂ * ξ ^ 4

/-- Linearized `N'(0, μ)` Fourier symbol matrix for `brusselatorPDE`. -/
def brusselatorLinNonlin (n : ℕ) (a : ℝ) (μ : ℝ)
    (_ _ : TauCeti.CoordinateSpace n) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(((1 + a ^ 2) * μ : ℝ) : ℂ), 0], ![(-((1 + a ^ 2) * μ : ℝ) : ℂ), 0]]

private lemma sum_coord_sq_complex {n : ℕ} (ξ : TauCeti.CoordinateSpace n) :
    (∑ i : Fin n, (ξ i : ℂ) ^ 2) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma brusselator_eigenMatrix_eq {n : ℕ} (hn : 1 ≤ n) (d₁ d₂ a μ : ℝ)
    (x ξ : TauCeti.CoordinateSpace n) :
    (staticSubsystem (brusselatorPDE n hn d₁ d₂ a)).eigenMatrix (brusselatorLinNonlin n a) μ x ξ =
      Matrix.of ![![(((a ^ 2 + (1 + a ^ 2) * μ - d₁ * ‖ξ‖ ^ 2 : ℝ)) : ℂ), ((a ^ 2 : ℝ) : ℂ)],
        ![((-(1 + a ^ 2) * (1 + μ) : ℝ) : ℂ), ((-a ^ 2 - d₂ * ‖ξ‖ ^ 2 : ℝ) : ℂ)]] := by
  ext i j
  rw [PatternPDE.eigenMatrix_def, staticSubsystem_constMat, staticSubsystem_diffOp,
    brusselatorPDE_constMat, brusselatorPDE_diffOp, diagLaplacianOp_symbol]
  fin_cases i <;> fin_cases j <;>
    simp [brusselatorConstMat, brusselatorLinNonlin, sum_coord_sq_complex] <;> ring

/-- Characteristic polynomial of the linearized Brusselator matrix equals
`X^2 + σ(‖ξ‖, b) X + κ(‖ξ‖, b)` at `b = (1 + a^2)(1 + μ)`. -/
theorem brusselator_eigenMatrix_charpoly {n : ℕ} (hn : 1 ≤ n) (d₁ d₂ a μ : ℝ)
    (x ξ_vec : TauCeti.CoordinateSpace n) :
    let b := (1 + a ^ 2) * (1 + μ)
    ((staticSubsystem (brusselatorPDE n hn d₁ d₂ a)).eigenMatrix
      (brusselatorLinNonlin n a) μ x ξ_vec).charpoly =
      X ^ 2 + C (brusselatorSigma d₁ d₂ a ‖ξ_vec‖ b : ℂ) * X +
        C (brusselatorKappa d₁ d₂ a ‖ξ_vec‖ b : ℂ) := by
  intro b
  rw [brusselator_eigenMatrix_eq hn d₁ d₂ a μ x ξ_vec, Matrix.charpoly_fin_two]
  set M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of
    ![![(((a ^ 2 + (1 + a ^ 2) * μ - d₁ * ‖ξ_vec‖ ^ 2 : ℝ)) : ℂ), ((a ^ 2 : ℝ) : ℂ)],
      ![((-(1 + a ^ 2) * (1 + μ) : ℝ) : ℂ), ((-a ^ 2 - d₂ * ‖ξ_vec‖ ^ 2 : ℝ) : ℂ)]]
  have htr : -M.trace = (brusselatorSigma d₁ d₂ a ‖ξ_vec‖ b : ℂ) := by
    simp [M, Matrix.trace, Fin.sum_univ_two, brusselatorSigma, b]; ring
  have hdet : M.det = (brusselatorKappa d₁ d₂ a ‖ξ_vec‖ b : ℂ) := by
    simp [M, Matrix.det_fin_two, brusselatorKappa, b]; ring
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg, htr, hdet]

private lemma brusselator_kappa_pos_of_cross_pos {d₁ d₂ a b : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha : 0 < a) (hcross : 0 < 2 * a * Real.sqrt (d₁ * d₂) + a ^ 2 * d₁ + (1 - b) * d₂) (ξ : ℝ) :
    0 < brusselatorKappa d₁ d₂ a ξ b := by
  have hsq : Real.sqrt (d₁ * d₂) ^ 2 = d₁ * d₂ := Real.sq_sqrt (mul_pos hd₁ hd₂).le
  have hid : brusselatorKappa d₁ d₂ a ξ b = (a - Real.sqrt (d₁ * d₂) * ξ ^ 2) ^ 2 +
      (2 * a * Real.sqrt (d₁ * d₂) + a ^ 2 * d₁ + (1 - b) * d₂) * ξ ^ 2 := by
    rw [brusselatorKappa]; linear_combination -hsq * ξ ^ 4
  rw [hid]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simpa using sq_pos_of_pos ha
  · nlinarith [sq_pos_of_ne_zero hξ, sq_nonneg (a - Real.sqrt (d₁ * d₂) * ξ ^ 2)]

private lemma hopf_cross_pos_of_threshold {d₁ d₂ a : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha : 0 < a) (hth : (Real.sqrt (1 + a ^ 2) - 1) / a < Real.sqrt (d₁ / d₂)) :
    0 < 2 * a * Real.sqrt (d₁ * d₂) + a ^ 2 * (d₁ - d₂) := by
  have h1 : Real.sqrt (1 + a ^ 2) < a * Real.sqrt (d₁ / d₂) + 1 := by
    have := (div_lt_iff₀ ha).mp hth; linarith
  have hsq1 : 1 + a ^ 2 < (a * Real.sqrt (d₁ / d₂) + 1) ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ 1 + a ^ 2)]
    exact sq_lt_sq.mpr (by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)]; exact h1)
  have hdiv_sq : Real.sqrt (d₁ / d₂) ^ 2 = d₁ / d₂ := Real.sq_sqrt (div_pos hd₁ hd₂).le
  have hmul_sqrt : Real.sqrt (d₁ / d₂) * d₂ = Real.sqrt (d₁ * d₂) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (d₁ / d₂) * d₂), mul_pow, hdiv_sq]
    congr 1; field_simp [hd₂.ne']
  have hexp : (a * Real.sqrt (d₁ / d₂) + 1) ^ 2 * d₂ =
      a ^ 2 * d₁ + 2 * a * Real.sqrt (d₁ * d₂) + d₂ := by
    calc (a * Real.sqrt (d₁ / d₂) + 1) ^ 2 * d₂
        = a ^ 2 * (Real.sqrt (d₁ / d₂) ^ 2 * d₂) + 2 * a * (Real.sqrt (d₁ / d₂) * d₂) + d₂ := by
          ring
      _ = a ^ 2 * d₁ + 2 * a * Real.sqrt (d₁ * d₂) + d₂ := by
          rw [hdiv_sq, div_mul_cancel₀ _ hd₂.ne', hmul_sqrt]
  linarith [mul_lt_mul_of_pos_right hsq1 hd₂]

/-- Turing instability (`κ = 0`) is ruled out at the Hopf threshold `b = 1 + a^2` whenever
`(√(1 + a^2) - 1) / a < √(d₁ / d₂)`. -/
theorem brusselator_kappa_pos_at_hopf {d₁ d₂ a : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (ha : 0 < a)
    (hth : (Real.sqrt (1 + a ^ 2) - 1) / a < Real.sqrt (d₁ / d₂)) (ξ : ℝ) :
    0 < brusselatorKappa d₁ d₂ a ξ (1 + a ^ 2) :=
  brusselator_kappa_pos_of_cross_pos hd₁ hd₂ ha
    (by linarith [hopf_cross_pos_of_threshold hd₁ hd₂ ha hth]) ξ

/-- For every `a > 0`, `(√(1 + a^2) - 1) / a < 1`, so `d₂ < d₁` suffices to exclude Turing
instability. -/
theorem brusselator_threshold_lt_one {a : ℝ} (ha : 0 < a) :
    (Real.sqrt (1 + a ^ 2) - 1) / a < 1 ∧
      ∀ {d₁ d₂ : ℝ}, 0 < d₂ → d₂ < d₁ →
        (Real.sqrt (1 + a ^ 2) - 1) / a < Real.sqrt (d₁ / d₂) := by
  have hlt1 : (Real.sqrt (1 + a ^ 2) - 1) / a < 1 := by
    rw [div_lt_one ha]
    have hsq : 1 + a ^ 2 < (1 + a) ^ 2 := by nlinarith
    linarith [(Real.sqrt_lt' (by positivity : 0 < 1 + a)).mpr hsq]
  refine ⟨hlt1, fun {d₁ d₂} hd₂ hlt ↦ hlt1.trans ?_⟩
  rw [Real.lt_sqrt zero_le_one, one_pow]; exact (one_lt_div hd₂).mpr hlt

/-- Isotropic ordered eigenvalue branches `λ₁(ξ, μ)` (`j = 0`) and `λ₂(ξ, μ)` (`j ≥ 1`) of the
linearized Brusselator dispersion polynomial. -/
noncomputable def brusselatorEigIso (d₁ d₂ a : ℝ) (j : ℕ) (ξ μ : ℝ) : ℂ :=
  let b := (1 + a ^ 2) * (1 + μ)
  let σ := brusselatorSigma d₁ d₂ a ξ b
  let κ := brusselatorKappa d₁ d₂ a ξ b
  let Δ := σ ^ 2 - 4 * κ
  let s : ℝ := match j with | 0 => 1 | _ + 1 => -1
  if Δ < 0 then ((-σ / 2 : ℝ) : ℂ) + Complex.I * ((s * Real.sqrt (-Δ) / 2 : ℝ) : ℂ)
  else (((-σ + s * Real.sqrt Δ) / 2 : ℝ) : ℂ)

/-- Upper neutral wave-number curve `ξ_+(δ) = √((1 + a^2) / (d₁ + d₂)) δ` for `μ = δ^2`. -/
noncomputable def brusselatorNeutralPlus (d₁ d₂ a δ : ℝ) : ℝ :=
  Real.sqrt ((1 + a ^ 2) / (d₁ + d₂)) * δ

/-- Lower neutral wave-number curve `ξ_-(δ) = -√((1 + a^2) / (d₁ + d₂)) δ` for `μ = δ^2`. -/
noncomputable def brusselatorNeutralMinus (d₁ d₂ a δ : ℝ) : ℝ :=
  -brusselatorNeutralPlus d₁ d₂ a δ

/-- Exact neutral curve `σ(ξ, (1 + a^2)(1 + δ^2)) = 0`, showing the leading slope in `δ` carries
the square root `√((1 + a^2) / (d₁ + d₂))`. -/
theorem brusselatorNeutralPlus_eq {d₁ d₂ a δ ξ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (brusselatorSigma d₁ d₂ a ξ ((1 + a ^ 2) * (1 + δ ^ 2)) = 0 ↔
      ξ = brusselatorNeutralPlus d₁ d₂ a δ ∨ ξ = brusselatorNeutralMinus d₁ d₂ a δ) ∧
    (0 < δ → (1 + a ^ 2) / (d₁ + d₂) ≠ 1 →
      brusselatorNeutralPlus d₁ d₂ a δ ≠ ((1 + a ^ 2) / (d₁ + d₂)) * δ) := by
  have hd : 0 < d₁ + d₂ := add_pos hd₁ hd₂
  have hc_pos : 0 < (1 + a ^ 2) / (d₁ + d₂) := div_pos (by positivity) hd
  have hsq : (brusselatorNeutralPlus d₁ d₂ a δ) ^ 2 = (1 + a ^ 2) / (d₁ + d₂) * δ ^ 2 := by
    rw [brusselatorNeutralPlus, mul_pow, Real.sq_sqrt hc_pos.le]
  refine ⟨?_, fun hδ hne heq ↦ ?_⟩
  · rw [brusselatorSigma, brusselatorNeutralMinus, ← sq_eq_sq_iff_eq_or_eq_neg, hsq]
    have hdiv : (d₁ + d₂) * ((1 + a ^ 2) / (d₁ + d₂) * δ ^ 2) = (1 + a ^ 2) * δ ^ 2 := by
      field_simp [hd.ne']
    exact ⟨fun h ↦ mul_left_cancel₀ hd.ne' (by linarith),
      fun h ↦ by linarith [congrArg ((d₁ + d₂) * ·) h]⟩
  · rw [brusselatorNeutralPlus] at heq
    have h1 := mul_right_cancel₀ hδ.ne' heq
    have h2 : (1 + a ^ 2) / (d₁ + d₂) = ((1 + a ^ 2) / (d₁ + d₂)) ^ 2 := by
      calc (1 + a ^ 2) / (d₁ + d₂) = Real.sqrt ((1 + a ^ 2) / (d₁ + d₂)) ^ 2 :=
            (Real.sq_sqrt hc_pos.le).symm
        _ = ((1 + a ^ 2) / (d₁ + d₂)) ^ 2 := by rw [h1]
    exact hne (mul_left_cancel₀ hc_pos.ne' (by linarith))

private lemma brusselatorEigIso_quad_eq_zero (d₁ d₂ a : ℝ) (j : ℕ) (ξ μ : ℝ) :
    let b := (1 + a ^ 2) * (1 + μ)
    let lam := brusselatorEigIso d₁ d₂ a j ξ μ
    lam ^ 2 + (brusselatorSigma d₁ d₂ a ξ b : ℂ) * lam +
      (brusselatorKappa d₁ d₂ a ξ b : ℂ) = 0 := by
  intro b lam; dsimp only [lam, brusselatorEigIso]
  set σ := brusselatorSigma d₁ d₂ a ξ b
  set κ := brusselatorKappa d₁ d₂ a ξ b
  set Δ := σ ^ 2 - 4 * κ
  set s : ℝ := match j with | 0 => 1 | _ + 1 => -1
  have hs : (s : ℂ) ^ 2 = 1 := by cases j <;> simp [s]
  by_cases hΔ : Δ < 0
  · simp only [hΔ, ↓reduceIte]
    have hneg : ((Real.sqrt (-Δ) : ℂ)) ^ 2 = (4 * κ - σ ^ 2 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith : 0 ≤ -Δ)]; simp [Δ]
    calc (((-σ / 2 : ℝ) : ℂ) + Complex.I * ((s * Real.sqrt (-Δ) / 2 : ℝ) : ℂ)) ^ 2 +
          (σ : ℂ) * (((-σ / 2 : ℝ) : ℂ) + Complex.I * ((s * Real.sqrt (-Δ) / 2 : ℝ) : ℂ)) + (κ : ℂ)
        = -(s : ℂ) ^ 2 * ((Real.sqrt (-Δ) : ℂ)) ^ 2 / 4 + (4 * κ - σ ^ 2 : ℂ) / 4 := by
          push_cast; rw [show Complex.I * ((s : ℂ) * Real.sqrt (-Δ) / 2) =
            Complex.I * (s : ℂ) * Real.sqrt (-Δ) / 2 by ring]; ring_nf; rw [Complex.I_sq]; ring
      _ = 0 := by rw [hs, hneg]; ring
  · simp only [hΔ, ↓reduceIte]
    have hnonneg : ((Real.sqrt Δ : ℂ)) ^ 2 = (σ ^ 2 - 4 * κ : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (not_lt.mp hΔ)]; simp [Δ]
    calc ((((-σ + s * Real.sqrt Δ) / 2 : ℝ)) : ℂ) ^ 2 +
          (σ : ℂ) * ((((-σ + s * Real.sqrt Δ) / 2 : ℝ)) : ℂ) + (κ : ℂ)
        = ((s : ℂ) ^ 2 * ((Real.sqrt Δ : ℂ)) ^ 2 - (σ ^ 2 - 4 * κ : ℂ)) / 4 := by push_cast; ring
      _ = 0 := by rw [hs, hnonneg]; ring

private lemma brusselatorEigIso_re_signs {d₁ d₂ a ξ μ : ℝ}
    (hκ : 0 < brusselatorKappa d₁ d₂ a ξ ((1 + a ^ 2) * (1 + μ))) :
    let σ := brusselatorSigma d₁ d₂ a ξ ((1 + a ^ 2) * (1 + μ))
    ((brusselatorEigIso d₁ d₂ a 0 ξ μ).re < 0 ↔ 0 < σ) ∧
      ((brusselatorEigIso d₁ d₂ a 0 ξ μ).re = 0 ↔ σ = 0) ∧
      (0 < (brusselatorEigIso d₁ d₂ a 0 ξ μ).re ↔ σ < 0) := by
  intro σ; dsimp only [brusselatorEigIso]
  set κ := brusselatorKappa d₁ d₂ a ξ ((1 + a ^ 2) * (1 + μ))
  set Δ := σ ^ 2 - 4 * κ
  by_cases hΔ : Δ < 0
  · simp only [hΔ, ↓reduceIte, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.ofReal_im, sub_self, add_zero]
    exact ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
  · simp only [hΔ, ↓reduceIte, Complex.ofReal_re, one_mul]
    have hΔ0 : 0 ≤ Δ := not_lt.mp hΔ
    have hσ_ne : σ ≠ 0 := fun h0 ↦ by simp [Δ, h0] at hΔ0; linarith
    have hsqrt_lt : Real.sqrt Δ < |σ| :=
      Real.sqrt_sq_eq_abs σ ▸ Real.sqrt_lt_sqrt hΔ0 (by dsimp [Δ]; linarith)
    have hsqrt0 : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
    refine ⟨⟨fun h ↦ ?_, fun h ↦ by rw [abs_of_pos h] at hsqrt_lt; linarith⟩,
      ⟨fun h ↦ ?_, fun h ↦ (hσ_ne h).elim⟩, ⟨fun h ↦ ?_, fun h ↦ by linarith⟩⟩
    · by_contra hle; linarith [lt_of_le_of_ne (not_lt.mp hle) hσ_ne]
    · rcases lt_or_gt_of_ne hσ_ne with hn | hp
      · linarith
      · rw [abs_of_pos hp] at hsqrt_lt; linarith
    · by_contra hge
      have hp := lt_of_le_of_ne (not_lt.mp hge) hσ_ne.symm
      rw [abs_of_pos hp] at hsqrt_lt; linarith

private lemma isotropicWaveNumber_sq_eq_norm_sq {n : ℕ} (ξ : TauCeti.CoordinateSpace n) :
    (isotropicWaveNumber n ξ) ^ 2 = ‖ξ‖ ^ 2 := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [isotropicWaveNumber_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs]
  · rw [isotropicWaveNumber_of_ne_one hn1]

private lemma brusselatorEigIso_congr_sq (d₁ d₂ a : ℝ) (j : ℕ) {ξ₁ ξ₂ : ℝ}
    (hsq : ξ₁ ^ 2 = ξ₂ ^ 2) (μ : ℝ) :
    brusselatorEigIso d₁ d₂ a j ξ₁ μ = brusselatorEigIso d₁ d₂ a j ξ₂ μ := by
  have h4 : ξ₁ ^ 4 = ξ₂ ^ 4 := by linear_combination (ξ₁ ^ 2 + ξ₂ ^ 2) * hsq
  have hσ : brusselatorSigma d₁ d₂ a ξ₁ ((1 + a ^ 2) * (1 + μ)) =
      brusselatorSigma d₁ d₂ a ξ₂ ((1 + a ^ 2) * (1 + μ)) := by simp [brusselatorSigma, hsq]
  have hκ : brusselatorKappa d₁ d₂ a ξ₁ ((1 + a ^ 2) * (1 + μ)) =
      brusselatorKappa d₁ d₂ a ξ₂ ((1 + a ^ 2) * (1 + μ)) := by simp [brusselatorKappa, hsq, h4]
  dsimp only [brusselatorEigIso]; rw [hσ, hκ]

/-- The static subsystem of `brusselatorPDE` undergoes a Hopf bifurcation (`.hopf`, `ξc = 0`,
`ωc = a ≠ 0`) at `μ = 0` in arbitrary spatial dimension `n ≥ 1` whenever
`(√(1 + a^2) - 1) / a < √(d₁ / d₂)`. -/
theorem isStaticBifurcationType_brusselator (n : ℕ) (hn : 1 ≤ n) {d₁ d₂ a : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (ha : 0 < a)
    (hth : (Real.sqrt (1 + a ^ 2) - 1) / a < Real.sqrt (d₁ / d₂)) :
    ∃ μ₀ > 0, IsStaticBifurcationType (staticSubsystem (brusselatorPDE n hn d₁ d₂ a))
      .hopf 0 (Set.Ioo (-μ₀) μ₀) := by
  let S := staticSubsystem (brusselatorPDE n hn d₁ d₂ a)
  have hγ : 0 < 2 * a * Real.sqrt (d₁ * d₂) + a ^ 2 * (d₁ - d₂) :=
    hopf_cross_pos_of_threshold hd₁ hd₂ ha hth
  let μ₀ : ℝ := min (1 / 2)
    ((2 * a * Real.sqrt (d₁ * d₂) + a ^ 2 * (d₁ - d₂)) / (2 * (1 + a ^ 2) * d₂))
  have hμ₀ : 0 < μ₀ := lt_min (by norm_num) (div_pos hγ (by positivity))
  let I : Set ℝ := Set.Ioo (-μ₀) μ₀
  have h0I : 0 ∈ interior I := by rw [interior_Ioo]; exact ⟨by linarith, by linarith⟩
  have hκ_pos : ∀ μ ∈ I, ∀ ξ : ℝ, 0 < brusselatorKappa d₁ d₂ a ξ ((1 + a ^ 2) * (1 + μ)) := by
    intro μ hμ ξ; refine brusselator_kappa_pos_of_cross_pos hd₁ hd₂ ha ?_ ξ
    have hm := (lt_div_iff₀ (by positivity : 0 < 2 * (1 + a ^ 2) * d₂)).mp
      (hμ.2.trans_le (min_le_right _ _))
    linarith
  let lam : ℕ → TauCeti.CoordinateSpace S.unboundedDim → (Fin (n - S.unboundedDim) → ℤ) → ℝ → ℂ :=
    fun j ξ_ub _ μ ↦ brusselatorEigIso d₁ d₂ a j (isotropicWaveNumber S.unboundedDim ξ_ub) μ
  have hrange0 : (0 : ℝ) ∈ Set.range (isotropicWaveNumber S.unboundedDim) :=
    ⟨0, by rw [isotropicWaveNumber_def]; split_ifs <;> simp⟩
  refine ⟨μ₀, hμ₀, hrange0, by rw [neg_zero]; exact hrange0, lam, brusselatorEigIso d₁ d₂ a,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨h0I,
      fun μ v x ↦ ![(1 + a ^ 2) * v x 0 * μ, -(1 + a ^ 2) * v x 0 * μ],
      brusselatorLinNonlin n a,
      fun j _ ξ_ub _ μ ↦ ![(a ^ 2 : ℂ),
        brusselatorEigIso d₁ d₂ a j ‖ξ_ub‖ μ -
          (((a ^ 2 + (1 + a ^ 2) * μ - d₁ * ‖ξ_ub‖ ^ 2 : ℝ)) : ℂ)],
      ?_, ?_, ?_, ?_⟩
    · intro μ _ v x; rw [hasDerivAt_pi]; intro j
      have hu : HasDerivAt (fun s : ℝ ↦ s * v x 0) (1 * v x 0) 0 := (hasDerivAt_id 0).mul_const _
      have hv : HasDerivAt (fun s : ℝ ↦ s * v x 1) (1 * v x 1) 0 := (hasDerivAt_id 0).mul_const _
      have hreact :
          HasDerivAt (fun s : ℝ ↦ brusselatorReaction a (s * v x 0) (s * v x 1) μ) 0 0 := by
        simpa [brusselatorReaction] using
          (((hu.fun_pow 2).const_mul (((1 + a ^ 2) * (1 + μ) / a))).fun_add
            ((hu.const_mul (2 * a)).fun_mul hv)).fun_add ((hu.fun_pow 2).fun_mul hv)
      have hlin : HasDerivAt (fun s : ℝ ↦ (1 + a ^ 2) * (s * v x 0) * μ)
          ((1 + a ^ 2) * v x 0 * μ) 0 :=
        ((hu.const_mul (1 + a ^ 2)).mul_const μ).congr_deriv (by ring)
      have hlin_neg : HasDerivAt (fun s : ℝ ↦ -(1 + a ^ 2) * (s * v x 0) * μ)
          (-(1 + a ^ 2) * v x 0 * μ) 0 :=
        ((hu.const_mul (-(1 + a ^ 2))).mul_const μ).congr_deriv (by ring)
      have hnonlin : ∀ s : ℝ, S.nonlin (s • v) μ 0 x =
          brusselatorNonlin n a (s • v) μ 0 x :=
        fun s ↦ by simp [S, staticSubsystem_nonlin]
      rw [funext fun s ↦ congrFun (hnonlin s) j]
      fin_cases j
      · simpa [brusselatorNonlin] using hlin.fun_add hreact
      · simpa [brusselatorNonlin] using hlin_neg.fun_sub hreact
    · intro μ _ x ξ v; ext j
      have hpw0 : (((planeWave ξ v x 0).re : ℂ) + Complex.I * ((planeWave ξ v x 0).im : ℂ)) =
          planeWave ξ v x 0 := by
        simpa [mul_comm Complex.I] using Complex.re_add_im (planeWave ξ v x 0)
      fin_cases j
      · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, brusselatorLinNonlin,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, zero_mul, add_zero]
        push_cast; linear_combination (1 + (a : ℂ) ^ 2) * (μ : ℂ) * hpw0
      · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          brusselatorLinNonlin, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_fin_one, zero_mul, add_zero]
        push_cast; linear_combination -(1 + (a : ℂ) ^ 2) * (μ : ℂ) * hpw0
    · intro μ _ j x ξ_ub ξ_b
      have hw : waveVector S.unboundedDim S.unboundedDim_le ξ_ub ξ_b = ξ_ub := by
        ext i
        have hi : i.1 < S.unboundedDim := by
          simp [S, staticSubsystem_unboundedDim, brusselatorPDE_unboundedDim]
        rw [waveVector_apply, dite_eq_left_of_eq_true (eq_true hi)]; rfl
      refine ⟨fun h0 ↦ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ha.ne'))
        (by simpa using congrFun h0 0), ?_⟩
      rw [hw, brusselator_eigenMatrix_eq hn d₁ d₂ a μ x ξ_ub]
      have hlam_eq : lam j ξ_ub ξ_b μ = brusselatorEigIso d₁ d₂ a j ‖ξ_ub‖ μ :=
        brusselatorEigIso_congr_sq d₁ d₂ a j (isotropicWaveNumber_sq_eq_norm_sq ξ_ub) μ
      have hroot := brusselatorEigIso_quad_eq_zero d₁ d₂ a j ‖ξ_ub‖ μ
      set r_norm : ℂ := (‖ξ_ub‖ : ℂ)
      set L_eig : ℂ := brusselatorEigIso d₁ d₂ a j ‖ξ_ub‖ μ
      ext k; fin_cases k
      · simp only [Fin.isValue, Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Pi.smul_apply, smul_eq_mul, hlam_eq]
        push_cast; change ((a : ℂ) ^ 2 + (1 + (a : ℂ) ^ 2) * (μ : ℂ) - (d₁ : ℂ) * r_norm ^ 2) *
          (a : ℂ) ^ 2 + (a : ℂ) ^ 2 * (L_eig - ((a : ℂ) ^ 2 + (1 + (a : ℂ) ^ 2) * (μ : ℂ) -
            (d₁ : ℂ) * r_norm ^ 2)) = L_eig * (a : ℂ) ^ 2
        ring
      · simp only [Fin.isValue, Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Pi.smul_apply, smul_eq_mul, hlam_eq]
        dsimp only at hroot
        rw [brusselatorSigma, brusselatorKappa] at hroot; push_cast at hroot ⊢
        change (-(1 + (a : ℂ) ^ 2) * (1 + (μ : ℂ))) * (a : ℂ) ^ 2 +
          (-(a : ℂ) ^ 2 - (d₂ : ℂ) * r_norm ^ 2) *
            (L_eig - ((a : ℂ) ^ 2 + (1 + (a : ℂ) ^ 2) * (μ : ℂ) - (d₁ : ℂ) * r_norm ^ 2)) =
          L_eig * (L_eig - ((a : ℂ) ^ 2 + (1 + (a : ℂ) ^ 2) * (μ : ℂ) - (d₁ : ℂ) * r_norm ^ 2))
        change L_eig ^ 2 + (1 + (a : ℂ) ^ 2 - (1 + (a : ℂ) ^ 2) * (1 + (μ : ℂ)) +
            ((d₁ : ℂ) + (d₂ : ℂ)) * r_norm ^ 2) * L_eig +
          ((a : ℂ) ^ 2 + ((a : ℂ) ^ 2 * (d₁ : ℂ) + (1 - (1 + (a : ℂ) ^ 2) * (1 + (μ : ℂ))) *
            (d₂ : ℂ)) * r_norm ^ 2 + (d₁ : ℂ) * (d₂ : ℂ) * r_norm ^ 4) = 0 at hroot
        linear_combination -hroot
    · dsimp only; intro μ _ x ξ_ub ξ_b z hz
      let ξ_vec : TauCeti.CoordinateSpace n := ξ_ub
      have hw : waveVector S.unboundedDim S.unboundedDim_le ξ_ub ξ_b = ξ_vec := by
        ext i
        have hi : i.1 < S.unboundedDim := by
          simp [S, staticSubsystem_unboundedDim, brusselatorPDE_unboundedDim]
        rw [waveVector_apply, dite_eq_left_of_eq_true (eq_true hi)]; rfl
      rw [hw, Polynomial.IsRoot, brusselator_eigenMatrix_charpoly hn d₁ d₂ a μ x ξ_vec] at hz
      simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C] at hz
      set b := (1 + a ^ 2) * (1 + μ)
      set σ := brusselatorSigma d₁ d₂ a ‖ξ_vec‖ b
      set κ := brusselatorKappa d₁ d₂ a ‖ξ_vec‖ b
      set r₀ := brusselatorEigIso d₁ d₂ a 0 ‖ξ_vec‖ μ
      set r₁ := brusselatorEigIso d₁ d₂ a 1 ‖ξ_vec‖ μ
      have hvieta : r₀ + r₁ = -(σ : ℂ) ∧ r₀ * r₁ = (κ : ℂ) := by
        dsimp only [r₀, r₁, brusselatorEigIso]
        set Δ := σ ^ 2 - 4 * κ
        by_cases hΔ : Δ < 0
        · simp only [hΔ, ↓reduceIte, one_mul, neg_one_mul]
          refine ⟨by push_cast; ring, ?_⟩
          have hsq : ((Real.sqrt (-Δ) : ℂ)) ^ 2 = (4 * κ - σ ^ 2 : ℂ) := by
            rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith : 0 ≤ -Δ)]; simp [Δ]
          calc (((-σ / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt (-Δ) / 2 : ℝ) : ℂ)) *
                (((-σ / 2 : ℝ) : ℂ) + Complex.I * ((-Real.sqrt (-Δ) / 2 : ℝ) : ℂ))
              = ((σ : ℂ) ^ 2 + ((Real.sqrt (-Δ) : ℂ)) ^ 2) / 4 := by
                push_cast; ring_nf; rw [Complex.I_sq]; ring
            _ = (κ : ℂ) := by rw [hsq]; ring
        · simp only [hΔ, ↓reduceIte, one_mul, neg_one_mul]
          refine ⟨by push_cast; ring, ?_⟩
          have hsq : ((Real.sqrt Δ : ℂ)) ^ 2 = (σ ^ 2 - 4 * κ : ℂ) := by
            rw [← Complex.ofReal_pow, Real.sq_sqrt (not_lt.mp hΔ)]; simp [Δ]
          calc ((((-σ + Real.sqrt Δ) / 2 : ℝ)) : ℂ) * ((((-σ + -Real.sqrt Δ) / 2 : ℝ)) : ℂ)
              = ((σ : ℂ) ^ 2 - ((Real.sqrt Δ : ℂ)) ^ 2) / 4 := by push_cast; ring
            _ = (κ : ℂ) := by rw [hsq]; ring
      have hfac : (z - r₀) * (z - r₁) = 0 := by linear_combination hz - z * hvieta.1 + hvieta.2
      rcases mul_eq_zero.mp hfac with hz0 | hz1
      · exact ⟨0, (sub_eq_zero.mp hz0).trans
          (brusselatorEigIso_congr_sq d₁ d₂ a 0 (isotropicWaveNumber_sq_eq_norm_sq ξ_vec) μ).symm⟩
      · exact ⟨1, (sub_eq_zero.mp hz1).trans
          (brusselatorEigIso_congr_sq d₁ d₂ a 1 (isotropicWaveNumber_sq_eq_norm_sq ξ_vec) μ).symm⟩
  · refine ⟨fun _ _ _ _ _ ↦ rfl, fun μ _ j ξ ↦ ?_,
      fun μ _ ξ ↦ congrArg Complex.re (brusselatorEigIso_congr_sq d₁ d₂ a 0 (neg_sq ξ) μ),
      fun μ _ _ ↦ brusselatorEigIso_congr_sq d₁ d₂ a 0
        (by rw [isotropicWaveNumber_sq_eq_norm_sq, norm_zero]) μ, fun _ _ _ _ _ ↦ rfl⟩
    dsimp only [brusselatorEigIso]
    cases j with
    | zero =>
      split_ifs with hΔ
      · simp
      · simp only [Complex.ofReal_re]
        have hnn := Real.sqrt_nonneg
          (brusselatorSigma d₁ d₂ a ξ ((1 + a ^ 2) * (1 + μ)) ^ 2 -
            4 * brusselatorKappa d₁ d₂ a ξ ((1 + a ^ 2) * (1 + μ)))
        linarith
    | succ k => simp
  · refine ⟨h0I, fun μ hμ hneg ξ ↦ ?_, ⟨?_, ?_, fun ξ hξ ↦ ?_⟩,
      μ₀, hμ₀, Subset.rfl, brusselatorNeutralMinus d₁ d₂ a, brusselatorNeutralPlus d₁ d₂ a,
      (continuous_const.mul continuous_id).neg.continuousOn,
      (continuous_const.mul continuous_id).continuousOn,
      by simp [brusselatorNeutralMinus, brusselatorNeutralPlus], fun μ hμ_pos hμ_lt ↦ ?_⟩
    · rw [(brusselatorEigIso_re_signs (hκ_pos μ hμ ξ)).1, brusselatorSigma]
      nlinarith [sq_nonneg ξ]
    · rw [(brusselatorEigIso_re_signs (hκ_pos 0 ⟨by linarith, by linarith⟩ 0)).2.1]
      simp [brusselatorSigma]
    · rw [neg_zero, (brusselatorEigIso_re_signs (hκ_pos 0 ⟨by linarith, by linarith⟩ 0)).2.1]
      simp [brusselatorSigma]
    · rw [(brusselatorEigIso_re_signs (hκ_pos 0 ⟨by linarith, by linarith⟩ ξ)).1, brusselatorSigma]
      nlinarith [sq_pos_of_ne_zero (fun h0 : ξ = 0 ↦ hξ (by simp [h0]))]
    · set δ := Real.sqrt μ
      have hμI : μ ∈ I := ⟨by linarith, hμ_lt⟩
      have hd : 0 < d₁ + d₂ := add_pos hd₁ hd₂
      have hplus_pos : 0 < brusselatorNeutralPlus d₁ d₂ a δ :=
        mul_pos (Real.sqrt_pos.mpr (div_pos (by positivity) hd)) (Real.sqrt_pos.mpr hμ_pos)
      have hplus_sq : (brusselatorNeutralPlus d₁ d₂ a δ) ^ 2 * (d₁ + d₂) = (1 + a ^ 2) * μ := by
        rw [brusselatorNeutralPlus, mul_pow, Real.sq_sqrt (div_nonneg (by positivity) hd.le),
          Real.sq_sqrt hμ_pos.le]; field_simp [hd.ne']
      refine ⟨by rw [brusselatorNeutralMinus]; linarith, fun ξ _ hlt ↦ ?_, ?_, ?_, fun ξ hnot ↦ ?_⟩
      · rw [(brusselatorEigIso_re_signs (hκ_pos μ hμI ξ)).2.2, brusselatorSigma]
        have hsq_lt : ξ ^ 2 < (brusselatorNeutralPlus d₁ d₂ a δ) ^ 2 := by
          rw [← sq_abs]; exact sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos hplus_pos]; exact hlt)
        linarith [mul_lt_mul_of_pos_right hsq_lt hd]
      · rw [(brusselatorEigIso_re_signs (hκ_pos μ hμI _)).2.1, brusselatorSigma,
          brusselatorNeutralMinus, neg_sq]; linarith
      · rw [(brusselatorEigIso_re_signs (hκ_pos μ hμI _)).2.1, brusselatorSigma]; linarith
      · rw [(brusselatorEigIso_re_signs (hκ_pos μ hμI ξ)).1, brusselatorSigma]
        have hgt : brusselatorNeutralPlus d₁ d₂ a δ < |ξ| := by
          by_contra hle
          exact hnot ⟨by rw [brusselatorNeutralMinus]; linarith [abs_nonneg ξ], not_lt.mp hle⟩
        have hsq_gt : (brusselatorNeutralPlus d₁ d₂ a δ) ^ 2 < ξ ^ 2 := by
          rw [← sq_abs ξ]; exact sq_lt_sq.mpr (by rw [abs_of_pos hplus_pos, abs_abs]; exact hgt)
        linarith [mul_lt_mul_of_pos_right hsq_gt hd]
  · rw [isBifurcationKind_hopf]; refine ⟨rfl, ?_⟩
    dsimp only [brusselatorEigIso]
    have hσ0 : brusselatorSigma d₁ d₂ a 0 ((1 + a ^ 2) * (1 + 0)) = 0 := by simp [brusselatorSigma]
    have hκ0 : brusselatorKappa d₁ d₂ a 0 ((1 + a ^ 2) * (1 + 0)) = a ^ 2 := by
      simp [brusselatorKappa]
    rw [hσ0, hκ0]
    have hΔ : (0 : ℝ) ^ 2 - 4 * a ^ 2 < 0 := by nlinarith
    simp only [hΔ, ↓reduceIte, one_mul, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re, zero_add]
    rw [show -((0 : ℝ) ^ 2 - 4 * a ^ 2) = (2 * a) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    linarith

/-- Dynamic Hopf bifurcation (`.hopf`, `ξc = 0`, `ωc = a ≠ 0`) of `brusselatorPDE` in arbitrary
spatial dimension `n ≥ 1`. -/
theorem isDynamicBifurcationType_brusselator (n : ℕ) (hn : 1 ≤ n) {d₁ d₂ a : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (ha : 0 < a)
    (hth : (Real.sqrt (1 + a ^ 2) - 1) / a < Real.sqrt (d₁ / d₂)) :
    ∃ μ₀ > 0, IsDynamicBifurcationType (brusselatorPDE n hn d₁ d₂ a) .hopf 0 (Set.Ioo (-μ₀) μ₀) :=
  isStaticBifurcationType_brusselator n hn hd₁ hd₂ ha hth

end DispersionAndDynamicHopf

/-! ### Section 5.2: Critical Eigenvectors, Pairing, and Fredholm Orthogonality -/

section CriticalVectorsAndFredholm

/-- Critical neutral eigenvector `φ = (1, -1 + i / a)^⊤` at `λ₁(0, 0) = i a`. -/
noncomputable def brusselatorPhi (a : ℝ) : Fin 2 → ℂ :=
  ![1, -1 + Complex.I / (a : ℂ)]

theorem brusselatorPhi_def (a : ℝ) : brusselatorPhi a = ![1, -1 + Complex.I / (a : ℂ)] := rfl

/-- Adjoint eigenvector `φ* = ((1 - i a) / 2, -i a / 2)^⊤`. -/
noncomputable def brusselatorPhiStar (a : ℝ) : Fin 2 → ℂ :=
  ![(1 - Complex.I * (a : ℂ)) / 2, (-Complex.I * (a : ℂ)) / 2]

theorem brusselatorPhiStar_def (a : ℝ) :
    brusselatorPhiStar a = ![(1 - Complex.I * (a : ℂ)) / 2, (-Complex.I * (a : ℂ)) / 2] := rfl

/-- Bilinear pairing `φ* · w = u₀ v₀ + u₁ v₁` on `ℂ^2`. -/
def brusselatorPair (u v : Fin 2 → ℂ) : ℂ :=
  u 0 * v 0 + u 1 * v 1

theorem brusselatorPair_def (u v : Fin 2 → ℂ) : brusselatorPair u v = u 0 * v 0 + u 1 * v 1 := rfl

/-- Normalization `φ* · φ = 1` for `a ≠ 0`. -/
theorem brusselatorPair_phiStar_phi {a : ℝ} (ha : a ≠ 0) :
    brusselatorPair (brusselatorPhiStar a) (brusselatorPhi a) = 1 := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  simp only [brusselatorPair, brusselatorPhiStar, brusselatorPhi, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [haC]; ring_nf; rw [Complex.I_sq]; ring

/-- Orthogonality `φ* · φ̄ = 0` for `a ≠ 0`. -/
theorem brusselatorPair_phiStar_conj_phi {a : ℝ} (ha : a ≠ 0) :
    brusselatorPair (brusselatorPhiStar a) (fun j ↦ starRingEnd ℂ (brusselatorPhi a j)) = 0 := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  simp only [brusselatorPair, brusselatorPhiStar, brusselatorPhi, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_one, map_add, map_neg, map_div₀, Complex.conj_I,
    Complex.conj_ofReal]
  field_simp [haC]; ring_nf; rw [Complex.I_sq]; ring

/-- Pairing of `φ*` with the reaction direction `(1, -1)^⊤` equals `1 / 2`. -/
@[simp] theorem brusselatorPair_phiStar_reactionDir (a : ℝ) :
    brusselatorPair (brusselatorPhiStar a) ![1, -1] = 1 / 2 := by
  simp only [brusselatorPair, brusselatorPhiStar, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Right eigenvector identity `M φ = i a φ` for `a ≠ 0`. -/
theorem brusselatorConstMat_mulVec_phi {a : ℝ} (ha : a ≠ 0) :
    ((brusselatorConstMat a).map Complex.ofReal).mulVec (brusselatorPhi a) =
      (Complex.I * (a : ℂ)) • brusselatorPhi a := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  ext j; fin_cases j <;>
    simp only [brusselatorConstMat, brusselatorPhi, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
  · push_cast; field_simp [haC]; ring
  · push_cast; field_simp [haC]; ring_nf; rw [Complex.I_sq]; ring

/-- Adjoint eigenvector identity `M^⊤ φ* = i a φ*`. -/
theorem brusselatorConstMat_transpose_mulVec_phiStar (a : ℝ) :
    ((brusselatorConstMat a).transpose.map Complex.ofReal).mulVec (brusselatorPhiStar a) =
      (Complex.I * (a : ℂ)) • brusselatorPhiStar a := by
  ext j; fin_cases j <;>
    simp only [brusselatorConstMat, brusselatorPhiStar, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply,
      smul_eq_mul] <;>
    · push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma hasDerivAt_cexp_mul (z : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (z * (τ : ℂ))) (z * Complex.exp (z * (t : ℂ))) t := by
  let L : ℝ →L[ℝ] ℂ :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight z).restrictScalars ℝ |>.comp
      (ContinuousLinearMap.id ℝ ℝ |> Complex.ofRealCLM.comp)
  have hL : ∀ τ : ℝ, L τ = z * (τ : ℂ) := fun τ ↦ by simp [L, mul_comm]
  have hd := (((Complex.hasDerivAt_exp (L t)).hasFDerivAt).restrictScalars ℝ).comp t L.hasFDerivAt
  simpa [Function.comp_def, hL, ContinuousLinearMap.coe_restrictScalars', mul_comm] using
    hd.hasDerivAt

/-- Fredholm orthogonality: for any `C^1` map `w : ℝ → ℝ^2` satisfying `w(2π / a) = w(0)`
(`0 < a`), `(∂_t - M) w` is orthogonal to `φ* e^{i a t}` over `[0, 2π / a]`. -/
theorem brusselator_fredholm_orthog {a : ℝ} (ha : 0 < a) {w : ℝ → Fin 2 → ℝ}
    (hw : ContDiff ℝ 1 w) (hper : w (2 * Real.pi / a) = w 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / a),
      brusselatorPair (brusselatorPhiStar a)
        (fun j ↦ ((deriv (fun τ ↦ w τ j) t - (brusselatorConstMat a).mulVec (w t) j : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (a : ℂ) * (t : ℂ)) = 0 := by
  let F : ℝ → ℂ := fun t ↦ brusselatorPair (brusselatorPhiStar a) (fun j ↦ (w t j : ℂ)) *
    Complex.exp (-Complex.I * (a : ℂ) * (t : ℂ))
  let F' : ℝ → ℂ := fun t ↦ brusselatorPair (brusselatorPhiStar a)
    (fun j ↦ ((deriv (fun τ ↦ w τ j) t - (brusselatorConstMat a).mulVec (w t) j : ℝ) : ℂ)) *
    Complex.exp (-Complex.I * (a : ℂ) * (t : ℂ))
  have hw0 : ContDiff ℝ 1 (fun t ↦ w t 0) := contDiff_pi.mp hw 0
  have hw1 : ContDiff ℝ 1 (fun t ↦ w t 1) := contDiff_pi.mp hw 1
  have hderiv : ∀ t ∈ Set.uIcc 0 (2 * Real.pi / a), HasDerivAt F (F' t) t := by
    intro t _
    have hd0 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hw0.differentiable one_ne_zero t).hasDerivAt)
    have hd1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hw1.differentiable one_ne_zero t).hasDerivAt)
    have hpair : HasDerivAt (fun τ ↦ brusselatorPair (brusselatorPhiStar a) (fun j ↦ (w τ j : ℂ)))
        (brusselatorPair (brusselatorPhiStar a)
          (fun j ↦ ((deriv (fun τ ↦ w τ j) t : ℝ) : ℂ))) t :=
      (hd0.const_mul (brusselatorPhiStar a 0)).add (hd1.const_mul (brusselatorPhiStar a 1))
    have hexp := hasDerivAt_cexp_mul (-Complex.I * (a : ℂ)) t
    have hadj := brusselatorConstMat_transpose_mulVec_phiStar a
    have hmat : brusselatorPair (brusselatorPhiStar a)
        (fun j ↦ (((brusselatorConstMat a).mulVec (w t) j : ℝ) : ℂ)) =
        (Complex.I * (a : ℂ)) * brusselatorPair (brusselatorPhiStar a) (fun j ↦ (w t j : ℂ)) := by
      have h0 := congrFun hadj 0; have h1 := congrFun hadj 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
      simp only [brusselatorPair, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; push_cast
      linear_combination (w t 0 : ℂ) * h0 + (w t 1 : ℂ) * h1
    refine (hpair.mul hexp).congr_deriv ?_
    dsimp only [F']
    have hlin : brusselatorPair (brusselatorPhiStar a)
        (fun j ↦ ((deriv (fun τ ↦ w τ j) t - (brusselatorConstMat a).mulVec (w t) j : ℝ) : ℂ)) =
        brusselatorPair (brusselatorPhiStar a) (fun j ↦ ((deriv (fun τ ↦ w τ j) t : ℝ) : ℂ)) -
          brusselatorPair (brusselatorPhiStar a)
            (fun j ↦ (((brusselatorConstMat a).mulVec (w t) j : ℝ) : ℂ)) := by
      simp only [brusselatorPair]; push_cast; ring
    rw [hlin, hmat]; ring
  have hcont : Continuous F' := by
    have hc0 : Continuous (deriv fun τ ↦ w τ 0) := hw0.continuous_deriv le_rfl
    have hc1 : Continuous (deriv fun τ ↦ w τ 1) := hw1.continuous_deriv le_rfl
    have hw0c := hw0.continuous; have hw1c := hw1.continuous
    dsimp only [F', brusselatorPair]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hexp_per : Complex.exp (-Complex.I * (a : ℂ) * ((2 * Real.pi / a : ℝ) : ℂ)) = 1 := by
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have harg : -Complex.I * (a : ℂ) * ((2 * Real.pi / a : ℝ) : ℂ) =
        ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [haC]
    rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I (-1)
  dsimp only [F]; rw [hper, hexp_per]; simp

end CriticalVectorsAndFredholm

end Papers.arxiv_2302_06343
