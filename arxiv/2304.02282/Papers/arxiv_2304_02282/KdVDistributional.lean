module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy A. Es'kin, Danil V. Davydov,
   Ekaterina D. Egorova, Alexey O. Malkhanov, Mikhail A. Akhukov, and Mikhail E. Smorkalov,
   "About optimal loss function for training physics-informed neural networks under respecting
   causality", arXiv:2304.02282, https://arxiv.org/abs/2304.02282. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.Leibniz
public import PaperLib.Analysis.Distribution.PointSupport
public import PaperLib.Analysis.PDE.KortewegDeVries.ConservationLaws

import TauCeti.Analysis.Distribution.Restriction
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Allen–Cahn, Korteweg–de Vries, Exact Solitons, and Distributional Spatial Extensions

Lean 4 formalization of Sections 4.1–4.2 (Eqs. (62), (64)–(74)) of Es'kin et al., *About optimal
loss function for training physics-informed neural networks under respecting causality*
(`arXiv:2304.02282v1`).

## Main declarations

- **Section 4.1 — Allen–Cahn**: `allenCahnResidual`,
  `allenCahnIC`, equilibria `allenCahnResidual_const`,
  `allenCahnResidual_zero`, `allenCahnResidual_one`,
  `allenCahnResidual_neg_one`, `allenCahnIC_neg_one_eq_one`,
  `deriv_allenCahnIC_neg_one`, `deriv_allenCahnIC_one`.
- **Section 4.2 — Korteweg–de Vries & exact soliton (Eqs. (64)–(66))**:
  `kdvResidual`, `kdvIC`, `periodic_kdvIC`,
  `isKdVSolution_iff_kdvResidual_eq_zero`, `kdvSolitonProfile`,
  `kdvResidual_solitonProfile`, `kdvResidual_solitonProfile_eq_zero_iff`,
  `kdvSoliton_eq_kdvSolitonProfile`, `kdvResidual_kdvSoliton_eq_zero`,
  `isKdVSolution_kdvSolitonProfile`, Zabusky–Kruskal specialization (`η = 1, μ = 0.022`).
- **Section 4.2.1 — Distributional calculus for `U*` & Discrepancies
  (Eqs. (67)–(73))**:
  `piecewiseSpatialExt`, `distUStar`, `lineDerivOp_distUStar`,
  `lineDerivOp_two_distUStar`, `lineDerivOp_three_distUStar`,
  `contDiff_deriv_of_top`, `contDiff_iteratedDeriv_two_of_top`,
  `lineDerivOp_three_distUStar_eq_eq68_leibniz`,
  `lineDerivOp_half_sq_distUStar`, `lineDerivOp_half_sq_distUStar_sub_eq68`,
  `eq68_burgers_jump_ne_half_sq_kdvIC`, `eq70ThirdDerivDist`,
  `lineDerivOp_three_distUStar_sub_eq70ThirdDerivDist`,
  `lineDerivOp_three_distUStar_eq_eq70_iff`,
  `eq68_ne_eq70_kdvIC_counterexample`,
  `eq68_ne_eq70_allenCahnIC_counterexample`,
  `tendsto_unshifted_cauchy_of_ne_zero`, `shifted_cauchy_self`,
  `tendsto_shifted_cauchy_self_atTop`,
  `eq73_unshifted_cauchy_limit_counterexample`.

## Source correspondence

- Eq. (62) (Sec. 4.1): `allenCahnResidual`, `allenCahnIC`, `allenCahnResidual_zero`,
  `allenCahnResidual_one`, `allenCahnResidual_neg_one`, `allenCahnIC_neg_one_eq_one`,
  `deriv_allenCahnIC_neg_one`, `deriv_allenCahnIC_one`.
- Eqs. (64)–(66) (Sec. 4.2): `kdvResidual`, `kdvIC`, `periodic_kdvIC`,
  `kdvIC_neg_one_eq_one`, `deriv_kdvIC_neg_one`, `deriv_kdvIC_one`,
  `isKdVSolution_iff_kdvResidual_eq_zero`.
- Eqs. (67)–(73) (Sec. 4.2.1): `piecewiseSpatialExt`, `distUStar`,
  `lineDerivOp_distUStar`, `lineDerivOp_two_distUStar`, `lineDerivOp_three_distUStar`,
  `lineDerivOp_three_distUStar_eq_eq68_leibniz`, `lineDerivOp_half_sq_distUStar`,
  `lineDerivOp_half_sq_distUStar_sub_eq68`, `eq68_burgers_jump_ne_half_sq_kdvIC`,
  `eq70ThirdDerivDist`, `lineDerivOp_three_distUStar_sub_eq70ThirdDerivDist`,
  `lineDerivOp_three_distUStar_eq_eq70_iff`, `eq73_unshifted_cauchy_limit_counterexample`.
- Eq. (74) (Sec. 4.2.2): `kdvSolitonProfile`, `kdvResidual_solitonProfile`,
  `kdvResidual_solitonProfile_eq_zero_iff`, `kdvSoliton_eq_kdvSolitonProfile`.

## Formalization Notes

- **Eq. (68) conservative Burgers flux vs. non-conservative product (Sec. 4.2.1, lines 645–646
  and Eq. (72), line 677 of `Eskin_PINN_2023.tex`)**: for the discontinuous spatial extension
  `U*`, the non-conservative product `U* ∂_x U*` pairs a jump discontinuity at `X₁, X₂` against
  Dirac masses `(v X₁ - f₁) δ_{X₁} + (f₂ - v X₂) δ_{X₂}` and is undefined in `𝓓'(ℝ)`.
  `lineDerivOp_half_sq_distUStar` formalizes the well-defined conservative Burgers flux
  `(1 / 2) ∂_x ((U*)^2)` in `𝓓'(ℝ)`, yielding the Rankine–Hugoniot jump weights
  `((v X₁ ^ 2 - f₁ ^ 2) / 2) δ_{X₁} + ((f₂ ^ 2 - v X₂ ^ 2) / 2) δ_{X₂}` consistent with
  `χ(0) = 1 / 2`, rather than Eq. (68)'s printed `f₁ (v - f₁) δ_{X₁} + f₂ (v - f₂) δ_{X₂}`
  (see `lineDerivOp_half_sq_distUStar_sub_eq68` and `eq68_burgers_jump_ne_half_sq_kdvIC`).
- **Eqs. (68)–(70) third-derivative reduction discrepancy (Sec. 4.2.1, lines 647–664 of
  `Eskin_PINN_2023.tex`)**: Eq. (68)'s
  smooth-multiplier form of `∂_x^3 U*` agrees identically with the exact distributional third
  derivative (`lineDerivOp_three_distUStar_eq_eq68_leibniz`), but passing from Eq. (68) to Eq. (70)
  via Eq. (69) omits the test-function derivatives, dropping `v'(X₁) δ'_{X₁} - v'(X₂) δ'_{X₂} +`
  `(v X₁ - f₁) δ''_{X₁} + (f₂ - v X₂) δ''_{X₂}`
  (`lineDerivOp_three_distUStar_sub_eq70ThirdDerivDist`).
  Equality holds iff `v X₁ = f₁ ∧ v X₂ = f₂ ∧ v' X₁ = 0 ∧ v' X₂ = 0`
  (`lineDerivOp_three_distUStar_eq_eq70_iff`), and fails both on the paper's KdV initial
  profile `cos(π x)` with zero exterior padding (`eq68_ne_eq70_kdvIC_counterexample`) and on
  Dirichlet-matched profiles with nonzero boundary slope
  (`eq68_ne_eq70_allenCahnIC_counterexample`).
- **Eq. (73) unshifted spatial Cauchy kernel discrepancy (Sec. 4.2.1, lines 685–686)**:
  the spatial Dirac approximation `lim_{(x, σ) → (X₁, 0)} σ / (x² + σ²)` omits the shift `x - X₁`
  in the denominator; whenever `X₁ ≠ 0` — in particular at the KdV left boundary `X₁ = -1` — this
  limit is `0` (`eq73_unshifted_cauchy_limit_counterexample`), whereas the shifted denominator
  `(x - X₁)² + σ²` evaluates at `x = X₁` to `σ⁻¹` and diverges to `+∞` as `σ → 0⁺`.
-/

public section

namespace Papers.arxiv_2304_02282

noncomputable section

open Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology

namespace TauCeti
export PaperLib.PDE (IsKdVSolution isKdVSolution_iff kdvSoliton kdvSoliton_apply
  isKdVSolution_kdvSoliton)
end TauCeti

/-! ### 1. Allen–Cahn Benchmark PDE (Section 4.1, Eq. (62)) -/

section AllenCahn

/-- Pointwise PDE residual of the 1D Allen–Cahn equation:
`u_t - 0.0001 u_{xx} + 5 u^3 - 5 u`. -/
def allenCahnResidual (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ u s x) t - (1 / 10000 : ℝ) * iteratedDeriv 2 (u t) x +
    5 * (u t x) ^ 3 - 5 * u t x

/-- Definitional expansion of `allenCahnResidual`. -/
theorem allenCahnResidual_def (u : ℝ → ℝ → ℝ) : allenCahnResidual u = fun t x ↦
    deriv (fun s ↦ u s x) t - (1 / 10000 : ℝ) * iteratedDeriv 2 (u t) x +
      5 * (u t x) ^ 3 - 5 * u t x := by rfl

/-- Pointwise evaluation of `allenCahnResidual`. -/
@[simp, grind =]
theorem allenCahnResidual_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) : allenCahnResidual u t x =
    deriv (fun s ↦ u s x) t - (1 / 10000 : ℝ) * iteratedDeriv 2 (u t) x +
      5 * (u t x) ^ 3 - 5 * u t x := by rfl

/-- Initial condition for the Allen–Cahn benchmark: `x ↦ x^2 cos(π x)`. -/
def allenCahnIC (x : ℝ) : ℝ := x ^ 2 * Real.cos (Real.pi * x)

/-- Definitional expansion of `allenCahnIC`. -/
theorem allenCahnIC_def : allenCahnIC = fun x ↦ x ^ 2 * Real.cos (Real.pi * x) := by rfl

/-- Pointwise evaluation of `allenCahnIC`. -/
@[simp, grind =]
theorem allenCahnIC_apply (x : ℝ) : allenCahnIC x = x ^ 2 * Real.cos (Real.pi * x) := by rfl

/-- Allen–Cahn residual evaluated at a constant field `u ≡ c`. -/
theorem allenCahnResidual_const (c t x : ℝ) :
    allenCahnResidual (fun _ _ ↦ c) t x = 5 * c * (c - 1) * (c + 1) := by
  rw [allenCahnResidual_apply, deriv_const, iteratedDeriv_succ',
    show deriv (fun _ : ℝ ↦ c) = 0 from funext fun _ ↦ deriv_const _ c]
  simp; ring

/-- A constant field `u ≡ c` solves the Allen–Cahn PDE iff `c = 0`, `c = 1`, or `c = -1`. -/
theorem allenCahnResidual_const_eq_zero_iff (c : ℝ) :
    (∀ t x : ℝ, allenCahnResidual (fun _ _ ↦ c) t x = 0) ↔ c = 0 ∨ c = 1 ∨ c = -1 := by
  simp_rw [allenCahnResidual_const]
  constructor
  · intro h
    rcases mul_eq_zero.mp (h 0 0) with hc | hc1
    · rcases mul_eq_zero.mp hc with h5c | hsub
      · left; linarith
      · right; left; linarith
    · right; right; linarith
  · rintro (rfl | rfl | rfl) t x <;> norm_num

private lemma allenCahn_const_eq_of_mem {c : ℝ} (hc : c = 0 ∨ c = 1 ∨ c = -1) (t x : ℝ) :
    allenCahnResidual (fun _ _ ↦ c) t x = 0 ∧
      (fun _ _ : ℝ ↦ c) t (-1) = (fun _ _ : ℝ ↦ c) t 1 ∧
      deriv (fun _ : ℝ ↦ c) (-1) = deriv (fun _ : ℝ ↦ c) 1 :=
  ⟨(allenCahnResidual_const_eq_zero_iff c).mpr hc t x, rfl, by simp⟩

/-- The constant equilibrium `u ≡ 0` satisfies the Allen–Cahn PDE and periodic BCs on `[-1, 1]`. -/
theorem allenCahnResidual_zero (t x : ℝ) :
    allenCahnResidual (fun _ _ ↦ (0 : ℝ)) t x = 0 ∧
      (fun _ _ : ℝ ↦ (0 : ℝ)) t (-1) = (fun _ _ : ℝ ↦ (0 : ℝ)) t 1 ∧
      deriv (fun _ : ℝ ↦ (0 : ℝ)) (-1) = deriv (fun _ : ℝ ↦ (0 : ℝ)) 1 :=
  allenCahn_const_eq_of_mem (Or.inl rfl) t x

/-- The constant equilibrium `u ≡ 1` satisfies the Allen–Cahn PDE and periodic BCs on `[-1, 1]`. -/
theorem allenCahnResidual_one (t x : ℝ) :
    allenCahnResidual (fun _ _ ↦ (1 : ℝ)) t x = 0 ∧
      (fun _ _ : ℝ ↦ (1 : ℝ)) t (-1) = (fun _ _ : ℝ ↦ (1 : ℝ)) t 1 ∧
      deriv (fun _ : ℝ ↦ (1 : ℝ)) (-1) = deriv (fun _ : ℝ ↦ (1 : ℝ)) 1 :=
  allenCahn_const_eq_of_mem (Or.inr (Or.inl rfl)) t x

/-- The constant equilibrium `u ≡ -1` satisfies the Allen–Cahn PDE and periodic BCs on `[-1, 1]`. -/
theorem allenCahnResidual_neg_one (t x : ℝ) :
    allenCahnResidual (fun _ _ ↦ (-1 : ℝ)) t x = 0 ∧
      (fun _ _ : ℝ ↦ (-1 : ℝ)) t (-1) = (fun _ _ : ℝ ↦ (-1 : ℝ)) t 1 ∧
      deriv (fun _ : ℝ ↦ (-1 : ℝ)) (-1) = deriv (fun _ : ℝ ↦ (-1 : ℝ)) 1 :=
  allenCahn_const_eq_of_mem (Or.inr (Or.inr rfl)) t x

/-- Value of `allenCahnIC` at `x = -1`: `allenCahnIC (-1) = -1`. -/
theorem allenCahnIC_neg_one : allenCahnIC (-1) = -1 := by simp [allenCahnIC_apply]

/-- Value of `allenCahnIC` at `x = 1`: `allenCahnIC 1 = -1`. -/
theorem allenCahnIC_one : allenCahnIC 1 = -1 := by simp [allenCahnIC_apply]

/-- Periodic Dirichlet boundary match of `allenCahnIC` at `x = ±1`. -/
theorem allenCahnIC_neg_one_eq_one : allenCahnIC (-1) = allenCahnIC 1 := by
  rw [allenCahnIC_neg_one, allenCahnIC_one]

/-- Pointwise derivative formula for `allenCahnIC`:
`d/dx (x^2 cos(π x)) = 2 x cos(π x) - π x^2 sin(π x)`. -/
theorem hasDerivAt_allenCahnIC (x : ℝ) :
    HasDerivAt allenCahnIC
      (2 * x * Real.cos (Real.pi * x) - Real.pi * x ^ 2 * Real.sin (Real.pi * x)) x := by
  have hx2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (Real.pi * y))
      (-Real.sin (Real.pi * x) * Real.pi) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (Real.pi * x)).comp x hlin
  rw [allenCahnIC_def]; exact (hx2.mul hcos).congr_deriv (by ring)

/-- `allenCahnIC` has smoothness `C^∞` on `ℝ`. -/
theorem contDiff_allenCahnIC {n : WithTop ℕ∞} : ContDiff ℝ n allenCahnIC := by
  rw [allenCahnIC_def]; fun_prop

/-- Boundary slope of `allenCahnIC` at `x = -1`: `deriv allenCahnIC (-1) = 2`. -/
theorem deriv_allenCahnIC_neg_one : deriv allenCahnIC (-1) = 2 := by
  rw [(hasDerivAt_allenCahnIC (-1)).deriv]; simp

/-- Boundary slope of `allenCahnIC` at `x = 1`: `deriv allenCahnIC 1 = -2`. -/
theorem deriv_allenCahnIC_one : deriv allenCahnIC 1 = -2 := by
  rw [(hasDerivAt_allenCahnIC 1).deriv]; simp

/-- `allenCahnIC` violates the periodic Neumann condition at `±1` (`2 ≠ -2`). -/
theorem deriv_allenCahnIC_neg_one_ne_one : deriv allenCahnIC (-1) ≠ deriv allenCahnIC 1 := by
  rw [deriv_allenCahnIC_neg_one, deriv_allenCahnIC_one]; norm_num

end AllenCahn

/-! ### 2. Korteweg–de Vries PDE and Exact Soliton (Section 4.2, Eqs. (64)–(66), (74)) -/

section KdV

/-- Pointwise PDE residual of the 1D Korteweg–de Vries equation:
`u_t + η u u_x + μ^2 u_{xxx}`. -/
def kdvResidual (η μ : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ u s x) t + η * u t x * deriv (u t) x + μ ^ 2 * iteratedDeriv 3 (u t) x

/-- Definitional expansion of `kdvResidual`. -/
theorem kdvResidual_def (η μ : ℝ) (u : ℝ → ℝ → ℝ) : kdvResidual η μ u = fun t x ↦
    deriv (fun s ↦ u s x) t + η * u t x * deriv (u t) x + μ ^ 2 * iteratedDeriv 3 (u t) x := by
  rfl

/-- Pointwise evaluation of `kdvResidual`. -/
@[simp, grind =]
theorem kdvResidual_apply (η μ : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : kdvResidual η μ u t x =
    deriv (fun s ↦ u s x) t + η * u t x * deriv (u t) x + μ ^ 2 * iteratedDeriv 3 (u t) x := by
  rfl

/-- Initial condition for the Korteweg–de Vries benchmark: `x ↦ cos(π x)`. -/
def kdvIC (x : ℝ) : ℝ := Real.cos (Real.pi * x)

/-- Definitional expansion of `kdvIC`. -/
theorem kdvIC_def : kdvIC = fun x ↦ Real.cos (Real.pi * x) := by rfl

/-- Pointwise evaluation of `kdvIC`. -/
@[simp, grind =]
theorem kdvIC_apply (x : ℝ) : kdvIC x = Real.cos (Real.pi * x) := by rfl

/-- `kdvIC` is spatially `2`-periodic on `ℝ`. -/
theorem periodic_kdvIC : Function.Periodic kdvIC 2 := fun x ↦ by
  rw [kdvIC_apply, kdvIC_apply, mul_add, mul_comm Real.pi 2, Real.cos_add_two_pi]

/-- Value of `kdvIC` at `x = -1`: `kdvIC (-1) = -1`. -/
theorem kdvIC_neg_one : kdvIC (-1) = -1 := by simp [kdvIC_apply]

/-- Value of `kdvIC` at `x = 1`: `kdvIC 1 = -1`. -/
theorem kdvIC_one : kdvIC 1 = -1 := by simp [kdvIC_apply]

/-- Periodic boundary equality `kdvIC (-1) = kdvIC 1`. -/
theorem kdvIC_neg_one_eq_one : kdvIC (-1) = kdvIC 1 := by rw [kdvIC_neg_one, kdvIC_one]

/-- Pointwise derivative of `kdvIC`: `d/dx cos(π x) = -π sin(π x)`. -/
theorem hasDerivAt_kdvIC (x : ℝ) :
    HasDerivAt kdvIC (-Real.pi * Real.sin (Real.pi * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  rw [kdvIC_def]; exact ((Real.hasDerivAt_cos (Real.pi * x)).comp x hlin).congr_deriv (by ring)

/-- `kdvIC` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_kdvIC {n : WithTop ℕ∞} : ContDiff ℝ n kdvIC := by rw [kdvIC_def]; fun_prop

/-- Boundary slope of `kdvIC` at `x = -1`: `deriv kdvIC (-1) = 0`. -/
theorem deriv_kdvIC_neg_one : deriv kdvIC (-1) = 0 := by rw [(hasDerivAt_kdvIC (-1)).deriv]; simp

/-- Boundary slope of `kdvIC` at `x = 1`: `deriv kdvIC 1 = 0`. -/
theorem deriv_kdvIC_one : deriv kdvIC 1 = 0 := by rw [(hasDerivAt_kdvIC 1).deriv]; simp

/-- Every classical solution in `TauCeti.IsKdVSolution (μ ^ 2) η u` has zero `kdvResidual η μ u`. -/
theorem kdvResidual_eq_zero_of_isKdVSolution {η μ : ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : TauCeti.IsKdVSolution (μ ^ 2) η u) (t x : ℝ) :
    kdvResidual η μ u t x = 0 := by
  obtain ⟨_, _, hpde⟩ := TauCeti.isKdVSolution_iff.mp hsol
  rw [kdvResidual_apply, add_right_comm]
  exact hpde t x

/-- Equivalence between `TauCeti.IsKdVSolution (μ ^ 2) η u` and regularity plus vanishing of
`kdvResidual η μ u`. -/
theorem isKdVSolution_iff_kdvResidual_eq_zero (η μ : ℝ) (u : ℝ → ℝ → ℝ) :
    TauCeti.IsKdVSolution (μ ^ 2) η u ↔
      (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (u t)) ∧
        (∀ t x : ℝ, kdvResidual η μ u t x = 0) := by
  rw [TauCeti.isKdVSolution_iff]
  simp only [kdvResidual_apply, add_right_comm]

/-- Four-parameter traveling `sech^2` soliton profile:
`kdvSolitonProfile a b c d x t = c * sech^2(a * x - b * t - d)`. -/
def kdvSolitonProfile (a b c d : ℝ) (x t : ℝ) : ℝ :=
  c * (Real.cosh (a * x - b * t - d))⁻¹ ^ 2

/-- Definitional expansion of `kdvSolitonProfile`. -/
theorem kdvSolitonProfile_def (a b c d : ℝ) :
    kdvSolitonProfile a b c d = fun x t ↦ c * (Real.cosh (a * x - b * t - d))⁻¹ ^ 2 := by rfl

/-- Pointwise evaluation of `kdvSolitonProfile`. -/
@[simp, grind =]
theorem kdvSolitonProfile_apply (a b c d x t : ℝ) :
    kdvSolitonProfile a b c d x t = c * (Real.cosh (a * x - b * t - d))⁻¹ ^ 2 := by rfl

private lemma hasDerivAt_inv_cosh_sq_local (z : ℝ) :
    HasDerivAt (fun y ↦ (Real.cosh y)⁻¹ ^ 2) (-2 * Real.tanh z * (Real.cosh z)⁻¹ ^ 2) z :=
  ((Real.hasDerivAt_inv_cosh z).pow 2).congr_deriv (by ring)

/-- Exact pointwise KdV residual of the four-parameter `sech^2` profile:
`kdvResidual η μ (fun t x ↦ kdvSolitonProfile a b c d x t) t x =`
`2 * c * tanh θ * sech^2 θ * ((b - 4 μ^2 a^3) + a * (12 μ^2 a^2 - η c) * sech^2 θ)`
where `θ = a x - b t - d`. -/
theorem kdvResidual_solitonProfile (η μ a b c d t x : ℝ) :
    kdvResidual η μ (fun t x ↦ kdvSolitonProfile a b c d x t) t x =
      2 * c * Real.tanh (a * x - b * t - d) * (Real.cosh (a * x - b * t - d))⁻¹ ^ 2 *
        ((b - 4 * μ ^ 2 * a ^ 3) +
          a * (12 * μ ^ 2 * a ^ 2 - η * c) * (Real.cosh (a * x - b * t - d))⁻¹ ^ 2) := by
  let θ : ℝ → ℝ → ℝ := fun s y ↦ a * y - b * s - d
  have hθ_t (s y : ℝ) : HasDerivAt (fun r ↦ θ r y) (-b) s :=
    show HasDerivAt (fun r : ℝ ↦ a * y - b * r - d) (-b) s by
      simpa using ((hasDerivAt_const s (a * y)).sub ((hasDerivAt_id s).const_mul b)).sub_const d
  have hθ_x (s y : ℝ) : HasDerivAt (θ s) a y := by
    simpa [θ] using (((hasDerivAt_id y).const_mul a).sub_const (b * s)).sub_const d
  have hdt : HasDerivAt (fun s ↦ kdvSolitonProfile a b c d x s)
      (2 * b * c * Real.tanh (θ t x) * (Real.cosh (θ t x))⁻¹ ^ 2) t := by
    have hd : HasDerivAt (fun s ↦ c * (Real.cosh (θ s x))⁻¹ ^ 2)
        (c * ((-2 * Real.tanh (θ t x) * (Real.cosh (θ t x))⁻¹ ^ 2) * (-b))) t := by
      simpa only [Function.comp_def] using
        (((hasDerivAt_inv_cosh_sq_local (θ t x)).comp t (hθ_t t x))).const_mul c
    simpa only [kdvSolitonProfile_apply] using hd.congr_deriv (by ring)
  have hdx1_at (y : ℝ) : HasDerivAt (fun z ↦ kdvSolitonProfile a b c d z t)
      (-(2 * a * c) * Real.tanh (θ t y) * (Real.cosh (θ t y))⁻¹ ^ 2) y := by
    have hd : HasDerivAt (fun z ↦ c * (Real.cosh (θ t z))⁻¹ ^ 2)
        (c * ((-2 * Real.tanh (θ t y) * (Real.cosh (θ t y))⁻¹ ^ 2) * a)) y := by
      simpa only [Function.comp_def] using
        (((hasDerivAt_inv_cosh_sq_local (θ t y)).comp y (hθ_x t y))).const_mul c
    simpa only [kdvSolitonProfile_apply] using hd.congr_deriv (by ring)
  have hdx1_eq : deriv (fun z ↦ kdvSolitonProfile a b c d z t) =
      fun y ↦ -(2 * a * c) * Real.tanh (θ t y) * (Real.cosh (θ t y))⁻¹ ^ 2 :=
    funext fun y ↦ (hdx1_at y).deriv
  have hdx2_at (y : ℝ) : HasDerivAt (deriv (fun z ↦ kdvSolitonProfile a b c d z t))
      (a ^ 2 * c * (4 * (Real.cosh (θ t y))⁻¹ ^ 2 - 6 * (Real.cosh (θ t y))⁻¹ ^ 4)) y := by
    have hT := (Real.hasDerivAt_tanh (θ t y)).comp y (hθ_x t y)
    have hS2 := (hasDerivAt_inv_cosh_sq_local (θ t y)).comp y (hθ_x t y)
    rw [hdx1_eq]
    refine ((hT.const_mul (-(2 * a * c))).mul hS2).congr_deriv ?_
    have hsq := Real.one_sub_tanh_sq (θ t y)
    rw [one_div, ← inv_pow] at hsq ⊢
    change -(2 * a * c) * ((Real.cosh (θ t y))⁻¹ ^ 2 * a) * (Real.cosh (θ t y))⁻¹ ^ 2 +
        -(2 * a * c) * Real.tanh (θ t y) *
          ((-2 * Real.tanh (θ t y) * (Real.cosh (θ t y))⁻¹ ^ 2) * a) = _
    linear_combination -4 * a ^ 2 * c * (Real.cosh (θ t y))⁻¹ ^ 2 * hsq
  have hdx2_eq : iteratedDeriv 2 (fun z ↦ kdvSolitonProfile a b c d z t) =
      fun y ↦ a ^ 2 * c * (4 * (Real.cosh (θ t y))⁻¹ ^ 2 - 6 * (Real.cosh (θ t y))⁻¹ ^ 4) :=
    funext fun y ↦ by rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, (hdx2_at y).deriv]
  have hdx3 : HasDerivAt (iteratedDeriv 2 (fun z ↦ kdvSolitonProfile a b c d z t))
      (a ^ 3 * c * (-8 * Real.tanh (θ t x) * (Real.cosh (θ t x))⁻¹ ^ 2 +
        24 * Real.tanh (θ t x) * (Real.cosh (θ t x))⁻¹ ^ 4)) x := by
    have hS : HasDerivAt (fun z ↦ (Real.cosh (θ t z))⁻¹)
        ((-Real.tanh (θ t x) * (Real.cosh (θ t x))⁻¹) * a) x := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_inv_cosh (θ t x)).comp x (hθ_x t x)
    rw [hdx2_eq]
    exact ((((hS.pow 2).const_mul 4).sub ((hS.pow 4).const_mul 6)).const_mul
      (a ^ 2 * c)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  rw [kdvResidual_apply, hdt.deriv, congr_fun (iteratedDeriv_succ (n := 2)) x, hdx3.deriv,
    hdx1_eq, kdvSolitonProfile_apply]
  dsimp only [θ]; ring

/-- Exact characterization of when `kdvSolitonProfile a b c d` solves the KdV PDE: for `a ≠ 0`
and `c ≠ 0`, `kdvResidual` vanishes everywhere iff `b = 4 * μ^2 * a^3` and `η * c = 12 * μ^2 * a^2`.
-/
theorem kdvResidual_solitonProfile_eq_zero_iff {η μ a b c d : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    (∀ t x : ℝ, kdvResidual η μ (fun t x ↦ kdvSolitonProfile a b c d x t) t x = 0) ↔
      b = 4 * μ ^ 2 * a ^ 3 ∧ η * c = 12 * μ ^ 2 * a ^ 2 := by
  simp_rw [kdvResidual_solitonProfile]
  constructor
  · intro h
    have heval (z : ℝ) (hz : 0 < z) :
        (b - 4 * μ ^ 2 * a ^ 3) + a * (12 * μ ^ 2 * a ^ 2 - η * c) * (Real.cosh z)⁻¹ ^ 2 = 0 := by
      have hpt := h 0 ((z + d) / a)
      rw [show a * ((z + d) / a) - b * 0 - d = z by field_simp [ha]; ring] at hpt
      have htanh : Real.tanh z ≠ 0 :=
        (by simpa [Real.tanh_zero] using Real.tanh_lt_tanh_iff.mpr hz : 0 < Real.tanh z).ne'
      have hpref : 2 * c * Real.tanh z * (Real.cosh z)⁻¹ ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) htanh)
          (pow_ne_zero 2 (inv_ne_zero (Real.cosh_pos z).ne'))
      exact (mul_eq_zero.mp hpt).resolve_left hpref
    have h1 := heval 1 zero_lt_one; have h2 := heval 2 zero_lt_two
    have hinv_lt : (Real.cosh 2)⁻¹ < (Real.cosh 1)⁻¹ :=
      inv_strictAnti₀ (Real.cosh_pos 1) (Real.cosh_lt_cosh.mpr (by norm_num))
    have hsq_ne : (Real.cosh 1)⁻¹ ^ 2 - (Real.cosh 2)⁻¹ ^ 2 ≠ 0 :=
      sub_ne_zero.mpr (by nlinarith [inv_nonneg.mpr (Real.cosh_pos 2).le])
    have hdiff :
        a * (12 * μ ^ 2 * a ^ 2 - η * c) * ((Real.cosh 1)⁻¹ ^ 2 - (Real.cosh 2)⁻¹ ^ 2) = 0 := by
      linarith
    have hamp : 12 * μ ^ 2 * a ^ 2 - η * c = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsq_ne)).resolve_left ha
    have hb : b - 4 * μ ^ 2 * a ^ 3 = 0 := by
      rw [hamp, mul_zero, zero_mul, add_zero] at h1; exact h1
    exact ⟨sub_eq_zero.mp hb, (sub_eq_zero.mp hamp).symm⟩
  · rintro ⟨rfl, hc_eq⟩ t x; rw [hc_eq]; ring

/-- Bridge between `TauCeti.kdvSoliton` and `kdvSolitonProfile`. -/
theorem kdvSoliton_eq_kdvSolitonProfile (μ η a x₀ t x : ℝ) :
    TauCeti.kdvSoliton (μ ^ 2) η a x₀ t x =
      kdvSolitonProfile a (4 * μ ^ 2 * a ^ 3) (12 * μ ^ 2 * a ^ 2 / η) (a * x₀) x t := by
  rw [TauCeti.kdvSoliton_apply, kdvSolitonProfile_apply]
  congr 1; congr 2; congr 1; ring

/-- For `η ≠ 0`, `TauCeti.kdvSoliton (μ ^ 2) η κ x₀` has zero `kdvResidual η μ` via
`TauCeti.isKdVSolution_kdvSoliton`. -/
theorem kdvResidual_kdvSoliton_eq_zero {η : ℝ} (hη : η ≠ 0) (μ κ x₀ t x : ℝ) :
    kdvResidual η μ (TauCeti.kdvSoliton (μ ^ 2) η κ x₀) t x = 0 :=
  kdvResidual_eq_zero_of_isKdVSolution (TauCeti.isKdVSolution_kdvSoliton hη) t x

/-- For `η ≠ 0`, the matched soliton profile `kdvSolitonProfile` is a global classical solution in
`TauCeti.IsKdVSolution (μ ^ 2) η`. -/
theorem isKdVSolution_kdvSolitonProfile {η μ : ℝ} (hη : η ≠ 0) (a d : ℝ) :
    TauCeti.IsKdVSolution (μ ^ 2) η
      (fun t x ↦ kdvSolitonProfile a (4 * μ ^ 2 * a ^ 3) (12 * μ ^ 2 * a ^ 2 / η) d x t) := by
  refine (isKdVSolution_iff_kdvResidual_eq_zero η μ _).mpr ⟨fun t x ↦ ?_, fun t ↦ ?_, fun t x ↦ ?_⟩
  · have harg : ContDiff ℝ 1 (fun s : ℝ ↦ a * x - (4 * μ ^ 2 * a ^ 3) * s - d) := by fun_prop
    have hfun : ContDiff ℝ 1
        (fun s : ℝ ↦ kdvSolitonProfile a (4 * μ ^ 2 * a ^ 3) (12 * μ ^ 2 * a ^ 2 / η) d x s) :=
      contDiff_const.mul
        (((Real.contDiff_cosh.of_le le_top).comp harg).inv (fun _ ↦ (Real.cosh_pos _).ne') |>.pow 2)
    exact hfun.differentiable one_ne_zero t
  · have harg : ContDiff ℝ 3 (fun y : ℝ ↦ a * y - (4 * μ ^ 2 * a ^ 3) * t - d) := by fun_prop
    exact contDiff_const.mul
      (((Real.contDiff_cosh.of_le le_top).comp harg).inv (fun _ ↦ (Real.cosh_pos _).ne') |>.pow 2)
  · rw [kdvResidual_solitonProfile, mul_div_cancel₀ _ hη]
    ring

/-- Specialization of the soliton bridge to the Zabusky–Kruskal parameters `η = 1`, `μ = 0.022`
used in Section 4.2. -/
theorem kdvSoliton_zabuskyKruskal_eq (a x₀ t x : ℝ) :
    TauCeti.kdvSoliton ((0.022 : ℝ) ^ 2) 1 a x₀ t x =
      kdvSolitonProfile a (4 * (0.022 : ℝ) ^ 2 * a ^ 3)
        (12 * (0.022 : ℝ) ^ 2 * a ^ 2) (a * x₀) x t := by
  simpa using kdvSoliton_eq_kdvSolitonProfile 0.022 1 a x₀ t x

/-- Exact Zabusky–Kruskal (`η = 1`, `μ = 0.022`) global KdV solution and zero residual for the
matched `sech^2` soliton profile. -/
theorem isKdVSolution_kdvSolitonProfile_zabuskyKruskal (a d : ℝ) :
    TauCeti.IsKdVSolution ((0.022 : ℝ) ^ 2) 1
        (fun t x ↦ kdvSolitonProfile a (4 * (0.022 : ℝ) ^ 2 * a ^ 3)
          (12 * (0.022 : ℝ) ^ 2 * a ^ 2) d x t) ∧
      ∀ t x : ℝ, kdvResidual 1 0.022
        (fun t x ↦ kdvSolitonProfile a (4 * (0.022 : ℝ) ^ 2 * a ^ 3)
          (12 * (0.022 : ℝ) ^ 2 * a ^ 2) d x t) t x = 0 := by
  have hsol : TauCeti.IsKdVSolution ((0.022 : ℝ) ^ 2) 1
      (fun t x ↦ kdvSolitonProfile a (4 * (0.022 : ℝ) ^ 2 * a ^ 3)
        (12 * (0.022 : ℝ) ^ 2 * a ^ 2) d x t) := by
    simpa using isKdVSolution_kdvSolitonProfile (η := 1) (μ := 0.022) one_ne_zero a d
  exact ⟨hsol, fun t x ↦ kdvResidual_eq_zero_of_isKdVSolution hsol t x⟩

end KdV

/-! ### 3. Distributional Calculus for `U*` and Errata (Section 4.2.1, Eqs. (67)–(73)) -/

section SpatialDistributionalCalculus

/-- Piecewise spatial extension `U*(x)`: equals `f₁` for
`x < X₁`, `v x` for `X₁ ≤ x ≤ X₂`, and `f₂` for `X₂ < x`. -/
def piecewiseSpatialExt (v : ℝ → ℝ) (f₁ f₂ X₁ X₂ : ℝ) (x : ℝ) : ℝ :=
  if x < X₁ then f₁ else if x ≤ X₂ then v x else f₂

/-- Definitional expansion of `piecewiseSpatialExt`. -/
theorem piecewiseSpatialExt_def (v : ℝ → ℝ) (f₁ f₂ X₁ X₂ : ℝ) :
    piecewiseSpatialExt v f₁ f₂ X₁ X₂ =
      fun x ↦ if x < X₁ then f₁ else if x ≤ X₂ then v x else f₂ := by rfl

/-- Pointwise evaluation of `piecewiseSpatialExt`. -/
@[simp, grind =]
theorem piecewiseSpatialExt_apply (v : ℝ → ℝ) (f₁ f₂ X₁ X₂ x : ℝ) :
    piecewiseSpatialExt v f₁ f₂ X₁ X₂ x =
      if x < X₁ then f₁ else if x ≤ X₂ then v x else f₂ := by rfl

/-- Left exterior branch of `piecewiseSpatialExt`: for `x < X₁`, `U*(x) = f₁`. -/
theorem piecewiseSpatialExt_of_lt (v : ℝ → ℝ) (f₁ f₂ : ℝ) {X₁ X₂ x : ℝ} (hx : x < X₁) :
    piecewiseSpatialExt v f₁ f₂ X₁ X₂ x = f₁ := by simp [piecewiseSpatialExt_apply, hx]

/-- Interior branch of `piecewiseSpatialExt`: for `X₁ ≤ x ≤ X₂`, `U*(x) = v x`. -/
theorem piecewiseSpatialExt_of_mem_Icc (v : ℝ → ℝ) (f₁ f₂ : ℝ) {X₁ X₂ x : ℝ}
    (hx₁ : X₁ ≤ x) (hx₂ : x ≤ X₂) : piecewiseSpatialExt v f₁ f₂ X₁ X₂ x = v x := by
  simp [piecewiseSpatialExt_apply, not_lt.mpr hx₁, hx₂]

/-- Right exterior branch of `piecewiseSpatialExt`: for `X₁ ≤ X₂ < x`, `U*(x) = f₂`. -/
theorem piecewiseSpatialExt_of_gt (v : ℝ → ℝ) (f₁ f₂ : ℝ) {X₁ X₂ x : ℝ}
    (hX : X₁ ≤ X₂) (hx : X₂ < x) : piecewiseSpatialExt v f₁ f₂ X₁ X₂ x = f₂ := by
  simp [piecewiseSpatialExt_apply, not_lt.mpr (hX.trans hx.le), not_le.mpr hx]

/-- Local Lebesgue integrability of `piecewiseSpatialExt` on `ℝ` for any continuous `v`. -/
theorem locallyIntegrableOn_piecewiseSpatialExt {v : ℝ → ℝ} (hv : Continuous v)
    (f₁ f₂ X₁ X₂ : ℝ) :
    LocallyIntegrableOn (piecewiseSpatialExt v f₁ f₂ X₁ X₂) (⊤ : Opens ℝ) volume := by
  rw [Opens.coe_top, locallyIntegrableOn_univ]
  have hmeas : Measurable (piecewiseSpatialExt v f₁ f₂ X₁ X₂) :=
    Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iic hv.measurable measurable_const)
  refine ((continuous_const (y := |f₁| + |f₂|)).add hv.norm).locallyIntegrable.mono
    hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hnonneg : 0 ≤ (|f₁| + |f₂|) + ‖v x‖ := by positivity
  change ‖piecewiseSpatialExt v f₁ f₂ X₁ X₂ x‖ ≤ ‖(|f₁| + |f₂|) + ‖v x‖‖
  rw [Real.norm_of_nonneg hnonneg, piecewiseSpatialExt_apply]
  split_ifs
  · rw [Real.norm_eq_abs]; linarith [abs_nonneg f₂, norm_nonneg (v x)]
  · linarith [abs_nonneg f₁, abs_nonneg f₂]
  · rw [Real.norm_eq_abs]; linarith [abs_nonneg f₁, norm_nonneg (v x)]

/-- Classical distribution on `(⊤ : Opens ℝ)` induced by the piecewise spatial extension
`piecewiseSpatialExt v f₁ f₂ X₁ X₂` via `Distribution.ofFun`. -/
def distUStar (v : ℝ → ℝ) (hv : Continuous v) (f₁ f₂ X₁ X₂ : ℝ) :
    𝓓'((⊤ : Opens ℝ), ℝ) :=
  TestFunction.limitCLM ℝ
    (fun φ ↦
      (Distribution.ofFun (⊤ : Opens ℝ) (piecewiseSpatialExt v f₁ f₂ X₁ X₂) volume ⊤) φ)
    (fun _ _ ↦
      ContDiffMapSupportedIn.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ)
        volume (piecewiseSpatialExt v f₁ f₂ X₁ X₂))
    (fun K K_sub_Ω f ↦ by
      have hloc := locallyIntegrableOn_piecewiseSpatialExt hv f₁ f₂ X₁ X₂
      have hint := hloc.integrableOn_compact_subset K_sub_Ω K.isCompact
      rw [Distribution.ofFun_apply hloc,
        ContDiffMapSupportedIn.integralAgainstBilinCLM_eq_integral hint]
      rfl)

/-- Definitional identification of `distUStar` with `Distribution.ofFun`. -/
theorem distUStar_def (v : ℝ → ℝ) (hv : Continuous v) (f₁ f₂ X₁ X₂ : ℝ) :
    distUStar v hv f₁ f₂ X₁ X₂ =
      Distribution.ofFun (⊤ : Opens ℝ) (piecewiseSpatialExt v f₁ f₂ X₁ X₂) volume ⊤ := by
  ext φ; rfl

/-- Pairing `distUStar v hv f₁ f₂ X₁ X₂` with a test function `φ`. -/
@[simp, grind =]
theorem distUStar_apply (v : ℝ → ℝ) (hv : Continuous v) (f₁ f₂ X₁ X₂ : ℝ)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    distUStar v hv f₁ f₂ X₁ X₂ φ =
      ∫ x : ℝ, φ x * piecewiseSpatialExt v f₁ f₂ X₁ X₂ x := by
  rw [distUStar_def,
    Distribution.ofFun_apply (locallyIntegrableOn_piecewiseSpatialExt hv f₁ f₂ X₁ X₂)]; rfl

private lemma locallyIntegrableOn_indicator_Ioo {w : ℝ → ℝ} (hw : Continuous w) (X₁ X₂ : ℝ) :
    LocallyIntegrableOn (Set.indicator (Set.Ioo X₁ X₂) w) (⊤ : Opens ℝ) volume := by
  rw [Opens.coe_top, locallyIntegrableOn_univ]
  refine hw.norm.locallyIntegrable.mono
    (hw.measurable.indicator measurableSet_Ioo).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg (w x))]; exact norm_indicator_le_norm_self w x

private lemma neg_integral_Ioo_deriv_mul {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    {X₁ X₂ : ℝ} (hX : X₁ < X₂) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    -(∫ x in Set.Ioo X₁ X₂, deriv φ x * w x) =
      (∫ x in Set.Ioo X₁ X₂, φ x * deriv w x) + w X₁ * φ X₁ - w X₂ * φ X₂ := by
  have hg_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ φ y * w y)
      (deriv φ x * w x + φ x * deriv w x) x := fun x ↦
    (φ.contDiff.differentiable (by simp) x).hasDerivAt.mul
      (hw.differentiable one_ne_zero x).hasDerivAt
  have hint1 : IntegrableOn (fun x : ℝ ↦ deriv φ x * w x) (Set.Ioo X₁ X₂) volume :=
    ((φ.contDiff.continuous_deriv (by simp)).mul
      hw.continuous).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun x : ℝ ↦ φ x * deriv w x) (Set.Ioo X₁ X₂) volume :=
    (φ.continuous.mul (hw.continuous_deriv le_rfl)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hg_deriv x)
    (((φ.contDiff.continuous_deriv (by simp)).mul hw.continuous |>.add
      (φ.continuous.mul (hw.continuous_deriv le_rfl))).intervalIntegrable X₁ X₂)
  rw [intervalIntegral.integral_of_le hX.le, integral_Ioc_eq_integral_Ioo,
    integral_add hint1 hint2] at hibp
  linarith

private lemma lineDerivOp_ofFun_indicator_Ioo {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    {X₁ X₂ : ℝ} (hX : X₁ < X₂) :
    ∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ)
        (Set.indicator (Set.Ioo X₁ X₂) w) volume ⊤) =
      Distribution.ofFun (⊤ : Opens ℝ)
        (Set.indicator (Set.Ioo X₁ X₂) (deriv w)) volume ⊤ +
        w X₁ • Distribution.delta X₁ - w X₂ • Distribution.delta X₂ := by
  have hw_loc := locallyIntegrableOn_indicator_Ioo hw.continuous X₁ X₂
  have hdw_loc := locallyIntegrableOn_indicator_Ioo (hw.continuous_deriv le_rfl) X₁ X₂
  ext φ
  rw [Distribution.lineDerivOp_apply_apply, map_neg, Distribution.ofFun_apply hw_loc,
    sub_apply, add_apply, smul_apply, smul_apply,
    Distribution.ofFun_apply hdw_loc, Distribution.delta_apply, Distribution.delta_apply]
  have hderiv_φ := TestFunction.lineDerivOp_one_apply_eq_deriv φ
  have hlhs_eq : (fun x : ℝ ↦ (∂_{(1 : ℝ)} φ) x • Set.indicator (Set.Ioo X₁ X₂) w x) =
      Set.indicator (Set.Ioo X₁ X₂) (fun x : ℝ ↦ deriv φ x * w x) :=
    funext fun x ↦ by by_cases hx : x ∈ Set.Ioo X₁ X₂ <;> simp [smul_eq_mul, hderiv_φ, hx]
  have hrhs_eq : (fun x : ℝ ↦ φ x • Set.indicator (Set.Ioo X₁ X₂) (deriv w) x) =
      Set.indicator (Set.Ioo X₁ X₂) (fun x : ℝ ↦ φ x * deriv w x) :=
    funext fun x ↦ by by_cases hx : x ∈ Set.Ioo X₁ X₂ <;> simp [smul_eq_mul, hx]
  rw [hlhs_eq, integral_indicator measurableSet_Ioo, hrhs_eq,
    integral_indicator measurableSet_Ioo, neg_integral_Ioo_deriv_mul hw hX φ]
  simp only [smul_eq_mul]

/-- **First-order distributional derivative of `distUStar`** (Eqs. (67)–(68)):
for `v ∈ C¹(ℝ)` and `X₁ < X₂`,
`∂_1 distUStar = ofFun (1_{(X₁, X₂)} * v') + (v X₁ - f₁) • δ_{X₁} + (f₂ - v X₂) • δ_{X₂}`. -/
theorem lineDerivOp_distUStar {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (f₁ f₂ : ℝ)
    {X₁ X₂ : ℝ} (hX : X₁ < X₂) :
    ∂_{(1 : ℝ)} (distUStar v hv.continuous f₁ f₂ X₁ X₂) =
      Distribution.ofFun (⊤ : Opens ℝ) (Set.indicator (Set.Ioo X₁ X₂) (deriv v)) volume ⊤ +
        (v X₁ - f₁) • Distribution.delta X₁ +
        (f₂ - v X₂) • Distribution.delta X₂ := by
  have hU_loc := locallyIntegrableOn_piecewiseSpatialExt hv.continuous f₁ f₂ X₁ X₂
  have hdv_loc := locallyIntegrableOn_indicator_Ioo (hv.continuous_deriv le_rfl) X₁ X₂
  ext φ
  rw [Distribution.lineDerivOp_apply_apply, map_neg, distUStar_apply,
    add_apply, add_apply, smul_apply, smul_apply,
    Distribution.ofFun_apply hdv_loc, Distribution.delta_apply, Distribution.delta_apply]
  have hderiv_φ := TestFunction.lineDerivOp_one_apply_eq_deriv φ
  have hlhs_congr : (fun x : ℝ ↦ (∂_{(1 : ℝ)} φ) x * piecewiseSpatialExt v f₁ f₂ X₁ X₂ x) =
      fun x : ℝ ↦ deriv φ x * piecewiseSpatialExt v f₁ f₂ X₁ X₂ x :=
    funext fun x ↦ by rw [hderiv_φ]
  have hint_full : Integrable (fun x : ℝ ↦ deriv φ x * piecewiseSpatialExt v f₁ f₂ X₁ X₂ x)
      volume :=
    ((∂_{(1 : ℝ)} φ).integrable_smul hU_loc).congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [smul_eq_mul, hderiv_φ])
  have hsplit1 := integral_add_compl (s := Set.Iic X₁) measurableSet_Iic hint_full
  rw [Set.compl_Iic] at hsplit1
  have hIic : ∫ x in Set.Iic X₁, deriv φ x * piecewiseSpatialExt v f₁ f₂ X₁ X₂ x =
      f₁ * φ X₁ := by
    have hne : ∀ᵐ x ∂(volume.restrict (Set.Iic X₁)), x ≠ X₁ := by
      rw [ae_restrict_iff' measurableSet_Iic]
      filter_upwards [(by simp [ae_iff] : ∀ᵐ x : ℝ ∂volume, x ≠ X₁)] with x hx _; exact hx
    have hcongr : (fun x : ℝ ↦ deriv φ x * piecewiseSpatialExt v f₁ f₂ X₁ X₂ x) =ᵐ[
        volume.restrict (Set.Iic X₁)] fun x : ℝ ↦ f₁ * deriv φ x := by
      filter_upwards [hne, ae_restrict_mem measurableSet_Iic] with x hx_ne hx_le
      rw [piecewiseSpatialExt_of_lt v f₁ f₂ (lt_of_le_of_ne hx_le hx_ne), mul_comm]
    rw [integral_congr_ae hcongr, integral_const_mul,
      HasCompactSupport.integral_Iic_deriv_eq (φ.contDiff.of_le (by simp)) φ.hasCompactSupport X₁]
  have hsplit2 : ∫ x in Set.Ioi X₁, deriv φ x * piecewiseSpatialExt v f₁ f₂ X₁ X₂ x =
      (∫ x in Set.Ioc X₁ X₂, deriv φ x * piecewiseSpatialExt v f₁ f₂ X₁ X₂ x) +
        ∫ x in Set.Ioi X₂, deriv φ x * piecewiseSpatialExt v f₁ f₂ X₁ X₂ x := by
    rw [(Set.Ioc_union_Ioi_eq_Ioi hX.le).symm, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hint_full.integrableOn hint_full.integrableOn]
  have hIoc_eq : ∫ x in Set.Ioc X₁ X₂, deriv φ x * piecewiseSpatialExt v f₁ f₂ X₁ X₂ x =
      ∫ x in Set.Ioo X₁ X₂, deriv φ x * v x := by
    rw [integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [piecewiseSpatialExt_of_mem_Icc v f₁ f₂ hx.1.le hx.2.le]
  have hIoi2_eq : ∫ x in Set.Ioi X₂, deriv φ x * piecewiseSpatialExt v f₁ f₂ X₁ X₂ x =
      -(f₂ * φ X₂) := by
    have hcongr : (fun x : ℝ ↦ deriv φ x * piecewiseSpatialExt v f₁ f₂ X₁ X₂ x) =ᵐ[
        volume.restrict (Set.Ioi X₂)] fun x : ℝ ↦ f₂ * deriv φ x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [piecewiseSpatialExt_of_gt v f₁ f₂ hX.le hx, mul_comm]
    rw [integral_congr_ae hcongr, integral_const_mul,
      HasCompactSupport.integral_Ioi_deriv_eq (φ.contDiff.of_le (by simp)) φ.hasCompactSupport X₂]
    ring
  have hibp := neg_integral_Ioo_deriv_mul hv hX φ
  have hrhs_int : (∫ x : ℝ, φ x • Set.indicator (Set.Ioo X₁ X₂) (deriv v) x) =
      ∫ x in Set.Ioo X₁ X₂, φ x * deriv v x := by
    rw [show (fun x : ℝ ↦ φ x • Set.indicator (Set.Ioo X₁ X₂) (deriv v) x) =
        Set.indicator (Set.Ioo X₁ X₂) (fun x : ℝ ↦ φ x * deriv v x) from
      funext fun x ↦ by by_cases hx : x ∈ Set.Ioo X₁ X₂ <;> simp [smul_eq_mul, hx],
      integral_indicator measurableSet_Ioo]
  rw [hlhs_congr, ← hsplit1, hIic, hsplit2, hIoc_eq, hIoi2_eq, hrhs_int]
  simp only [smul_eq_mul]; linarith

/-- **Second-order distributional derivative of `distUStar`** (Eqs. (67)–(68)):
for `v ∈ C²(ℝ)` and `X₁ < X₂`,
`∂_1^[2] distUStar = ofFun (1_{(X₁, X₂)} * v'') + v'(X₁) • δ_{X₁} - v'(X₂) • δ_{X₂} +`
`(v X₁ - f₁) • δ'_{X₁} + (f₂ - v X₂) • δ'_{X₂}`. -/
theorem lineDerivOp_two_distUStar {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (f₁ f₂ : ℝ)
    {X₁ X₂ : ℝ} (hX : X₁ < X₂) :
    (lineDerivOp (1 : ℝ))^[2] (distUStar v hv.continuous f₁ f₂ X₁ X₂) =
      Distribution.ofFun (⊤ : Opens ℝ)
          (Set.indicator (Set.Ioo X₁ X₂) (iteratedDeriv 2 v)) volume ⊤ +
        deriv v X₁ • Distribution.delta X₁ - deriv v X₂ • Distribution.delta X₂ +
        (v X₁ - f₁) • Distribution.deltaDeriv X₁ 1 +
        (f₂ - v X₂) • Distribution.deltaDeriv X₂ 1 := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hv11 : ContDiff ℝ ((1 : ℕ∞) + 1 : ℕ∞) v := hv.of_le (by norm_num)
  have hdv : ContDiff ℝ 1 (deriv v) := hv11.deriv'
  have hd2_eq : deriv (deriv v) = iteratedDeriv 2 v := by
    ext x
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  rw [Function.iterate_succ_apply', Function.iterate_one,
    lineDerivOp_distUStar hv1 f₁ f₂ hX,
    LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_add,
    LineDeriv.lineDerivOp_smul, LineDeriv.lineDerivOp_smul,
    lineDerivOp_ofFun_indicator_Ioo hdv hX, hd2_eq]
  simp only [← Distribution.lineDerivOp_one_deltaDeriv, Distribution.deltaDeriv_zero]

/-- **Third-order distributional derivative of `distUStar`** (Eqs. (67)–(68)):
for `v ∈ C³(ℝ)` and `X₁ < X₂`,
`∂_1^[3] distUStar = ofFun (1_{(X₁, X₂)} * v''') + v''(X₁) • δ_{X₁} - v''(X₂) • δ_{X₂} +`
`v'(X₁) • δ'_{X₁} - v'(X₂) • δ'_{X₂} + (v X₁ - f₁) • δ''_{X₁} + (f₂ - v X₂) • δ''_{X₂}`. -/
theorem lineDerivOp_three_distUStar {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) (f₁ f₂ : ℝ)
    {X₁ X₂ : ℝ} (hX : X₁ < X₂) :
    (lineDerivOp (1 : ℝ))^[3] (distUStar v hv.continuous f₁ f₂ X₁ X₂) =
      Distribution.ofFun (⊤ : Opens ℝ)
          (Set.indicator (Set.Ioo X₁ X₂) (iteratedDeriv 3 v)) volume ⊤ +
        iteratedDeriv 2 v X₁ • Distribution.delta X₁ -
        iteratedDeriv 2 v X₂ • Distribution.delta X₂ +
        deriv v X₁ • Distribution.deltaDeriv X₁ 1 -
        deriv v X₂ • Distribution.deltaDeriv X₂ 1 +
        (v X₁ - f₁) • Distribution.deltaDeriv X₁ 2 +
        (f₂ - v X₂) • Distribution.deltaDeriv X₂ 2 := by
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  have hdv : ContDiff ℝ 2 (deriv v) :=
    (hv.of_le (by norm_num) : ContDiff ℝ ((2 : ℕ∞) + 1 : ℕ∞) v).deriv'
  have hdv2 : ContDiff ℝ 1 (iteratedDeriv 2 v) := by
    simpa [iteratedDeriv_succ (n := 1), iteratedDeriv_one] using
      (hdv.of_le (by norm_num) : ContDiff ℝ ((1 : ℕ∞) + 1 : ℕ∞) (deriv v)).deriv'
  have hd3_eq : deriv (iteratedDeriv 2 v) = iteratedDeriv 3 v :=
    funext fun x ↦ by rw [iteratedDeriv_succ (n := 2)]
  have hstep : (lineDerivOp (1 : ℝ))^[3] (distUStar v hv.continuous f₁ f₂ X₁ X₂) =
      ∂_{(1 : ℝ)} ((lineDerivOp (1 : ℝ))^[2] (distUStar v hv2.continuous f₁ f₂ X₁ X₂)) := rfl
  rw [hstep, lineDerivOp_two_distUStar hv2 f₁ f₂ hX,
    LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_add, sub_eq_add_neg,
    LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_neg,
    LineDeriv.lineDerivOp_smul, LineDeriv.lineDerivOp_smul, LineDeriv.lineDerivOp_smul,
    LineDeriv.lineDerivOp_smul, lineDerivOp_ofFun_indicator_Ioo hdv2 hX, hd3_eq]
  simp only [← Distribution.lineDerivOp_one_deltaDeriv, Distribution.deltaDeriv_zero]
  abel

/-- Smoothness `C^∞` is preserved under `deriv` on `ℝ`. -/
theorem contDiff_deriv_of_top {v : ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv v) :=
  Distribution.lineDerivFun_one_eq_deriv v ▸ hv.lineDerivFun (1 : ℝ)

/-- Smoothness `C^∞` is preserved under `iteratedDeriv 2` on `ℝ`. -/
theorem contDiff_iteratedDeriv_two_of_top {v : ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv 2 v) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact contDiff_deriv_of_top (contDiff_deriv_of_top hv)

private lemma smulLeftCLM_deltaDeriv_one {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a : ℝ) :
    Distribution.smulLeftCLM hg (Distribution.deltaDeriv a 1 : 𝓓'((⊤ : Opens ℝ), ℝ)) =
      g a • Distribution.deltaDeriv a 1 - deriv g a • Distribution.delta a := by
  rw [show (Distribution.deltaDeriv a 1 : 𝓓'((⊤ : Opens ℝ), ℝ)) = ∂_{(1 : ℝ)} (Distribution.delta a)
    from by rw [← Distribution.deltaDeriv_zero a, Distribution.lineDerivOp_one_deltaDeriv],
    Distribution.smulLeftCLM_lineDerivOp_delta hg a 1, Distribution.lineDerivFun_one_eq_deriv]

private lemma smulLeftCLM_deltaDeriv_two {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a : ℝ) :
    Distribution.smulLeftCLM hg (Distribution.deltaDeriv a 2 : 𝓓'((⊤ : Opens ℝ), ℝ)) =
      g a • Distribution.deltaDeriv a 2 - (2 * deriv g a) • Distribution.deltaDeriv a 1 +
        iteratedDeriv 2 g a • Distribution.delta a := by
  have hleib := Distribution.lineDerivOp_smulLeftCLM hg
    (Distribution.deltaDeriv a 1 : 𝓓'((⊤ : Opens ℝ), ℝ)) (1 : ℝ)
  rw [Distribution.lineDerivOp_one_deltaDeriv, smulLeftCLM_deltaDeriv_one hg a,
    sub_eq_add_neg, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_neg,
    LineDeriv.lineDerivOp_smul, LineDeriv.lineDerivOp_smul, Distribution.lineDerivOp_one_deltaDeriv,
    show ∂_{(1 : ℝ)} (Distribution.delta a : 𝓓'((⊤ : Opens ℝ), ℝ)) = Distribution.deltaDeriv a 1
      from by rw [← Distribution.deltaDeriv_zero a, Distribution.lineDerivOp_one_deltaDeriv],
    ← sub_eq_add_neg] at hleib
  have hdg : Distribution.smulLeftCLM (hg.lineDerivFun (1 : ℝ))
      (Distribution.deltaDeriv a 1 : 𝓓'((⊤ : Opens ℝ), ℝ)) =
      deriv g a • Distribution.deltaDeriv a 1 - iteratedDeriv 2 g a • Distribution.delta a :=
    (smulLeftCLM_deltaDeriv_one (hg.lineDerivFun (1 : ℝ)) a).trans (by
      rw [Distribution.lineDerivFun_one_eq_deriv, iteratedDeriv_succ (n := 1), iteratedDeriv_one])
  rw [eq_sub_of_add_eq' hleib.symm, hdg, two_mul, add_smul]; abel

/-- **Equivalence with Eq. (68)'s smooth-multiplier Leibniz form**:
for `v ∈ C^∞(ℝ)` and `X₁ < X₂`, `∂_1^[3] distUStar` equals
`ofFun (1_{(X₁, X₂)} * v''') + 3 • (v' • δ'_{X₁} + v'' • δ_{X₁}) -`
`3 • (v' • δ'_{X₂} + v'' • δ_{X₂}) + (v - f₁) • δ''_{X₁} + (f₂ - v) • δ''_{X₂}`. -/
theorem lineDerivOp_three_distUStar_eq_eq68_leibniz {v : ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (f₁ f₂ : ℝ) {X₁ X₂ : ℝ} (hX : X₁ < X₂) :
    (lineDerivOp (1 : ℝ))^[3] (distUStar v hv.continuous f₁ f₂ X₁ X₂) =
      Distribution.ofFun (⊤ : Opens ℝ)
          (Set.indicator (Set.Ioo X₁ X₂) (iteratedDeriv 3 v)) volume ⊤ +
        (3 : ℝ) •
          (Distribution.smulLeftCLM (contDiff_deriv_of_top hv) (Distribution.deltaDeriv X₁ 1) +
            Distribution.smulLeftCLM (contDiff_iteratedDeriv_two_of_top hv)
              (Distribution.delta X₁)) -
        (3 : ℝ) •
          (Distribution.smulLeftCLM (contDiff_deriv_of_top hv) (Distribution.deltaDeriv X₂ 1) +
            Distribution.smulLeftCLM (contDiff_iteratedDeriv_two_of_top hv)
              (Distribution.delta X₂)) +
        Distribution.smulLeftCLM (hv.sub (contDiff_const (c := f₁)))
          (Distribution.deltaDeriv X₁ 2) +
        Distribution.smulLeftCLM ((contDiff_const (c := f₂)).sub hv)
          (Distribution.deltaDeriv X₂ 2) := by
  rw [lineDerivOp_three_distUStar (hv.of_le (WithTop.coe_le_coe.mpr le_top)) f₁ f₂ hX,
    smulLeftCLM_deltaDeriv_one (contDiff_deriv_of_top hv) X₁,
    smulLeftCLM_deltaDeriv_one (contDiff_deriv_of_top hv) X₂,
    Distribution.smulLeftCLM_delta (contDiff_iteratedDeriv_two_of_top hv) X₁,
    Distribution.smulLeftCLM_delta (contDiff_iteratedDeriv_two_of_top hv) X₂,
    smulLeftCLM_deltaDeriv_two (hv.sub (contDiff_const (c := f₁))) X₁,
    smulLeftCLM_deltaDeriv_two ((contDiff_const (c := f₂)).sub hv) X₂]
  have hd2_sub (a : ℝ) : iteratedDeriv 2 (fun x ↦ v x - f₁) a = iteratedDeriv 2 v a := by
    rw [iteratedDeriv_succ', iteratedDeriv_one,
      show deriv (fun x ↦ v x - f₁) = deriv v from funext fun y ↦ deriv_sub_const f₁,
      ← iteratedDeriv_one, ← iteratedDeriv_succ']
  have hd2_sub2 (a : ℝ) : iteratedDeriv 2 (fun x ↦ f₂ - v x) a = -iteratedDeriv 2 v a := by
    have hdv1 := ((contDiff_deriv_of_top hv).differentiable (by simp)) a
    rw [iteratedDeriv_succ', iteratedDeriv_one,
      show deriv (fun x ↦ f₂ - v x) = -deriv v from funext fun y ↦ deriv_const_sub f₂,
      hdv1.hasDerivAt.neg.deriv, ← iteratedDeriv_one, ← iteratedDeriv_succ']
  have hd2_v (a : ℝ) : deriv (deriv v) a = iteratedDeriv 2 v a := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  rw [deriv_sub_const f₁, deriv_const_sub f₂, hd2_sub X₁, hd2_sub2 X₂, hd2_v X₁, hd2_v X₂]
  ext φ; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring

/-- **Conservative Burgers flux identity for `U*`**: for `v ∈ C¹(ℝ)` and `X₁ < X₂`,
`(1 / 2) • ∂_1 (ofFun (U*^2)) = ofFun (1_{(X₁, X₂)} * (v * v')) +`
`((v X₁ ^ 2 - f₁ ^ 2) / 2) • δ_{X₁} + ((f₂ ^ 2 - v X₂ ^ 2) / 2) • δ_{X₂}`. -/
theorem lineDerivOp_half_sq_distUStar {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (f₁ f₂ : ℝ)
    {X₁ X₂ : ℝ} (hX : X₁ < X₂) :
    (1 / 2 : ℝ) •
        ∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ)
          (fun x ↦ piecewiseSpatialExt v f₁ f₂ X₁ X₂ x ^ 2) volume ⊤) =
      Distribution.ofFun (⊤ : Opens ℝ)
          (Set.indicator (Set.Ioo X₁ X₂) (fun x ↦ v x * deriv v x)) volume ⊤ +
        ((v X₁ ^ 2 - f₁ ^ 2) / 2) • Distribution.delta X₁ +
        ((f₂ ^ 2 - v X₂ ^ 2) / 2) • Distribution.delta X₂ := by
  let w : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * v x ^ 2
  have hw : ContDiff ℝ 1 w := contDiff_const.mul (hv.pow 2)
  have hfun : (fun x ↦ (1 / 2 : ℝ) * piecewiseSpatialExt v f₁ f₂ X₁ X₂ x ^ 2) =
      piecewiseSpatialExt w ((1 / 2 : ℝ) * f₁ ^ 2) ((1 / 2 : ℝ) * f₂ ^ 2) X₁ X₂ := by
    ext x; rw [piecewiseSpatialExt_apply, piecewiseSpatialExt_apply]; split_ifs <;> rfl
  have hderiv_w : deriv w = fun x ↦ v x * deriv v x := funext fun x ↦
    (((hv.differentiable one_ne_zero x).hasDerivAt.pow 2).const_mul (1 / 2 : ℝ) |>.congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)).deriv
  have hsmul : (1 / 2 : ℝ) • ∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ)
      (fun x ↦ piecewiseSpatialExt v f₁ f₂ X₁ X₂ x ^ 2) volume ⊤) =
      ∂_{(1 : ℝ)} (distUStar w hw.continuous ((1 / 2 : ℝ) * f₁ ^ 2) ((1 / 2 : ℝ) * f₂ ^ 2)
        X₁ X₂) := by
    rw [← LineDeriv.lineDerivOp_smul, ← Distribution.ofFun_smul, distUStar_def]
    exact congrArg (LineDeriv.lineDerivOp 1)
      (congrArg (fun g ↦ Distribution.ofFun (⊤ : Opens ℝ) g volume ⊤) hfun)
  rw [hsmul, lineDerivOp_distUStar hw ((1 / 2 : ℝ) * f₁ ^ 2) ((1 / 2 : ℝ) * f₂ ^ 2) hX, hderiv_w,
    show w X₁ - (1 / 2 : ℝ) * f₁ ^ 2 = (v X₁ ^ 2 - f₁ ^ 2) / 2 by dsimp [w]; ring,
    show (1 / 2 : ℝ) * f₂ ^ 2 - w X₂ = (f₂ ^ 2 - v X₂ ^ 2) / 2 by dsimp [w]; ring]

/-- Exact jump discrepancy between the conservative Burgers flux `(1 / 2) ∂_x ((U*)^2)` and
Eq. (68)'s printed boundary-jump terms `f₁ (v - f₁) δ_{X₁} + f₂ (v - f₂) δ_{X₂}`. -/
theorem lineDerivOp_half_sq_distUStar_sub_eq68 {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (f₁ f₂ : ℝ)
    {X₁ X₂ : ℝ} (hX : X₁ < X₂) :
    (1 / 2 : ℝ) •
        ∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ)
          (fun x ↦ piecewiseSpatialExt v f₁ f₂ X₁ X₂ x ^ 2) volume ⊤) -
      (Distribution.ofFun (⊤ : Opens ℝ)
          (Set.indicator (Set.Ioo X₁ X₂) (fun x ↦ v x * deriv v x)) volume ⊤ +
        (f₁ * (v X₁ - f₁)) • Distribution.delta X₁ +
        (f₂ * (v X₂ - f₂)) • Distribution.delta X₂) =
      ((v X₁ - f₁) ^ 2 / 2) • Distribution.delta X₁ -
        ((v X₂ - f₂) * (v X₂ + 3 * f₂) / 2) • Distribution.delta X₂ := by
  rw [lineDerivOp_half_sq_distUStar hv f₁ f₂ hX]
  ext φ
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Counterexample on the paper's KdV initial profile `kdvIC` (`X₁ = -1`, `X₂ = 1`, `f₁ = f₂ = 0`)
showing that the conservative Burgers flux `(1 / 2) ∂_x ((U*)^2)` differs strictly from Eq. (68)'s
printed `f₁ (v - f₁) δ_{X₁} + f₂ (v - f₂) δ_{X₂}` jump terms. -/
theorem eq68_burgers_jump_ne_half_sq_kdvIC :
    (1 / 2 : ℝ) •
        ∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ)
          (fun x ↦ piecewiseSpatialExt kdvIC 0 0 (-1) 1 x ^ 2) volume ⊤) ≠
      Distribution.ofFun (⊤ : Opens ℝ)
          (Set.indicator (Set.Ioo (-1) 1) (fun x ↦ kdvIC x * deriv kdvIC x)) volume ⊤ +
        ((0 : ℝ) * (kdvIC (-1) - 0)) • Distribution.delta (-1) +
        ((0 : ℝ) * (kdvIC 1 - 0)) • Distribution.delta 1 := by
  intro heq
  have hsub := sub_eq_zero.mpr heq
  rw [lineDerivOp_half_sq_distUStar_sub_eq68 (contDiff_kdvIC (n := 1)) 0 0
    (by norm_num : (-1 : ℝ) < 1)] at hsub
  let Ω₁ : Opens ℝ := ⟨Set.Iio 1, isOpen_Iio⟩
  have hR := congrArg (Distribution.restrictCLM (Ω' := Ω₁)) hsub
  have hdel : ∀ a : ℝ, (Distribution.restrictCLM (Distribution.delta a : 𝓓'((⊤ : Opens ℝ), ℝ)) :
      𝓓'(Ω₁, ℝ)) = Distribution.delta a := fun a ↦ by
    ext φ
    rw [Distribution.restrictCLM_apply, Distribution.delta_apply, Distribution.delta_apply]
    simp [TestFunction.monoCLM_apply]
  rw [map_zero, map_sub, map_smul, map_smul, hdel (-1), hdel 1,
    Distribution.delta_eq_zero_of_notMem (Ω := Ω₁) (x := 1) (by simp [Ω₁]),
    smul_zero, sub_zero] at hR
  have hli := (linearIndependent_iff'.mp
    (Distribution.linearIndependent_deltaDeriv (Ω := Ω₁) (a := (-1 : ℝ)) (by simp [Ω₁])))
    ({0} : Finset ℕ) (fun _ ↦ (kdvIC (-1) - 0) ^ 2 / 2)
  have hsum : ∑ k ∈ ({0} : Finset ℕ),
      ((kdvIC (-1) - 0) ^ 2 / 2) • (Distribution.deltaDeriv (-1) k : 𝓓'(Ω₁, ℝ)) = 0 := by
    simpa [Distribution.deltaDeriv_zero] using hR
  have hc := hli hsum 0 (by simp)
  rw [kdvIC_neg_one] at hc
  norm_num at hc

/-! ### 4. Verified Erratum 1: Eq. (68) → Eq. (70) Discrepancy -/

/-- Simplified third-derivative distribution printed in Eq. (70) (Sec. 4.2.1, line 663):
`ofFun (1_{(X₁, X₂)} * v''') + v''(X₁) • δ_{X₁} - v''(X₂) • δ_{X₂}`. -/
def eq70ThirdDerivDist (v : ℝ → ℝ) (X₁ X₂ : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  Distribution.ofFun (⊤ : Opens ℝ)
      (Set.indicator (Set.Ioo X₁ X₂) (iteratedDeriv 3 v)) volume ⊤ +
    iteratedDeriv 2 v X₁ • Distribution.delta X₁ -
    iteratedDeriv 2 v X₂ • Distribution.delta X₂

/-- Definitional expansion of `eq70ThirdDerivDist`. -/
theorem eq70ThirdDerivDist_def (v : ℝ → ℝ) (X₁ X₂ : ℝ) : eq70ThirdDerivDist v X₁ X₂ =
    Distribution.ofFun (⊤ : Opens ℝ) (Set.indicator (Set.Ioo X₁ X₂) (iteratedDeriv 3 v))
        volume ⊤ +
      iteratedDeriv 2 v X₁ • Distribution.delta X₁ -
      iteratedDeriv 2 v X₂ • Distribution.delta X₂ := by rfl

/-- Pointwise evaluation of `eq70ThirdDerivDist` for `C³` profiles `v`. -/
@[simp, grind =]
theorem eq70ThirdDerivDist_apply {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) (X₁ X₂ : ℝ)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    eq70ThirdDerivDist v X₁ X₂ φ =
      (∫ x : ℝ, φ x * Set.indicator (Set.Ioo X₁ X₂) (iteratedDeriv 3 v) x) +
        iteratedDeriv 2 v X₁ * φ X₁ - iteratedDeriv 2 v X₂ * φ X₂ := by
  have hv3_cont : Continuous (iteratedDeriv 3 v) := hv.continuous_iteratedDeriv' 3
  rw [eq70ThirdDerivDist_def, sub_apply, add_apply, smul_apply, smul_apply,
    Distribution.ofFun_apply (locallyIntegrableOn_indicator_Ioo hv3_cont X₁ X₂),
    Distribution.delta_apply, Distribution.delta_apply]
  rfl

/-- Exact discrepancy between the true distributional third derivative of `U*`
and Eq. (70)'s simplified expression. -/
theorem lineDerivOp_three_distUStar_sub_eq70ThirdDerivDist
    {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) (f₁ f₂ : ℝ) {X₁ X₂ : ℝ} (hX : X₁ < X₂) :
    (lineDerivOp (1 : ℝ))^[3] (distUStar v hv.continuous f₁ f₂ X₁ X₂) -
        eq70ThirdDerivDist v X₁ X₂ =
      deriv v X₁ • Distribution.deltaDeriv X₁ 1 -
        deriv v X₂ • Distribution.deltaDeriv X₂ 1 +
        (v X₁ - f₁) • Distribution.deltaDeriv X₁ 2 +
        (f₂ - v X₂) • Distribution.deltaDeriv X₂ 2 := by
  rw [lineDerivOp_three_distUStar hv f₁ f₂ hX, eq70ThirdDerivDist_def]; abel

private lemma restrictCLM_deltaDeriv {Ω : Opens ℝ} (a : ℝ) (k : ℕ) :
    (Distribution.restrictCLM (Distribution.deltaDeriv a k : 𝓓'((⊤ : Opens ℝ), ℝ)) :
        𝓓'(Ω, ℝ)) = Distribution.deltaDeriv a k := by
  ext φ
  rw [Distribution.restrictCLM_apply, Distribution.deltaDeriv_apply, Distribution.deltaDeriv_apply]
  congr 2; ext x; simp [TestFunction.monoCLM_apply, le_top]

private lemma deltaDeriv_pair_coeff_zero {Ω : Opens ℝ} {a : ℝ} (ha : a ∈ Ω) (c₁ c₂ : ℝ)
    (hsum : c₁ • (Distribution.deltaDeriv a 1 : 𝓓'(Ω, ℝ)) +
        c₂ • (Distribution.deltaDeriv a 2 : 𝓓'(Ω, ℝ)) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hli := (linearIndependent_iff'.mp (Distribution.linearIndependent_deltaDeriv ha))
    ({1, 2} : Finset ℕ) (fun k ↦ if k = 1 then c₁ else c₂)
  have hsum' : ∑ k ∈ ({1, 2} : Finset ℕ),
      (if k = 1 then c₁ else c₂) • (Distribution.deltaDeriv a k : 𝓓'(Ω, ℝ)) = 0 := by
    rw [Finset.sum_pair (by norm_num)]; simpa using hsum
  exact ⟨by simpa using hli hsum' 1 (by simp), by simpa using hli hsum' 2 (by simp)⟩

/-- **Exact characterization of the Eq. (68) → Eq. (70) discrepancy**:
for `v ∈ C³(ℝ)` and `X₁ < X₂`, `∂_1^[3] distUStar` equals `eq70ThirdDerivDist` in
`𝓓'((⊤ : Opens ℝ), ℝ)` if and only if both the Dirichlet boundary values and the Neumann boundary
slopes match: `v X₁ = f₁ ∧ v X₂ = f₂ ∧ deriv v X₁ = 0 ∧ deriv v X₂ = 0`. -/
theorem lineDerivOp_three_distUStar_eq_eq70_iff
    {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) (f₁ f₂ : ℝ) {X₁ X₂ : ℝ} (hX : X₁ < X₂) :
    (lineDerivOp (1 : ℝ))^[3] (distUStar v hv.continuous f₁ f₂ X₁ X₂) =
        eq70ThirdDerivDist v X₁ X₂ ↔
      v X₁ = f₁ ∧ v X₂ = f₂ ∧ deriv v X₁ = 0 ∧ deriv v X₂ = 0 := by
  rw [← sub_eq_zero, lineDerivOp_three_distUStar_sub_eq70ThirdDerivDist hv f₁ f₂ hX]
  constructor
  · intro hzero
    let Ω₁ : Opens ℝ := ⟨Set.Iio X₂, isOpen_Iio⟩
    let Ω₂ : Opens ℝ := ⟨Set.Ioi X₁, isOpen_Ioi⟩
    have hR1 := congrArg (Distribution.restrictCLM (Ω' := Ω₁)) hzero
    rw [map_zero, map_add, map_add, map_sub, map_smul, map_smul, map_smul, map_smul,
      restrictCLM_deltaDeriv, restrictCLM_deltaDeriv, restrictCLM_deltaDeriv,
      restrictCLM_deltaDeriv,
      Distribution.deltaDeriv_eq_zero_of_notMem (Ω := Ω₁) (a := X₂) (by simp [Ω₁]) 1,
      Distribution.deltaDeriv_eq_zero_of_notMem (Ω := Ω₁) (a := X₂) (by simp [Ω₁]) 2] at hR1
    simp only [smul_zero, sub_zero, add_zero] at hR1
    obtain ⟨hdv1, hsub1⟩ := deltaDeriv_pair_coeff_zero (Ω := Ω₁) (by simpa [Ω₁] using hX) _ _ hR1
    have hR2 := congrArg (Distribution.restrictCLM (Ω' := Ω₂)) hzero
    rw [map_zero, map_add, map_add, map_sub, map_smul, map_smul, map_smul, map_smul,
      restrictCLM_deltaDeriv, restrictCLM_deltaDeriv, restrictCLM_deltaDeriv,
      restrictCLM_deltaDeriv,
      Distribution.deltaDeriv_eq_zero_of_notMem (Ω := Ω₂) (a := X₁) (by simp [Ω₂]) 1,
      Distribution.deltaDeriv_eq_zero_of_notMem (Ω := Ω₂) (a := X₁) (by simp [Ω₂]) 2] at hR2
    simp only [smul_zero, zero_sub, add_zero, ← neg_smul] at hR2
    obtain ⟨hdv2', hsub2⟩ :=
      deltaDeriv_pair_coeff_zero (Ω := Ω₂) (by simpa [Ω₂] using hX) _ _ hR2
    exact ⟨sub_eq_zero.mp hsub1, (sub_eq_zero.mp hsub2).symm, hdv1, neg_eq_zero.mp hdv2'⟩
  · rintro ⟨hv1, hv2, hdv1, hdv2⟩
    rw [hv1, hv2, hdv1, hdv2, sub_self, sub_self, zero_smul, zero_smul, zero_smul, zero_smul]; abel

/-- Concrete counterexample to the Eq. (68) → Eq. (70) reduction on the paper's own KdV initial
profile `v = kdvIC` (`cos(π x)`), `X₁ = -1`, `X₂ = 1`, `f₁ = 0`, `f₂ = 0`. -/
theorem eq68_ne_eq70_kdvIC_counterexample :
    (lineDerivOp (1 : ℝ))^[3]
        (distUStar kdvIC (contDiff_kdvIC (n := 3)).continuous 0 0 (-1) 1) ≠
      eq70ThirdDerivDist kdvIC (-1) 1 := by
  intro heq
  have h0 := ((lineDerivOp_three_distUStar_eq_eq70_iff (contDiff_kdvIC (n := 3)) 0 0
    (by norm_num : (-1 : ℝ) < 1)).mp heq).1
  rw [kdvIC_neg_one] at h0; norm_num at h0

/-- Even when Dirichlet boundary conditions match identically (`f₁ = f₂ = -1`), Eq. (70) still
fails whenever the boundary derivative is nonzero, as witnessed by `v = allenCahnIC` on
`[-1, 1]`. -/
theorem eq68_ne_eq70_allenCahnIC_counterexample :
    allenCahnIC (-1) = (-1 : ℝ) ∧ allenCahnIC 1 = (-1 : ℝ) ∧
      (lineDerivOp (1 : ℝ))^[3]
          (distUStar allenCahnIC (contDiff_allenCahnIC (n := 3)).continuous
            (-1) (-1) (-1) 1) ≠
        eq70ThirdDerivDist allenCahnIC (-1) 1 := by
  refine ⟨allenCahnIC_neg_one, allenCahnIC_one, fun heq ↦ ?_⟩
  have h0 := ((lineDerivOp_three_distUStar_eq_eq70_iff (contDiff_allenCahnIC (n := 3))
    (-1) (-1) (by norm_num : (-1 : ℝ) < 1)).mp heq).2.2.1
  rw [deriv_allenCahnIC_neg_one] at h0; norm_num at h0

/-! ### 5. Eq. (73) Unshifted Spatial Cauchy Kernel Discrepancy -/

/-- Whenever `X₁ ≠ 0`, the unshifted spatial Cauchy expression `σ / (x^2 + σ^2)` printed in
Eq. (73) (lines 685–686) tends to `0` as `(x, σ) → (X₁, 0)` rather than approximating
`δ(x - X₁)`. -/
theorem tendsto_unshifted_cauchy_of_ne_zero {X₁ : ℝ} (hX : X₁ ≠ 0) :
    Tendsto (fun p : ℝ × ℝ ↦ p.2 / (p.1 ^ 2 + p.2 ^ 2)) (𝓝 (X₁, (0 : ℝ))) (𝓝 0) := by
  have hden : X₁ ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
  have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ p.2 / (p.1 ^ 2 + p.2 ^ 2)) (X₁, (0 : ℝ)) :=
    continuousAt_snd.div ((continuousAt_fst.pow 2).add (continuousAt_snd.pow 2)) hden
  simpa using hcont.tendsto

/-- With the shifted denominator `(x - X₁)^2 + σ^2`, evaluating at `x = X₁` gives `σ⁻¹` for all
`σ ≠ 0`. -/
theorem shifted_cauchy_self (X₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    σ / ((X₁ - X₁) ^ 2 + σ ^ 2) = σ⁻¹ := by
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  field_simp [hσ]

/-- With the shifted denominator `(x - X₁)^2 + σ^2`, the peak value at `x = X₁` diverges to `+∞`
as `σ → 0⁺`. -/
theorem tendsto_shifted_cauchy_self_atTop (X₁ : ℝ) :
    Tendsto (fun σ : ℝ ↦ σ / ((X₁ - X₁) ^ 2 + σ ^ 2)) (𝓝[>] 0) atTop :=
  tendsto_inv_nhdsGT_zero.congr'
    (Eventually.mono self_mem_nhdsWithin fun _ (hσ : 0 < _) ↦ (shifted_cauchy_self X₁ hσ.ne').symm)

/-- Counterexample for Eq. (73) (Sec. 4.2.1, lines 685–686) at the KdV left endpoint
`X₁ = -1`: the printed unshifted quotient `σ / (x^2 + σ^2)` tends to `0` as `(x, σ) → (-1, 0)`,
whereas the properly shifted quotient `σ / ((x - X₁)^2 + σ^2)` equals `σ⁻¹` at `x = -1` and
diverges to `+∞` as `σ → 0⁺`. -/
theorem eq73_unshifted_cauchy_limit_counterexample :
    Tendsto (fun p : ℝ × ℝ ↦ p.2 / (p.1 ^ 2 + p.2 ^ 2)) (𝓝 ((-1 : ℝ), (0 : ℝ))) (𝓝 0) ∧
      (∀ σ : ℝ, σ ≠ 0 → σ / (((-1 : ℝ) - (-1 : ℝ)) ^ 2 + σ ^ 2) = σ⁻¹) ∧
      Tendsto (fun σ : ℝ ↦ σ / (((-1 : ℝ) - (-1 : ℝ)) ^ 2 + σ ^ 2)) (𝓝[>] 0) atTop :=
  ⟨tendsto_unshifted_cauchy_of_ne_zero (by norm_num),
    fun _ hσ ↦ shifted_cauchy_self (-1) hσ, tendsto_shifted_cauchy_self_atTop (-1)⟩

end SpatialDistributionalCalculus

end

end Papers.arxiv_2304_02282
