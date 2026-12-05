module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Ibraguimov, E. Zakirov, I. Indrupskiy,
   D. Anikeev, A. Zhaglova, "Peaceman Well Block Problem For Time-Dependent Flows of
   Compressible Fluid", arXiv:2309.05372v1, https://arxiv.org/abs/2309.05372v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05372.MaterialBalance
public import Papers.arxiv_2309_05372.OneDimRegimes
public import Papers.arxiv_2309_05372.TwoDimPSS
public import Papers.arxiv_2309_05372.TwoDimBD
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2309.05372`

Provides concrete, genuine-domain counterexamples witnessing the algebraic and differential
discrepancies in `Archive-RUDN-NNP.tex` documented in
`README.md#formalization-notes`.

## Main declarations

- `counterexample_directional_accumulation_subscript`: verifies in both symmetric and asymmetric
  configurations that `IsDirectionalMaterialBalance` (using `p_r0_posx` and `p_r0_negy` in the
  `+x` and `-y` accumulation terms) holds and implies `IsSymmetricYMaterialBalance` under
  `HasDirectionalSymmetry`, whereas the verbatim `p_{-r_0, 0}` copy-paste subscript printed in
  Equations (1.4)–(1.5) (`\eqref{Mat-Bal-Alg}`, lines 196–197) fails.
- `counterexample_symmetric_directional_factor`: verifies that under `HasDirectionalSymmetry`
  (`Q_x^- = Q_x^+ = Q_x / 2`), summing the `-x` and `+x` directional balance laws yields `Q_x`
  rather than `2 * Q_x` (Equation (1.14), line 242).
- `counterexample_pss1d_quadratic_chain`: verifies at `Δ = 1, r_e = 1` that the printed first
  and second right-hand expressions in `\eqref{exp-R-pss-chain-1d}` (line 629) neither satisfy
  `\eqref{quad-eq-R-pss}` nor agree with each other.
- `counterexample_bd1d_constraint_ratio`: verifies at `K = 1, r_e = 1, R_0 = 1/4, Δ = 1/2`
  (`0 < R_0 < Δ < r_e`) that the 1-D boundary-dominated eigenmode satisfies `IsBD1DConstraint`
  with the relative difference quotient `(p_0(s + τ) - p_0(s)) / (τ * p_0(s))`, whereas for
  every constant `P_0 : ℝ`, the unsubtracted ratio `p_0(s + τ) / p_0(s)` printed in Definition
  `\ref{MB-BDD-constr}` item 3 (line 665) fails for `s = 0` and positive `τ`.
- `counterexample_bd1d_eigenmode_exponent`: verifies at `K = 1, r_e = 1, x = 1 / 2, t = 0` that
  `exp(-K * λ_0 * t) * sin(λ_0 * x)` in `\eqref{bd-sol-0}` (line 691) fails the 1-D parabolic
  PDE `K * ∂_{xx} u = ∂_t u`, whereas `bd1DAnalyticalSol` (`exp(-K * λ_0^2 * t) * sin(λ_0 * x)`)
  satisfies it.
- `counterexample_bd1d_transcendental_delta`: verifies at `K = 1, r_e = 2, Δ = 2, τ = 1` that the
  unique root `R_0 ∈ (0, Δ)` of `bd1DTranscendentalEqScaled` (`\eqref{1-D MB-t-bd-an-1}` divided
  by `2 K`) does not satisfy the unscaled equation `bd1DTranscendentalEq` (`\eqref{r-0-bd-geneic}`,
  line 718).
- `counterexample_bd2d_remark_formula`: constructs admissible annular eigenmode parameters
  `(r_w, r_e, λ, Δ, R_0)` (`0 < r_w < Δ < r_e`, `r_w < R_0 < r_e`, `λ > 0` solving
  `IsBD2DEigenvalueDet r_w r_e λ`, `φ_0(Δ) ≠ 0`, `φ_0(R_0) ≠ 0`, `R_0 = Δ`) where the printed
  Remark equation (line 1300) holds as `0 = 0` while the exact `τ → 0` asymptotic material
  balance (`bd2DRadial_asymptotic_mb`) fails.

## Source correspondence

- `Archive-RUDN-NNP.tex`: lines 194–199, lines 241–255, line 629, line 665,
  line 691, line 718, and lines 1296–1304.
-/

public section

namespace Papers.arxiv_2309_05372

open Filter Topology

/-- Under `IsDirectionalMaterialBalance` with consistent directional accumulation terms, both
the symmetric configuration (`p_{r_0}^x(s) = 2 * s + 2`, `p_{r_0}^y(s) = s + 1`) and the
asymmetric configuration (`p_{-r_0, 0}(s) = 2 * s + 2`, `p_{r_0, 0}(s) = p_{0, -r_0}(s) = s + 1`)
satisfy all four directional balance laws (and, in the symmetric case, `HasDirectionalSymmetry`,
`IsSymmetricXMaterialBalance`, and `IsSymmetricYMaterialBalance`), whereas the verbatim
copy-paste subscript `p_{-r_0, 0}` printed in the `+x` and `-y` accumulation terms of Equations
(1.4)–(1.5) (`\eqref{Mat-Bal-Alg}`, lines 196–197) yields `1 ≠ 3 / 2` at `s = 0`. -/
theorem counterexample_directional_accumulation_subscript :
    let p_fast : ℝ → ℝ := fun s ↦ 2 * s + 2
    let p1_fast : ℝ → ℝ := fun s ↦ 2 * s
    let p_slow : ℝ → ℝ := fun s ↦ s + 1
    let p1_slow : ℝ → ℝ := fun s ↦ s
    let q_fast : ℝ → ℝ := fun _ ↦ 1
    let q_fast_tot : ℝ → ℝ := fun _ ↦ 2
    let q_slow : ℝ → ℝ := fun _ ↦ 1 / 2
    let q_slow_tot : ℝ → ℝ := fun _ ↦ 1
    (IsDirectionalMaterialBalance 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1
      p_fast p_fast p_slow p_slow p1_fast p1_fast p1_slow p1_slow
      q_fast q_fast q_slow q_slow ∧
    HasDirectionalSymmetry 1 1 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1
      p_fast p_fast p_slow p_slow p_fast p_slow
      p1_fast p1_fast p1_slow p1_slow p1_fast p1_slow
      q_fast q_fast q_slow q_slow q_fast_tot q_slow_tot ∧
    IsSymmetricXMaterialBalance 1 1 1 p_fast p1_fast q_fast_tot ∧
    IsSymmetricYMaterialBalance 1 1 1 p_slow p1_slow q_slow_tot ∧
    (1 : ℝ) * 1 * (p_slow 0 - p1_slow 0) ≠
      1 * q_slow 0 + (1 / 2) * (p_fast (0 + 1) - p_fast 0)) ∧
    (IsDirectionalMaterialBalance 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1
      p_fast p_slow p_slow p_slow p1_fast p1_slow p1_slow p1_slow
      q_fast q_slow q_slow q_slow ∧
    (1 : ℝ) * 1 * (p_slow 0 - p1_slow 0) ≠
      1 * q_slow 0 + (1 / 2) * (p_fast (0 + 1) - p_fast 0)) := by
  dsimp only
  have hmb_sym : IsDirectionalMaterialBalance 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1
      (fun s ↦ 2 * s + 2) (fun s ↦ 2 * s + 2) (fun s ↦ s + 1) (fun s ↦ s + 1)
      (fun s ↦ 2 * s) (fun s ↦ 2 * s) (fun s ↦ s) (fun s ↦ s)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) := by
    rw [isDirectionalMaterialBalance_iff]
    intro s
    refine ⟨by ring, by ring, by ring, by ring⟩
  have hsym : HasDirectionalSymmetry 1 1 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1
      (fun s ↦ 2 * s + 2) (fun s ↦ 2 * s + 2) (fun s ↦ s + 1) (fun s ↦ s + 1)
      (fun s ↦ 2 * s + 2) (fun s ↦ s + 1)
      (fun s ↦ 2 * s) (fun s ↦ 2 * s) (fun s ↦ s) (fun s ↦ s)
      (fun s ↦ 2 * s) (fun s ↦ s)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
      (fun _ ↦ 2) (fun _ ↦ 1) := by
    rw [hasDirectionalSymmetry_iff]
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ ↦ ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
      fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩
  refine ⟨⟨hmb_sym, hsym, directional_balance_symmetric_x hmb_sym hsym,
    directional_balance_symmetric_y hmb_sym hsym, by norm_num⟩, ?_, by norm_num⟩
  rw [isDirectionalMaterialBalance_iff]
  intro s
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Under `IsDirectionalMaterialBalance` and `HasDirectionalSymmetry` with `K = 1`, `Q_x = 1`,
`Q_y = 1`, `τ = 1`, `q_x(s) = q_y(s) = 1`, `p_{r_0}(s) = s + 1`, and `p_1(s) = s`, the exact
symmetric `x`-direction balance (`Q_x = 1`) holds, while the printed factor `2 * Q_x` in
`\eqref{MB-A-Sym-x}` (line 242) yields `2 = 3`. -/
theorem counterexample_symmetric_directional_factor :
    let p_r0 : ℝ → ℝ := fun s ↦ s + 1
    let p1 : ℝ → ℝ := fun s ↦ s
    let q_dir : ℝ → ℝ := fun _ ↦ 1 / 2
    let q_tot : ℝ → ℝ := fun _ ↦ 1
    IsDirectionalMaterialBalance 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1
      p_r0 p_r0 p_r0 p_r0 p1 p1 p1 p1 q_dir q_dir q_dir q_dir ∧
    HasDirectionalSymmetry 1 1 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1
      p_r0 p_r0 p_r0 p_r0 p_r0 p_r0 p1 p1 p1 p1 p1 p1 q_dir q_dir q_dir q_dir q_tot q_tot ∧
    IsSymmetricXMaterialBalance 1 1 1 p_r0 p1 q_tot ∧
    (1 : ℝ) * 2 * 1 * (p_r0 0 - p1 0) ≠ 1 * q_tot 0 + (1 * 2) * (p_r0 (0 + 1) - p_r0 0) := by
  dsimp only
  rw [isDirectionalMaterialBalance_iff, hasDirectionalSymmetry_iff, isSymmetricXMaterialBalance_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨by ring, by ring, by ring, by ring⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ ↦ ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
      ⟨rfl, rfl, rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro s
    ring
  · norm_num

/-- At `Δ = 1` and `r_e = 1`, the printed intermediate value `(-2 + √16) / 2 = 1` in
`\eqref{exp-R-pss-chain-1d}` (line 629) fails `\eqref{quad-eq-R-pss}` (`R^2 + 2 R - 2 = 0`),
while the actual root `peacemanRadiusPSS1D 1 1` satisfies it, and the printed right-hand
expression `1 / (1 + √4) + 2 = 7 / 3` does not equal `1`. -/
theorem counterexample_pss1d_quadratic_chain :
    let Δ : ℝ := 1
    let r_e : ℝ := 1
    let r_printed1 : ℝ :=
      (-2 * r_e + Real.sqrt (4 * r_e ^ 2 + 4 * Δ * r_e + 8 * Δ ^ 2)) / 2
    let r_printed2 : ℝ :=
      Δ / (1 + Real.sqrt (1 + Δ / r_e + 2 * Δ ^ 2 / r_e ^ 2)) + 2 * Δ ^ 2 / r_e
    pss1DQuadraticEq Δ r_e (peacemanRadiusPSS1D Δ r_e) ∧
    ¬ pss1DQuadraticEq Δ r_e r_printed1 ∧
    r_printed1 ≠ r_printed2 := by
  dsimp only
  refine ⟨peacemanRadiusPSS1D_solves_quadratic (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [pss1DQuadraticEq_iff]
    have h16 : (4 * (1 : ℝ) ^ 2 + 4 * 1 * 1 + 8 * 1 ^ 2) = 4 ^ 2 := by norm_num
    rw [h16, Real.sqrt_sq (by norm_num)]
    norm_num
  · have h16 : (4 * (1 : ℝ) ^ 2 + 4 * 1 * 1 + 8 * 1 ^ 2) = 4 ^ 2 := by norm_num
    have h4 : (1 + (1 : ℝ) / 1 + 2 * 1 ^ 2 / 1 ^ 2) = 2 ^ 2 := by norm_num
    rw [h16, h4, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num

/-- At `K = 1, r_e = 1, R_0 = 1/4, Δ = 1/2` (`0 < R_0 < Δ < r_e`), the fundamental eigenmode
`p_0(t) = bd1DAnalyticalSol 1 1 (1 / 4) t` satisfies `IsBD1DConstraint` with `P_0 = 1` and
`C = (π / 2) ^ 2`, whereas for every `τ`-independent constant `P_0 : ℝ`, the unsubtracted ratio
`p_0(s + τ) / p_0(s)` printed in Definition `\ref{MB-BDD-constr}` item 3 (line 665) cannot match
`P_0 * ((exp(-C * τ) - 1) / τ)` across all `τ ≠ 0` (failing already on `τ = 1` and `τ = 2`). -/
theorem counterexample_bd1d_constraint_ratio :
    let K : ℝ := 1
    let r_e : ℝ := 1
    let R_0 : ℝ := 1 / 4
    let Δ : ℝ := 1 / 2
    let C : ℝ := K * (bd1DFirstEigenvalue r_e) ^ 2
    let p_0 : ℝ → ℝ := fun t ↦ bd1DAnalyticalSol K r_e R_0 t
    0 < R_0 ∧ R_0 < Δ ∧ Δ < r_e ∧
    IsBD1DConstraint p_0
      (fun t ↦ bd1DAnalyticalSol K r_e Δ t)
      (fun t ↦ K * deriv (fun y ↦ bd1DAnalyticalSol K r_e y t) 0)
      (K * bd1DFirstEigenvalue r_e / Real.sin (bd1DFirstEigenvalue r_e * R_0))
      (Real.sin (bd1DFirstEigenvalue r_e * Δ) / Real.sin (bd1DFirstEigenvalue r_e * R_0))
      1 C ∧
    ∀ P_0 : ℝ, ¬ ∀ τ : ℝ, τ ≠ 0 →
      p_0 (0 + τ) / p_0 0 = P_0 * ((Real.exp (-C * τ) - 1) / τ) := by
  dsimp only
  have hlam : bd1DFirstEigenvalue 1 = Real.pi / 2 := by
    simp [bd1DFirstEigenvalue_apply]
  have hsin : Real.sin (bd1DFirstEigenvalue 1 * (1 / 4)) ≠ 0 := by
    rw [hlam]
    have hpos : 0 < Real.pi / 2 * (1 / 4) := by positivity [Real.pi_pos]
    have hlt : Real.pi / 2 * (1 / 4) < Real.pi := by linarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  refine ⟨by norm_num, by norm_num, by norm_num, bd1DAnalyticalSol_satisfies_constraints hsin, ?_⟩
  intro P_0 hforall
  have h1 := hforall 1 one_ne_zero
  have h2 := hforall 2 two_ne_zero
  simp only [bd1DAnalyticalSol_apply, zero_add, mul_zero, Real.exp_zero, one_mul, div_one] at h1 h2
  rw [mul_div_cancel_right₀ _ hsin] at h1 h2
  set C : ℝ := 1 * (bd1DFirstEigenvalue 1) ^ 2
  set u : ℝ := Real.exp (-C)
  have hu_pos : 0 < u := Real.exp_pos _
  have hC_pos : 0 < C := by
    dsimp [C]
    rw [hlam]
    positivity [Real.pi_pos]
  have hu_lt : u < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hC_pos)
  have hu1 : Real.exp (-1 * (bd1DFirstEigenvalue 1) ^ 2 * 1) = u := by
    dsimp [u, C]
    ring_nf
  have hu2 : Real.exp (-1 * (bd1DFirstEigenvalue 1) ^ 2 * 2) = u ^ 2 := by
    dsimp [u, C]
    rw [← Real.exp_nat_mul]
    ring_nf
  have hC1 : Real.exp (-(bd1DFirstEigenvalue 1) ^ 2 * 1) = u := by
    dsimp [u, C]
    ring_nf
  have hpow2 : Real.exp (-(bd1DFirstEigenvalue 1) ^ 2 * 2) = u ^ 2 := by
    dsimp [u, C]
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [hu1, hC1] at h1
  rw [hu2, hpow2] at h2
  have hmul : u * (u - 1) = 0 := by
    have h2' : 2 * u ^ 2 = P_0 * (u ^ 2 - 1) := by linarith
    have hfact : P_0 * (u ^ 2 - 1) = P_0 * (u - 1) * (u + 1) := by ring
    rw [hfact, ← h1] at h2'
    linarith
  rcases mul_eq_zero.mp hmul with h0 | h1'
  · linarith
  · linarith

/-- At `K = 1, r_e = 1` (`λ_0 = π / 2`), the printed function
`u_bad(x, t) = exp(-K * λ_0 * t) * sin(λ_0 * x)` in `\eqref{bd-sol-0}` (line 691) fails the
1-D diffusion PDE `K * ∂_{xx} u = ∂_t u` at `(x, t) = (1 / 2, 0)`, whereas `bd1DAnalyticalSol`
(`exp(-K * λ_0^2 * t) * sin(λ_0 * x)`) satisfies the PDE everywhere. -/
theorem counterexample_bd1d_eigenmode_exponent :
    let K : ℝ := 1
    let r_e : ℝ := 1
    let lam : ℝ := bd1DFirstEigenvalue r_e
    let u_bad : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-K * lam * t) * Real.sin (lam * x)
    (∀ x t, K * deriv (deriv (fun y ↦ bd1DAnalyticalSol K r_e y t)) x =
      deriv (bd1DAnalyticalSol K r_e x) t) ∧
    K * deriv (deriv (fun y ↦ u_bad y 0)) (1 / 2) ≠ deriv (u_bad (1 / 2)) 0 := by
  dsimp only
  refine ⟨fun x t ↦ bd1DAnalyticalSol_pde 1 1 x t, ?_⟩
  have hdx : ∀ y : ℝ,
      deriv (fun z ↦ Real.exp (-(1 : ℝ) * bd1DFirstEigenvalue 1 * 0) *
        Real.sin (bd1DFirstEigenvalue 1 * z)) y =
      bd1DFirstEigenvalue 1 * Real.cos (bd1DFirstEigenvalue 1 * y) := by
    intro y
    have h1 : HasDerivAt (fun z ↦ Real.sin (bd1DFirstEigenvalue 1 * z))
        (Real.cos (bd1DFirstEigenvalue 1 * y) * (bd1DFirstEigenvalue 1 * 1)) y :=
      ((hasDerivAt_id y).const_mul (bd1DFirstEigenvalue 1)).sin
    simp only [mul_zero, Real.exp_zero, one_mul]
    rw [h1.deriv]
    ring
  have hdxx : deriv (deriv (fun z ↦ Real.exp (-(1 : ℝ) * bd1DFirstEigenvalue 1 * 0) *
      Real.sin (bd1DFirstEigenvalue 1 * z))) (1 / 2) =
      -(bd1DFirstEigenvalue 1) ^ 2 * Real.sin (bd1DFirstEigenvalue 1 * (1 / 2)) := by
    have hfun : deriv (fun z ↦ Real.exp (-(1 : ℝ) * bd1DFirstEigenvalue 1 * 0) *
        Real.sin (bd1DFirstEigenvalue 1 * z)) =
        fun y ↦ bd1DFirstEigenvalue 1 * Real.cos (bd1DFirstEigenvalue 1 * y) := funext hdx
    rw [hfun]
    have h2 : HasDerivAt (fun y ↦ bd1DFirstEigenvalue 1 * Real.cos (bd1DFirstEigenvalue 1 * y))
        (bd1DFirstEigenvalue 1 *
          (-Real.sin (bd1DFirstEigenvalue 1 * (1 / 2)) * (bd1DFirstEigenvalue 1 * 1))) (1 / 2) := by
      simpa using ((Real.hasDerivAt_cos _).comp (1 / 2 : ℝ)
        ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (bd1DFirstEigenvalue 1))).const_mul
        (bd1DFirstEigenvalue 1)
    rw [h2.deriv]
    ring
  have hdt : deriv (fun t ↦ Real.exp (-(1 : ℝ) * bd1DFirstEigenvalue 1 * t) *
      Real.sin (bd1DFirstEigenvalue 1 * (1 / 2))) 0 =
      -(bd1DFirstEigenvalue 1) * Real.sin (bd1DFirstEigenvalue 1 * (1 / 2)) := by
    have h3 : HasDerivAt (fun t ↦ Real.exp (-(1 : ℝ) * bd1DFirstEigenvalue 1 * t) *
        Real.sin (bd1DFirstEigenvalue 1 * (1 / 2)))
        (Real.exp (-(1 : ℝ) * bd1DFirstEigenvalue 1 * 0) * (-(1 : ℝ) * bd1DFirstEigenvalue 1 * 1) *
          Real.sin (bd1DFirstEigenvalue 1 * (1 / 2))) 0 := by
      simpa using (((Real.hasDerivAt_exp _).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_mul (-(1 : ℝ) * bd1DFirstEigenvalue 1))).mul_const _)
    rw [h3.deriv]
    simp
  rw [hdxx, hdt]
  have hlam : bd1DFirstEigenvalue 1 = Real.pi / 2 := by
    simp [bd1DFirstEigenvalue_apply]
  have hsin : Real.sin (Real.pi / 2 * (1 / 2)) = Real.sqrt 2 / 2 := by
    have harg : Real.pi / 2 * (1 / 2) = Real.pi / 4 := by ring
    rw [harg, Real.sin_pi_div_four]
  rw [hlam, hsin]
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  intro heq
  have hcancel : (Real.pi / 2) ^ 2 = Real.pi / 2 := by
    nlinarith
  nlinarith

/-- At `K = 1, r_e = 2, Δ = 2, τ = 1` (`Δ ≤ r_e`, `Δ ≠ 1`), there exists `R_0 ∈ (0, Δ)`
solving the scaled 1-D boundary-dominated equation `bd1DTranscendentalEqScaled`
(`\eqref{1-D MB-t-bd-an-1}` divided by `2 K`), whereas `bd1DTranscendentalEq`
(`\eqref{r-0-bd-geneic}`, line 718, which omits the `Δ` factor) fails at `R_0`. -/
theorem counterexample_bd1d_transcendental_delta :
    ∃ R_0 ∈ Set.Ioo (0 : ℝ) 2,
      bd1DTranscendentalEqScaled 1 2 2 1 R_0 ∧
      ¬ bd1DTranscendentalEq 1 2 2 1 R_0 := by
  obtain ⟨R_0, ⟨hmem, hscaled⟩, _⟩ :=
    existsUnique_bd1DTranscendentalEqScaled (K := 1) (r_e := 2) (Δ := 2) (τ := 1)
      (by norm_num) le_rfl (by norm_num) (by norm_num)
  refine ⟨R_0, hmem, hscaled, fun hunscaled ↦ ?_⟩
  have hlam : bd1DFirstEigenvalue 2 = Real.pi / 4 := by
    simp [bd1DFirstEigenvalue_apply]
    ring
  have harg_pos : 0 < bd1DFirstEigenvalue 2 * R_0 := by
    rw [hlam]
    have := hmem.1
    positivity
  have harg_lt : bd1DFirstEigenvalue 2 * R_0 < Real.pi := by
    rw [hlam]
    have := hmem.2
    have := Real.pi_pos
    nlinarith
  have hsin_ne : Real.sin (bd1DFirstEigenvalue 2 * R_0) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne'
  have hexp_lt : Real.exp (-(bd1DFirstEigenvalue 2) ^ 2 * 1) < 1 := by
    rw [Real.exp_lt_one_iff, hlam]
    have := Real.pi_pos
    nlinarith
  have hquot_ne : (Real.exp (-(bd1DFirstEigenvalue 2) ^ 2 * 1) - 1) / 1 ≠ 0 := by
    linarith
  rw [bd1DTranscendentalEqScaled_iff] at hscaled
  rw [bd1DTranscendentalEq_iff] at hunscaled
  have hdiff : Real.sin (bd1DFirstEigenvalue 2 * R_0) *
      ((Real.exp (-(bd1DFirstEigenvalue 2) ^ 2 * 1) - 1) / 1) * (2 / 2 - 1 / 2) = 0 := by
    linarith
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · rcases mul_eq_zero.mp h1 with hsin0 | hq0
    · exact hsin_ne hsin0
    · exact hquot_ne hq0
  · norm_num at h2

private theorem besselJ_zero_wronskian_const {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (Real.besselJ 0 y * deriv (Real.besselYInt 0) y -
      Real.besselYInt 0 y * deriv (Real.besselJ 0) y) =
    x * (Real.besselJ 0 x * deriv (Real.besselYInt 0) x -
      Real.besselYInt 0 x * deriv (Real.besselJ 0) x) := by
  let W : ℝ → ℝ := fun t ↦
    t * (Real.besselJ 0 t * deriv (Real.besselYInt 0) t -
      Real.besselYInt 0 t * deriv (Real.besselJ 0) t)
  have hW : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt W 0 t := by
    intro t ht
    change 0 < t at ht
    have hdJ : HasDerivAt (Real.besselJ 0) (deriv (Real.besselJ 0) t) t :=
      (Real.hasDerivAt_besselJ_zero t).differentiableAt.hasDerivAt
    have hdY : HasDerivAt (Real.besselYInt 0) (deriv (Real.besselYInt 0) t) t :=
      (Real.hasDerivAt_besselYInt_zero ht).differentiableAt.hasDerivAt
    have hdJ' : HasDerivAt (deriv (Real.besselJ 0)) (deriv (deriv (Real.besselJ 0)) t) t := by
      have hfn : deriv (Real.besselJ 0) = fun z : ℝ ↦ -Real.besselJ 1 z :=
        funext Real.deriv_besselJ_zero
      have hc1 : ContDiff ℝ (↑(⊤ : ℕ∞)) (Real.besselJ 1) := by
        simpa using Real.contDiff_besselJ_natCast 1
      have hdiff : DifferentiableAt ℝ (deriv (Real.besselJ 0)) t := by
        rw [hfn]
        exact (hc1.differentiable (by simp)).differentiableAt.neg
      exact hdiff.hasDerivAt
    have hdY' : HasDerivAt (deriv (Real.besselYInt 0)) (deriv (deriv (Real.besselYInt 0)) t) t := by
      have hc1 : DifferentiableAt ℝ (fun z : ℝ ↦ -Real.besselYInt 1 z) t :=
        ((Real.contDiffAt_besselYInt 1 ht).differentiableAt (by simp)).neg
      have heq : deriv (Real.besselYInt 0) =ᶠ[𝓝 t] fun z : ℝ ↦ -Real.besselYInt 1 z := by
        filter_upwards [Ioi_mem_nhds ht] with z hz
        exact Real.deriv_besselYInt_zero hz
      exact (hc1.congr_of_eventuallyEq heq).hasDerivAt
    have hprod := (hasDerivAt_id t).mul ((hdJ.mul hdY').sub (hdY.mul hdJ'))
    have hJ : t * deriv (deriv (Real.besselJ 0)) t + deriv (Real.besselJ 0) t +
        t * Real.besselJ 0 t = 0 :=
      Real.besselJ_zero_ode t
    have hYsq : t ^ 2 * deriv (deriv (Real.besselYInt 0)) t +
        t * deriv (Real.besselYInt 0) t + (t ^ 2 - (0 : ℝ) ^ 2) * Real.besselYInt 0 t = 0 := by
      simpa using Real.sq_mul_deriv_deriv_besselYInt_add 0 ht
    have hY : t * deriv (deriv (Real.besselYInt 0)) t + deriv (Real.besselYInt 0) t +
        t * Real.besselYInt 0 t = 0 := by
      apply mul_left_cancel₀ ht.ne'
      linear_combination hYsq
    convert hprod using 1
    · rfl
    · simp only [Pi.sub_apply, Pi.mul_apply, id_eq, one_mul]
      have hJ' : t * deriv (deriv (Real.besselJ 0)) t =
          -deriv (Real.besselJ 0) t - t * Real.besselJ 0 t := by linarith
      have hY' : t * deriv (deriv (Real.besselYInt 0)) t =
          -deriv (Real.besselYInt 0) t - t * Real.besselYInt 0 t := by linarith
      have hexp : Real.besselJ 0 t * deriv (Real.besselYInt 0) t -
            Real.besselYInt 0 t * deriv (Real.besselJ 0) t +
          t * (deriv (Real.besselJ 0) t * deriv (Real.besselYInt 0) t +
              Real.besselJ 0 t * deriv (deriv (Real.besselYInt 0)) t -
            (deriv (Real.besselYInt 0) t * deriv (Real.besselJ 0) t +
              Real.besselYInt 0 t * deriv (deriv (Real.besselJ 0)) t)) =
          Real.besselJ 0 t * deriv (Real.besselYInt 0) t -
            Real.besselYInt 0 t * deriv (Real.besselJ 0) t +
          Real.besselJ 0 t * (t * deriv (deriv (Real.besselYInt 0)) t) -
          Real.besselYInt 0 t * (t * deriv (deriv (Real.besselJ 0)) t) := by ring
      rw [hexp, hY', hJ']
      ring
  have hconst_on : ∀ a b : ℝ, 0 < a → a < b → W b = W a := by
    intro a b ha hab
    have hcont : ContinuousOn W (Set.Icc a b) := fun t ht ↦
      (hW t (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope W (fun _ ↦ 0) hab hcont
      (fun t ht ↦ hW t (ha.trans ht.1))
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hsub : W b - W a = 0 := by
      have h1 := (eq_div_iff hne).mp hc
      linarith
    exact sub_eq_zero.mp hsub
  change W y = W x
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · exact (hconst_on y x hy hlt).symm
  · rfl
  · exact hconst_on x y hx hgt

private theorem besselYInt_zero_ne_zero_of_besselJ_zero {x : ℝ} (hx : 0 < x)
    (hJ : Real.besselJ 0 x = 0) : Real.besselYInt 0 x ≠ 0 := by
  intro hY
  have hW0 : ∀ y : ℝ, 0 < y →
      y * (Real.besselJ 0 y * deriv (Real.besselYInt 0) y -
        Real.besselYInt 0 y * deriv (Real.besselJ 0) y) = 0 := by
    intro y hy
    rw [besselJ_zero_wronskian_const hx hy, hJ, hY]
    ring
  set j1 : ℝ := Real.besselJZero 1
  have hj1_pos : 0 < j1 := Real.besselJZero_pos le_rfl
  have hJ_pos_on : ∀ y ∈ Set.Ioo (0 : ℝ) j1, Real.besselJ 0 y ≠ 0 := by
    intro y hy hJy
    obtain ⟨k, hk1, hky⟩ := (Real.besselJ_zero_eq_zero_iff_exists_besselJZero hy.1).mp hJy
    have hle : j1 ≤ Real.besselJZero k := Real.strictMono_besselJZero.monotone hk1
    linarith [hy.2]
  have hquot_deriv : ∀ y ∈ Set.Ioo (0 : ℝ) j1,
      HasDerivAt (fun t : ℝ ↦ Real.besselYInt 0 t / Real.besselJ 0 t) 0 y := by
    intro y hy
    have hdJ : HasDerivAt (Real.besselJ 0) (deriv (Real.besselJ 0) y) y :=
      (Real.hasDerivAt_besselJ_zero y).differentiableAt.hasDerivAt
    have hdY : HasDerivAt (Real.besselYInt 0) (deriv (Real.besselYInt 0) y) y :=
      (Real.hasDerivAt_besselYInt_zero hy.1).differentiableAt.hasDerivAt
    have hd := hdY.div hdJ (hJ_pos_on y hy)
    have hwy := hW0 y hy.1
    have hnum : deriv (Real.besselYInt 0) y * Real.besselJ 0 y -
        Real.besselYInt 0 y * deriv (Real.besselJ 0) y = 0 := by
      apply mul_left_cancel₀ hy.1.ne'
      rw [mul_zero]
      have hmul : y * (deriv (Real.besselYInt 0) y * Real.besselJ 0 y -
          Real.besselYInt 0 y * deriv (Real.besselJ 0) y) =
          y * (Real.besselJ 0 y * deriv (Real.besselYInt 0) y -
          Real.besselYInt 0 y * deriv (Real.besselJ 0) y) := by ring
      rw [hmul, hwy]
    convert hd using 1
    rw [hnum, zero_div]
  set y0 : ℝ := j1 / 2
  have hy0_mem : y0 ∈ Set.Ioo (0 : ℝ) j1 := by
    dsimp [y0]
    exact ⟨by linarith, by linarith⟩
  set c : ℝ := Real.besselYInt 0 y0 / Real.besselJ 0 y0
  have hY_eq : ∀ y ∈ Set.Ioo (0 : ℝ) j1, Real.besselYInt 0 y = c * Real.besselJ 0 y := by
    let q : ℝ → ℝ := fun t ↦ Real.besselYInt 0 t / Real.besselJ 0 t
    have hq_const : ∀ a b : ℝ, 0 < a → a < b → b < j1 → q b = q a := by
      intro a b ha hab hb
      have hcont : ContinuousOn q (Set.Icc a b) := fun t ht ↦
        (hquot_deriv t ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
          ).continuousAt.continuousWithinAt
      obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope q (fun _ ↦ 0) hab hcont
        (fun t ht ↦ hquot_deriv t ⟨ha.trans ht.1, ht.2.trans hb⟩)
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      have hsub : q b - q a = 0 := by
        have h1 := (eq_div_iff hne).mp hξ
        linarith
      exact sub_eq_zero.mp hsub
    intro y hy
    have hqy : q y = c := by
      rcases lt_trichotomy y y0 with hlt | rfl | hgt
      · exact (hq_const y y0 hy.1 hlt hy0_mem.2).symm
      · rfl
      · exact hq_const y0 y hy0_mem.1 hgt hy.2
    exact (div_eq_iff (hJ_pos_on y hy)).mp hqy
  have hJ_tendsto : Tendsto (Real.besselJ 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hc0 : Continuous (Real.besselJ 0) := by
      simpa using Real.continuous_besselJ_natCast 0
    have hcw : ContinuousWithinAt (Real.besselJ 0) (Set.Ioi 0) 0 := hc0.continuousWithinAt
    rwa [ContinuousWithinAt, Real.besselJ_zero_zero] at hcw
  have hY_nhds : Tendsto (Real.besselYInt 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
    have hmul : Tendsto (fun y : ℝ ↦ c * Real.besselJ 0 y) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (c * 1)) :=
      tendsto_const_nhds.mul hJ_tendsto
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hj1_pos] with y hy1 hy2
    exact (hY_eq y hy2).symm
  have hlog_bot : Tendsto (fun y : ℝ ↦ Real.log (y / 2) + Real.eulerMascheroniConstant)
      (nhdsWithin 0 (Set.Ioi 0)) atBot := by
    have hhalf : Tendsto (fun y : ℝ ↦ y / 2) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcw : ContinuousWithinAt (fun y : ℝ ↦ y / 2) (Set.Ioi 0) 0 :=
          (continuous_id.div_const (2 : ℝ)).continuousWithinAt
        simpa [ContinuousWithinAt] using hcw
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact div_pos hy two_pos
    exact Filter.tendsto_atBot_add_const_right _ Real.eulerMascheroniConstant
      (Real.tendsto_log_nhdsGT_zero.comp hhalf)
  have hprod_bot : Tendsto
      (fun y : ℝ ↦ (2 / Real.pi) * (Real.log (y / 2) + Real.eulerMascheroniConstant) *
        Real.besselJ 0 y)
      (nhdsWithin 0 (Set.Ioi 0)) atBot := by
    have h1 : Tendsto
        (fun y : ℝ ↦ (2 / Real.pi) * (Real.log (y / 2) + Real.eulerMascheroniConstant))
        (nhdsWithin 0 (Set.Ioi 0)) atBot :=
      Filter.Tendsto.const_mul_atBot (by positivity : 0 < 2 / Real.pi) hlog_bot
    exact Filter.Tendsto.atBot_mul_pos zero_lt_one h1 hJ_tendsto
  have hY_bot : Tendsto (Real.besselYInt 0) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
    have hser : Tendsto (fun y : ℝ ↦ -((1 / Real.pi) * Real.besselYSeriesNat 0 y))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Continuous (Real.besselYSeriesNat 0) := Real.continuous_besselYSeriesNat 0
      have hcw : ContinuousWithinAt (fun y : ℝ ↦ -((1 / Real.pi) * Real.besselYSeriesNat 0 y))
          (Set.Ioi 0) 0 := (tendsto_const_nhds.mul hc.continuousWithinAt).neg
      simpa [ContinuousWithinAt, Real.besselYSeriesNat_at_zero] using hcw
    have hsub := Filter.Tendsto.atBot_add hprod_bot hser
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Real.besselYInt_zero_order y, Real.besselYNat_of_pos 0 hy,
      Real.besselYSingularNat_zero]
    simp only [Nat.cast_zero]
    ring
  exact not_tendsto_nhds_of_tendsto_atBot hY_bot c hY_nhds

/-- On genuine admissible annular eigenmode parameters `(r_w, r_e, λ, Δ, R_0)` satisfying
`0 < r_w < r_e`, `0 < λ`, `IsBD2DEigenvalueDet r_w r_e λ`, interior-annulus radii
`r_w < Δ < r_e` and `r_w < R_0 < r_e`, Assumption 3 non-vanishing `φ_0(Δ) ≠ 0` and
`φ_0(R_0) ≠ 0`, and `R_0 = Δ`, the printed equation in Remark (line 1300) holds (`0 = 0`),
whereas the exact `τ → 0` asymptotic material balance (`bd2DRadial_asymptotic_mb` at `K = 1`)
fails. -/
theorem counterexample_bd2d_remark_formula :
    ∃ r_w r_e lam Δ R_0 : ℝ,
      0 < r_w ∧ r_w < r_e ∧ 0 < lam ∧ IsBD2DEigenvalueDet r_w r_e lam ∧
      r_w < Δ ∧ Δ < r_e ∧ r_w < R_0 ∧ R_0 < r_e ∧
      bd2DRadialEigenmode r_w lam Δ ≠ 0 ∧ bd2DRadialEigenmode r_w lam R_0 ≠ 0 ∧
      bd2DRadialEigenmode r_w lam R_0 - bd2DRadialEigenmode r_w lam Δ =
        -(2 / Real.pi) * Real.log (Δ / R_0) ∧
      -4 * 1 * (bd2DRadialEigenmode r_w lam R_0 - bd2DRadialEigenmode r_w lam Δ) -
          2 * Real.pi * r_w * 1 * deriv (bd2DRadialEigenmode r_w lam) r_w ≠
        -lam * 1 * Δ ^ 2 * bd2DRadialEigenmode r_w lam R_0 := by
  set j1 : ℝ := Real.besselJZero 1
  set j2 : ℝ := Real.besselJZero 2
  have hj1_pos : 0 < j1 := Real.besselJZero_pos le_rfl
  have hj1_lt_j2 : j1 < j2 := Real.strictMono_besselJZero (by decide : 1 < 2)
  have hJ_j1 : Real.besselJ 0 j1 = 0 := Real.besselJ_besselJZero le_rfl
  have hJ_j2 : Real.besselJ 0 j2 = 0 := Real.besselJ_besselJZero (by decide : 1 ≤ 2)
  have hcJ : ContinuousOn (Real.besselJ 0) (Set.Icc j1 j2) := by
    have hc : Continuous (Real.besselJ 0) := by
      simpa using Real.continuous_besselJ_natCast 0
    exact hc.continuousOn
  obtain ⟨z1, hz1_mem, hz1_deriv⟩ := exists_deriv_eq_zero hj1_lt_j2 hcJ
    (hJ_j1.trans hJ_j2.symm)
  set r_w : ℝ := 1
  set r_e : ℝ := z1 / j1
  set lam : ℝ := j1 ^ 2
  have hre_gt : r_w < r_e := (one_lt_div hj1_pos).mpr hz1_mem.1
  have hlam_pos : 0 < lam := sq_pos_of_pos hj1_pos
  have hsqrt_lam : Real.sqrt lam = j1 := Real.sqrt_sq hj1_pos.le
  have hdet : IsBD2DEigenvalueDet r_w r_e lam := by
    rw [isBD2DEigenvalueDet_iff]
    have hrw_arg : Real.sqrt lam * r_w = j1 := by simp [hsqrt_lam, r_w]
    have hre_arg : Real.sqrt lam * r_e = z1 := by
      rw [hsqrt_lam]
      dsimp [r_e]
      field_simp [hj1_pos.ne']
    rw [hrw_arg, hre_arg, hJ_j1, hz1_deriv]
    ring
  have hY_ne : Real.besselYInt 0 j1 ≠ 0 := besselYInt_zero_ne_zero_of_besselJ_zero hj1_pos hJ_j1
  have hJ'_ne : deriv (Real.besselJ 0) j1 ≠ 0 :=
    Real.deriv_besselJ_zero_ne_zero_of_eq_zero hj1_pos hJ_j1
  have hderiv_ne : deriv (bd2DRadialEigenmode r_w lam) r_w ≠ 0 := by
    rw [deriv_bd2DRadialEigenmode hlam_pos zero_lt_one]
    have hrw_arg : Real.sqrt lam * r_w = j1 := by simp [hsqrt_lam, r_w]
    rw [hrw_arg, hJ_j1]
    have hrew : Real.sqrt lam *
        (0 * deriv (Real.besselYInt 0) j1 - Real.besselYInt 0 j1 * deriv (Real.besselJ 0) j1) =
        -(Real.sqrt lam * (Real.besselYInt 0 j1 * deriv (Real.besselJ 0) j1)) := by
      ring
    rw [hrew, neg_ne_zero]
    exact mul_ne_zero (Real.sqrt_pos.mpr hlam_pos).ne' (mul_ne_zero hY_ne hJ'_ne)
  have hflux_ne : 2 * Real.pi * r_w * deriv (bd2DRadialEigenmode r_w lam) r_w ≠ 0 := by
    have hrw_ne : r_w ≠ 0 := zero_lt_one.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne') hrw_ne) hderiv_ne
  set c_flux : ℝ := |2 * Real.pi * r_w * deriv (bd2DRadialEigenmode r_w lam) r_w|
  have hc_pos : 0 < c_flux := abs_pos.mpr hflux_ne
  have hcont_rhs : ContinuousAt (fun r : ℝ ↦ lam * r ^ 2 * bd2DRadialEigenmode r_w lam r) r_w := by
    have hcJ0 : Continuous (Real.besselJ 0) := by
      simpa using Real.continuous_besselJ_natCast 0
    have hY_at : ContinuousAt (fun r : ℝ ↦ Real.besselYInt 0 (Real.sqrt lam * r)) r_w :=
      (Real.contDiffAt_besselYInt 0
        (mul_pos (Real.sqrt_pos.mpr hlam_pos) zero_lt_one)).continuousAt.comp
        (continuousAt_const.mul continuousAt_id)
    have hJ_at : ContinuousAt (fun r : ℝ ↦ Real.besselJ 0 (Real.sqrt lam * r)) r_w :=
      hcJ0.continuousAt.comp (continuousAt_const.mul continuousAt_id)
    have hφ_at : ContinuousAt (bd2DRadialEigenmode r_w lam) r_w :=
      (continuousAt_const.mul hY_at).sub (continuousAt_const.mul hJ_at)
    exact (continuousAt_const.mul (continuousAt_id.pow 2)).mul hφ_at
  have hval_rw : lam * r_w ^ 2 * bd2DRadialEigenmode r_w lam r_w = 0 := by
    rw [bd2DRadialEigenmode_well_zero, mul_zero]
  have hev_small : ∀ᶠ r in nhds r_w,
      |lam * r ^ 2 * bd2DRadialEigenmode r_w lam r| < c_flux := by
    have hdist := Metric.tendsto_nhds.mp hcont_rhs c_flux hc_pos
    filter_upwards [hdist] with r hr
    simpa only [hval_rw, sub_zero, Real.dist_eq] using hr
  have hhasderiv_rw : HasDerivAt (bd2DRadialEigenmode r_w lam)
      (deriv (bd2DRadialEigenmode r_w lam) r_w) r_w := by
    have ha : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
    have hdY : HasDerivAt (fun ρ : ℝ ↦ Real.besselYInt 0 (Real.sqrt lam * ρ))
        (deriv (Real.besselYInt 0) (Real.sqrt lam * r_w) * Real.sqrt lam) r_w :=
      ((Real.hasDerivAt_besselYInt_zero (mul_pos ha zero_lt_one)).differentiableAt.hasDerivAt).comp
        r_w (by simpa using (hasDerivAt_id r_w).const_mul (Real.sqrt lam))
    have hdJ : HasDerivAt (fun ρ : ℝ ↦ Real.besselJ 0 (Real.sqrt lam * ρ))
        (deriv (Real.besselJ 0) (Real.sqrt lam * r_w) * Real.sqrt lam) r_w :=
      ((Real.hasDerivAt_besselJ_zero (Real.sqrt lam * r_w)).differentiableAt.hasDerivAt).comp
        r_w (by simpa using (hasDerivAt_id r_w).const_mul (Real.sqrt lam))
    have hdiff := (hdY.const_mul (Real.besselJ 0 (Real.sqrt lam * r_w))).sub
      (hdJ.const_mul (Real.besselYInt 0 (Real.sqrt lam * r_w)))
    rw [deriv_bd2DRadialEigenmode hlam_pos zero_lt_one]
    convert hdiff using 1
    · ext ρ
      simp [bd2DRadialEigenmode_apply]
    · ring
  have hev_nz : ∀ᶠ r in nhdsWithin r_w (Set.Ioi r_w),
      bd2DRadialEigenmode r_w lam r ≠ 0 := by
    have hslope : Tendsto (slope (bd2DRadialEigenmode r_w lam) r_w) (nhdsWithin r_w {r_w}ᶜ)
        (nhds (deriv (bd2DRadialEigenmode r_w lam) r_w)) :=
      hasDerivAt_iff_tendsto_slope.mp hhasderiv_rw
    have hle_nhds : nhdsWithin r_w (Set.Ioi r_w) ≤ nhdsWithin r_w {r_w}ᶜ :=
      nhdsWithin_mono r_w (fun _ (hx : r_w < _) ↦ hx.ne')
    have hslope_gt : ∀ᶠ r in nhdsWithin r_w (Set.Ioi r_w),
        slope (bd2DRadialEigenmode r_w lam) r_w r ≠ 0 :=
      (hslope.eventually_ne hderiv_ne).filter_mono hle_nhds
    filter_upwards [self_mem_nhdsWithin, hslope_gt] with r hr hsr hzero
    apply hsr
    rw [slope_def_field, hzero, bd2DRadialEigenmode_well_zero, sub_zero, zero_div]
  have hev_mem : ∀ᶠ r in nhdsWithin r_w (Set.Ioi r_w),
      r ∈ Set.Ioo r_w r_e ∧ |lam * r ^ 2 * bd2DRadialEigenmode r_w lam r| < c_flux ∧
        bd2DRadialEigenmode r_w lam r ≠ 0 :=
    Filter.Eventually.and (Ioo_mem_nhdsGT hre_gt)
      (Filter.Eventually.and (nhdsWithin_le_nhds hev_small) hev_nz)
  obtain ⟨Δ, hΔ_mem, hΔ_small, hΔ_nz⟩ := hev_mem.exists
  have hΔ_pos : 0 < Δ := zero_lt_one.trans hΔ_mem.1
  refine ⟨r_w, r_e, lam, Δ, Δ, zero_lt_one, hre_gt, hlam_pos, hdet,
    hΔ_mem.1, hΔ_mem.2, hΔ_mem.1, hΔ_mem.2, hΔ_nz, hΔ_nz, ?_, ?_⟩
  · rw [sub_self, div_self hΔ_pos.ne', Real.log_one, mul_zero]
  · intro heq
    have h1 : lam * Δ ^ 2 * bd2DRadialEigenmode r_w lam Δ =
        2 * Real.pi * r_w * deriv (bd2DRadialEigenmode r_w lam) r_w := by
      linarith
    have habs : |lam * Δ ^ 2 * bd2DRadialEigenmode r_w lam Δ| = c_flux := congrArg abs h1
    linarith

end Papers.arxiv_2309_05372

end
