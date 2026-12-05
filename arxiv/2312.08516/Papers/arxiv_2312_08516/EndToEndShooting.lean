module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "A shooting-Newton procedure for solving fractional terminal value problems",
   arXiv:2312.08516v1, https://arxiv.org/abs/2312.08516, DOI:
   https://doi.org/10.1016/j.amc.2024.129164. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2312_08516.MittagLefflerSemilinear
public import Papers.arxiv_2312_08516.PiecewiseDecomposition
public import Papers.arxiv_2312_08516.ShootingConvergence
public import Papers.arxiv_2312_08516.VariationalPerturbation

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# End-to-End Shooting-Newton and Semilinear Simplified Shooting-Newton Convergence

Connects the nonlinear Volterra flow `ivpFlow`, state-dependent variational matrix
`variationalMatrix`, callback-free Caputo regularity, shooting-Newton and simplified
shooting-Newton convergence theorems, nodal stopping error bounds, and Mittag-Leffler semilinear
propagators into end-to-end theorems for `arXiv:2312.08516v1` under standard Lean axioms:

- End-to-end local exponential, arbitrary-rate linear, and quadratic convergence of the
  shooting-Newton iteration directly on `ivpFlow` and `variationalMatrix`, plus a callback-free
  $C^2$ theorem establishing Caputo TVP/variational satisfaction together with simultaneous
  exponential and quadratic convergence without extra assumptions on $\Phi(T, \cdot)$.
- Exact Mittag-Leffler state and variational propagator identities for `ivpFlow` and
  `variationalMatrix` on autonomous linear systems and one-step termination of the shooting-Newton
  iteration.
- End-to-end simplified shooting-Newton convergence and graded-mesh nodal trajectory error
  bounds directly on `ivpFlow` and `variationalMatrix`.
- Exact and truncated matrix Mittag-Leffler simplified shooting-Newton convergence for semilinear
  problems $y^{(\alpha)} = L y + g(y)$, deriving nonsingularity and spectral-radius contraction of
  the truncated series directly from the stopping criterion
  $\|(T^\alpha L)^J\| / \Gamma(\alpha J + 1) \le \varepsilon$.

## Main declarations

- `Papers.«arxiv-2312.08516».shootingNewtonSeq_ivpFlow_converges`,
  `Papers.«arxiv-2312.08516».shootingNewtonSeq_contraction_ivpFlow`,
  `Papers.«arxiv-2312.08516».shootingNewtonSeq_ivpFlow_quadratic`,
  `Papers.«arxiv-2312.08516».shootingNewtonSeq_ivpFlow_converges_and_quadratic_of_c2`.
- `Papers.«arxiv-2312.08516».jacobianMatrix_semilinearField`,
  `Papers.«arxiv-2312.08516».jacobianMatrix_semilinearField_zero`,
  `Papers.«arxiv-2312.08516».ivpFlow_semilinearField_zero_eq`,
  `Papers.«arxiv-2312.08516».variationalMatrix_semilinearField_zero_eq`,
  `Papers.«arxiv-2312.08516».shootingNewtonSeq_ivpFlow_linear_one_step`.
- `Papers.«arxiv-2312.08516».simplifiedShootingNewtonSeq_ivpFlow_converges`,
  `Papers.«arxiv-2312.08516».stopping_nodal_error_bound_ivpFlow`.
- `Papers.«arxiv-2312.08516».spectralRadius_lt_one_of_norm_toEuclideanCLM_lt_one`,
  `Papers.«arxiv-2312.08516».semilinear_simplifiedShootingNewton_converges`,
  `Papers.«arxiv-2312.08516».semilinear_truncated_simplifiedShootingNewton_converges`.

## Source correspondence

- `ShootingNewton5.tex` (`arXiv:2312.08516v1`):
  - Section 2, Algorithm 1 (`\label{alg1}`), Theorem 2 (`\label{perron}`, lines 302–315), and
    Theorem 3 (`\label{quadratic}`, lines 331–350):
    `shootingNewtonSeq_ivpFlow_converges`, `shootingNewtonSeq_contraction_ivpFlow`,
    `shootingNewtonSeq_ivpFlow_quadratic`,
    `shootingNewtonSeq_ivpFlow_converges_and_quadratic_of_c2`.
  - Section 2, Theorem 4 (`\label{linear}`, `\label{linp}`, lines 355–375):
    `ivpFlow_semilinearField_zero_eq`, `variationalMatrix_semilinearField_zero_eq`,
    `shootingNewtonSeq_ivpFlow_linear_one_step`.
  - Section 2.1, Algorithm 2 (`\label{alg2}`) and Theorem 5 (`\label{perron1}`, lines 400–403):
    `simplifiedShootingNewtonSeq_ivpFlow_converges`.
  - Section 3.2, Error estimation (`\label{errest}`, `\label{stop}`, `\label{erro}`,
    lines 643–660): `stopping_nodal_error_bound_ivpFlow`.
  - Section 3.3, Semilinear simplified shooting-Newton (`\label{semilin}`, `\label{semi}`,
    `\label{hPhi}`, lines 662–678): `jacobianMatrix_semilinearField`,
    `jacobianMatrix_semilinearField_zero`,
    `spectralRadius_lt_one_of_norm_toEuclideanCLM_lt_one`,
    `semilinear_simplifiedShootingNewton_converges`,
    `semilinear_truncated_simplifiedShootingNewton_converges`.
-/

public section

namespace Papers.arxiv_2312_08516

open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

/-! ### Internal Flow and Operator Helpers -/

private lemma isVolterraIVPSolution_ivpFlow_of_exists_sol {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ₀ : EuclideanSpace ℝ (Fin m)} (hex : ∃ y, IsVolterraIVPSolution α T f ρ₀ y) :
    IsVolterraIVPSolution α T f ρ₀ (ivpFlow α T f ρ₀) := by
  rw [ivpFlow_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

private lemma exists_radius_of_isOpen_mem {E : Type*} [SeminormedAddCommGroup E]
    {V : Set E} {ρStar : E} (hV : IsOpen V) (hρStar : ρStar ∈ V) :
    ∃ r₀ > 0, ∀ ρ₀ : E, ‖ρ₀ - ρStar‖ ≤ r₀ → ρ₀ ∈ V := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV ρStar hρStar
  refine ⟨r / 2, half_pos hr_pos, fun ρ₀ hρ₀ ↦ hr_sub ?_⟩
  rw [mem_ball, dist_eq_norm]
  exact hρ₀.trans_lt (half_lt_self hr_pos)

private lemma exists_nhds_ivpFlow_terminal_fderiv {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {η ρStar : EuclideanSpace ℝ (Fin m)} {yStar : ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hyStar : IsVolterraIVPSolution α T f ρStar yStar) (hyStarT : yStar T = η)
    (hU : IsOpen U) (hyStarU : yStar '' Icc 0 T ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    IsCaputoTVPSolution α T f η yStar ∧
      ivpFlow α T f ρStar T = η ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin m)), IsOpen V ∧ ρStar ∈ V ∧
        ∀ ξ ∈ V, IsCaputoIVPSolution α T f ξ (ivpFlow α T f ξ) ∧
          HasFDerivAt (fun ζ ↦ ivpFlow α T f ζ T)
            (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (variationalMatrix α T f ξ T)) ξ := by
  obtain ⟨_, _, _, hcapStar⟩ :=
    isCaputoIVPSolution_of_isVolterraIVPSolution_contDiffOn hα0 hα1 hT.le hyStar hU hyStarU hf
  rcases isCaputoIVPSolution_iff.mp hcapStar with ⟨hcont, hderiv, -⟩
  obtain ⟨V, hV_open, hρStarV, hStar_eq, -, -, -, hV_all⟩ :=
    exists_nhds_volterraFlow_and_hasFDerivAt (n := 1) hα0 hα1 hT le_rfl hyStar hU hyStarU hf
  have hT_mem : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  refine ⟨isCaputoTVPSolution_iff.mpr ⟨hcont, hderiv, hyStarT⟩,
    (hStar_eq hT_mem).trans hyStarT, V, hV_open, hρStarV, fun ξ hξ ↦ ?_⟩
  obtain ⟨himg, hvolt, -, hfderiv⟩ := hV_all ξ hξ
  obtain ⟨_, _, _, hcap⟩ :=
    isCaputoIVPSolution_of_isVolterraIVPSolution_contDiffOn hα0 hα1 hT.le hvolt hU himg hf
  exact ⟨hcap, hfderiv T hT_mem⟩

private lemma differentiableAt_of_toEuclideanCLM_contDiffOn {m : ℕ}
    {ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {V : Set (EuclideanSpace ℝ (Fin m))} {ρStar : EuclideanSpace ℝ (Fin m)}
    (hV : IsOpen V) (hρStar : ρStar ∈ V)
    (hΦT : ContDiffOn ℝ 1
      (fun ξ ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ξ)) V) :
    DifferentiableAt ℝ ΦT ρStar := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let symmCLM : (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ]
      Matrix (Fin m) (Fin m) ℝ :=
    { toFun := e.symm, map_add' := map_add e.symm, map_smul' := map_smul e.symm,
      cont := Matrix.continuous_toEuclideanCLM_symm }
  have he_diff : DifferentiableAt ℝ (fun ξ ↦ e (ΦT ξ)) ρStar :=
    (hΦT.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hρStar)
  exact (symmCLM.differentiableAt.comp ρStar he_diff).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ξ ↦ (StarAlgEquiv.symm_apply_apply e (ΦT ξ)).symm)

private lemma norm_pow_clm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

/-! ### End-to-End Shooting-Newton Convergence on `ivpFlow` and `variationalMatrix` -/

/-- End-to-end local exponential convergence of the shooting-Newton iteration on `ivpFlow` and
`variationalMatrix`: if $y^*$ solves the Abel–Volterra fractional initial value problem at
$\rho^*$ with terminal value $y^*(T) = \eta$ inside an open $C^1$ domain $U$ of $f$,
$\det(\Phi(T, \rho^*)) \neq 0$, and $\xi \mapsto \Phi(T, \xi)^{-1}$ is differentiable at $\rho^*$,
then $y^*$ solves the Caputo fractional terminal value problem, $\rho^*$ is a well-posed terminal
root, and on a closed ball around $\rho^*$ every initial guess $\rho_0$ yields a Caputo fractional
initial value solution `ivpFlow α T f ρ₀` and exponential shooting-Newton convergence to
$\rho^*$. -/
theorem shootingNewtonSeq_ivpFlow_converges {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {η ρStar : EuclideanSpace ℝ (Fin m)} {yStar : ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hyStar : IsVolterraIVPSolution α T f ρStar yStar) (hyStarT : yStar T = η)
    (hU : IsOpen U) (hyStarU : yStar '' Icc 0 T ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hdet : (variationalMatrix α T f ρStar T).det ≠ 0)
    (hinv : DifferentiableAt ℝ (fun ξ ↦ (variationalMatrix α T f ξ T)⁻¹) ρStar) :
    IsCaputoTVPSolution α T f η yStar ∧
      IsWellPosedTVPRoot
        (fun ξ ↦ ivpFlow α T f ξ T) (fun ξ ↦ variationalMatrix α T f ξ T) η ρStar ∧
      ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
        ∀ ρ₀ : EuclideanSpace ℝ (Fin m), ‖ρ₀ - ρStar‖ ≤ δ →
          IsCaputoIVPSolution α T f ρ₀ (ivpFlow α T f ρ₀) ∧
          (∀ ℓ : ℕ, ‖shootingNewtonSeq
            (fun ξ ↦ ivpFlow α T f ξ T) (fun ξ ↦ variationalMatrix α T f ξ T) η ρ₀ ℓ -
              ρStar‖ ≤ C * γ ^ ℓ * ‖ρ₀ - ρStar‖) ∧
          Tendsto (shootingNewtonSeq
            (fun ξ ↦ ivpFlow α T f ξ T) (fun ξ ↦ variationalMatrix α T f ξ T) η ρ₀)
            atTop (𝓝 ρStar) := by
  obtain ⟨htvp, hyT, V, hV_open, hρStarV, hV_all⟩ :=
    exists_nhds_ivpFlow_terminal_fderiv hα0 hα1 hT hyStar hyStarT hU hyStarU hf
  have hroot : IsWellPosedTVPRoot
      (fun ξ ↦ ivpFlow α T f ξ T) (fun ξ ↦ variationalMatrix α T f ξ T) η ρStar :=
    isWellPosedTVPRoot_iff.mpr ⟨hyT, hdet⟩
  obtain ⟨δ₁, hδ₁, C, hC, γ, hγ, hconv⟩ :=
    shootingNewtonSeq_converges_of_perron hroot (hV_all ρStar hρStarV).2 hinv
  obtain ⟨r₀, hr₀, hball⟩ := exists_radius_of_isOpen_mem hV_open hρStarV
  exact ⟨htvp, hroot, min δ₁ r₀, lt_min hδ₁ hr₀, C, hC, γ, hγ, fun ρ₀ hρ₀ ↦
    ⟨(hV_all ρ₀ (hball ρ₀ (hρ₀.trans (min_le_right _ _)))).1,
      hconv ρ₀ (hρ₀.trans (min_le_left _ _))⟩⟩

/-- Arbitrary-rate local linear contraction of the shooting-Newton iteration on `ivpFlow` and
`variationalMatrix`: for every contraction factor $\gamma \in (0, 1)$, there exists a closed ball
around $\rho^*$ on which the iterates contract with unit prefactor $\gamma^\ell$. -/
theorem shootingNewtonSeq_contraction_ivpFlow {m : ℕ} {α T γ : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {η ρStar : EuclideanSpace ℝ (Fin m)} {yStar : ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hyStar : IsVolterraIVPSolution α T f ρStar yStar) (hyStarT : yStar T = η)
    (hU : IsOpen U) (hyStarU : yStar '' Icc 0 T ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hdet : (variationalMatrix α T f ρStar T).det ≠ 0)
    (hinv : DifferentiableAt ℝ (fun ξ ↦ (variationalMatrix α T f ξ T)⁻¹) ρStar)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    ∃ δ > 0, ∀ ρ₀ : EuclideanSpace ℝ (Fin m), ‖ρ₀ - ρStar‖ ≤ δ →
      IsCaputoIVPSolution α T f ρ₀ (ivpFlow α T f ρ₀) ∧
      (∀ ℓ : ℕ, ‖shootingNewtonSeq
        (fun ξ ↦ ivpFlow α T f ξ T) (fun ξ ↦ variationalMatrix α T f ξ T) η ρ₀ ℓ -
          ρStar‖ ≤ γ ^ ℓ * ‖ρ₀ - ρStar‖) ∧
      Tendsto (shootingNewtonSeq
        (fun ξ ↦ ivpFlow α T f ξ T) (fun ξ ↦ variationalMatrix α T f ξ T) η ρ₀)
        atTop (𝓝 ρStar) := by
  obtain ⟨-, hyT, V, hV_open, hρStarV, hV_all⟩ :=
    exists_nhds_ivpFlow_terminal_fderiv hα0 hα1 hT hyStar hyStarT hU hyStarU hf
  have hroot : IsWellPosedTVPRoot
      (fun ξ ↦ ivpFlow α T f ξ T) (fun ξ ↦ variationalMatrix α T f ξ T) η ρStar :=
    isWellPosedTVPRoot_iff.mpr ⟨hyT, hdet⟩
  obtain ⟨δ₁, hδ₁, hconv⟩ :=
    shootingNewtonSeq_contraction_of_perron hroot (hV_all ρStar hρStarV).2 hinv hγ
  obtain ⟨r₀, hr₀, hball⟩ := exists_radius_of_isOpen_mem hV_open hρStarV
  exact ⟨min δ₁ r₀, lt_min hδ₁ hr₀, fun ρ₀ hρ₀ ↦
    ⟨(hV_all ρ₀ (hball ρ₀ (hρ₀.trans (min_le_right _ _)))).1,
      hconv ρ₀ (hρ₀.trans (min_le_left _ _))⟩⟩

/-- End-to-end quadratic convergence of the shooting-Newton iteration on `ivpFlow` and
`variationalMatrix` whenever $\xi \mapsto \Phi(T, \xi)$ is $C^1$ on an open neighborhood $W$ of
$\rho^*$ and the shooting-Newton sequence converges to $\rho^*$. -/
theorem shootingNewtonSeq_ivpFlow_quadratic {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {η ρStar ρ₀ : EuclideanSpace ℝ (Fin m)} {yStar : ℝ → EuclideanSpace ℝ (Fin m)}
    {U W : Set (EuclideanSpace ℝ (Fin m))}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hyStar : IsVolterraIVPSolution α T f ρStar yStar) (hyStarT : yStar T = η)
    (hU : IsOpen U) (hyStarU : yStar '' Icc 0 T ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hdet : (variationalMatrix α T f ρStar T).det ≠ 0)
    (hW : IsOpen W) (hρStarW : ρStar ∈ W)
    (hΦT_c1 : ContDiffOn ℝ 1
      (fun ξ ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (variationalMatrix α T f ξ T)) W)
    (hconv : Tendsto (shootingNewtonSeq
      (fun ξ ↦ ivpFlow α T f ξ T) (fun ξ ↦ variationalMatrix α T f ξ T) η ρ₀)
      atTop (𝓝 ρStar)) :
    let yT := fun ξ ↦ ivpFlow α T f ξ T
    let ΦT := fun ξ ↦ variationalMatrix α T f ξ T
    let ρseq := shootingNewtonSeq yT ΦT η ρ₀
    let err := fun ℓ : ℕ ↦ ρStar - ρseq ℓ
    (∀ᶠ ℓ in atTop, (ΦT (ρseq ℓ)).det ≠ 0) ∧
    ∃ θ : ℕ → Fin m → ℝ,
      (∀ (ℓ : ℕ) (i : Fin m), θ ℓ i ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ ℓ in atTop, err (ℓ + 1) =
        -(1 / 2 : ℝ) • Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT (ρseq ℓ))⁻¹
          (sliceDerivPhi ΦT (fun i ↦ ρseq ℓ + θ ℓ i • err ℓ) (err ℓ) (err ℓ))) ∧
      (∀ᶠ ℓ in atTop, ‖err (ℓ + 1)‖ ≤
        ((1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT (ρseq ℓ))⁻¹‖ *
          ‖sliceDerivPhi ΦT (fun i ↦ ρseq ℓ + θ ℓ i • err ℓ)‖) * ‖err ℓ‖ ^ 2) ∧
      Tendsto (fun ℓ ↦
          (1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT (ρseq ℓ))⁻¹‖ *
            ‖sliceDerivPhi ΦT (fun i ↦ ρseq ℓ + θ ℓ i • err ℓ)‖)
        atTop
        (𝓝 ((1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ρStar)⁻¹‖ *
          ‖sliceDerivPhi ΦT (fun _ ↦ ρStar)‖)) ∧
      Filter.limsup (fun ℓ : ℕ ↦ ((‖err (ℓ + 1)‖ / ‖err ℓ‖ ^ 2 : ℝ) : EReal)) atTop ≤
        (((1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ρStar)⁻¹‖ *
          ‖sliceDerivPhi ΦT (fun _ ↦ ρStar)‖ : ℝ) : EReal) := by
  dsimp only
  obtain ⟨-, hyT, V, hV_open, hρStarV, hV_all⟩ :=
    exists_nhds_ivpFlow_terminal_fderiv hα0 hα1 hT hyStar hyStarT hU hyStarU hf
  exact shootingNewtonSeq_quadratic_convergence (isWellPosedTVPRoot_iff.mpr ⟨hyT, hdet⟩)
    (hV_open.inter hW) ⟨hρStarV, hρStarW⟩ (fun ξ hξ ↦ (hV_all ξ hξ.1).2)
    (hΦT_c1.mono inter_subset_right) hconv

/-- Callback-free $C^2$ end-to-end shooting-Newton theorem: if $f$ is $C^2$ on an open
neighborhood $U$ of the reference Volterra trajectory $y^*([0, T])$ with $y^*(T) = \eta$ and
$\det(\Phi(T, \rho^*)) \neq 0$, then without any extra differentiability assumptions on
$\Phi(T, \cdot)$ or $\Phi(T, \cdot)^{-1}$, $y^*$ solves the Caputo fractional terminal value
problem, `variationalMatrix` solves the Caputo fractional variational equation at $\rho^*$, and
there exists a closed ball around $\rho^*$ on which the shooting-Newton sequence converges both
exponentially and quadratically. -/
theorem shootingNewtonSeq_ivpFlow_converges_and_quadratic_of_c2 {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {η ρStar : EuclideanSpace ℝ (Fin m)} {yStar : ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hyStar : IsVolterraIVPSolution α T f ρStar yStar) (hyStarT : yStar T = η)
    (hU : IsOpen U) (hyStarU : yStar '' Icc 0 T ⊆ U) (hf : ContDiffOn ℝ 2 f U)
    (hdet : (variationalMatrix α T f ρStar T).det ≠ 0) :
    let yT := fun ξ ↦ ivpFlow α T f ξ T
    let ΦT := fun ξ ↦ variationalMatrix α T f ξ T
    IsCaputoTVPSolution α T f η yStar ∧
      IsCaputoVariationalSolution α T f
        (ivpFlow α T f ρStar) (variationalMatrix α T f ρStar) ∧
      ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
        ∀ ρ₀ : EuclideanSpace ℝ (Fin m), ‖ρ₀ - ρStar‖ ≤ δ →
          let ρseq := shootingNewtonSeq yT ΦT η ρ₀
          let err := fun ℓ : ℕ ↦ ρStar - ρseq ℓ
          IsCaputoIVPSolution α T f ρ₀ (ivpFlow α T f ρ₀) ∧
          IsCaputoVariationalSolution α T f
            (ivpFlow α T f ρ₀) (variationalMatrix α T f ρ₀) ∧
          (∀ ℓ : ℕ, ‖ρseq ℓ - ρStar‖ ≤ C * γ ^ ℓ * ‖ρ₀ - ρStar‖) ∧
          Tendsto ρseq atTop (𝓝 ρStar) ∧
          Filter.limsup (fun ℓ : ℕ ↦ ((‖err (ℓ + 1)‖ / ‖err ℓ‖ ^ 2 : ℝ) : EReal)) atTop ≤
            (((1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ρStar)⁻¹‖ *
              ‖sliceDerivPhi ΦT (fun _ ↦ ρStar)‖ : ℝ) : EReal) := by
  dsimp only
  have hf1 : ContDiffOn ℝ 1 f U := hf.of_le one_le_two
  obtain ⟨V, hV_open, hρStarV, -, -, -, hΦT_c1_imp, hV_all⟩ :=
    exists_nhds_volterraFlow_and_hasFDerivAt (n := 2) hα0 hα1 hT one_le_two hyStar hU hyStarU hf
  have hΦT_c1 := hΦT_c1_imp le_rfl
  have hinv := differentiableAt_inv_of_differentiableAt
    (differentiableAt_of_toEuclideanCLM_contDiffOn hV_open hρStarV hΦT_c1) hdet
  have hcapVarStar := isCaputoVariationalSolution_variationalMatrix_of_contDiffOn
    hα0 hα1 hT.le (hV_all ρStar hρStarV).2.1 hU (hV_all ρStar hρStarV).1 hf
  obtain ⟨htvp, -, δ₁, hδ₁, C, hC, γ, hγ, hconv₁⟩ :=
    shootingNewtonSeq_ivpFlow_converges hα0 hα1 hT hyStar hyStarT hU hyStarU hf1 hdet hinv
  obtain ⟨r₀, hr₀, hball⟩ := exists_radius_of_isOpen_mem hV_open hρStarV
  refine ⟨htvp, hcapVarStar, min δ₁ r₀, lt_min hδ₁ hr₀, C, hC, γ, hγ, fun ρ₀ hρ₀ ↦ ?_⟩
  have hρ₀_V := hball ρ₀ (hρ₀.trans (min_le_right _ _))
  have hcapVar₀ := isCaputoVariationalSolution_variationalMatrix_of_contDiffOn
    hα0 hα1 hT.le (hV_all ρ₀ hρ₀_V).2.1 hU (hV_all ρ₀ hρ₀_V).1 hf
  obtain ⟨hcap₀, hexp, htend⟩ := hconv₁ ρ₀ (hρ₀.trans (min_le_left _ _))
  obtain ⟨-, -, -, -, -, -, hlimsup⟩ := shootingNewtonSeq_ivpFlow_quadratic
    hα0 hα1 hT hyStar hyStarT hU hyStarU hf1 hdet hV_open hρStarV hΦT_c1 htend
  exact ⟨hcap₀, hcapVar₀, hexp, htend, hlimsup⟩

/-! ### Autonomous Linear `ivpFlow` and `variationalMatrix` Identities -/

/-- Jacobian matrix decomposition
`jacobianMatrix (semilinearField L g) y = L + jacobianMatrix g y` whenever $g$ is differentiable
at $y$. -/
theorem jacobianMatrix_semilinearField {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin m)} (hg : DifferentiableAt ℝ g y) :
    jacobianMatrix (semilinearField L g) y = L + jacobianMatrix g y := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  have hfderiv : fderiv ℝ (semilinearField L g) y = e L + fderiv ℝ g y :=
    (((e L).hasFDerivAt.add hg.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ semilinearField_apply L g z)).fderiv
  rw [jacobianMatrix_def, hfderiv, map_add, StarAlgEquiv.symm_apply_apply, ← jacobianMatrix_def]

/-- For the homogeneous linear vector field `semilinearField L 0`, the Jacobian matrix is
identically equal to $L$ everywhere. -/
@[simp, grind =] theorem jacobianMatrix_semilinearField_zero {m : ℕ}
    (L : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    jacobianMatrix (semilinearField L 0) y = L := by
  have hd0 : DifferentiableAt ℝ (0 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) y :=
    differentiableAt_const (0 : EuclideanSpace ℝ (Fin m))
  rw [jacobianMatrix_semilinearField L hd0]
  have h0 : jacobianMatrix (0 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) y = 0 := by
    rw [jacobianMatrix_def]
    change (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm
      (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin m) ↦ (0 : EuclideanSpace ℝ (Fin m))) y) = 0
    rw [fderiv_const_apply, map_zero]
  rw [h0, add_zero]

private lemma contDiffOn_semilinearField {m : ℕ} {n : ℕ∞ω} (L : Matrix (Fin m) (Fin m) ℝ)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hg : ContDiffOn ℝ n g U) :
    ContDiffOn ℝ n (semilinearField L g) U :=
  ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) L).contDiff.contDiffOn.add hg).congr
    fun y _ ↦ semilinearField_apply L g y

/-- On $[0, T]$, the nonlinear Volterra flow `ivpFlow` of the autonomous linear vector field
`semilinearField L 0` coincides with the matrix Mittag-Leffler trajectory
$t \mapsto E_\alpha(\max(0, t)^\alpha L) \rho_0$. -/
theorem ivpFlow_semilinearField_zero_eq {m : ℕ} {α T : ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) (L : Matrix (Fin m) (Fin m) ℝ) (ρ₀ : EuclideanSpace ℝ (Fin m)) :
    EqOn (ivpFlow α T (semilinearField L 0) ρ₀)
      (fun t ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
        (matrixMittagLefflerPropagator α L t) ρ₀) (Icc 0 T) := by
  have hML := isVolterraIVPSolution_matrixMittagLefflerPropagator hα T L ρ₀
  exact volterraIVPSolution_unique_of_contDiffOn hα hT
    (isVolterraIVPSolution_ivpFlow_of_exists_sol ⟨_, hML⟩) hML isOpen_univ (subset_univ _)
    (contDiffOn_semilinearField L contDiffOn_const)

/-- On $[0, T]$, the state-dependent variational matrix `variationalMatrix` of the autonomous
linear vector field `semilinearField L 0` coincides with `matrixMittagLefflerPropagator α L`
independently of the initial state $\rho_0$. -/
theorem variationalMatrix_semilinearField_zero_eq {m : ℕ} {α T : ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) (L : Matrix (Fin m) (Fin m) ℝ) (ρ₀ : EuclideanSpace ℝ (Fin m)) :
    EqOn (variationalMatrix α T (semilinearField L 0) ρ₀)
      (matrixMittagLefflerPropagator α L) (Icc 0 T) := by
  have hjac : (fun x ↦ jacobianMatrix (semilinearField L 0)
      (ivpFlow α T (semilinearField L 0) ρ₀ x)) = fun _ ↦ L :=
    funext fun _ ↦ jacobianMatrix_semilinearField_zero L _
  rw [variationalMatrix_def, hjac]
  exact (eqOn_matrixMittagLefflerPropagator_linearVariationalMatrix hα hT L).symm

/-- Exact one-step convergence of the shooting-Newton iteration on `ivpFlow` and
`variationalMatrix` for autonomous linear fractional systems $y^{(\alpha)} = L y$ when
$\det(E_\alpha(T^\alpha L)) \neq 0$. -/
theorem shootingNewtonSeq_ivpFlow_linear_one_step {m : ℕ} {α T : ℝ}
    (L : Matrix (Fin m) (Fin m) ℝ) (η : EuclideanSpace ℝ (Fin m)) (hα : 0 < α) (hT : 0 ≤ T)
    (hdet : (matrixMittagLefflerOne α (T ^ α • L)).det ≠ 0) :
    let yT := fun ξ ↦ ivpFlow α T (semilinearField L 0) ξ T
    let ΦT := fun ξ ↦ variationalMatrix α T (semilinearField L 0) ξ T
    let ρStar := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
      (matrixMittagLefflerOne α (T ^ α • L))⁻¹ η
    IsWellPosedTVPRoot yT ΦT η ρStar ∧
      (∀ ρ : EuclideanSpace ℝ (Fin m), yT ρ = η ↔ ρ = ρStar) ∧
      (∀ ρ₀ : EuclideanSpace ℝ (Fin m), shootingNewtonSeq yT ΦT η ρ₀ 1 = ρStar) ∧
      (∀ (ρ₀ : EuclideanSpace ℝ (Fin m)) {ℓ : ℕ}, 1 ≤ ℓ →
        shootingNewtonSeq yT ΦT η ρ₀ ℓ = ρStar) := by
  dsimp only
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let M := matrixMittagLefflerOne α (T ^ α • L)
  let yT := fun ξ ↦ ivpFlow α T (semilinearField L 0) ξ T
  let ΦT := fun ξ ↦ variationalMatrix α T (semilinearField L 0) ξ T
  let ρStar := e M⁻¹ η
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hyT_eq : ∀ ξ, yT ξ = e M ξ := fun ξ ↦ by
    dsimp only [yT, M]
    rw [ivpFlow_semilinearField_zero_eq hα hT L ξ hT_mem]
    dsimp only
    rw [matrixMittagLefflerPropagator_of_nonneg α L hT]
  have hΦT_eq : ∀ ξ, ΦT ξ = M := fun ξ ↦ by
    dsimp only [ΦT, M]
    rw [variationalMatrix_semilinearField_zero_eq hα hT L ξ hT_mem,
      matrixMittagLefflerPropagator_of_nonneg α L hT]
  have hyStar : yT ρStar = η :=
    (hyT_eq ρStar).trans (Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet η)
  have hinv_left : ∀ w, e M⁻¹ (e M w) = w := fun w ↦ by
    change (e M⁻¹ * e M) w = w
    rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), map_one]
    rfl
  have hiff : ∀ ρ, yT ρ = η ↔ ρ = ρStar := fun ρ ↦
    ⟨fun hρ ↦ hinv_left ρ ▸ congr_arg (e M⁻¹) ((hyT_eq ρ).symm.trans hρ),
      fun h ↦ h ▸ hyStar⟩
  have hone : ∀ ρ₀, shootingNewtonMap yT ΦT η ρ₀ = ρStar := fun ρ₀ ↦ by
    rw [shootingNewtonMap_apply, hΦT_eq ρ₀, hyT_eq ρ₀, ← hyStar, hyT_eq ρStar,
      ← map_sub, hinv_left]
    abel
  have hseq1 : ∀ ρ₀, shootingNewtonSeq yT ΦT η ρ₀ 1 = ρStar := fun ρ₀ ↦ by
    rw [shootingNewtonSeq_succ, shootingNewtonSeq_zero, hone]
  have hdetStar : (ΦT ρStar).det ≠ 0 := by
    rw [hΦT_eq ρStar]
    exact hdet
  refine ⟨isWellPosedTVPRoot_iff.mpr ⟨hyStar, hdetStar⟩, hiff, hseq1, fun ρ₀ {ℓ} hℓ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  clear hℓ
  induction k with
  | zero => exact hseq1 ρ₀
  | succ k ih =>
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega, shootingNewtonSeq_succ, ih,
      shootingNewtonMap_fixedPoint hyStar]

/-! ### End-to-End Simplified Shooting-Newton and Nodal Error Estimation -/

/-- End-to-end local exponential convergence of the simplified shooting-Newton iteration on
`ivpFlow` and `variationalMatrix` whenever $\hat{\Phi}(T, \cdot)$ is continuous and nonsingular at
$\rho^*$ and $I - \hat{\Phi}(T, \rho^*)^{-1} \Phi(T, \rho^*)$ has complex spectral radius strictly
less than $1$. -/
theorem simplifiedShootingNewtonSeq_ivpFlow_converges {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ΦHatT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {η ρStar : EuclideanSpace ℝ (Fin m)} {yStar : ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hyStar : IsVolterraIVPSolution α T f ρStar yStar) (hyStarT : yStar T = η)
    (hU : IsOpen U) (hyStarU : yStar '' Icc 0 T ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hHat_cont : ContinuousAt ΦHatT ρStar) (hHat_det : (ΦHatT ρStar).det ≠ 0)
    (hr : spectralRadius ℂ
      ((1 - (ΦHatT ρStar)⁻¹ * variationalMatrix α T f ρStar T).map Complex.ofRealHom) < 1) :
    IsCaputoTVPSolution α T f η yStar ∧
      IsWellPosedTVPRoot
        (fun ξ ↦ ivpFlow α T f ξ T) (fun ξ ↦ variationalMatrix α T f ξ T) η ρStar ∧
      (∀ᶠ ξ in 𝓝 ρStar, (ΦHatT ξ).det ≠ 0) ∧
      ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
        ∀ ρ₀ : EuclideanSpace ℝ (Fin m), ‖ρ₀ - ρStar‖ ≤ δ →
          IsCaputoIVPSolution α T f ρ₀ (ivpFlow α T f ρ₀) ∧
          (∀ ℓ : ℕ, ‖simplifiedShootingNewtonSeq
            (fun ξ ↦ ivpFlow α T f ξ T) ΦHatT η ρ₀ ℓ - ρStar‖ ≤
              C * γ ^ ℓ * ‖ρ₀ - ρStar‖) ∧
          Tendsto (simplifiedShootingNewtonSeq
            (fun ξ ↦ ivpFlow α T f ξ T) ΦHatT η ρ₀) atTop (𝓝 ρStar) := by
  obtain ⟨htvp, hyT, V, hV_open, hρStarV, hV_all⟩ :=
    exists_nhds_ivpFlow_terminal_fderiv hα0 hα1 hT hyStar hyStarT hU hyStarU hf
  obtain ⟨hwp, hev_det, δ₁, hδ₁, C, hC, γ, hγ, hconv⟩ :=
    simplifiedShootingNewtonSeq_converges_of_perron
      (yT := fun ξ ↦ ivpFlow α T f ξ T) (ΦT := fun ξ ↦ variationalMatrix α T f ξ T)
      hyT (hV_all ρStar hρStarV).2 hHat_cont hHat_det hr
  obtain ⟨r₀, hr₀, hball⟩ := exists_radius_of_isOpen_mem hV_open hρStarV
  exact ⟨htvp, hwp, hev_det, min δ₁ r₀, lt_min hδ₁ hr₀, C, hC, γ, hγ, fun ρ₀ hρ₀ ↦
    ⟨(hV_all ρ₀ (hball ρ₀ (hρ₀.trans (min_le_right _ _)))).1,
      hconv ρ₀ (hρ₀.trans (min_le_left _ _))⟩⟩

/-- End-to-end nodal trajectory error estimate $\|y(t_n, \rho^*) - y(t_n, \rho_\ell)\| \le
2\,\mathrm{tol}\cdot M_n$ at mesh node $t_n = \mathrm{gradedNode}\,h_1\,r\,n \in [0, T]$ when the
shooting iterate $\rho_\ell$ satisfies `MeetsStoppingCriterion ρ tol ℓ`,
$\|\rho_{\ell+1} - \rho^*\| \le \mathrm{tol}$, and each initial state along the segment
$\mathrm{convexHull}\,\mathbb{R}\,\{\rho_\ell, \rho^*\}$ admits a Volterra trajectory inside $U$
with variational norm at $t_n$ bounded by $M_n$. -/
theorem stopping_nodal_error_bound_ivpFlow {m ℓ n : ℕ} {α T h₁ r tol Mn : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ : ℕ → EuclideanSpace ℝ (Fin m)} {ρStar : EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (htn : gradedNode h₁ r n ∈ Icc 0 T)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hstop : MeetsStoppingCriterion ρ tol ℓ) (hrem : ‖ρ (ℓ + 1) - ρStar‖ ≤ tol)
    (hsol : ∀ ξ ∈ convexHull ℝ {ρ ℓ, ρStar},
      ∃ y, IsVolterraIVPSolution α T f ξ y ∧ y '' Icc 0 T ⊆ U)
    (hbound : ∀ ξ ∈ convexHull ℝ {ρ ℓ, ρStar},
      ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
        (variationalMatrix α T f ξ (gradedNode h₁ r n))‖ ≤ Mn) :
    IsCaputoIVPSolution α T f ρStar (ivpFlow α T f ρStar) ∧
      IsCaputoIVPSolution α T f (ρ ℓ) (ivpFlow α T f (ρ ℓ)) ∧
      ‖ivpFlow α T f ρStar (gradedNode h₁ r n) -
        ivpFlow α T f (ρ ℓ) (gradedNode h₁ r n)‖ ≤ 2 * tol * Mn := by
  have hcap_at : ∀ ξ ∈ convexHull ℝ {ρ ℓ, ρStar},
      IsCaputoIVPSolution α T f ξ (ivpFlow α T f ξ) ∧
      HasFDerivAt (fun ζ ↦ ivpFlow α T f ζ (gradedNode h₁ r n))
        (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
          (variationalMatrix α T f ξ (gradedNode h₁ r n))) ξ := fun ξ hξ ↦ by
    obtain ⟨y, hy, hyU⟩ := hsol ξ hξ
    obtain ⟨V, _, hξV, -, -, -, -, hV_all⟩ :=
      exists_nhds_volterraFlow_and_hasFDerivAt (n := 1) hα0 hα1 hT le_rfl hy hU hyU hf
    obtain ⟨himg_ξ, hvolt_ξ, -, hfderiv_ξ⟩ := hV_all ξ hξV
    obtain ⟨_, _, _, hcap_ξ⟩ :=
      isCaputoIVPSolution_of_isVolterraIVPSolution_contDiffOn hα0 hα1 hT.le hvolt_ξ hU himg_ξ hf
    exact ⟨hcap_ξ, hfderiv_ξ (gradedNode h₁ r n) htn⟩
  exact ⟨(hcap_at ρStar (subset_convexHull ℝ _ (by simp))).1,
    (hcap_at (ρ ℓ) (subset_convexHull ℝ _ (by simp))).1,
    stopping_nodal_error_bound
      (yNode := fun ζ ↦ ivpFlow α T f ζ (gradedNode h₁ r n))
      (ΦNode := fun ζ ↦ variationalMatrix α T f ζ (gradedNode h₁ r n))
      hstop hrem (fun ξ hξ ↦ (hcap_at ξ hξ).2) hbound⟩

/-! ### Semilinear Simplified Shooting-Newton via Exact and Truncated Mittag-Leffler -/

/-- If a real matrix $J \in \mathbb{R}^{m \times m}$ has Euclidean operator norm strictly less
than $1$, then its complexification has spectral radius strictly less than $1$. -/
theorem spectralRadius_lt_one_of_norm_toEuclideanCLM_lt_one {m : ℕ}
    {J : Matrix (Fin m) (Fin m) ℝ}
    (hJ : ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) J‖ < 1) :
    spectralRadius ℂ (J.map Complex.ofRealHom) < 1 := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let γ₀ : ℝ := max (1 / 2) ‖e J‖
  have hγ₀_mem : γ₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) hJ⟩
  have hSchur : J.IsSchurStable := by
    refine Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mpr ⟨1, zero_lt_one, γ₀, hγ₀_mem, ?_⟩
    intro k v
    let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
    have heq : WithLp.toLp 2 ((J ^ k).mulVec v) = (e J ^ k) u := by
      rw [← map_pow]
      exact WithLp.ofLp_injective 2 (Matrix.ofLp_toEuclideanCLM (J ^ k) u).symm
    rw [heq, one_mul]
    exact (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul_of_nonneg_right (norm_pow_clm_le (e J) k) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) k) (norm_nonneg _))
  cases m with
  | zero =>
    let JC : Matrix (Fin 0) (Fin 0) ℂ := J.map Complex.ofRealHom
    have hspec_empty : spectrum ℂ JC = ∅ := by
      ext μ
      simp only [Set.mem_empty_iff_false, iff_false, spectrum.mem_iff, not_not]
      exact isUnit_of_subsingleton _
    change (⨆ μ ∈ quasispectrum ℂ JC, (‖μ‖₊ : ENNReal)) < 1
    rw [quasispectrum_eq_spectrum_union_zero ℂ JC, hspec_empty, empty_union]
    simp
  | succ _ =>
    exact Matrix.isSchurStable_iff_spectralRadius_lt_one.mp hSchur

/-- Local exponential convergence of the simplified shooting-Newton iteration on semilinear
fractional terminal value problems $y^{(\alpha)} = L y + g(y)$ using the exact matrix
Mittag-Leffler linear propagator $\hat{\Phi}(T) = E_\alpha(T^\alpha L)$. -/
theorem semilinear_simplifiedShootingNewton_converges {m : ℕ} {α T : ℝ}
    {L : Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {η ρStar : EuclideanSpace ℝ (Fin m)} {yStar : ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hyStar : IsVolterraIVPSolution α T (semilinearField L g) ρStar yStar) (hyStarT : yStar T = η)
    (hU : IsOpen U) (hyStarU : yStar '' Icc 0 T ⊆ U) (hg : ContDiffOn ℝ 1 g U)
    (hML_det : (matrixMittagLefflerOne α (T ^ α • L)).det ≠ 0)
    (hr : spectralRadius ℂ
      ((1 - (matrixMittagLefflerOne α (T ^ α • L))⁻¹ *
        variationalMatrix α T (semilinearField L g) ρStar T).map Complex.ofRealHom) < 1) :
    IsCaputoTVPSolution α T (semilinearField L g) η yStar ∧
      IsWellPosedTVPRoot
        (fun ξ ↦ ivpFlow α T (semilinearField L g) ξ T)
        (fun ξ ↦ variationalMatrix α T (semilinearField L g) ξ T) η ρStar ∧
      ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
        ∀ ρ₀ : EuclideanSpace ℝ (Fin m), ‖ρ₀ - ρStar‖ ≤ δ →
          IsCaputoIVPSolution α T (semilinearField L g) ρ₀
            (ivpFlow α T (semilinearField L g) ρ₀) ∧
          (∀ ℓ : ℕ, ‖simplifiedShootingNewtonSeq
            (fun ξ ↦ ivpFlow α T (semilinearField L g) ξ T)
            (fun _ ↦ matrixMittagLefflerOne α (T ^ α • L)) η ρ₀ ℓ - ρStar‖ ≤
              C * γ ^ ℓ * ‖ρ₀ - ρStar‖) ∧
          Tendsto (simplifiedShootingNewtonSeq
            (fun ξ ↦ ivpFlow α T (semilinearField L g) ξ T)
            (fun _ ↦ matrixMittagLefflerOne α (T ^ α • L)) η ρ₀) atTop (𝓝 ρStar) := by
  obtain ⟨htvp, hwp, -, hexp⟩ := simplifiedShootingNewtonSeq_ivpFlow_converges
    hα0 hα1 hT hyStar hyStarT hU hyStarU (contDiffOn_semilinearField L hg)
    continuousAt_const hML_det hr
  exact ⟨htvp, hwp, hexp⟩

/-- End-to-end convergence of the simplified shooting-Newton iteration on semilinear fractional
terminal value problems $y^{(\alpha)} = L y + g(y)$ using the truncated matrix Mittag-Leffler
partial sum $\hat{\Phi}(T) = \sum_{j=0}^J \frac{(T^\alpha L)^j}{\Gamma(\alpha j + 1)}$ selected by
the stopping criterion $\frac{\|(T^\alpha L)^J\|}{\Gamma(\alpha J + 1)} \le \varepsilon$: deduces
quantitative truncation accuracy, nonsingularity of the truncated partial sum, spectral-radius
contraction strictly below $1$, and local exponential convergence to $\rho^*$. -/
theorem semilinear_truncated_simplifiedShootingNewton_converges {m J : ℕ} {α T ε : ℝ}
    {L : Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {η ρStar : EuclideanSpace ℝ (Fin m)} {yStar : ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hyStar : IsVolterraIVPSolution α T (semilinearField L g) ρStar yStar) (hyStarT : yStar T = η)
    (hU : IsOpen U) (hyStarU : yStar '' Icc 0 T ⊆ U) (hg : ContDiffOn ℝ 1 g U)
    (hML_det : (matrixMittagLefflerOne α (T ^ α • L)).det ≠ 0)
    (hε : ‖(Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (T ^ α • L)) ^ J‖ /
      Real.Gamma (α * (J : ℝ) + 1) ≤ ε)
    (hpert : ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
        (matrixMittagLefflerOne α (T ^ α • L))⁻¹‖ *
      (‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
        (matrixMittagLefflerOne α (T ^ α • L) -
          variationalMatrix α T (semilinearField L g) ρStar T)‖ +
        2 * (ε * (Real.mittagLefflerOne α
          ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (T ^ α • L)‖ - 1))) < 1) :
    let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
    let M := T ^ α • L
    let ΦJ := matrixMittagLefflerPartial α M J
    let ΦStar := variationalMatrix α T (semilinearField L g) ρStar T
    ‖e (matrixMittagLefflerOne α M - ΦJ)‖ ≤ ε * (Real.mittagLefflerOne α ‖e M‖ - 1) ∧
      ΦJ.det ≠ 0 ∧
      spectralRadius ℂ ((1 - ΦJ⁻¹ * ΦStar).map Complex.ofRealHom) < 1 ∧
      IsCaputoTVPSolution α T (semilinearField L g) η yStar ∧
      IsWellPosedTVPRoot
        (fun ξ ↦ ivpFlow α T (semilinearField L g) ξ T)
        (fun ξ ↦ variationalMatrix α T (semilinearField L g) ξ T) η ρStar ∧
      ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
        ∀ ρ₀ : EuclideanSpace ℝ (Fin m), ‖ρ₀ - ρStar‖ ≤ δ →
          IsCaputoIVPSolution α T (semilinearField L g) ρ₀
            (ivpFlow α T (semilinearField L g) ρ₀) ∧
          (∀ ℓ : ℕ, ‖simplifiedShootingNewtonSeq
            (fun ξ ↦ ivpFlow α T (semilinearField L g) ξ T)
            (fun _ ↦ ΦJ) η ρ₀ ℓ - ρStar‖ ≤ C * γ ^ ℓ * ‖ρ₀ - ρStar‖) ∧
          Tendsto (simplifiedShootingNewtonSeq
            (fun ξ ↦ ivpFlow α T (semilinearField L g) ξ T)
            (fun _ ↦ ΦJ) η ρ₀) atTop (𝓝 ρStar) := by
  dsimp only
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let M : Matrix (Fin m) (Fin m) ℝ := T ^ α • L
  let A₀ : Matrix (Fin m) (Fin m) ℝ := matrixMittagLefflerOne α M
  let ΦJ : Matrix (Fin m) (Fin m) ℝ := matrixMittagLefflerPartial α M J
  let ΦStar : Matrix (Fin m) (Fin m) ℝ := variationalMatrix α T (semilinearField L g) ρStar T
  let τ : ℝ := ε * (Real.mittagLefflerOne α ‖e M‖ - 1)
  have htrunc : ‖e (A₀ - ΦJ)‖ ≤ τ :=
    norm_matrixMittagLefflerOne_sub_partial_le_of_pow_bound hα0 M J hε
  have hτ_nn : 0 ≤ τ := (norm_nonneg _).trans htrunc
  have hA₀_unit : IsUnit A₀.det := isUnit_iff_ne_zero.mpr hML_det
  let R : Matrix (Fin m) (Fin m) ℝ := A₀⁻¹ * (A₀ - ΦJ)
  have hA₀_mul_one_sub : A₀ * (1 - R) = ΦJ := by
    dsimp only [R]
    rw [mul_sub, mul_one, ← mul_assoc, Matrix.mul_nonsing_inv _ hA₀_unit, one_mul, sub_sub_cancel]
  have hinv_tau_lt : ‖e A₀⁻¹‖ * τ < 1 :=
    (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (e (A₀ - ΦStar))])
      (norm_nonneg _)).trans_lt hpert
  have heR_lt : ‖e R‖ < 1 := by
    dsimp only [R]
    rw [map_mul]
    exact ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left htrunc (norm_nonneg _))).trans_lt hinv_tau_lt
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one heR_lt
  let Q := ↑u⁻¹ * e A₀⁻¹
  have hu_mul_inv : (1 - e R) * ↑u⁻¹ = 1 := hu ▸ u.mul_inv
  have hinv_mul_u : ↑u⁻¹ * (1 - e R) = 1 := hu ▸ u.inv_mul
  have hQ_fp : Q = e A₀⁻¹ + Q * (e (A₀ - ΦJ) * e A₀⁻¹) := by
    refine eq_add_of_sub_eq ?_
    calc Q - Q * (e (A₀ - ΦJ) * e A₀⁻¹)
        = (↑u⁻¹ * (1 - e R)) * e A₀⁻¹ := by dsimp only [Q, R]; rw [map_mul]; noncomm_ring
      _ = e A₀⁻¹ := by rw [hinv_mul_u, one_mul]
  have hQ_bound : (1 - ‖e A₀⁻¹‖ * τ) * ‖Q‖ ≤ ‖e A₀⁻¹‖ := by
    have hprod_le : ‖e (A₀ - ΦJ) * e A₀⁻¹‖ ≤ ‖e A₀⁻¹‖ * τ :=
      (norm_mul_le _ _).trans
        ((mul_comm ‖e (A₀ - ΦJ)‖ ‖e A₀⁻¹‖) ▸ mul_le_mul_of_nonneg_left htrunc (norm_nonneg _))
    have hnormQ : ‖Q‖ ≤ ‖e A₀⁻¹‖ + ‖Q‖ * (‖e A₀⁻¹‖ * τ) :=
      (congr_arg norm hQ_fp).le.trans <| (norm_add_le _ _).trans <|
        add_le_add le_rfl ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)))
    nlinarith
  have heΦJ_mul_Q : e ΦJ * Q = 1 := by
    rw [← hA₀_mul_one_sub, map_mul, map_sub, map_one]
    calc (e A₀ * (1 - e R)) * (↑u⁻¹ * e A₀⁻¹)
        = e A₀ * ((1 - e R) * ↑u⁻¹) * e A₀⁻¹ := by noncomm_ring
      _ = 1 := by rw [hu_mul_inv, mul_one, ← map_mul, Matrix.mul_nonsing_inv _ hA₀_unit, map_one]
  have hQ_mul_eΦJ : Q * e ΦJ = 1 := by
    rw [← hA₀_mul_one_sub, map_mul, map_sub, map_one]
    calc (↑u⁻¹ * e A₀⁻¹) * (e A₀ * (1 - e R))
        = ↑u⁻¹ * (e A₀⁻¹ * e A₀) * (1 - e R) := by noncomm_ring
      _ = 1 := by
          rw [← map_mul, Matrix.nonsing_inv_mul _ hA₀_unit, map_one, mul_one, hinv_mul_u]
  let K : Matrix (Fin m) (Fin m) ℝ := e.symm Q
  have hΦJ_K : ΦJ * K = 1 := EquivLike.injective e <| by
    change e (ΦJ * K) = e 1
    rw [map_mul, StarAlgEquiv.apply_symm_apply, heΦJ_mul_Q, map_one]
  have hK_ΦJ : K * ΦJ = 1 := EquivLike.injective e <| by
    change e (K * ΦJ) = e 1
    rw [map_mul, StarAlgEquiv.apply_symm_apply, hQ_mul_eΦJ, map_one]
  have hΦJ_det : ΦJ.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det ΦJ).mp ⟨⟨ΦJ, K, hΦJ_K, hK_ΦJ⟩, rfl⟩)
  have heΦJ_inv : e ΦJ⁻¹ = Q := by
    rw [Matrix.inv_eq_right_inv hΦJ_K]
    exact StarAlgEquiv.apply_symm_apply e Q
  have hiter_id : 1 - ΦJ⁻¹ * ΦStar = ΦJ⁻¹ * ((A₀ - ΦStar) - (A₀ - ΦJ)) := by
    rw [← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΦJ_det), ← mul_sub]
    congr 1; abel
  have hnorm_iter_lt : ‖e (1 - ΦJ⁻¹ * ΦStar)‖ < 1 := by
    have hpos : 0 < 1 - ‖e A₀⁻¹‖ * τ := sub_pos.mpr hinv_tau_lt
    have hsub_le : ‖e ((A₀ - ΦStar) - (A₀ - ΦJ))‖ ≤ ‖e (A₀ - ΦStar)‖ + τ := by
      rw [map_sub]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl htrunc)
    have hle1 : ‖e (1 - ΦJ⁻¹ * ΦStar)‖ ≤ ‖Q‖ * (‖e (A₀ - ΦStar)‖ + τ) := by
      rw [hiter_id, map_mul, heΦJ_inv]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hsub_le (norm_nonneg _))
    have hmul_lt : (1 - ‖e A₀⁻¹‖ * τ) * ‖e (1 - ΦJ⁻¹ * ΦStar)‖ < 1 - ‖e A₀⁻¹‖ * τ :=
      calc (1 - ‖e A₀⁻¹‖ * τ) * ‖e (1 - ΦJ⁻¹ * ΦStar)‖
          ≤ ((1 - ‖e A₀⁻¹‖ * τ) * ‖Q‖) * (‖e (A₀ - ΦStar)‖ + τ) := by
            simpa [mul_assoc] using mul_le_mul_of_nonneg_left hle1 hpos.le
        _ ≤ ‖e A₀⁻¹‖ * (‖e (A₀ - ΦStar)‖ + τ) :=
            mul_le_mul_of_nonneg_right hQ_bound (add_nonneg (norm_nonneg _) hτ_nn)
        _ < 1 - ‖e A₀⁻¹‖ * τ := by linarith [hpert]
    exact (mul_lt_iff_lt_one_right hpos).mp hmul_lt
  have hr_J : spectralRadius ℂ ((1 - ΦJ⁻¹ * ΦStar).map Complex.ofRealHom) < 1 :=
    spectralRadius_lt_one_of_norm_toEuclideanCLM_lt_one hnorm_iter_lt
  obtain ⟨htvp, hwp, -, hexp⟩ := simplifiedShootingNewtonSeq_ivpFlow_converges
    hα0 hα1 hT hyStar hyStarT hU hyStarU (contDiffOn_semilinearField L hg)
    continuousAt_const hΦJ_det hr_J
  exact ⟨htrunc, hΦJ_det, hr_J, htvp, hwp, hexp⟩

end Papers.arxiv_2312_08516
