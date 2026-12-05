module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Ricketson, Luis Chacón,
   "Asymptotic-preserving gyrokinetic implicit particle-orbit integrator for arbitrary
   electromagnetic fields", arXiv:2312.00730 (v1), https://arxiv.org/abs/2312.00730v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00730.Defs
public import Mathlib.Geometry.Euclidean.Circumcenter

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Pure Gyration Orbit Geometry, Lemma 1, Corollary 1, and Alternating Steps

Exact algebraic and Euclidean geometry of Crank–Nicolson pure gyration sequences with arbitrary
time-steps $\Delta t_n$, formalizing Section 3.3, Figure 1, Figure 8, Appendix A (Lemma 1), and
Appendix B (Corollary 1) of Ricketson and Chacón (`arXiv:2312.00730v1`).

## Main declarations

- `IsPureGyrationSeq`, `isPureGyrationSeq_def`, `pureGyrationStep_inner_u_B`,
  `pureGyrationStep_halfStep_eq_rodriguesRotate`, `pureGyrationStep_u_succ_eq_rodriguesRotate`:
  single-step and sequence-level Crank–Nicolson pure gyration.
- `pureGyration_inner_u_axis`, `pureGyration_norm_u`, `pureGyration_u_succ_eq_rodriguesRotate`,
  `pureGyration_halfStep_eq`, `pureGyration_norm_halfStep_eq`, `pureGyration_disp_norm_eq`,
  `pureGyration_twoStep_chord_eq`: Eq. (62)–(68) identities.
- `pureGyration_gyrocenter_invariant`, `lemma1_pureGyration_mem_circle`,
  `pureGyration_three_affineIndependent`, `lemma1_circumsphere_eq`: Lemma 1 geometry.
- `pureGyration_inscribed_angle`, `twoCircles_dichotomy`: Figure 1 and Figure 8 geometry.
- `corollary1_exact_gyrocenter`, `corollary1_small_dt_limit`, `corollary1_large_dt_limit`,
  `corollary1_large_dt_diameter`: Corollary 1 gyrocenter recovery and limits.
- `altSmallStepAngle_half_sum`, `altSmallDtParam_altSmallStepAngle_eq`,
  `cos_cnRotAngle_altSmallDtParam`, `altSmallDtParam_large_limit`: Eq. (34)–(36) formulas.

## Source correspondence & errata

`paperdraftFLR.tex` (`arXiv:2312.00730v1`): Section 3.3, Fig. 1
(`Figures/inscribedAngle.png`), Lemma 1, Corollary 1, Eq. (34)–(38), (60)–(71), Fig. 8
(`Figures/TwoCircles.png`), Appendices A–B. Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2312_00730

open InnerProductGeometry Filter NumericalAnalysis
open scoped RealInnerProductSpace

/-! ### Pure Gyration Sequences & Step-wise Rotation Identities -/

/-- Sequence of Crank–Nicolson pure gyration steps with constant
magnetic field `B`, charge `q`, mass `m`, and arbitrary time-step sequence `dt : ℕ → ℝ`. -/
def IsPureGyrationSeq (q m : ℝ) (B : E3) (dt : ℕ → ℝ) (x u : ℕ → E3) : Prop :=
  ∀ n : ℕ, IsPureGyrationStep q m (dt n) B (x n) (x (n + 1)) (u n) (u (n + 1))

/-- Definitional unfolding of `IsPureGyrationSeq`. -/
lemma isPureGyrationSeq_def (q m : ℝ) (B : E3) (dt : ℕ → ℝ) (x u : ℕ → E3) :
    IsPureGyrationSeq q m B dt x u ↔
      ∀ n : ℕ, IsPureGyrationStep q m (dt n) B (x n) (x (n + 1)) (u n) (u (n + 1)) := by rfl

private lemma step_u_sub_u {q m dt : ℝ} {B x₀ x₁ u₀ u₁ : E3}
    (hstep : IsPureGyrationStep q m dt B x₀ x₁ u₀ u₁) :
    u₁ - u₀ = ((q / m) * ‖B‖ * dt) • cross3 (halfStepVec u₀ u₁) (unitDir B) := by
  rcases (isPureGyrationStep_def q m dt B x₀ x₁ u₀ u₁).mp hstep with ⟨_, hu⟩
  nth_rw 1 [hu]; rw [add_sub_cancel_left]; nth_rw 1 [← norm_smul_unitDir B]
  rw [cross3_smul_right, smul_smul]; ring_nf

/-- Single-step orthogonality preservation: if `⟪u₀, B⟫ = 0`, then `⟪u₁, B⟫ = 0`. -/
theorem pureGyrationStep_inner_u_B {q m dt : ℝ} {B x₀ x₁ u₀ u₁ : E3}
    (hstep : IsPureGyrationStep q m dt B x₀ x₁ u₀ u₁) (hu₀ : ⟪u₀, B⟫ = 0) : ⟪u₁, B⟫ = 0 := by
  rcases (isPureGyrationStep_def q m dt B x₀ x₁ u₀ u₁).mp hstep with ⟨_, hu⟩
  rw [hu, inner_add_left, real_inner_smul_left, inner_cross3_right_self, mul_zero, hu₀, add_zero]

private lemma step_inner_u_B {q m dt : ℝ} {B x₀ x₁ u₀ u₁ : E3}
    (hstep : IsPureGyrationStep q m dt B x₀ x₁ u₀ u₁) (hu₀ : ⟪u₀, B⟫ = 0) : ⟪u₁, B⟫ = 0 :=
  pureGyrationStep_inner_u_B hstep hu₀

private lemma step_norm_u {q m dt : ℝ} {B x₀ x₁ u₀ u₁ : E3}
    (hstep : IsPureGyrationStep q m dt B x₀ x₁ u₀ u₁) : ‖u₁‖ = ‖u₀‖ := by
  rcases (isPureGyrationStep_def q m dt B x₀ x₁ u₀ u₁).mp hstep with ⟨_, hu⟩
  have hmid : (1 / 2 : ℝ) * (‖u₁‖ ^ 2 - ‖u₀‖ ^ 2) = ⟪u₁ - u₀, halfStepVec u₀ u₁⟫ := by
    rw [halfStepVec_eq_thetaWeight]; simpa using (inner_sub_thetaWeight (H := E3) 0 u₀ u₁).symm
  have hzero : ⟪u₁ - u₀, halfStepVec u₀ u₁⟫ = 0 := by
    nth_rw 1 [hu]
    rw [add_sub_cancel_left, real_inner_smul_left, inner_cross3_left_self, mul_zero]
  rw [hzero] at hmid; exact (sq_eq_sq₀ (norm_nonneg u₁) (norm_nonneg u₀)).mp (by linarith)

private lemma step_halfStep_eq {q m dt : ℝ} {B x₀ x₁ u₀ u₁ : E3}
    (hstep : IsPureGyrationStep q m dt B x₀ x₁ u₀ u₁) (hB : B ≠ 0) (hu₀ : ⟪u₀, B⟫ = 0) :
    let Ωc := (q / m) * ‖B‖
    halfStepVec u₀ u₁ = (1 / (1 + (Ωc * dt) ^ 2 / 4)) •
      (u₀ + ((Ωc * dt) / 2) • cross3 u₀ (unitDir B)) :=
  halfStepVec_cn_eq (norm_unitDir hB)
    (by rw [unitDir_def, real_inner_smul_right, hu₀, mul_zero]) _ (step_u_sub_u hstep)

private lemma step_norm_halfStep_eq {q m dt : ℝ} {B x₀ x₁ u₀ u₁ : E3}
    (hstep : IsPureGyrationStep q m dt B x₀ x₁ u₀ u₁) (hB : B ≠ 0) (hu₀ : ⟪u₀, B⟫ = 0) :
    let Ωc := (q / m) * ‖B‖
    ‖halfStepVec u₀ u₁‖ = ‖u₀‖ / Real.sqrt (1 + (Ωc * dt) ^ 2 / 4) :=
  norm_halfStepVec_cn_eq (norm_unitDir hB)
    (by rw [unitDir_def, real_inner_smul_right, hu₀, mul_zero]) _ (step_u_sub_u hstep)

private lemma cnRotAngle_half (α : ℝ) : cnRotAngle α / 2 = Real.arctan (α / 2) := by
  rw [cnRotAngle_def, mul_div_cancel_left₀ _ two_ne_zero]

/-- Single-step half-step gyration velocity as a scaled Rodrigues rotation by `θ/2`. -/
theorem pureGyrationStep_halfStep_eq_rodriguesRotate {q m dt : ℝ} {B x₀ x₁ u₀ u₁ : E3}
    (hstep : IsPureGyrationStep q m dt B x₀ x₁ u₀ u₁) (hB : B ≠ 0) (hu₀ : ⟪u₀, B⟫ = 0) :
    let Ωc := (q / m) * ‖B‖
    halfStepVec u₀ u₁ = (1 / Real.sqrt (1 + (Ωc * dt) ^ 2 / 4)) •
      rodriguesRotate (unitDir B) (cnRotAngle (Ωc * dt) / 2) u₀ := by
  intro Ωc; set α := Ωc * dt; set rt := Real.sqrt (1 + α ^ 2 / 4)
  have hu₀b : ⟪u₀, unitDir B⟫ = 0 := by rw [unitDir_def, real_inner_smul_right, hu₀, mul_zero]
  have h1 : 1 + (α / 2) ^ 2 = 1 + α ^ 2 / 4 := by ring
  have hsq : rt * rt = 1 + α ^ 2 / 4 := Real.mul_self_sqrt (by positivity)
  have hrt : rt ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hcos : Real.cos (cnRotAngle α / 2) = 1 / rt := by rw [cnRotAngle_half, Real.cos_arctan, h1]
  have hsin : Real.sin (cnRotAngle α / 2) = (α / 2) / rt := by
    rw [cnRotAngle_half, Real.sin_arctan, h1]
  have ha : 1 / (1 + α ^ 2 / 4) = 1 / rt * (1 / rt) := by rw [← hsq]; field_simp [hrt]
  rw [step_halfStep_eq hstep hB hu₀, rodriguesRotate_of_inner_eq_zero hu₀b, hcos, hsin, smul_add,
    smul_add]; simp only [smul_smul]
  rw [ha, mul_assoc, show 1 / rt * (α / 2) = (α / 2) / rt by ring]

private lemma step_halfStep_eq_rodriguesRotate {q m dt : ℝ} {B x₀ x₁ u₀ u₁ : E3}
    (hstep : IsPureGyrationStep q m dt B x₀ x₁ u₀ u₁) (hB : B ≠ 0) (hu₀ : ⟪u₀, B⟫ = 0) :
    let Ωc := (q / m) * ‖B‖
    halfStepVec u₀ u₁ = (1 / Real.sqrt (1 + (Ωc * dt) ^ 2 / 4)) •
      rodriguesRotate (unitDir B) (cnRotAngle (Ωc * dt) / 2) u₀ :=
  pureGyrationStep_halfStep_eq_rodriguesRotate hstep hB hu₀

/-- Single-step Crank–Nicolson pure gyration velocity update as a Rodrigues rotation by
`cnRotAngle ((q / m) * ‖B‖ * dt)`. -/
theorem pureGyrationStep_u_succ_eq_rodriguesRotate {q m dt : ℝ} {B x₀ x₁ u₀ u₁ : E3}
    (hstep : IsPureGyrationStep q m dt B x₀ x₁ u₀ u₁) (hB : B ≠ 0) (hu₀ : ⟪u₀, B⟫ = 0) :
    u₁ = rodriguesRotate (unitDir B) (cnRotAngle ((q / m) * ‖B‖ * dt)) u₀ := by
  set α := (q / m) * ‖B‖ * dt; have hden : (1 : ℝ) + α ^ 2 / 4 ≠ 0 := by positivity
  have hu₀b : ⟪u₀, unitDir B⟫ = 0 := by rw [unitDir_def, real_inner_smul_right, hu₀, mul_zero]
  rw [← two_smul_halfStepVec_sub u₀ u₁, step_halfStep_eq hstep hB hu₀,
    rodriguesRotate_of_inner_eq_zero hu₀b, cos_cnRotAngle α, sin_cnRotAngle α,
    ← show (2 : ℝ) * (1 / (1 + α ^ 2 / 4)) - 1 = (1 - α ^ 2 / 4) / (1 + α ^ 2 / 4) by
      field_simp [hden]; ring,
    ← show (2 : ℝ) * (1 / (1 + α ^ 2 / 4)) * (α / 2) = α / (1 + α ^ 2 / 4) by field_simp [hden]]
  module

private lemma step_disp_eq_sin_rodriguesRotate {q m dt : ℝ} {B x₀ x₁ u₀ u₁ : E3}
    (hstep : IsPureGyrationStep q m dt B x₀ x₁ u₀ u₁) (hq : q ≠ 0) (hm : m ≠ 0) (hB : B ≠ 0)
    (hu₀ : ⟪u₀, B⟫ = 0) :
    let Ωc := (q / m) * ‖B‖
    x₁ - x₀ = ((2 / Ωc) * Real.sin (cnRotAngle (Ωc * dt) / 2)) •
      rodriguesRotate (unitDir B) (cnRotAngle (Ωc * dt) / 2) u₀ := by
  intro Ωc; have hΩ : Ωc ≠ 0 := mul_ne_zero (div_ne_zero hq hm) (norm_ne_zero_iff.mpr hB)
  rcases (isPureGyrationStep_def q m dt B x₀ x₁ u₀ u₁).mp hstep with ⟨hx, _⟩
  set rt := Real.sqrt (1 + (Ωc * dt) ^ 2 / 4)
  have hrt : rt ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hstep_rot : halfStepVec u₀ u₁ =
      (1 / rt) • rodriguesRotate (unitDir B) (cnRotAngle (Ωc * dt) / 2) u₀ :=
    step_halfStep_eq_rodriguesRotate hstep hB hu₀
  have hsin : Real.sin (cnRotAngle (Ωc * dt) / 2) = (Ωc * dt / 2) / rt := by
    rw [cnRotAngle_half, Real.sin_arctan, show 1 + (Ωc * dt / 2) ^ 2 = 1 + (Ωc * dt) ^ 2 / 4 by
      ring]
  rw [hx, add_sub_cancel_left, hstep_rot, smul_smul, hsin]; congr 1; field_simp [hΩ, hrt]

private lemma pureGyration_inner_u_B {q m : ℝ} {B : E3} {dt : ℕ → ℝ} {x u : ℕ → E3}
    (hseq : IsPureGyrationSeq q m B dt x u) (hu₀ : ⟪u 0, B⟫ = 0) (n : ℕ) : ⟪u n, B⟫ = 0 := by
  induction n with | zero => exact hu₀ | succ n ih => exact step_inner_u_B (hseq n) ih

/-- Every gyration velocity `u n` along a pure gyration sequence remains orthogonal to `unitDir B`
when `⟪u 0, B⟫ = 0`. -/
theorem pureGyration_inner_u_axis {q m : ℝ} {B : E3} {dt : ℕ → ℝ} {x u : ℕ → E3}
    (hseq : IsPureGyrationSeq q m B dt x u) (hu₀ : ⟪u 0, B⟫ = 0) (n : ℕ) :
    ⟪u n, unitDir B⟫ = 0 := by
  rw [unitDir_def, real_inner_smul_right, pureGyration_inner_u_B hseq hu₀ n, mul_zero]

/-- Speed conservation `‖u n‖ = ‖u 0‖` for any pure gyration sequence. -/
theorem pureGyration_norm_u {q m : ℝ} {B : E3} {dt : ℕ → ℝ} {x u : ℕ → E3}
    (hseq : IsPureGyrationSeq q m B dt x u) (n : ℕ) : ‖u n‖ = ‖u 0‖ := by
  induction n with | zero => rfl | succ n ih => rw [step_norm_u (hseq n), ih]

/-- Crank–Nicolson pure gyration velocity update as a Rodrigues rotation by
`cnRotAngle (Ωc * dt n)` about `unitDir B`. -/
theorem pureGyration_u_succ_eq_rodriguesRotate {q m : ℝ} {B : E3} {dt : ℕ → ℝ} {x u : ℕ → E3}
    (hseq : IsPureGyrationSeq q m B dt x u) (hB : B ≠ 0) (hu₀ : ⟪u 0, B⟫ = 0) (n : ℕ) :
    u (n + 1) = rodriguesRotate (unitDir B) (cnRotAngle ((q / m) * ‖B‖ * dt n)) (u n) :=
  pureGyrationStep_u_succ_eq_rodriguesRotate (hseq n) hB (pureGyration_inner_u_B hseq hu₀ n)

/-- Closed-form half-step gyration velocity (Appendix A, Eq. (62) of `arXiv:2312.00730v1`). -/
theorem pureGyration_halfStep_eq {q m : ℝ} {B : E3} {dt : ℕ → ℝ} {x u : ℕ → E3}
    (hseq : IsPureGyrationSeq q m B dt x u) (hB : B ≠ 0) (hu₀ : ⟪u 0, B⟫ = 0) (n : ℕ) :
    let Ωc := (q / m) * ‖B‖; let b := unitDir B
    halfStepVec (u n) (u (n + 1)) =
      (1 / (1 + (Ωc * dt n) ^ 2 / 4)) • (u n + ((Ωc * dt n) / 2) • cross3 (u n) b) :=
  step_halfStep_eq (hseq n) hB (pureGyration_inner_u_B hseq hu₀ n)

/-- Exact magnitude of the half-step gyration velocity (Appendix A, Eq. (63)). -/
theorem pureGyration_norm_halfStep_eq {q m : ℝ} {B : E3} {dt : ℕ → ℝ} {x u : ℕ → E3}
    (hseq : IsPureGyrationSeq q m B dt x u) (hB : B ≠ 0) (hu₀ : ⟪u 0, B⟫ = 0) (n : ℕ) :
    let Ωc := (q / m) * ‖B‖
    ‖halfStepVec (u n) (u (n + 1))‖ = ‖u 0‖ / Real.sqrt (1 + (Ωc * dt n) ^ 2 / 4) := by
  rw [step_norm_halfStep_eq (hseq n) hB (pureGyration_inner_u_B hseq hu₀ n),
    pureGyration_norm_u hseq n]

/-- Single-step displacement chord length (Appendix A, Eq. (64)–(65)). -/
theorem pureGyration_disp_norm_eq {q m : ℝ} {B : E3} {dt : ℕ → ℝ} {x u : ℕ → E3}
    (hseq : IsPureGyrationSeq q m B dt x u) (hq : q ≠ 0) (hm : m ≠ 0) (hB : B ≠ 0)
    (hu₀ : ⟪u 0, B⟫ = 0) (n : ℕ) :
    let Ωc := (q / m) * ‖B‖
    ‖x (n + 1) - x n‖ = 2 * (‖u 0‖ / |Ωc|) * |Real.sin (cnRotAngle (Ωc * dt n) / 2)| := by
  intro Ωc
  rw [step_disp_eq_sin_rodriguesRotate (hseq n) hq hm hB (pureGyration_inner_u_B hseq hu₀ n),
    norm_smul, norm_rodriguesRotate (norm_unitDir hB), pureGyration_norm_u hseq n,
    Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos two_pos]; ring

private lemma step2_rodriguesRotate {q m : ℝ} {B : E3} {dt : ℕ → ℝ} {x u : ℕ → E3}
    (hseq : IsPureGyrationSeq q m B dt x u) (hB : B ≠ 0) (hu₀ : ⟪u 0, B⟫ = 0) (n : ℕ) :
    rodriguesRotate (unitDir B) (cnRotAngle ((q / m) * ‖B‖ * dt (n + 1)) / 2) (u (n + 1)) =
      rodriguesRotate (unitDir B)
        ((cnRotAngle ((q / m) * ‖B‖ * dt n) + cnRotAngle ((q / m) * ‖B‖ * dt (n + 1))) / 2)
        (rodriguesRotate (unitDir B) (cnRotAngle ((q / m) * ‖B‖ * dt n) / 2) (u n)) := by
  have hb : ‖unitDir B‖ = 1 := norm_unitDir hB
  rw [pureGyration_u_succ_eq_rodriguesRotate hseq hB hu₀ n, rodriguesRotate_add hb,
    rodriguesRotate_add hb]; congr 1; ring

private lemma step2_disp_eq {q m : ℝ} {B : E3} {dt : ℕ → ℝ} {x u : ℕ → E3}
    (hseq : IsPureGyrationSeq q m B dt x u) (hq : q ≠ 0) (hm : m ≠ 0) (hB : B ≠ 0)
    (hu₀ : ⟪u 0, B⟫ = 0) (n : ℕ) :
    let Ωc := (q / m) * ‖B‖; let b := unitDir B
    let θ₀ := cnRotAngle (Ωc * dt n); let θ₁ := cnRotAngle (Ωc * dt (n + 1))
    let w := rodriguesRotate b (θ₀ / 2) (u n)
    x (n + 1) - x n = ((2 / Ωc) * Real.sin (θ₀ / 2)) • w ∧
      x (n + 2) - x (n + 1) =
        ((2 / Ωc) * Real.sin (θ₁ / 2)) • rodriguesRotate b ((θ₀ + θ₁) / 2) w := by
  intro Ωc b θ₀ θ₁ w
  have h1 := step_disp_eq_sin_rodriguesRotate (hseq (n + 1)) hq hm hB
    (pureGyration_inner_u_B hseq hu₀ (n + 1))
  dsimp only at h1; rw [step2_rodriguesRotate hseq hB hu₀ n] at h1
  exact ⟨step_disp_eq_sin_rodriguesRotate (hseq n) hq hm hB (pureGyration_inner_u_B hseq hu₀ n),
    h1⟩

/-- Two-step chord length via the Law of Cosines (Appendix A, Eq. (67)–(68)). -/
theorem pureGyration_twoStep_chord_eq {q m : ℝ} {B : E3} {dt : ℕ → ℝ} {x u : ℕ → E3}
    (hseq : IsPureGyrationSeq q m B dt x u) (hq : q ≠ 0) (hm : m ≠ 0) (hB : B ≠ 0)
    (hu₀ : ⟪u 0, B⟫ = 0) (n : ℕ) :
    let Ωc := (q / m) * ‖B‖
    ‖x (n + 2) - x n‖ = 2 * (‖u 0‖ / |Ωc|) *
      |Real.sin ((cnRotAngle (Ωc * dt n) + cnRotAngle (Ωc * dt (n + 1))) / 2)| := by
  intro Ωc; have hb : ‖unitDir B‖ = 1 := norm_unitDir hB
  set b := unitDir B; set θ₀ := cnRotAngle (Ωc * dt n); set θ₁ := cnRotAngle (Ωc * dt (n + 1))
  set ψ := (θ₀ + θ₁) / 2; set w := rodriguesRotate b (θ₀ / 2) (u n)
  have hwb : ⟪w, b⟫ = 0 := by
    dsimp only [w]; rw [inner_rodriguesRotate_axis hb, pureGyration_inner_u_axis hseq hu₀ n]
  obtain ⟨hd₀, hd₁⟩ := step2_disp_eq hseq hq hm hB hu₀ n
  have htrig : Real.sin (θ₀ / 2) ^ 2 + Real.sin (θ₁ / 2) ^ 2 +
      2 * Real.sin (θ₀ / 2) * Real.sin (θ₁ / 2) * Real.cos ψ = Real.sin ψ ^ 2 := by
    rw [show ψ = θ₀ / 2 + θ₁ / 2 by ring, Real.cos_add, Real.sin_add]
    linear_combination -Real.sin (θ₀ / 2) ^ 2 * Real.sin_sq_add_cos_sq (θ₁ / 2) -
      Real.sin (θ₁ / 2) ^ 2 * Real.sin_sq_add_cos_sq (θ₀ / 2)
  have hsq_vec : ‖Real.sin (θ₀ / 2) • w + Real.sin (θ₁ / 2) • rodriguesRotate b ψ w‖ ^ 2 =
      (‖u 0‖ * |Real.sin ψ|) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (rodriguesRotate b ψ w) w,
      inner_rodriguesRotate_self_of_inner_eq_zero hwb ψ]
    simp_rw [norm_rodriguesRotate hb, Real.norm_eq_abs]; dsimp only [w]
    rw [norm_rodriguesRotate hb, pureGyration_norm_u hseq n, mul_pow, mul_pow, mul_pow, sq_abs,
      sq_abs, sq_abs]
    linear_combination ‖u 0‖ ^ 2 * htrig
  rw [show x (n + 2) - x n = (2 / Ωc) • (Real.sin (θ₀ / 2) • w +
        Real.sin (θ₁ / 2) • rodriguesRotate b ψ w) by
      rw [show x (n + 2) - x n = (x (n + 1) - x n) + (x (n + 2) - x (n + 1)) by abel, hd₀, hd₁,
        smul_add, smul_smul, smul_smul],
    norm_smul, (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq_vec, Real.norm_eq_abs, abs_div,
    abs_of_pos two_pos]; ring

/-! ### Exact Gyrocenter Invariant, Lemma 1, Figure 1, and Figure 8 -/

private lemma pureGyration_halfStep_inner_axis {q m : ℝ} {B : E3} {dt : ℕ → ℝ} {x u : ℕ → E3}
    (hseq : IsPureGyrationSeq q m B dt x u) (hu₀ : ⟪u 0, B⟫ = 0) (n : ℕ) :
    ⟪halfStepVec (u n) (u (n + 1)), unitDir B⟫ = 0 := by
  rw [halfStepVec_def, real_inner_smul_left, inner_add_left, pureGyration_inner_u_axis hseq hu₀ n,
    pureGyration_inner_u_axis hseq hu₀ (n + 1), add_zero, mul_zero]

/-- Exact gyrocenter invariant for arbitrary time-steps `dt : ℕ → ℝ`. -/
theorem pureGyration_gyrocenter_invariant {q m : ℝ} {B : E3} {dt : ℕ → ℝ} {x u : ℕ → E3}
    (hseq : IsPureGyrationSeq q m B dt x u) (hq : q ≠ 0) (hm : m ≠ 0) (hB : B ≠ 0)
    (hu₀ : ⟪u 0, B⟫ = 0) (n : ℕ) :
    let Ωc := (q / m) * ‖B‖; let b := unitDir B
    gyrocenter (x n) (u n) b Ωc = gyrocenter (x 0) (u 0) b Ωc := by
  intro Ωc b; have hΩ : Ωc ≠ 0 := mul_ne_zero (div_ne_zero hq hm) (norm_ne_zero_iff.mpr hB)
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases (isPureGyrationStep_def q m (dt n) B (x n) (x (n + 1)) (u n) (u (n + 1))).mp
        (hseq n) with ⟨hx, _⟩
    have hcross : cross3 (u (n + 1) - u n) b = -Ωc • (x (n + 1) - x n) := by
      rw [step_u_sub_u (hseq n), cross3_smul_left,
        cross3_cross3_self_unit (norm_unitDir hB) (pureGyration_halfStep_inner_axis hseq hu₀ n),
        hx, add_sub_cancel_left]; module
    exact (sub_eq_zero.mp (by
      rw [show gyrocenter (x (n + 1)) (u (n + 1)) b Ωc - gyrocenter (x n) (u n) b Ωc =
          (x (n + 1) - x n) + Ωc⁻¹ • cross3 (u (n + 1) - u n) b by
            simp only [gyrocenter_def, cross3_sub_left, smul_sub]; abel,
        hcross, smul_smul, mul_neg, inv_mul_cancel₀ hΩ, neg_one_smul, add_neg_cancel])).trans ih

/-- **Lemma 1**: all particle locations `x n` under a pure gyration
sequence with arbitrary time-steps `dt` lie in the plane through `x 0` orthogonal to `b` and on
a single `EuclideanGeometry.Sphere E3` centered at `gyrocenter (x 0) (u 0) b Ωc` with radius
`‖u 0‖ / |Ωc|`. -/
theorem lemma1_pureGyration_mem_circle {q m : ℝ} {B : E3} {dt : ℕ → ℝ} {x u : ℕ → E3}
    (hseq : IsPureGyrationSeq q m B dt x u) (hq : q ≠ 0) (hm : m ≠ 0) (hB : B ≠ 0)
    (hu₀ : ⟪u 0, B⟫ = 0) :
    let Ωc := (q / m) * ‖B‖; let b := unitDir B
    let c := gyrocenter (x 0) (u 0) b Ωc; let ρ := ‖u 0‖ / |Ωc|
    (∀ n : ℕ, ⟪x n - x 0, b⟫ = 0) ∧ ∀ n : ℕ, x n ∈ EuclideanGeometry.Sphere.mk c ρ := by
  intro Ωc b c ρ; have hb : ‖b‖ = 1 := norm_unitDir hB
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      rcases (isPureGyrationStep_def q m (dt n) B (x n) (x (n + 1)) (u n) (u (n + 1))).mp
          (hseq n) with ⟨hx, _⟩
      rw [show x (n + 1) - x 0 = (x (n + 1) - x n) + (x n - x 0) by abel, inner_add_left, hx,
        add_sub_cancel_left, real_inner_smul_left, pureGyration_halfStep_inner_axis hseq hu₀ n,
        mul_zero, ih, add_zero]
  · have hcn : c = gyrocenter (x n) (u n) b Ωc :=
      (pureGyration_gyrocenter_invariant hseq hq hm hB hu₀ n).symm
    rw [EuclideanGeometry.mem_sphere, dist_eq_norm,
      show x n - c = (-Ωc⁻¹) • cross3 (u n) b by rw [hcn, gyrocenter_def]; module,
      norm_smul, norm_cross3_of_inner_eq_zero (pureGyration_inner_u_axis hseq hu₀ n), hb, mul_one,
      Real.norm_eq_abs, abs_neg, abs_inv, pureGyration_norm_u hseq n, inv_mul_eq_div]

private lemma sin_cnRotAngle_half_ne_zero {α : ℝ} (hα : α ≠ 0) :
    Real.sin (cnRotAngle α / 2) ≠ 0 := by
  rw [ne_eq, cnRotAngle_half, Real.sin_arctan_eq_zero]; exact div_ne_zero hα two_ne_zero

/-- Non-collinearity of three consecutive particle positions `{x n, x (n + 1), x (n + 2)}` when
`u 0 ≠ 0`, `q ≠ 0`, `m ≠ 0`, `B ≠ 0`, and `0 < dt n`, `0 < dt (n + 1)`. -/
theorem pureGyration_three_affineIndependent {q m : ℝ} {B : E3} {dt : ℕ → ℝ} {x u : ℕ → E3}
    (hseq : IsPureGyrationSeq q m B dt x u) (hq : q ≠ 0) (hm : m ≠ 0) (hB : B ≠ 0)
    (hu₀ : ⟪u 0, B⟫ = 0) (hune : u 0 ≠ 0) {n : ℕ} (hdt₀ : 0 < dt n) (hdt₁ : 0 < dt (n + 1)) :
    AffineIndependent ℝ ![x n, x (n + 1), x (n + 2)] := by
  set Ωc := (q / m) * ‖B‖; set b := unitDir B
  have hΩ : Ωc ≠ 0 := mul_ne_zero (div_ne_zero hq hm) (norm_ne_zero_iff.mpr hB)
  have hb : ‖b‖ = 1 := norm_unitDir hB
  set θ₀ := cnRotAngle (Ωc * dt n); set θ₁ := cnRotAngle (Ωc * dt (n + 1))
  set ψ := (θ₀ + θ₁) / 2; set w := rodriguesRotate b (θ₀ / 2) (u n)
  have hwb : ⟪w, b⟫ = 0 := by
    dsimp only [w]; rw [inner_rodriguesRotate_axis hb, pureGyration_inner_u_axis hseq hu₀ n]
  have hwne : w ≠ 0 := by
    rw [← norm_ne_zero_iff]; dsimp only [w]
    rw [norm_rodriguesRotate hb, pureGyration_norm_u hseq n, norm_ne_zero_iff]; exact hune
  have hsin₀ : Real.sin (θ₀ / 2) ≠ 0 := sin_cnRotAngle_half_ne_zero (mul_ne_zero hΩ hdt₀.ne')
  have hsin₁ : Real.sin (θ₁ / 2) ≠ 0 := sin_cnRotAngle_half_ne_zero (mul_ne_zero hΩ hdt₁.ne')
  have hψ_sin : Real.sin ψ ≠ 0 := by
    set a₀ := Ωc * dt n / 2; set a₁ := Ωc * dt (n + 1) / 2
    have h0 : θ₀ / 2 = Real.arctan a₀ := cnRotAngle_half _
    have h1 : θ₁ / 2 = Real.arctan a₁ := cnRotAngle_half _
    rw [show ψ = θ₀ / 2 + θ₁ / 2 by ring, h0, h1, Real.sin_add, Real.sin_arctan,
      Real.cos_arctan, Real.sin_arctan, Real.cos_arctan,
      show a₀ / Real.sqrt (1 + a₀ ^ 2) * (1 / Real.sqrt (1 + a₁ ^ 2)) +
          1 / Real.sqrt (1 + a₀ ^ 2) * (a₁ / Real.sqrt (1 + a₁ ^ 2)) =
        (a₀ + a₁) / (Real.sqrt (1 + a₀ ^ 2) * Real.sqrt (1 + a₁ ^ 2)) by ring]
    have ha_sum : a₀ + a₁ ≠ 0 := by
      dsimp only [a₀, a₁]
      rw [show Ωc * dt n / 2 + Ωc * dt (n + 1) / 2 = Ωc * (dt n + dt (n + 1)) / 2 by ring]
      exact div_ne_zero (mul_ne_zero hΩ (add_pos hdt₀ hdt₁).ne') two_ne_zero
    exact div_ne_zero ha_sum (mul_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
      (Real.sqrt_ne_zero'.mpr (by positivity)))
  obtain ⟨hd₀, hd₁⟩ := step2_disp_eq hseq hq hm hB hu₀ n
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![x n, x (n + 1), x (n + 2)] 0,
    Fintype.linearIndependent_iff]
  intro c hc i
  rw [show (Finset.univ : Finset {k : Fin 3 // k ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} by
      decide, Finset.sum_pair (by decide)] at hc
  have hsum' : (c ⟨1, by decide⟩ + c ⟨2, by decide⟩) • (x (n + 1) - x n) +
      c ⟨2, by decide⟩ • (x (n + 2) - x (n + 1)) = 0 := by
    rw [add_smul, add_assoc, ← smul_add,
      show (x (n + 1) - x n) + (x (n + 2) - x (n + 1)) = x (n + 2) - x n by abel]; exact hc
  have hc₂_perp : ⟪c ⟨2, by decide⟩ • (x (n + 2) - x (n + 1)), cross3 w b⟫ = 0 := by
    have h1 : ⟪(c ⟨1, by decide⟩ + c ⟨2, by decide⟩) • (x (n + 1) - x n), cross3 w b⟫ = 0 := by
      rw [hd₀, smul_smul, real_inner_smul_left, inner_self_cross3, mul_zero]
    simpa [inner_add_left, h1, inner_zero_left] using congrArg (⟪·, cross3 w b⟫) hsum'
  have hc₂ : c ⟨2, by decide⟩ = 0 := by
    rw [hd₁, smul_smul, real_inner_smul_left, rodriguesRotate_of_inner_eq_zero hwb,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_self_cross3, mul_zero,
      zero_add, real_inner_self_eq_norm_sq, norm_cross3_of_inner_eq_zero hwb, hb,
      mul_one] at hc₂_perp
    rcases mul_eq_zero.mp hc₂_perp with hm | hwz
    · exact (mul_eq_zero.mp hm).resolve_right (mul_ne_zero (div_ne_zero two_ne_zero hΩ) hsin₁)
    · exact absurd hwz (mul_ne_zero hψ_sin (pow_ne_zero 2 (norm_ne_zero_iff.mpr hwne)))
  have hc₁ : c ⟨1, by decide⟩ = 0 := by
    rw [hc₂, zero_smul, add_zero, add_zero, hd₀, smul_smul, smul_eq_zero] at hsum'
    rcases hsum' with hm | hwz
    · exact (mul_eq_zero.mp hm).resolve_right (mul_ne_zero (div_ne_zero two_ne_zero hΩ) hsin₀)
    · exact absurd hwz hwne
  rcases i with ⟨k, hk⟩; fin_cases k <;> [exact absurd rfl hk; exact hc₁; exact hc₂]

/-- Circumsphere uniqueness for any 2-simplex formed from three consecutive positions of a pure
gyration sequence (`Lemma 1`, Appendix A): its circumsphere equals
`EuclideanGeometry.Sphere.mk (gyrocenter (x 0) (u 0) b Ωc) (‖u 0‖ / |Ωc|)`. -/
theorem lemma1_circumsphere_eq {q m : ℝ} {B : E3} {dt : ℕ → ℝ} {x u : ℕ → E3}
    (hseq : IsPureGyrationSeq q m B dt x u) (hq : q ≠ 0) (hm : m ≠ 0) (hB : B ≠ 0)
    (hu₀ : ⟪u 0, B⟫ = 0) {n : ℕ} (s : Affine.Simplex ℝ E3 2)
    (hs : s.points = ![x n, x (n + 1), x (n + 2)]) :
    let Ωc := (q / m) * ‖B‖; let b := unitDir B
    s.circumsphere =
      EuclideanGeometry.Sphere.mk (gyrocenter (x 0) (u 0) b Ωc) (‖u 0‖ / |Ωc|) := by
  intro Ωc b; set c := gyrocenter (x 0) (u 0) b Ωc; set ρ := ‖u 0‖ / |Ωc|
  obtain ⟨hplane, hmem⟩ := lemma1_pureGyration_mem_circle hseq hq hm hB hu₀
  have hb_ne : b ≠ 0 := by rw [← norm_ne_zero_iff, norm_unitDir hB]; exact one_ne_zero
  have hpoint_orth : ∀ k : ℕ, ⟪x k - x n, b⟫ = 0 := fun k ↦ by
    rw [show x k - x n = (x k - x 0) - (x n - x 0) by abel, inner_sub_left]; simp [b, hplane]
  have hc_orth : ⟪c - x n, b⟫ = 0 := by
    have hcn : c = gyrocenter (x n) (u n) b Ωc :=
      (pureGyration_gyrocenter_invariant hseq hq hm hB hu₀ n).symm
    rw [hcn, gyrocenter_def, add_sub_cancel_left, real_inner_smul_left,
      inner_cross3_right_self, mul_zero]
  let f : {k : Fin 3 // k ≠ 0} → E3 := fun i ↦ s.points i -ᵥ s.points 0
  have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ s.points 0).mp s.independent
  let W : Submodule ℝ E3 := Submodule.span ℝ (Set.range f)
  have hW_le : W ≤ (ℝ ∙ b)ᗮ := Submodule.span_le.mpr fun _ ⟨⟨k, hk⟩, hx⟩ ↦ by
    rw [← hx, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
      show f ⟨k, hk⟩ = s.points k - s.points 0 from rfl, hs]
    fin_cases k <;> [exact absurd rfl hk; exact hpoint_orth (n + 1); exact hpoint_orth (n + 2)]
  have hW_eq : W = (ℝ ∙ b)ᗮ := Submodule.eq_of_le_of_finrank_eq hW_le (by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ b)
    have hcard : Fintype.card {k : Fin 3 // k ≠ 0} = 2 := by decide
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hb_ne] at hsum
    dsimp only [W]; rw [finrank_span_eq_card hlin, hcard]; omega)
  have hc_mem_W : c - s.points 0 ∈ W := by
    rw [hW_eq, Submodule.mem_orthogonal_singleton_iff_inner_left, hs]; exact hc_orth
  have hrange : Set.range f = {s.points 1 - s.points 0, s.points 2 - s.points 0} := by
    ext v; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, f, vsub_eq_sub]
    refine ⟨?_, by rintro (rfl | rfl); exacts [⟨⟨1, by decide⟩, rfl⟩, ⟨⟨2, by decide⟩, rfl⟩]⟩
    rintro ⟨⟨k, hk⟩, rfl⟩
    fin_cases k <;> [exact absurd rfl hk; exact Or.inl rfl; exact Or.inr rfl]
  dsimp only [W] at hc_mem_W; rw [hrange, Submodule.mem_span_pair] at hc_mem_W
  obtain ⟨a, d, had⟩ := hc_mem_W
  have hw : ∑ i : Fin 3, ![1 - a - d, a, d] i = 1 := by simp [Fin.sum_univ_three]; ring
  have hc_eq : c = Finset.univ.affineCombination ℝ s.points ![1 - a - d, a, d] := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
    exact (by rw [show c = s.points 0 + (c - s.points 0) by abel, ← had]; module :
      c = (1 - a - d) • s.points 0 + a • s.points 1 + d • s.points 2)
  have hc_span := hc_eq ▸ affineCombination_mem_affineSpan hw s.points
  have hdist : ∀ i : Fin 3, dist (s.points i) c = ρ := fun i ↦ by
    have hsub : ∀ k, dist (x k) c = ρ := fun k ↦ EuclideanGeometry.mem_sphere.mp (hmem k)
    fin_cases i <;> rw [hs]; exacts [hsub n, hsub (n + 1), hsub (n + 2)]
  exact EuclideanGeometry.Sphere.ext (s.eq_circumcenter_of_dist_eq hc_span hdist).symm
    (s.eq_circumradius_of_dist_eq hc_span hdist).symm

/-- **Figure 1 (`Figures/inscribedAngle.png`)**: along a pure gyration sequence with `0 ≤ dt n`
and `0 ≤ dt (n + 1)`, the inscribed angle along `x n → x (n + 1) → x (n + 2)` is `π - ψ` where
`ψ = (θ_n + θ_{n+1}) / 2`, while the central angle between `x n` and `x (n + 2)` at the
gyrocenter `c` satisfies `⟪x (n + 2) - c, x n - c⟫ = ρ^2 * cos(2 * (π - ψ))`. -/
theorem pureGyration_inscribed_angle {q m : ℝ} {B : E3} {dt : ℕ → ℝ} {x u : ℕ → E3}
    (hseq : IsPureGyrationSeq q m B dt x u) (hq : q ≠ 0) (hm : m ≠ 0) (hB : B ≠ 0)
    (hu₀ : ⟪u 0, B⟫ = 0) {n : ℕ} (hdt₀ : 0 ≤ dt n) (hdt₁ : 0 ≤ dt (n + 1)) :
    let Ωc := (q / m) * ‖B‖; let b := unitDir B
    let c := gyrocenter (x 0) (u 0) b Ωc; let ρ := ‖u 0‖ / |Ωc|
    let ψ := (cnRotAngle (Ωc * dt n) + cnRotAngle (Ωc * dt (n + 1))) / 2
    ⟪x n - x (n + 1), x (n + 2) - x (n + 1)⟫ =
        ‖x (n + 1) - x n‖ * ‖x (n + 2) - x (n + 1)‖ * (-Real.cos ψ) ∧
      ⟪x (n + 2) - c, x n - c⟫ = ρ ^ 2 * Real.cos (2 * (Real.pi - ψ)) := by
  intro Ωc b c ρ ψ; have hb : ‖b‖ = 1 := norm_unitDir hB
  set w := rodriguesRotate b (cnRotAngle (Ωc * dt n) / 2) (u n)
  have hwb : ⟪w, b⟫ = 0 := by
    dsimp only [w]; rw [inner_rodriguesRotate_axis hb, pureGyration_inner_u_axis hseq hu₀ n]
  have hmid₀ : halfStepVec (u n) (u (n + 1)) = (1 / Real.sqrt (1 + (Ωc * dt n) ^ 2 / 4)) • w :=
    step_halfStep_eq_rodriguesRotate (hseq n) hB (pureGyration_inner_u_B hseq hu₀ n)
  have hmid₁ : halfStepVec (u (n + 1)) (u (n + 2)) =
      (1 / Real.sqrt (1 + (Ωc * dt (n + 1)) ^ 2 / 4)) • rodriguesRotate b ψ w := by
    have hraw := step_halfStep_eq_rodriguesRotate (hseq (n + 1)) hB
      (pureGyration_inner_u_B hseq hu₀ (n + 1))
    dsimp only at hraw; rwa [step2_rodriguesRotate hseq hB hu₀ n] at hraw
  rcases (isPureGyrationStep_def q m (dt n) B (x n) (x (n + 1)) (u n) (u (n + 1))).mp
      (hseq n) with ⟨hx₀, _⟩
  rcases (isPureGyrationStep_def q m (dt (n + 1)) B (x (n + 1)) (x (n + 2)) (u (n + 1))
      (u (n + 2))).mp (hseq (n + 1)) with ⟨hx₁, _⟩
  set c₀ := dt n / Real.sqrt (1 + (Ωc * dt n) ^ 2 / 4)
  set c₁ := dt (n + 1) / Real.sqrt (1 + (Ωc * dt (n + 1)) ^ 2 / 4)
  have hd₀ : x (n + 1) - x n = c₀ • w := by
    rw [hx₀, add_sub_cancel_left, hmid₀, smul_smul]; congr 1; dsimp only [c₀]; ring
  have hd₁ : x (n + 2) - x (n + 1) = c₁ • rodriguesRotate b ψ w := by
    rw [hx₁, add_sub_cancel_left, hmid₁, smul_smul]; congr 1; dsimp only [c₁]; ring
  refine ⟨?_, ?_⟩
  · rw [show x n - x (n + 1) = -(c₀ • w) by rw [← hd₀]; abel, hd₀, hd₁, inner_neg_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm (rodriguesRotate b ψ w) w,
      inner_rodriguesRotate_self_of_inner_eq_zero hwb ψ, norm_smul, norm_smul]
    simp_rw [norm_rodriguesRotate hb]
    rw [Real.norm_of_nonneg (div_nonneg hdt₀ (Real.sqrt_nonneg _)),
      Real.norm_of_nonneg (div_nonneg hdt₁ (Real.sqrt_nonneg _))]; ring
  · have hc_inv : ∀ k, c = gyrocenter (x k) (u k) b Ωc := fun k ↦
      (pureGyration_gyrocenter_invariant hseq hq hm hB hu₀ k).symm
    have hxn : x n - c = (-Ωc⁻¹) • cross3 (u n) b := by rw [hc_inv n, gyrocenter_def]; module
    have hu_n2 : u (n + 2) = rodriguesRotate b (2 * ψ) (u n) := by
      rw [pureGyration_u_succ_eq_rodriguesRotate hseq hB hu₀ (n + 1),
        pureGyration_u_succ_eq_rodriguesRotate hseq hB hu₀ n, rodriguesRotate_add hb]
      congr 1; dsimp only [ψ]; ring
    have hxn2 : x (n + 2) - c = rodriguesRotate b (2 * ψ) (x n - c) := by
      rw [show x (n + 2) - c = (-Ωc⁻¹) • cross3 (u (n + 2)) b by
          rw [hc_inv (n + 2), gyrocenter_def]; module,
        hu_n2, cross3_rodriguesRotate_axis hb, ← rodriguesRotate_smul_vec, ← hxn]
    have hxn_norm : ‖x n - c‖ = ρ := dist_eq_norm (x n) c ▸
      EuclideanGeometry.mem_sphere.mp ((lemma1_pureGyration_mem_circle hseq hq hm hB hu₀).2 n)
    rw [hxn2, inner_rodriguesRotate_self_of_inner_eq_zero
        (by rw [hxn, real_inner_smul_left, inner_cross3_right_self, mul_zero]) (2 * ψ),
      hxn_norm, show 2 * (Real.pi - ψ) = 2 * Real.pi - 2 * ψ by ring, Real.cos_two_pi_sub,
      mul_comm]

/-- **Figure 8 (`Figures/TwoCircles.png`)**: given a unit axis `b`, distinct points `p₁ p₂` in
`b⊥` with `0 < dist p₁ p₂` and `dist p₁ p₂ < 2 * ρ`, any center `c` in the same plane `b⊥`
equidistant at radius `ρ` from `p₁` and `p₂` is one of the two explicit centers
`midpoint ℝ p₁ p₂ ± s • cross3 (unitDir (p₂ - p₁)) b`. -/
theorem twoCircles_dichotomy {b p₁ p₂ c : E3} {ρ : ℝ} (hb : ‖b‖ = 1) (hp : ⟪p₂ - p₁, b⟫ = 0)
    (hpos : 0 < dist p₁ p₂) (hlt : dist p₁ p₂ < 2 * ρ) (hcb : ⟪c - p₁, b⟫ = 0)
    (hc₁ : dist p₁ c = ρ) (hc₂ : dist p₂ c = ρ) :
    let s := Real.sqrt (ρ ^ 2 - (dist p₁ p₂ / 2) ^ 2)
    let n := cross3 (unitDir (p₂ - p₁)) b
    c = midpoint ℝ p₁ p₂ + s • n ∨ c = midpoint ℝ p₁ p₂ - s • n := by
  intro s n; set d := p₂ - p₁; set e₁ := unitDir d; set m := midpoint ℝ p₁ p₂
  have hd_ne : d ≠ 0 := by rw [← norm_ne_zero_iff, ← dist_eq_norm, dist_comm]; exact hpos.ne'
  have he₁_norm : ‖e₁‖ = 1 := norm_unitDir hd_ne
  have he₁_b : ⟪e₁, b⟫ = 0 := by
    dsimp only [e₁]; rw [unitDir_def, real_inner_smul_left, hp, mul_zero]
  have hn_norm : ‖n‖ = 1 := by
    dsimp only [n]; rw [norm_cross3_of_inner_eq_zero he₁_b, he₁_norm, hb, mul_one]
  have hne₁ : ⟪n, e₁⟫ = 0 := inner_cross3_left_self e₁ b
  have hcross_e₁n : cross3 e₁ (-n) = b := by
    dsimp only [n]; rw [cross3_neg_right, cross3_cross3_right, he₁_b, zero_smul,
      real_inner_self_eq_norm_sq, he₁_norm, one_pow, one_smul, zero_sub, neg_neg]
  have hf : IsRightHandedFrame3 e₁ (-n) b := (isRightHandedFrame3_iff e₁ (-n) b).mpr
    ⟨he₁_norm, by simp [hn_norm], by rw [inner_neg_right, real_inner_comm, hne₁, neg_zero],
      hcross_e₁n.symm⟩
  have hm_sub₁ : m - p₁ = (1 / 2 : ℝ) • d := by
    dsimp only [m]; rw [midpoint_eq_smul_add, show (⅟2 : ℝ) = 1 / 2 by norm_num]; module
  have hm_sub₂ : m - p₂ = -(1 / 2 : ℝ) • d := by
    dsimp only [m]; rw [midpoint_eq_smul_add, show (⅟2 : ℝ) = 1 / 2 by norm_num]; module
  have hcm_b : ⟪c - m, b⟫ = 0 := by
    rw [show c - m = (c - p₁) - (m - p₁) by abel, inner_sub_left, hcb, hm_sub₁,
      real_inner_smul_left, hp, mul_zero, sub_self]
  have hsq₁ : ‖c - p₁‖ ^ 2 = ρ ^ 2 := by rw [← dist_eq_norm, dist_comm, hc₁]
  have hsq₂ : ‖c - p₂‖ ^ 2 = ρ ^ 2 := by rw [← dist_eq_norm, dist_comm, hc₂]
  have hcm_d : ⟪c - m, d⟫ = 0 := by
    have h1 := norm_add_sq_real (c - m) (m - p₁); have h2 := norm_add_sq_real (c - m) (m - p₂)
    rw [show (c - m) + (m - p₁) = c - p₁ by abel, hsq₁] at h1
    rw [show (c - m) + (m - p₂) = c - p₂ by abel, hsq₂] at h2
    have hm_norm : ‖m - p₁‖ ^ 2 = ‖m - p₂‖ ^ 2 := by rw [hm_sub₁, hm_sub₂, neg_smul, norm_neg]
    have hdiff : 2 * ⟪c - m, m - p₁⟫ = 2 * ⟪c - m, m - p₂⟫ := by linarith
    rw [hm_sub₁, hm_sub₂, neg_smul, inner_neg_right, real_inner_smul_right] at hdiff; linarith
  have hcm_e₁ : ⟪c - m, e₁⟫ = 0 := by
    dsimp only [e₁]; rw [unitDir_def, real_inner_smul_right, hcm_d, mul_zero]
  set α := ⟪c - m, n⟫
  have hcm_eq : c - m = α • n := by
    have hex := hf.eq_inner_smul_add (c - m)
    rw [real_inner_comm (c - m) e₁, hcm_e₁, zero_smul, zero_add, real_inner_comm (c - m) b,
      hcm_b, zero_smul, add_zero, real_inner_comm (c - m) (-n), inner_neg_right] at hex
    nth_rw 1 [hex]; dsimp only [α]; module
  have hα_sq : α ^ 2 = ρ ^ 2 - (dist p₁ p₂ / 2) ^ 2 := by
    have hcp : c - p₁ = α • n + (1 / 2 : ℝ) • d := by
      rw [show c - p₁ = (c - m) + (m - p₁) by abel, hcm_eq, hm_sub₁]
    have hnd : ⟪n, d⟫ = 0 := by
      rw [← norm_smul_unitDir d, real_inner_smul_right, show unitDir d = e₁ from rfl]; simp [hne₁]
    have hnorm_d : ‖d‖ = dist p₁ p₂ := by dsimp only [d]; rw [dist_eq_norm, norm_sub_rev]
    rw [hcp, norm_add_sq_real, norm_smul, norm_smul, hn_norm, hnorm_d, real_inner_smul_left,
      real_inner_smul_right, hnd, mul_zero, mul_zero, mul_zero, add_zero, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, one_pow, mul_one] at hsq₁; linarith
  have hs_nn : 0 ≤ ρ ^ 2 - (dist p₁ p₂ / 2) ^ 2 := sub_nonneg.mpr <| by
    simpa only [sq] using (mul_self_lt_mul_self (div_nonneg dist_nonneg two_pos.le)
      (by linarith [hlt] : dist p₁ p₂ / 2 < ρ)).le
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show α ^ 2 = s ^ 2 by
      rw [hα_sq]; exact (Real.sq_sqrt hs_nn).symm) with hpos_α | hneg_α
  · left; rw [← sub_add_cancel c m, hcm_eq, hpos_α, add_comm]
  · right; rw [← sub_add_cancel c m, hcm_eq, hneg_α, neg_smul, add_comm, sub_eq_add_neg]

/-! ### Corollary 1 (Appendix B): Gyrocenter Recovery and Step-Size Limits -/

private lemma two_mul_norm_div_cross_unitDir (Ωc : ℝ) (u₀ b : E3) :
    (2 * (‖u₀‖ / Ωc)) • cross3 (unitDir u₀) b = (2 / Ωc) • cross3 u₀ b := by
  rw [show (2 * (‖u₀‖ / Ωc)) • cross3 (unitDir u₀) b =
      (2 / Ωc) • cross3 (‖u₀‖ • unitDir u₀) b by rw [cross3_smul_left, smul_smul]; ring_nf,
    norm_smul_unitDir]

/-- **Corollary 1 (exact gyrocenter)**: for any `dt 0 > 0, dt 1 > 0`, the circumcenter of the
first three positions `{x 0, x 1, x 2}` coincides with the exact initial gyrocenter
`gyrocenter (x 0) (u 0) (unitDir B) ((q / m) * ‖B‖)`. -/
theorem corollary1_exact_gyrocenter {q m : ℝ} {B : E3} {dt : ℕ → ℝ} {x u : ℕ → E3}
    (hseq : IsPureGyrationSeq q m B dt x u) (hq : q ≠ 0) (hm : m ≠ 0) (hB : B ≠ 0)
    (hu₀ : ⟪u 0, B⟫ = 0) (hune : u 0 ≠ 0) (hdt₀ : 0 < dt 0) (hdt₁ : 0 < dt 1) :
    let Ωc := (q / m) * ‖B‖; let b := unitDir B
    let s : Affine.Simplex ℝ E3 2 :=
      ⟨![x 0, x 1, x 2],
        pureGyration_three_affineIndependent hseq hq hm hB hu₀ hune hdt₀ hdt₁⟩
    s.circumcenter = gyrocenter (x 0) (u 0) b Ωc ∧ s.circumradius = ‖u 0‖ / |Ωc| := by
  intro Ωc b s; have hcs := lemma1_circumsphere_eq hseq hq hm hB hu₀ s rfl
  exact ⟨congrArg (·.center) hcs, congrArg (·.radius) hcs⟩

/-- **Corollary 1 (i), small-step limit**: as `max |dt₀| |dt₁| → 0`, `x₁ → x₀`, `x₂ → x₀`, and
`halfStepVec u₀ u₁ → u₀`. -/
theorem corollary1_small_dt_limit {ι : Type*} {l : Filter ι} {q m : ℝ} {B x₀ u₀ : E3}
    (hB : B ≠ 0) (hu₀ : ⟪u₀, B⟫ = 0) (dt₀ dt₁ : ι → ℝ) (x₁ x₂ u₁ u₂ : ι → E3)
    (hstep₀ : ∀ i, IsPureGyrationStep q m (dt₀ i) B x₀ (x₁ i) u₀ (u₁ i))
    (hstep₁ : ∀ i, IsPureGyrationStep q m (dt₁ i) B (x₁ i) (x₂ i) (u₁ i) (u₂ i))
    (hdt : Tendsto (fun i ↦ max |dt₀ i| |dt₁ i|) l (nhds 0)) :
    Tendsto x₁ l (nhds x₀) ∧ Tendsto x₂ l (nhds x₀) ∧
      Tendsto (fun i ↦ halfStepVec u₀ (u₁ i)) l (nhds u₀) := by
  set Ωc := (q / m) * ‖B‖; set b := unitDir B
  have h_abs₀ : Tendsto (fun i ↦ |dt₀ i|) l (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdt
      (fun _ ↦ abs_nonneg _) (fun _ ↦ le_max_left _ _)
  have h_abs₁ : Tendsto (fun i ↦ |dt₁ i|) l (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdt
      (fun _ ↦ abs_nonneg _) (fun _ ↦ le_max_right _ _)
  have hdt₀_lim : Tendsto dt₀ l (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h_abs₀)
  have hstep_bd : ∀ {dt' : ℝ} {x x' u u' : E3},
      IsPureGyrationStep q m dt' B x x' u u' → ⟪u, B⟫ = 0 → ‖x' - x‖ ≤ |dt'| * ‖u‖ := by
    intro dt' x x' u u' hs hu
    rcases (isPureGyrationStep_def q m dt' B x x' u u').mp hs with ⟨hx, _⟩
    rw [hx, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, step_norm_halfStep_eq hs hB hu]
    exact mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg u)
      (Real.one_le_sqrt.mpr (by linarith [sq_nonneg (Ωc * dt')]))) (abs_nonneg _)
  have hnorm_x₁ : ∀ i, ‖x₁ i - x₀‖ ≤ |dt₀ i| * ‖u₀‖ := fun i ↦ hstep_bd (hstep₀ i) hu₀
  have hnorm_x₂ : ∀ i, ‖x₂ i - x₀‖ ≤ (|dt₁ i| + |dt₀ i|) * ‖u₀‖ := fun i ↦ by
    have h21 : ‖x₂ i - x₁ i‖ ≤ |dt₁ i| * ‖u₀‖ :=
      step_norm_u (hstep₀ i) ▸ hstep_bd (hstep₁ i) (step_inner_u_B (hstep₀ i) hu₀)
    have htri : ‖x₂ i - x₀‖ ≤ ‖x₂ i - x₁ i‖ + ‖x₁ i - x₀‖ := by
      rw [show x₂ i - x₀ = (x₂ i - x₁ i) + (x₁ i - x₀) by abel]; exact norm_add_le _ _
    linarith [h21, hnorm_x₁ i]
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using h_abs₀.mul_const ‖u₀‖) (fun _ ↦ norm_nonneg _) hnorm_x₁),
    tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using (h_abs₁.add h_abs₀).mul_const ‖u₀‖)
      (fun _ ↦ norm_nonneg _) hnorm_x₂), ?_⟩
  have hden : Tendsto (fun i ↦ 1 + (Ωc * dt₀ i) ^ 2 / 4) l (nhds 1) := by
    simpa using (((hdt₀_lim.const_mul Ωc).pow 2).div_const 4).const_add 1
  have hc₁ : Tendsto (fun i ↦ 1 / (1 + (Ωc * dt₀ i) ^ 2 / 4)) l (nhds 1) := by
    simpa only [one_div, inv_one] using hden.inv₀ one_ne_zero
  have hc₂ : Tendsto (fun i ↦ (Ωc * dt₀ i) / 2) l (nhds 0) := by
    simpa using (hdt₀_lim.const_mul Ωc).div_const 2
  rw [show (fun i ↦ halfStepVec u₀ (u₁ i)) = fun i ↦
      (1 / (1 + (Ωc * dt₀ i) ^ 2 / 4)) • (u₀ + ((Ωc * dt₀ i) / 2) • cross3 u₀ b) from
    funext fun i ↦ step_halfStep_eq (hstep₀ i) hB hu₀]
  simpa using
    hc₁.smul (tendsto_const_nhds.add (hc₂.smul (tendsto_const_nhds (x := cross3 u₀ b))))

/-- The large-step limit point `x₀ + (2 * (‖u₀‖ / Ωc)) • (û₀ × b)` and `x₀` are antipodal
endpoints of a diameter of the true gyro-orbit centered at `gyrocenter x₀ u₀ b Ωc`, which is
the unique sphere of radius `ρ` containing both endpoints. -/
theorem corollary1_large_dt_diameter {Ωc : ℝ} (hΩ : Ωc ≠ 0) {x₀ u₀ b : E3} (hb : ‖b‖ = 1)
    (hu₀ : ⟪u₀, b⟫ = 0) :
    let xLim := x₀ + (2 * (‖u₀‖ / Ωc)) • cross3 (unitDir u₀) b
    let c := gyrocenter x₀ u₀ b Ωc; let ρ := ‖u₀‖ / |Ωc|
    midpoint ℝ x₀ xLim = c ∧ dist x₀ xLim = 2 * ρ ∧
      xLim ∈ EuclideanGeometry.Sphere.mk c ρ ∧
      ∀ c' : E3, dist x₀ c' = ρ → dist xLim c' = ρ → c' = c := by
  intro xLim c ρ
  have hxLim : xLim = x₀ + (2 / Ωc) • cross3 u₀ b := by
    dsimp only [xLim]; rw [two_mul_norm_div_cross_unitDir]
  have hnorm_c : ‖cross3 u₀ b‖ = ‖u₀‖ := by rw [norm_cross3_of_inner_eq_zero hu₀, hb, mul_one]
  have hmid : midpoint ℝ x₀ xLim = c := by
    rw [hxLim, midpoint_eq_smul_add, show (⅟2 : ℝ) = 1 / 2 by norm_num]; dsimp only [c]
    rw [gyrocenter_def]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hΩ]; ring
  have hdist : dist x₀ xLim = 2 * ρ := by
    rw [hxLim, dist_eq_norm, norm_sub_rev, add_sub_cancel_left, norm_smul, hnorm_c,
      Real.norm_eq_abs, abs_div, abs_of_pos two_pos]; dsimp only [ρ]; ring
  have hmem : xLim ∈ EuclideanGeometry.Sphere.mk c ρ := by
    rw [EuclideanGeometry.mem_sphere, hxLim]; dsimp only [c]; rw [gyrocenter_def, dist_eq_norm,
      show x₀ + (2 / Ωc) • cross3 u₀ b - (x₀ + Ωc⁻¹ • cross3 u₀ b) = Ωc⁻¹ • cross3 u₀ b by
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring,
      norm_smul, hnorm_c, Real.norm_eq_abs, abs_inv]; dsimp only [ρ]; rw [inv_mul_eq_div]
  refine ⟨hmid, hdist, hmem, fun c' hc₀ hcL ↦ ?_⟩
  have hxc : x₀ - c = c - xLim := by
    rw [← hmid, midpoint_eq_smul_add, show (⅟2 : ℝ) = 1 / 2 by norm_num]; module
  have hpar := norm_add_sq_real (c - c') (x₀ - c)
  have hpar2 := norm_sub_sq_real (c - c') (x₀ - c)
  have ha1 : (c - c') + (x₀ - c) = x₀ - c' := by abel
  have ha2 : (c - c') - (x₀ - c) = xLim - c' := by rw [hxc]; abel
  have hxc_norm : ‖x₀ - c‖ = ρ := by
    rw [hxc, norm_sub_rev, ← dist_eq_norm]; exact EuclideanGeometry.mem_sphere.mp hmem
  have h0 : ‖x₀ - c'‖ = ρ := dist_eq_norm x₀ c' ▸ hc₀
  have hL : ‖xLim - c'‖ = ρ := dist_eq_norm xLim c' ▸ hcL
  rw [ha1, h0, hxc_norm] at hpar; rw [ha2, hL, hxc_norm] at hpar2
  have hcc : ‖c - c'‖ ^ 2 = 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hcc))).symm

/-- **Corollary 1 (ii), large-step limit** (Appendix B, Eq. (70)–(71)): for any `IsPureGyrationStep`
family with `B ≠ 0`, `⟪u₀, B⟫ = 0`, and `Ωc = (q / m) * ‖B‖ ≠ 0`, as `dt₀ → +∞` we have
`x₁ → x₀ + (2 * (‖u₀‖ / Ωc)) • (û₀ × b)`, `dt₀ • u^{1/2} → (2 * (‖u₀‖ / Ωc)) • (û₀ × b)`,
and `halfStepVec u₀ u₁ → 0`, with `x₀` and `xLim` antipodal on the true gyro-orbit circle. -/
theorem corollary1_large_dt_limit {ι : Type*} {l : Filter ι} {q m : ℝ} {B x₀ u₀ : E3}
    (hB : B ≠ 0) (hu₀ : ⟪u₀, B⟫ = 0) (hΩ : (q / m) * ‖B‖ ≠ 0)
    (dt₀ : ι → ℝ) (x₁ u₁ : ι → E3)
    (hstep₀ : ∀ i, IsPureGyrationStep q m (dt₀ i) B x₀ (x₁ i) u₀ (u₁ i))
    (hdt : Tendsto dt₀ l atTop) :
    let Ωc := (q / m) * ‖B‖; let b := unitDir B
    let c := gyrocenter x₀ u₀ b Ωc; let ρ := ‖u₀‖ / |Ωc|
    let xLim := x₀ + (2 * (‖u₀‖ / Ωc)) • cross3 (unitDir u₀) b
    Tendsto x₁ l (nhds xLim) ∧
      Tendsto (fun i ↦ dt₀ i • halfStepVec u₀ (u₁ i)) l
        (nhds ((2 * (‖u₀‖ / Ωc)) • cross3 (unitDir u₀) b)) ∧
      Tendsto (fun i ↦ halfStepVec u₀ (u₁ i)) l (nhds 0) ∧
      midpoint ℝ x₀ xLim = c ∧ dist x₀ xLim = 2 * ρ ∧
      xLim ∈ EuclideanGeometry.Sphere.mk c ρ := by
  intro Ωc b c ρ xLim
  have hb : ‖b‖ = 1 := norm_unitDir hB
  have hu₀b : ⟪u₀, b⟫ = 0 := by
    rw [show b = unitDir B from rfl, unitDir_def, real_inner_smul_right, hu₀, mul_zero]
  have hinv : Tendsto (fun i ↦ (dt₀ i)⁻¹) l (nhds 0) := tendsto_inv_atTop_zero.comp hdt
  have hden : Tendsto (fun i ↦ (dt₀ i ^ 2)⁻¹ + Ωc ^ 2 / 4) l (nhds (Ωc ^ 2 / 4)) := by
    simpa [inv_pow] using (hinv.pow 2).add_const (Ωc ^ 2 / 4)
  have hden_pos : 0 < Ωc ^ 2 / 4 := div_pos (sq_pos_of_ne_zero hΩ) (by norm_num)
  have h_one : Tendsto (fun i ↦ 1 / (1 + (Ωc * dt₀ i) ^ 2 / 4)) l (nhds 0) := by
    have hq : Tendsto (fun i ↦ (dt₀ i ^ 2)⁻¹ / ((dt₀ i ^ 2)⁻¹ + Ωc ^ 2 / 4)) l
        (nhds (0 / (Ωc ^ 2 / 4))) := by
      simpa [Pi.div_def, zero_pow two_ne_zero] using
        ((hinv.pow 2).congr (fun _ ↦ by rw [inv_pow])).div hden hden_pos.ne'
    rw [zero_div] at hq
    refine hq.congr' ((hdt.eventually (eventually_ge_atTop 1)).mono fun i hi ↦ ?_)
    field_simp [show dt₀ i ≠ 0 by linarith]
  have hc₁ : Tendsto (fun i ↦ dt₀ i / (1 + (Ωc * dt₀ i) ^ 2 / 4)) l (nhds 0) := by
    have hq : Tendsto (fun i ↦ (dt₀ i)⁻¹ / ((dt₀ i ^ 2)⁻¹ + Ωc ^ 2 / 4)) l
        (nhds (0 / (Ωc ^ 2 / 4))) := hinv.div hden hden_pos.ne'
    rw [zero_div] at hq
    refine hq.congr' ((hdt.eventually (eventually_ge_atTop 1)).mono fun i hi ↦ ?_)
    field_simp [show dt₀ i ≠ 0 by linarith]
  have hc₂ : Tendsto (fun i ↦ dt₀ i * ((Ωc * dt₀ i) / 2) / (1 + (Ωc * dt₀ i) ^ 2 / 4)) l
      (nhds (2 / Ωc)) := by
    have hlim : (Ωc / 2) / (Ωc ^ 2 / 4) = 2 / Ωc := by rw [sq]; field_simp [hΩ]; norm_num
    have hq : Tendsto (fun i ↦ (Ωc / 2) / ((dt₀ i ^ 2)⁻¹ + Ωc ^ 2 / 4)) l (nhds (2 / Ωc)) :=
      hlim ▸ tendsto_const_nhds.div hden hden_pos.ne'
    refine hq.congr' ((hdt.eventually (eventually_ge_atTop 1)).mono fun i hi ↦ ?_)
    field_simp [show dt₀ i ≠ 0 by linarith]
  have hdisp_lim : Tendsto (fun i ↦ dt₀ i • halfStepVec u₀ (u₁ i)) l
      (nhds ((2 * (‖u₀‖ / Ωc)) • cross3 (unitDir u₀) b)) := by
    rw [show (2 * (‖u₀‖ / Ωc)) • cross3 (unitDir u₀) b = (0 : ℝ) • u₀ + (2 / Ωc) • cross3 u₀ b by
        rw [two_mul_norm_div_cross_unitDir, zero_smul, zero_add],
      show (fun i ↦ dt₀ i • halfStepVec u₀ (u₁ i)) = fun i ↦
        (dt₀ i / (1 + (Ωc * dt₀ i) ^ 2 / 4)) • u₀ +
          (dt₀ i * ((Ωc * dt₀ i) / 2) / (1 + (Ωc * dt₀ i) ^ 2 / 4)) • cross3 u₀ b from
        funext fun i ↦ by
          rw [step_halfStep_eq (hstep₀ i) hB hu₀]
          ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring]
    exact (hc₁.smul tendsto_const_nhds).add (hc₂.smul tendsto_const_nhds)
  have hx₁_lim : Tendsto x₁ l (nhds xLim) := by
    have hfun : x₁ = fun i ↦ x₀ + dt₀ i • halfStepVec u₀ (u₁ i) := funext fun i ↦
      ((isPureGyrationStep_def q m (dt₀ i) B x₀ (x₁ i) u₀ (u₁ i)).mp (hstep₀ i)).1
    rw [hfun]
    exact tendsto_const_nhds.add hdisp_lim
  have hhalf_lim : Tendsto (fun i ↦ halfStepVec u₀ (u₁ i)) l (nhds 0) := by
    have hfun : (fun i ↦ halfStepVec u₀ (u₁ i)) = fun i ↦
        (1 / (1 + (Ωc * dt₀ i) ^ 2 / 4)) • u₀ +
          ((Ωc / 2) * (dt₀ i / (1 + (Ωc * dt₀ i) ^ 2 / 4))) • cross3 u₀ b := funext fun i ↦ by
      rw [step_halfStep_eq (hstep₀ i) hB hu₀]
      ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hfun, show (0 : E3) = (0 : ℝ) • u₀ + ((Ωc / 2) * 0) • cross3 u₀ b by simp]
    exact (h_one.smul tendsto_const_nhds).add ((hc₁.const_mul (Ωc / 2)).smul tendsto_const_nhds)
  obtain ⟨hmid, hdist, hmem, _⟩ := corollary1_large_dt_diameter hΩ hb hu₀b
  exact ⟨hx₁_lim, hdisp_lim, hhalf_lim, hmid, hdist, hmem⟩

/-! ### Section 3.3 Alternating Time-Step Formulas (Eq. (34)–(36)) -/

/-- Exact half-sum identity `(θ + altSmallStepAngle θ m) / 2 = π * (1 - 1 / m)` from Eq. (34)
of `arXiv:2312.00730v1`. -/
theorem altSmallStepAngle_half_sum (θ m : ℝ) :
    (θ + altSmallStepAngle θ m) / 2 = Real.pi * (1 - 1 / m) := by rw [altSmallStepAngle_def]; ring

/-- Substitution identity Eq. (36) of `arXiv:2312.00730v1`:
`altSmallDtParam (altSmallStepAngle θ m) = 2 * √((1 - cos(θ + 2π/m)) / (1 + cos(θ + 2π/m)))`. -/
theorem altSmallDtParam_altSmallStepAngle_eq (θ m : ℝ) :
    altSmallDtParam (altSmallStepAngle θ m) =
      2 * Real.sqrt ((1 - Real.cos (θ + 2 * Real.pi / m)) /
        (1 + Real.cos (θ + 2 * Real.pi / m))) := by
  rw [altSmallDtParam_def, altSmallStepAngle_def,
    show (1 - 1 / m) * (2 * Real.pi) - θ = 2 * Real.pi - (θ + 2 * Real.pi / m) by ring,
    Real.cos_two_pi_sub]

/-- Inversion identity Eq. (35)–(36): for `1 + cos(θ + 2π/m) > 0`, the Crank–Nicolson angle of
`altSmallDtParam (altSmallStepAngle θ m)` recovers `cos(altSmallStepAngle θ m)`. -/
theorem cos_cnRotAngle_altSmallDtParam {θ m : ℝ}
    (hpos : 0 < 1 + Real.cos (θ + 2 * Real.pi / m)) :
    Real.cos (cnRotAngle (altSmallDtParam (altSmallStepAngle θ m))) =
      Real.cos (altSmallStepAngle θ m) := by
  have hcos : Real.cos (altSmallStepAngle θ m) = Real.cos (θ + 2 * Real.pi / m) := by
    rw [altSmallStepAngle_def,
      show (1 - 1 / m) * (2 * Real.pi) - θ = 2 * Real.pi - (θ + 2 * Real.pi / m) by ring,
      Real.cos_two_pi_sub]
  set c := Real.cos (altSmallStepAngle θ m)
  have hc_pos : 0 < 1 + c := hcos ▸ hpos
  have hy_sq : altSmallDtParam (altSmallStepAngle θ m) ^ 2 / 4 = (1 - c) / (1 + c) := by
    rw [altSmallDtParam_def, mul_pow,
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) hc_pos.le)]; ring
  rw [cos_cnRotAngle, hy_sq]; field_simp [hc_pos.ne']; ring

/-- Large-step asymptotic limit (Section 3.3) of `arXiv:2312.00730v1`: as `α → +∞`
(`cnRotAngle α → π`), `altSmallDtParam (altSmallStepAngle (cnRotAngle α) m)` converges to
`2 * √((1 + cos(2π/m)) / (1 - cos(2π/m)))`. -/
theorem altSmallDtParam_large_limit (m : ℝ) (hm : 0 < 1 - Real.cos (2 * Real.pi / m)) :
    Tendsto (fun α : ℝ ↦ altSmallDtParam (altSmallStepAngle (cnRotAngle α) m)) atTop
      (nhds (2 * Real.sqrt ((1 + Real.cos (2 * Real.pi / m)) /
        (1 - Real.cos (2 * Real.pi / m))))) := by
  have hθ : Tendsto (fun α : ℝ ↦ cnRotAngle α) atTop (nhds Real.pi) := by
    have harc := (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp
      (tendsto_id.atTop_div_const two_pos)
    simpa [cnRotAngle_def, mul_div_cancel₀ Real.pi two_ne_zero] using harc.const_mul 2
  have hcos : Tendsto (fun α : ℝ ↦ Real.cos (cnRotAngle α + 2 * Real.pi / m)) atTop
      (nhds (-Real.cos (2 * Real.pi / m))) := by
    have h := Real.continuous_cos.continuousAt.tendsto.comp (hθ.add_const (2 * Real.pi / m))
    rwa [add_comm Real.pi (2 * Real.pi / m), Real.cos_add_pi] at h
  have hfrac : Tendsto (fun α : ℝ ↦ (1 - Real.cos (cnRotAngle α + 2 * Real.pi / m)) /
        (1 + Real.cos (cnRotAngle α + 2 * Real.pi / m)))
      atTop (nhds ((1 + Real.cos (2 * Real.pi / m)) / (1 - Real.cos (2 * Real.pi / m)))) := by
    have hlim : (1 - -Real.cos (2 * Real.pi / m)) / (1 + -Real.cos (2 * Real.pi / m)) =
        (1 + Real.cos (2 * Real.pi / m)) / (1 - Real.cos (2 * Real.pi / m)) := by ring
    exact hlim ▸ (tendsto_const_nhds.sub hcos).div (tendsto_const_nhds.add hcos) (by linarith)
  exact ((Real.continuous_sqrt.continuousAt.tendsto.comp hfrac).const_mul (2 : ℝ)).congr fun α ↦
    (altSmallDtParam_altSmallStepAngle_eq (cnRotAngle α) m).symm

end Papers.arxiv_2312_00730
