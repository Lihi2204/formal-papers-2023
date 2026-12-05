module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. W. Collins, C. L. Hall, S. J. Hogan,
   "The rocking can: a reduced equation of motion and a matched asymptotic solution",
   arXiv:2302.08335v1, https://arxiv.org/abs/2302.08335v1, DOI: https://doi.org/10.1137/23m1551031.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2302_08335.Frobenius
public import Papers.arxiv_2302_08335.MatchedAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 6: Physical Phenomena and Joint Non-Vacuity

Formalizes Section 6 of `arXiv:2302.08335v1` (Collins, Hall, and Hogan):
* Section 6.1: angle of turn $\Delta\psi$, inner step limit,
  unscaled dimensional formula, $a_p \to \infty$ and $a_p \to 0^+$ asymptotics, benchmark angle
  estimate on `nondimBenchmarkCan` (and SI value on `benchmarkCan`), and the linear sign-boundary
  characterization for $B_{-2}$.
* Section 6.2: 3D contact-locus velocity $\vec{v}_l^{\mathcal{G}}$,
  planar reduction, circular contact-locus curve, true inner and outer contact-locus trajectories
  with exact derivatives, rotation-direction theorem, and explicit counterexamples for the
  printed $+ \sin(\dots)$ sign (`eq01:contact_pt_inner`, `eq01:contact_pt_outer`) and missing
  $I^{-3/2}$ factor (`main.tex` line 1073).
* Section 6.3: non-dimensional friction ratio $|\vec{F}| / N$,
  inner-region leading-order limit $h / a_p = m R H / (A + m H^2)$ as $\epsilon \to 0^+$, benchmark
  value on `nondimBenchmarkCan`, uniform solid cylinder friction ratio $12 h / (3 + 16 h^2)$ vs.
  the printed $12 h / (3 + 13 h^2)$ optimization (`main.tex` lines 1155–1157), and an unconditional
  non-degenerate joint witness `rockingCan_joint_nonvacuity`.

## Source correspondence

* Section 6.1 (`main.tex`, lines 980–1016).
* Section 6.2 (`main.tex`, lines 1019–1106).
* Section 6.3 (`main.tex`, lines 1108–1158).

## Formalization Notes

* `printed_contactLocusInner_deriv_ne` / `printed_contactLocusOuter_deriv_ne`: `main.tex` lines
  1061–1062 and 1078–1079 print $+ \sin(\dots)$ instead of $- \sin(\dots)$ for $y_l$, flipping
  the sign of $y_l'$ and reversing the rotation direction.
* `printedOuterPsi_deriv_ne`: `main.tex` line 1073 omits the $I^{-3/2}$ factor on
  $\mathrm{artanh}(t / \sqrt{I})$.
* `uniformSolidCylinder_frictionRatio_eq` vs `printedUniformCylinderFrictionRatio_ne`: `main.tex`
  line 1155 uses $H^2$ in place of $(2H)^2 / 4$ inside $A = m(3R^2 + (2H)^2)/12$, printing
  $12 h / (3 + 13 h^2)$ (max $6/\sqrt{39} \approx 0.96$ at $h = \sqrt{39}/13 \approx 0.48$) instead
  of $12 h / (3 + 16 h^2)$ (max $\sqrt{3}/2 \approx 0.866$ at $h = \sqrt{3}/4 \approx 0.433$).
-/

public section
noncomputable section

open scoped Matrix Topology

namespace Papers.arxiv_2302_08335

/-! ### Section 6.1: Angle of Turn and Sign Boundary -/

section AngleOfTurn

/-- Leading-order inner angle of turn $\Delta\psi = \pi \sqrt{(a_p + 1) / a_p}\,s$
(`eq01:angle_of_turn`), where $s = \mathrm{sign}(B_{-2})$. -/
def angleOfTurn (aP s : ℝ) : ℝ := Real.pi * Real.sqrt ((aP + 1) / aP) * s
theorem angleOfTurn_def (aP s : ℝ) :
    angleOfTurn aP s = Real.pi * Real.sqrt ((aP + 1) / aP) * s := by rfl

/-- True scaled inner precession antiderivative
$\psi_{\mathrm{true}}(T) = \sqrt{(a_p + 1) / a_p}\,s\,\arctan(I T / \sqrt{a_p}) + C_\psi$
(correcting the missing $1 / \sqrt{a_p}$ factor in `eq01:psi_inner`). -/
def innerPsiTrue (aP I s Cψ T : ℝ) : ℝ :=
  Real.sqrt ((aP + 1) / aP) * s * Real.arctan (I * T / Real.sqrt aP) + Cψ
theorem innerPsiTrue_def (aP I s Cψ T : ℝ) : innerPsiTrue aP I s Cψ T =
    Real.sqrt ((aP + 1) / aP) * s * Real.arctan (I * T / Real.sqrt aP) + Cψ := by rfl

private lemma sqrt_mul_sqrt_add_one_div {aP : ℝ} (haP : 0 < aP) :
    Real.sqrt aP * (Real.sqrt (aP + 1) / aP) = Real.sqrt ((aP + 1) / aP) := by
  have hsa : 0 < Real.sqrt aP := Real.sqrt_pos.mpr haP
  rw [Real.sqrt_div (by linarith)]
  field_simp [hsa.ne', haP.ne']
  rw [Real.sq_sqrt haP.le]

/-- Equivalence between `innerPsiTrue` and the scaled corrected `innerPsi` from
`MatchedAsymptotics.lean` (`0 < aP`). -/
theorem innerPsiTrue_sub_eq_scaled_innerPsi {aP : ℝ} (haP : 0 < aP) (I s Cψ T : ℝ) :
    innerPsiTrue aP I s Cψ T - Cψ = Real.sqrt aP * (innerPsi aP I s Cψ T - Cψ) := by
  rw [innerPsiTrue_def, innerPsi_def, add_sub_cancel_right, add_sub_cancel_right]
  have hsq : Real.sqrt aP * (Real.sqrt (aP + 1) * s / aP) = Real.sqrt ((aP + 1) / aP) * s := by
    calc Real.sqrt aP * (Real.sqrt (aP + 1) * s / aP)
        = (Real.sqrt aP * (Real.sqrt (aP + 1) / aP)) * s := by ring
      _ = Real.sqrt ((aP + 1) / aP) * s := by rw [sqrt_mul_sqrt_add_one_div haP]
  rw [← mul_assoc, hsq]

/-- Exact derivative $\psi_{\mathrm{true}}'(T) = \mathrm{innerPsiDeriv}\,a_p\,I\,s\,T$
(`0 < aP`, `0 < I`). -/
theorem hasDerivAt_innerPsiTrue {aP I : ℝ} (haP : 0 < aP) (hI : 0 < I) (s Cψ T : ℝ) :
    HasDerivAt (innerPsiTrue aP I s Cψ) (innerPsiDeriv aP I s T) T := by
  have heq : innerPsiTrue aP I s Cψ =
      fun τ ↦ Real.sqrt aP * (innerPsi aP I s Cψ τ - Cψ) + Cψ := by
    ext τ; linarith [innerPsiTrue_sub_eq_scaled_innerPsi haP I s Cψ τ]
  rw [heq]
  exact (hasDerivAt_innerPsi_scaled haP hI s Cψ T).add_const Cψ

/-- Inner bounce limits (`eq01:angle_of_turn`): for $0 < a_p$, $0 < I$, the true scaled
antiderivative satisfies
$\psi_{\mathrm{true}}(T) - C_\psi \to -\frac{\pi}{2}\sqrt{\frac{a_p+1}{a_p}}\,s$
as $T \to -\infty$ and $2 (\psi_{\mathrm{true}}(0) - \psi_{\mathrm{true}}(-T)) \to \Delta\psi$
as $T \to +\infty$. -/
theorem angleOfTurn_eq_innerPsi_step {aP I : ℝ} (haP : 0 < aP) (hI : 0 < I) (s Cψ : ℝ) :
    let psiTrue : ℝ → ℝ := fun T ↦ Real.sqrt aP * (innerPsi aP I s Cψ T - Cψ)
    Filter.Tendsto psiTrue Filter.atBot (𝓝 (-(Real.pi / 2) * Real.sqrt ((aP + 1) / aP) * s)) ∧
      Filter.Tendsto (fun T ↦ 2 * (psiTrue 0 - psiTrue (-T))) Filter.atTop
        (𝓝 (angleOfTurn aP s)) := by
  intro psiTrue
  have hlinBot : Filter.Tendsto (fun T : ℝ ↦ I * T / Real.sqrt aP) Filter.atBot Filter.atBot := by
    have hpos : 0 < I / Real.sqrt aP := div_pos hI (Real.sqrt_pos.mpr haP)
    exact (Filter.tendsto_id.const_mul_atBot hpos).congr fun T ↦ by dsimp only [id_eq]; ring
  have harcBot : Filter.Tendsto (fun T : ℝ ↦ Real.arctan (I * T / Real.sqrt aP))
      Filter.atBot (𝓝 (-(Real.pi / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hlinBot
  have h1 : Filter.Tendsto psiTrue Filter.atBot
      (𝓝 (-(Real.pi / 2) * Real.sqrt ((aP + 1) / aP) * s)) := by
    have hmul := harcBot.const_mul (Real.sqrt ((aP + 1) / aP) * s)
    have hlim : Real.sqrt ((aP + 1) / aP) * s * -(Real.pi / 2) =
        -(Real.pi / 2) * Real.sqrt ((aP + 1) / aP) * s := by ring
    rw [hlim] at hmul
    exact hmul.congr fun T ↦ by
      dsimp only [psiTrue]
      rw [← innerPsiTrue_sub_eq_scaled_innerPsi haP, innerPsiTrue_def, add_sub_cancel_right]
  have h0 : psiTrue 0 = 0 := by simp [psiTrue, innerPsi_def]
  have h2 : Filter.Tendsto (fun T ↦ 2 * (psiTrue 0 - psiTrue (-T))) Filter.atTop
      (𝓝 (angleOfTurn aP s)) := by
    have hneg := h1.comp Filter.tendsto_neg_atTop_atBot
    have hsub := ((tendsto_const_nhds (x := (0 : ℝ))).sub hneg).const_mul 2
    have hlim : 2 * (0 - -(Real.pi / 2) * Real.sqrt ((aP + 1) / aP) * s) = angleOfTurn aP s := by
      rw [angleOfTurn_def]; ring
    rw [hlim] at hsub
    exact hsub.congr fun T ↦ by simp [h0]
  exact ⟨h1, h2⟩

/-- Strict lower bound $\pi < |\Delta\psi|$ for all $a_p > 0$ when $|s| = 1$
(`main.tex` line 993). -/
theorem pi_lt_abs_angleOfTurn {aP s : ℝ} (haP : 0 < aP) (hs : |s| = 1) :
    Real.pi < |angleOfTurn aP s| := by
  rw [angleOfTurn_def, abs_mul, abs_mul, hs, mul_one,
    abs_of_pos Real.pi_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hgt : 1 < Real.sqrt ((aP + 1) / aP) := by
    rw [Real.lt_sqrt (by norm_num), one_pow, lt_div_iff₀ haP]
    linarith
  nlinarith [Real.pi_pos]

/-- Large-$a_p$ limit $\lim_{a_p \to \infty} |\Delta\psi| = \pi$ when $|s| = 1$
(`main.tex` line 993). -/
theorem tendsto_abs_angleOfTurn_atTop {s : ℝ} (hs : |s| = 1) :
    Filter.Tendsto (fun aP ↦ |angleOfTurn aP s|) Filter.atTop (𝓝 Real.pi) := by
  have hinv : Filter.Tendsto (fun aP : ℝ ↦ 1 + 1 / aP) Filter.atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
  have hsq : Filter.Tendsto (fun aP : ℝ ↦ Real.pi * Real.sqrt (1 + 1 / aP)) Filter.atTop
      (𝓝 (Real.pi * Real.sqrt (1 + 0))) :=
    tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto _).comp hinv)
  rw [add_zero, Real.sqrt_one, mul_one] at hsq
  refine hsq.congr' (Filter.mem_of_superset (Filter.eventually_gt_atTop (0 : ℝ)) fun aP haP ↦ ?_)
  have ha0 : aP ≠ 0 := haP.ne'
  change Real.pi * Real.sqrt (1 + 1 / aP) = |angleOfTurn aP s|
  rw [angleOfTurn_def, abs_mul, abs_mul, hs, mul_one, abs_of_pos Real.pi_pos,
    abs_of_nonneg (Real.sqrt_nonneg _), show (aP + 1) / aP = 1 + 1 / aP by field_simp [ha0]]

/-- Small-$a_p$ limit $\lim_{a_p \to 0^+} |\Delta\psi| = +\infty$ when $|s| = 1$
(`main.tex` line 993). -/
theorem tendsto_abs_angleOfTurn_nhdsGT_zero {s : ℝ} (hs : |s| = 1) :
    Filter.Tendsto (fun aP ↦ |angleOfTurn aP s|) (𝓝[>] 0) Filter.atTop := by
  have hinv : Filter.Tendsto (fun aP : ℝ ↦ 1 + aP⁻¹) (𝓝[>] (0 : ℝ)) Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ 1 tendsto_inv_nhdsGT_zero
  have hsq : Filter.Tendsto (fun aP : ℝ ↦ Real.pi * Real.sqrt (1 + aP⁻¹)) (𝓝[>] (0 : ℝ))
      Filter.atTop :=
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      refine ⟨b ^ 2, fun x hx ↦ ?_⟩
      by_cases hb : 0 ≤ b
      · exact Real.le_sqrt_of_sq_le (by linarith)
      · exact (by linarith : b ≤ 0).trans (Real.sqrt_nonneg _))
    |>.comp hinv |>.const_mul_atTop Real.pi_pos
  refine hsq.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun aP haP ↦ ?_)
  have ha0 : aP ≠ 0 := (Set.mem_Ioi.mp haP).ne'
  change Real.pi * Real.sqrt (1 + aP⁻¹) = |angleOfTurn aP s|
  rw [angleOfTurn_def, abs_mul, abs_mul, hs, mul_one, abs_of_pos Real.pi_pos,
    abs_of_nonneg (Real.sqrt_nonneg _), show (aP + 1) / aP = 1 + aP⁻¹ by field_simp [ha0]]

namespace RockingCan

/-- Dimensional unscaled size of the angle of turn (`eq01:size_angle_of_turn`, `main.tex` line 989):
$|\Delta\psi| = \pi \sqrt{(A + m H^2 + m R^2) / (A + m H^2)}$ for $|s| = 1$. -/
theorem abs_angleOfTurn_eq_dim (can : RockingCan) {s : ℝ} (hs : |s| = 1) :
    |angleOfTurn can.aP s| = Real.pi *
      Real.sqrt ((can.transverseInertia + can.mass * can.halfHeight ^ 2 +
        can.mass * can.radius ^ 2) / (can.transverseInertia + can.mass * can.halfHeight ^ 2)) := by
  rw [angleOfTurn_def, abs_mul, abs_mul, hs, mul_one, abs_of_pos Real.pi_pos,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hmR : can.mass * can.radius ^ 2 ≠ 0 :=
    (mul_pos can.mass_pos (sq_pos_of_pos can.radius_pos)).ne'
  have hden : can.transverseInertia + can.mass * can.halfHeight ^ 2 ≠ 0 :=
    (add_pos can.transverseInertia_pos
      (mul_pos can.mass_pos (sq_pos_of_pos can.halfHeight_pos))).ne'
  have hrat : (can.aP + 1) / can.aP =
      (can.transverseInertia + can.mass * can.halfHeight ^ 2 + can.mass * can.radius ^ 2) /
        (can.transverseInertia + can.mass * can.halfHeight ^ 2) := by
    rw [can.aP_eq_dim]
    rw [div_add_one hmR, div_div_div_cancel_right₀ hmR]
  rw [hrat]

/-- Numerical degree estimate on `nondimBenchmarkCan`
(`main.tex` line 991: $|\Delta\psi| \approx 209^\circ$). -/
theorem nondimBenchmarkCan_angleOfTurn_deg :
    |angleOfTurn nondimBenchmarkCan.aP 1| * (180 / Real.pi) ∈ Set.Ioo 208 210 := by
  have haP_val : nondimBenchmarkCan.aP = 3965513 / 1369000 := by
    rw [aP_def, a_def, h_def]; simp; norm_num
  have heq : |angleOfTurn nondimBenchmarkCan.aP 1| * (180 / Real.pi) =
      180 * Real.sqrt ((nondimBenchmarkCan.aP + 1) / nondimBenchmarkCan.aP) := by
    rw [angleOfTurn_def, mul_one, abs_of_nonneg (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  rw [heq]
  have hlo : (208 / 180 : ℝ) < Real.sqrt ((nondimBenchmarkCan.aP + 1) / nondimBenchmarkCan.aP) := by
    rw [Real.lt_sqrt (by norm_num), haP_val]; norm_num
  have hhi : Real.sqrt ((nondimBenchmarkCan.aP + 1) / nondimBenchmarkCan.aP) < 210 / 180 := by
    rw [Real.sqrt_lt' (by norm_num), haP_val]; norm_num
  exact ⟨by linarith, by linarith⟩

/-- Numerical degree estimate on SI `benchmarkCan`: $|\Delta\psi| \in (205^\circ, 206^\circ)$. -/
theorem benchmarkCan_angleOfTurn_deg :
    |angleOfTurn benchmarkCan.aP 1| * (180 / Real.pi) ∈ Set.Ioo 205 206 := by
  have haP_val : benchmarkCan.aP = 789683 / 235468 := by
    rw [aP_def, a_def, h_def]; simp; norm_num
  have heq : |angleOfTurn benchmarkCan.aP 1| * (180 / Real.pi) =
      180 * Real.sqrt ((benchmarkCan.aP + 1) / benchmarkCan.aP) := by
    rw [angleOfTurn_def, mul_one, abs_of_nonneg (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  rw [heq]
  have hlo : (205 / 180 : ℝ) < Real.sqrt ((benchmarkCan.aP + 1) / benchmarkCan.aP) := by
    rw [Real.lt_sqrt (by norm_num), haP_val]; norm_num
  have hhi : Real.sqrt ((benchmarkCan.aP + 1) / benchmarkCan.aP) < 206 / 180 := by
    rw [Real.sqrt_lt' (by norm_num), haP_val]; norm_num
  exact ⟨by linarith, by linarith⟩

/-- Sign-boundary slope $2 / (c_p k) - 1$ (`eq01:boundary`, `main.tex` line 1002). -/
def signBoundarySlope (can : RockingCan) : ℝ := 2 / (can.cP * can.k) - 1
theorem signBoundarySlope_def (can : RockingCan) :
    can.signBoundarySlope = 2 / (can.cP * can.k) - 1 := by rfl

private lemma Bm2Approx_eq_signBoundarySlope (can : RockingCan) (Ψ₀ Θ₀ φ₀ : ℝ) :
    can.Bm2Approx Ψ₀ Θ₀ φ₀ = (can.k * can.cP / 2) * (can.signBoundarySlope * Ψ₀ - Θ₀) * φ₀ ^ 2 := by
  have hk := can.k_pos.ne'; have hcP := can.cP_pos.ne'
  rw [Bm2Approx_def, signBoundarySlope_def]
  field_simp [hk, hcP]; ring

/-- Leading-order sign of `Bm2Approx` (`eq01:b_sol_later` and `eq01:boundary`, `main.tex` lines
998–1003) for $\phi_0 \ne 0$: positive iff $\Theta_0 < (2/(c_p k) - 1)\Psi_0$, zero iff equal,
and negative iff $(2/(c_p k) - 1)\Psi_0 < \Theta_0$. -/
theorem Bm2Approx_sign_iff (can : RockingCan) (Ψ₀ Θ₀ : ℝ) {φ₀ : ℝ} (hφ : φ₀ ≠ 0) :
    (0 < can.Bm2Approx Ψ₀ Θ₀ φ₀ ↔ Θ₀ < can.signBoundarySlope * Ψ₀) ∧
      (can.Bm2Approx Ψ₀ Θ₀ φ₀ = 0 ↔ Θ₀ = can.signBoundarySlope * Ψ₀) ∧
      (can.Bm2Approx Ψ₀ Θ₀ φ₀ < 0 ↔ can.signBoundarySlope * Ψ₀ < Θ₀) := by
  have hc : 0 < (can.k * can.cP / 2) := div_pos can.k_mul_cP_pos two_pos
  have hp : 0 < φ₀ ^ 2 := sq_pos_of_ne_zero hφ
  rw [can.Bm2Approx_eq_signBoundarySlope]
  have hmul : ∀ x : ℝ, (can.k * can.cP / 2) * x * φ₀ ^ 2 = x * ((can.k * can.cP / 2) * φ₀ ^ 2) :=
    fun x ↦ by ring
  have hcp : 0 < (can.k * can.cP / 2) * φ₀ ^ 2 := mul_pos hc hp
  rw [hmul]
  refine ⟨(mul_pos_iff_of_pos_right hcp).trans sub_pos, ?_, ?_⟩
  · simp only [mul_eq_zero, hcp.ne', or_false]
    exact ⟨fun hmul ↦ (sub_eq_zero.mp hmul).symm, fun hmul ↦ by rw [hmul, sub_self]⟩
  · refine ⟨fun hmul ↦ ?_, fun hmul ↦ mul_neg_of_neg_of_pos (sub_neg.mpr hmul) hcp⟩
    by_contra hle; push Not at hle
    have hnn : 0 ≤ (can.signBoundarySlope * Ψ₀ - Θ₀) * ((can.k * can.cP / 2) * φ₀ ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hle) hcp.le
    linarith

end RockingCan

end AngleOfTurn

/-! ### Section 6.2: Contact Point Motion and Contact Locus Notes -/

section ContactPointMotion

/-- Non-dimensional planar contact-locus velocity $\Theta (-\sin\psi, \cos\psi)$
(`eq01:contact_point_velocity`). -/
def nondimContactLocusVel (ψ Θ : ℝ) : ℝ × ℝ := (-Θ * Real.sin ψ, Θ * Real.cos ψ)
theorem nondimContactLocusVel_def (ψ Θ : ℝ) :
    nondimContactLocusVel ψ Θ = (-Θ * Real.sin ψ, Θ * Real.cos ψ) := by rfl

namespace RockingCan

/-- Dimensional 3D contact locus velocity (`eq01:contact_locus`, `main.tex` line 1044):
$\vec{v}_l^{\mathcal{G}} = \vec{v}_G^{\mathcal{G}} +
\mathrm{R}_{\mathcal{B}\mathcal{G}}((\vec{\Omega}^{\mathcal{B}} -
\Theta \hat{\vec{z}}^{\mathcal{B}}) \times \vec{GP}^{\mathcal{B}})$. -/
def contactLocusVelG (can : RockingCan) (ψ φ dψ dφ dθ : ℝ) : Fin 3 → ℝ :=
  can.comVelocity ψ φ dψ dφ dθ + (rotBG ψ φ).mulVec (frameAngVel φ dψ dφ ⨯₃ can.contactVecB)
theorem contactLocusVelG_def (can : RockingCan) (ψ φ dψ dφ dθ : ℝ) :
    can.contactLocusVelG ψ φ dψ dφ dθ = can.comVelocity ψ φ dψ dφ dθ +
      (rotBG ψ φ).mulVec (frameAngVel φ dψ dφ ⨯₃ can.contactVecB) := by rfl

/-- Exact contact-locus velocity formula (`eq01:contact_point_velocity`, `main.tex` lines
1048–1050):
$\vec{v}_l^{\mathcal{G}} = (-R\dot{\theta}\sin\psi, R\dot{\theta}\cos\psi, 0)^{\mathsf{T}}$. -/
theorem contactLocusVelG_eq (can : RockingCan) (ψ φ dψ dφ dθ : ℝ) :
    can.contactLocusVelG ψ φ dψ dφ dθ =
      ![-can.radius * dθ * Real.sin ψ, can.radius * dθ * Real.cos ψ, 0] := by
  ext i; fin_cases i <;>
    simp [contactLocusVelG_def, comVelocity_def, rotBG_def, rotGB_def, rotIB_def, rotGI_def,
      frameAngVel_def, contactVecB_def, cross_apply] <;>
    ring

/-- Dimensional equivalence between `contactLocusVelG` and `nondimContactLocusVel` for the planar
$(x, y)$ components. -/
theorem contactLocusVelG_eq_nondim (can : RockingCan) (ψ φ Ψ Φ Θ : ℝ) :
    (can.contactLocusVelG ψ φ (Ψ / can.timeScale) (Φ / can.timeScale) (Θ / can.timeScale) 0,
     can.contactLocusVelG ψ φ (Ψ / can.timeScale) (Φ / can.timeScale) (Θ / can.timeScale) 1) =
      ((can.radius / can.timeScale) * (nondimContactLocusVel ψ Θ).1,
       (can.radius / can.timeScale) * (nondimContactLocusVel ψ Θ).2) := by
  rw [can.contactLocusVelG_eq, nondimContactLocusVel_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq]
  constructor <;> ring

end RockingCan

/-- Circular contact-locus curve $(-\cos\psi + C_{xl}, -\sin\psi + C_{yl})$ correcting the
printed $+ \sin\psi$ sign error in `eq01:contact_pt_inner` and `eq01:contact_pt_outer`. -/
def contactLocusCurve (Cxl Cyl ψ : ℝ) : ℝ × ℝ := (-Real.cos ψ + Cxl, -Real.sin ψ + Cyl)
theorem contactLocusCurve_def (Cxl Cyl ψ : ℝ) :
    contactLocusCurve Cxl Cyl ψ = (-Real.cos ψ + Cxl, -Real.sin ψ + Cyl) := by rfl

/-- The contact-locus curve lies on the unit circle centered at $(C_{xl}, C_{yl})$. -/
theorem contactLocusCurve_mem_unitCircle (Cxl Cyl ψ : ℝ) :
    ((contactLocusCurve Cxl Cyl ψ).1 - Cxl) ^ 2 + ((contactLocusCurve Cxl Cyl ψ).2 - Cyl) ^ 2 =
      1 := by
  rw [contactLocusCurve_def]
  simp only [add_sub_cancel_right, neg_sq]
  exact Real.cos_sq_add_sin_sq ψ

/-- Chain-rule differentiation of `contactLocusCurve` recovers `nondimContactLocusVel` with
$\Theta = -\psi'$. -/
theorem hasDerivAt_contactLocusCurve {ψ : ℝ → ℝ} {Cxl Cyl dψ t : ℝ} (hψ : HasDerivAt ψ dψ t) :
    HasDerivAt (fun τ ↦ (contactLocusCurve Cxl Cyl (ψ τ)).1)
        (nondimContactLocusVel (ψ t) (-dψ)).1 t ∧
      HasDerivAt (fun τ ↦ (contactLocusCurve Cxl Cyl (ψ τ)).2)
        (nondimContactLocusVel (ψ t) (-dψ)).2 t := by
  rw [nondimContactLocusVel_def]
  constructor
  · have h1 := (((Real.hasDerivAt_cos (ψ t)).comp t hψ).neg).add_const Cxl
    refine h1.congr_deriv ?_
    simp only [neg_neg, neg_mul]; ring
  · have h2 := (((Real.hasDerivAt_sin (ψ t)).comp t hψ).neg).add_const Cyl
    refine h2.congr_deriv ?_
    simp only [neg_mul]; ring

/-- True inner contact-locus trajectory (`contactLocusCurve` composed with `innerPsiTrue`). -/
def contactLocusInnerTrue (aP I s Cψ Cxl Cyl T : ℝ) : ℝ × ℝ :=
  contactLocusCurve Cxl Cyl (innerPsiTrue aP I s Cψ T)
theorem contactLocusInnerTrue_def (aP I s Cψ Cxl Cyl T : ℝ) :
    contactLocusInnerTrue aP I s Cψ Cxl Cyl T =
      contactLocusCurve Cxl Cyl (innerPsiTrue aP I s Cψ T) := by rfl

/-- True outer precession antiderivative (`main.tex` line 1073 corrected with $I^{-3/2}$):
$\psi_{\mathrm{out}}(t) = 2 \epsilon^{1/2} s \sqrt{a_p + 1}
\left(\frac{t}{I(I - t^2)} + \frac{\mathrm{artanh}(t/\sqrt{I})}{I^{3/2}}\right) + C_\psi$. -/
def outerPsiTrue (ε aP I s Cψ t : ℝ) : ℝ :=
  2 * Real.sqrt ε * s * Real.sqrt (aP + 1) *
    (t / (I * (I - t ^ 2)) + Real.artanh (t / Real.sqrt I) / I ^ (3 / 2 : ℝ)) + Cψ
theorem outerPsiTrue_def (ε aP I s Cψ t : ℝ) : outerPsiTrue ε aP I s Cψ t =
    2 * Real.sqrt ε * s * Real.sqrt (aP + 1) *
      (t / (I * (I - t ^ 2)) + Real.artanh (t / Real.sqrt I) / I ^ (3 / 2 : ℝ)) + Cψ := by rfl

/-- True outer contact-locus trajectory (`contactLocusCurve` composed with `outerPsiTrue`). -/
def contactLocusOuterTrue (ε aP I s Cψ Cxl Cyl t : ℝ) : ℝ × ℝ :=
  contactLocusCurve Cxl Cyl (outerPsiTrue ε aP I s Cψ t)
theorem contactLocusOuterTrue_def (ε aP I s Cψ Cxl Cyl t : ℝ) :
    contactLocusOuterTrue ε aP I s Cψ Cxl Cyl t =
      contactLocusCurve Cxl Cyl (outerPsiTrue ε aP I s Cψ t) := by rfl

/-- Exact inner contact-locus derivative matching `nondimContactLocusVel` with
$\Theta = -\psi'(T)$ (`0 < aP`, `0 < I`). -/
theorem hasDerivAt_contactLocusInnerTrue {aP I : ℝ} (haP : 0 < aP) (hI : 0 < I)
    (s Cψ Cxl Cyl T : ℝ) :
    HasDerivAt (fun τ ↦ (contactLocusInnerTrue aP I s Cψ Cxl Cyl τ).1)
        (nondimContactLocusVel (innerPsiTrue aP I s Cψ T) (-innerPsiDeriv aP I s T)).1 T ∧
      HasDerivAt (fun τ ↦ (contactLocusInnerTrue aP I s Cψ Cxl Cyl τ).2)
        (nondimContactLocusVel (innerPsiTrue aP I s Cψ T) (-innerPsiDeriv aP I s T)).2 T :=
  hasDerivAt_contactLocusCurve (hasDerivAt_innerPsiTrue haP hI s Cψ T)

/-- Exact outer precession derivative (`eq01:dpsi_outer_contact`, `main.tex` line 1069):
$\psi_{\mathrm{out}}'(t) = \frac{4 \epsilon^{1/2} s \sqrt{a_p + 1}}{(I - t^2)^2}$
on $|t| < \sqrt{I}$ (`0 < I`). -/
theorem hasDerivAt_outerPsiTrue (ε aP : ℝ) {I t : ℝ} (hI : 0 < I) (ht : |t| < Real.sqrt I)
    (s Cψ : ℝ) :
    HasDerivAt (outerPsiTrue ε aP I s Cψ)
      (4 * Real.sqrt ε * s * Real.sqrt (aP + 1) / (I - t ^ 2) ^ 2) t := by
  have hsI : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI
  have ht2 : t ^ 2 < I := by
    have hsq := sq_lt_sq' (abs_lt.mp ht).1 (abs_lt.mp ht).2
    rwa [Real.sq_sqrt hI.le] at hsq
  have hIt : I - t ^ 2 ≠ 0 := (sub_pos.mpr ht2).ne'
  have hmem : t / Real.sqrt I ∈ Set.Ioo (-1 : ℝ) 1 := by
    have hdiv : |t / Real.sqrt I| < 1 := by
      rw [abs_div, abs_of_pos hsI]
      exact (div_lt_one hsI).mpr ht
    exact abs_lt.mp hdiv
  have hrpow : I ^ (3 / 2 : ℝ) = I * Real.sqrt I := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hI, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have h1 : HasDerivAt (fun u : ℝ ↦ u / (I * (I - u ^ 2)))
      ((I * (I + t ^ 2)) / (I * (I - t ^ 2)) ^ 2) t := by
    have hd : HasDerivAt (fun u : ℝ ↦ I * (I - u ^ 2)) (-2 * I * t) t := by
      convert (((hasDerivAt_const t I).sub (hasDerivAt_pow 2 t)).const_mul I) using 1
      ring
    refine ((hasDerivAt_id' t).div hd (mul_ne_zero hI.ne' hIt)).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.artanh (u / Real.sqrt I) / I ^ (3 / 2 : ℝ))
      (((1 - (t / Real.sqrt I) ^ 2)⁻¹ * (1 / Real.sqrt I)) / (I * Real.sqrt I)) t := by
    have harg : HasDerivAt (fun u : ℝ ↦ u / Real.sqrt I) (1 / Real.sqrt I) t := by
      simpa using (hasDerivAt_id' t).div_const (Real.sqrt I)
    rw [hrpow]
    exact (harg.artanh hmem).div_const (I * Real.sqrt I)
  have hsum := (((h1.add h2).const_mul (2 * Real.sqrt ε * s * Real.sqrt (aP + 1))).add_const Cψ)
  refine hsum.congr_deriv ?_
  have hsqI : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI.le
  have h2' : (1 - (t / Real.sqrt I) ^ 2)⁻¹ * (1 / Real.sqrt I) / (I * Real.sqrt I) =
      1 / (I * (I - t ^ 2)) := by
    rw [div_pow, hsqI]
    field_simp [hsI.ne', hI.ne', hIt]
    exact hsqI.symm
  rw [h2']
  field_simp [hI.ne', hIt]; ring

/-- Exact outer contact-locus derivative matching `nondimContactLocusVel` with
$\Theta = -\psi_{\mathrm{out}}'(t)$ on $|t| < \sqrt{I}$ (`0 < I`). -/
theorem hasDerivAt_contactLocusOuterTrue (ε aP : ℝ) {I t : ℝ} (hI : 0 < I)
    (ht : |t| < Real.sqrt I) (s Cψ Cxl Cyl : ℝ) :
    let dψ := 4 * Real.sqrt ε * s * Real.sqrt (aP + 1) / (I - t ^ 2) ^ 2
    HasDerivAt (fun u ↦ (contactLocusOuterTrue ε aP I s Cψ Cxl Cyl u).1)
        (nondimContactLocusVel (outerPsiTrue ε aP I s Cψ t) (-dψ)).1 t ∧
      HasDerivAt (fun u ↦ (contactLocusOuterTrue ε aP I s Cψ Cxl Cyl u).2)
        (nondimContactLocusVel (outerPsiTrue ε aP I s Cψ t) (-dψ)).2 t :=
  hasDerivAt_contactLocusCurve (hasDerivAt_outerPsiTrue ε aP hI ht s Cψ)

/-- Signed angular orientation along `contactLocusCurve Cxl Cyl ∘ ψ`: positive
$((x - C_{xl}) y' - (y - C_{yl}) x' = \psi'(t))$ when $\psi'(t) > 0$ (anticlockwise in $(x, y)$)
and negative when $\psi'(t) < 0$ (clockwise in $(x, y)$). Note that the paper text (`main.tex` line
1084) adopts the opposite convention on $s > 0$ matching its printed $+\sin\psi$ typo. -/
theorem contactLocusCurve_orientation (Cxl Cyl : ℝ) {ψ : ℝ → ℝ} {dψ t : ℝ}
    (hψ : HasDerivAt ψ dψ t) :
    let x := fun u ↦ (contactLocusCurve Cxl Cyl (ψ u)).1
    let y := fun u ↦ (contactLocusCurve Cxl Cyl (ψ u)).2
    (x t - Cxl) * deriv y t - (y t - Cyl) * deriv x t = dψ := by
  obtain ⟨hx, hy⟩ := hasDerivAt_contactLocusCurve (Cxl := Cxl) (Cyl := Cyl) hψ
  dsimp only
  rw [hx.deriv, hy.deriv, contactLocusCurve_def, nondimContactLocusVel_def]
  simp only [add_sub_cancel_right]
  have hsc := Real.cos_sq_add_sin_sq (ψ t)
  linear_combination dψ * hsc

/-- Sign of the inner angular rate (`main.tex` line 1084): $0 < s \implies \psi'(T) > 0$ and
$s < 0 \implies \psi'(T) < 0$ (`0 < aP`, `0 < I`). -/
theorem innerPsiDeriv_sign_iff {aP I : ℝ} (haP : 0 < aP) (hI : 0 < I) (s T : ℝ) :
    (0 < innerPsiDeriv aP I s T ↔ 0 < s) ∧ (innerPsiDeriv aP I s T < 0 ↔ s < 0) := by
  have hnum : 0 < Real.sqrt (aP + 1) := Real.sqrt_pos.mpr (by linarith)
  have hden : 0 < aP / I + I * T ^ 2 := by positivity
  rw [innerPsiDeriv_def]
  constructor
  · rw [div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hnum]
  · constructor
    · intro hd
      have hm : Real.sqrt (aP + 1) * s < 0 := by
        by_contra hge
        have hge' : 0 ≤ Real.sqrt (aP + 1) * s := le_of_not_gt hge
        have : 0 ≤ Real.sqrt (aP + 1) * s / (aP / I + I * T ^ 2) := div_nonneg hge' hden.le
        linarith
      by_contra hs0
      have hs' : 0 ≤ s := le_of_not_gt hs0
      have := mul_nonneg hnum.le hs'
      linarith
    · intro hs
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hnum hs) hden

/-- Printed Section 6.2 inner contact-locus curve (`main.tex` lines 1061–1062) with $+ \sin\psi$
instead of $- \sin\psi$ has the opposite $y$-derivative from `nondimContactLocusVel ψ (-dψ)`
whenever `cos ψ ≠ 0`. -/
theorem printed_contactLocusInner_deriv_ne {aP I : ℝ} (haP : 0 < aP) (hI : 0 < I)
    {s : ℝ} (hs : s ≠ 0) (Cψ Cyl T : ℝ)
    (hcos : Real.cos (innerPsiTrue aP I s Cψ T) ≠ 0) :
    let yPrinted := fun τ ↦ Real.sin (innerPsiTrue aP I s Cψ τ) + Cyl
    deriv yPrinted T = -(nondimContactLocusVel (innerPsiTrue aP I s Cψ T)
      (-innerPsiDeriv aP I s T)).2 ∧
      deriv yPrinted T ≠ (nondimContactLocusVel (innerPsiTrue aP I s Cψ T)
        (-innerPsiDeriv aP I s T)).2 := by
  intro yPrinted
  have hy := (((Real.hasDerivAt_sin (innerPsiTrue aP I s Cψ T)).comp T
    (hasDerivAt_innerPsiTrue haP hI s Cψ T)).add_const Cyl)
  have hdy : deriv yPrinted T =
      Real.cos (innerPsiTrue aP I s Cψ T) * innerPsiDeriv aP I s T := hy.deriv
  have hvel : (nondimContactLocusVel (innerPsiTrue aP I s Cψ T)
      (-innerPsiDeriv aP I s T)).2 =
      -(Real.cos (innerPsiTrue aP I s Cψ T) * innerPsiDeriv aP I s T) := by
    rw [nondimContactLocusVel_def]; ring
  have hne : innerPsiDeriv aP I s T ≠ 0 := by
    rw [innerPsiDeriv_def]
    exact div_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (by linarith)).ne' hs)
      (by positivity)
  have hprod : Real.cos (innerPsiTrue aP I s Cψ T) * innerPsiDeriv aP I s T ≠ 0 :=
    mul_ne_zero hcos hne
  refine ⟨by rw [hdy, hvel, neg_neg], fun h ↦ hprod ?_⟩
  rw [hdy, hvel] at h
  linarith

/-- Explicit printed outer $\psi$ formula (`main.tex` line 1073) missing the $I^{-3/2}$ factor
on $\mathrm{artanh}(t / \sqrt{I})$. -/
def printedOuterPsi (ε aP I s Cψ t : ℝ) : ℝ :=
  2 * Real.sqrt ε * s * Real.sqrt (aP + 1) *
    (t / (I * (I - t ^ 2)) + Real.artanh (t / Real.sqrt I)) + Cψ
theorem printedOuterPsi_def (ε aP I s Cψ t : ℝ) : printedOuterPsi ε aP I s Cψ t =
    2 * Real.sqrt ε * s * Real.sqrt (aP + 1) *
      (t / (I * (I - t ^ 2)) + Real.artanh (t / Real.sqrt I)) + Cψ := by rfl

/-- Printed Section 6.2 outer contact-locus curve (`main.tex` lines 1078–1079) with $+ \sin\psi$
instead of $- \sin\psi$ has the opposite $y$-derivative from `nondimContactLocusVel` at $t = 0$
(`Cψ = 0`, `0 < ε`, `0 < aP`, `0 < I`, `s ≠ 0`). -/
theorem printed_contactLocusOuter_deriv_ne {ε aP I s : ℝ} (hε : 0 < ε) (haP : 0 < aP)
    (hI : 0 < I) (hs : s ≠ 0) (Cyl : ℝ) :
    let dψ := 4 * Real.sqrt ε * s * Real.sqrt (aP + 1) / I ^ 2
    let yPrinted := fun t ↦ Real.sin (outerPsiTrue ε aP I s 0 t) + Cyl
    deriv yPrinted 0 = -(nondimContactLocusVel (outerPsiTrue ε aP I s 0 0) (-dψ)).2 ∧
      deriv yPrinted 0 ≠ (nondimContactLocusVel (outerPsiTrue ε aP I s 0 0) (-dψ)).2 := by
  intro dψ yPrinted
  have hpsi0 : outerPsiTrue ε aP I s 0 0 = 0 := by simp [outerPsiTrue_def]
  have hd := hasDerivAt_outerPsiTrue ε aP hI (t := 0) (by simpa using Real.sqrt_pos.mpr hI) s 0
  rw [zero_pow two_ne_zero, sub_zero] at hd
  have hy := (((Real.hasDerivAt_sin (outerPsiTrue ε aP I s 0 0)).comp 0 hd).add_const Cyl)
  have hdy : deriv yPrinted 0 = dψ := by
    simpa [yPrinted, hpsi0, dψ] using hy.deriv
  have hvel : (nondimContactLocusVel (outerPsiTrue ε aP I s 0 0) (-dψ)).2 = -dψ := by
    rw [nondimContactLocusVel_def, hpsi0, Real.cos_zero]; ring
  have hd0 : dψ ≠ 0 := by
    dsimp only [dψ]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Real.sqrt_pos.mpr hε).ne') hs) (Real.sqrt_pos.mpr (by linarith)).ne') (pow_ne_zero 2 hI.ne')
  refine ⟨by rw [hdy, hvel, neg_neg], fun h ↦ hd0 ?_⟩
  rw [hdy, hvel] at h
  linarith

/-- Counterexample witnessing the missing $I^{-3/2}$ factor in `main.tex` line 1073 at $t = 0$:
the derivative of `printedOuterPsi` disagrees with `eq01:dpsi_outer_contact` whenever
$\epsilon > 0$, $a_p > 0$, $s \ne 0$, $I > 0$, $I \ne 1$. -/
theorem printedOuterPsi_deriv_ne {ε aP I s : ℝ} (hε : 0 < ε) (haP : 0 < aP) (hI : 0 < I)
    (hI1 : I ≠ 1) (hs : s ≠ 0) (Cψ : ℝ) :
    deriv (printedOuterPsi ε aP I s Cψ) 0 ≠
      4 * Real.sqrt ε * s * Real.sqrt (aP + 1) / (I - (0 : ℝ) ^ 2) ^ 2 := by
  have hsI : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI
  have h1 : HasDerivAt (fun u : ℝ ↦ u / (I * (I - u ^ 2))) (1 / I ^ 2) 0 := by
    have hd : HasDerivAt (fun u : ℝ ↦ I * (I - u ^ 2)) 0 0 := by
      convert (((hasDerivAt_const (0 : ℝ) I).sub (hasDerivAt_pow 2 0)).const_mul I) using 1
      ring
    have hI0 : I * (I - (0 : ℝ) ^ 2) ≠ 0 := by simp [hI.ne']
    refine ((hasDerivAt_id' (0 : ℝ)).div hd hI0).congr_deriv ?_
    field_simp [hI.ne']; ring
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.artanh (u / Real.sqrt I)) (1 / Real.sqrt I) 0 := by
    have harg : HasDerivAt (fun u : ℝ ↦ u / Real.sqrt I) (1 / Real.sqrt I) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).div_const (Real.sqrt I)
    simpa using harg.artanh (by norm_num : (0 : ℝ) / Real.sqrt I ∈ Set.Ioo (-1 : ℝ) 1)
  have hd : HasDerivAt (printedOuterPsi ε aP I s Cψ)
      (2 * Real.sqrt ε * s * Real.sqrt (aP + 1) * (1 / I ^ 2 + 1 / Real.sqrt I)) 0 := by
    rw [show printedOuterPsi ε aP I s Cψ = fun u ↦ 2 * Real.sqrt ε * s * Real.sqrt (aP + 1) *
        (u / (I * (I - u ^ 2)) + Real.artanh (u / Real.sqrt I)) + Cψ from
      funext (printedOuterPsi_def ε aP I s Cψ)]
    exact ((h1.add h2).const_mul _).add_const Cψ
  rw [hd.deriv, zero_pow two_ne_zero, sub_zero]
  intro h
  have hpref : 2 * Real.sqrt ε * s * Real.sqrt (aP + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hε).ne') hs)
      (Real.sqrt_pos.mpr (by linarith)).ne'
  have hfrac : 1 / I ^ 2 + 1 / Real.sqrt I = 2 / I ^ 2 := by
    apply mul_left_cancel₀ hpref
    linear_combination h
  have hsqrt : Real.sqrt I = I ^ 2 := by
    have hinv : (Real.sqrt I)⁻¹ = (I ^ 2)⁻¹ := by
      rw [one_div, one_div] at hfrac
      linear_combination hfrac
    exact inv_injective hinv
  have hsq : I = I ^ 4 := by
    calc I = Real.sqrt I ^ 2 := (Real.sq_sqrt hI.le).symm
      _ = (I ^ 2) ^ 2 := by rw [hsqrt]
      _ = I ^ 4 := by ring
  have hcub : I ^ 3 = 1 := mul_left_cancel₀ hI.ne' (by linarith)
  have hfact : (I - 1) * (I ^ 2 + I + 1) = 0 := by linarith
  have hpos2 : 0 < I ^ 2 + I + 1 := by positivity
  rcases mul_eq_zero.mp hfact with h0 | h0
  · exact hI1 (sub_eq_zero.mp h0)
  · linarith

end ContactPointMotion

/-! ### Section 6.3: Coefficient of Friction and Uniform Solid Cylinder Optimization -/

section FrictionRatio

namespace RockingCan

/-- Non-dimensional Coulomb friction ratio $|\vec{F}| / N$ (`eq01:friction_short`, `main.tex`
lines 1129–1134). -/
def nondimFrictionRatio (can : RockingCan) (dΨ dΘ dΦ Ψ Θ Φ φ : ℝ) : ℝ :=
  Real.sqrt (can.nondimAccelL dΦ Φ Ψ Θ φ ^ 2 + can.nondimAccelM dΨ dΘ Φ Ψ φ ^ 2) /
    can.nondimNormalForce dΦ Φ φ
theorem nondimFrictionRatio_def (can : RockingCan) (dΨ dΘ dΦ Ψ Θ Φ φ : ℝ) :
    can.nondimFrictionRatio dΨ dΘ dΦ Ψ Θ Φ φ =
      Real.sqrt (can.nondimAccelL dΦ Φ Ψ Θ φ ^ 2 + can.nondimAccelM dΨ dΘ Φ Ψ φ ^ 2) /
        can.nondimNormalForce dΦ Φ φ := by rfl

/-- Exact equivalence between `nondimFrictionRatio` and the dimensional Coulomb ratio
$\sqrt{F_x^2 + F_y^2} / N$ (`eq01:friction_short`). -/
theorem nondimFrictionRatio_eq_dim (can : RockingCan) (ψ φ dΨ dΘ dΦ Ψ Θ Φ : ℝ) :
    let dψ := Ψ / can.timeScale; let dφ := Φ / can.timeScale; let dθ := Θ / can.timeScale
    let ddψ := dΨ / can.timeScale ^ 2; let ddφ := dΦ / can.timeScale ^ 2
    let ddθ := dΘ / can.timeScale ^ 2
    Real.sqrt (can.contactForceX ψ φ dψ dφ dθ ddψ ddφ ddθ ^ 2 +
        can.contactForceY ψ φ dψ dφ dθ ddψ ddφ ddθ ^ 2) / can.normalForce φ dφ ddφ =
      can.nondimFrictionRatio dΨ dΘ dΦ Ψ Θ Φ φ := by
  intro dψ dφ dθ ddψ ddφ ddθ
  have hm := can.mass_pos; have hg := can.gravity_pos
  rw [can.contactForce_sq_add_sq, can.accelCoeffL_eq_gravity_mul_nondimAccelL,
    can.accelCoeffM_eq_gravity_mul_nondimAccelM,
    can.normalForce_eq_mass_mul_gravity_mul_nondimNormalForce, nondimFrictionRatio_def]
  have hsq : can.mass ^ 2 *
      ((can.gravity * can.nondimAccelL dΦ Φ Ψ Θ φ) ^ 2 +
        (can.gravity * can.nondimAccelM dΨ dΘ Φ Ψ φ) ^ 2) =
      (can.mass * can.gravity) ^ 2 *
        (can.nondimAccelL dΦ Φ Ψ Θ φ ^ 2 + can.nondimAccelM dΨ dΘ Φ Ψ φ ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hm hg).le]
  have hmg : can.mass * can.gravity ≠ 0 := (mul_pos hm hg).ne'
  field_simp [hmg]

/-- Dimensional formula $h / a_p = m R H / (A + m H^2)$ (`eq01:required_friction`). -/
theorem h_div_aP_eq_dim (can : RockingCan) :
    can.h / can.aP = can.mass * can.radius * can.halfHeight /
      (can.transverseInertia + can.mass * can.halfHeight ^ 2) := by
  rw [can.h_def, can.aP_eq_dim]
  have hm := can.mass_pos.ne'; have hR := can.radius_pos.ne'
  have hden : can.transverseInertia + can.mass * can.halfHeight ^ 2 ≠ 0 :=
    (add_pos can.transverseInertia_pos
      (mul_pos can.mass_pos (sq_pos_of_pos can.halfHeight_pos))).ne'
  field_simp [hm, hR, hden]

/-- Benchmark value on `nondimBenchmarkCan` matching `0.508` in `main.tex` lines 1137 and 1147. -/
theorem nondimBenchmarkCan_h_div_aP :
    nondimBenchmarkCan.h / nondimBenchmarkCan.aP ∈ Set.Ioo 0.508 0.509 := by
  rw [h_def, aP_def, a_def, h_def]; simp; norm_num

/-- SI benchmark value on `benchmarkCan`: $h / a_p \in (0.439, 0.440)$. -/
theorem benchmarkCan_h_div_aP :
    benchmarkCan.h / benchmarkCan.aP ∈ Set.Ioo 0.439 0.440 := by
  rw [h_def, aP_def, a_def, h_def]; simp; norm_num

private lemma tendsto_sqrt_nhdsGT_zero :
    Filter.Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  have h0 : Filter.Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [Real.sqrt_zero] using Real.continuous_sqrt.tendsto (0 : ℝ)
  exact tendsto_nhdsWithin_iff.mpr
    ⟨h0.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ h ↦ Real.sqrt_pos.mpr h⟩

private lemma tendsto_mul_R_nhdsGT (R : ℝ) (hR : 0 < R) :
    Filter.Tendsto (fun x : ℝ ↦ x * R) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  have h0 : Filter.Tendsto (fun x : ℝ ↦ x * R) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have ht : Filter.Tendsto (fun x : ℝ ↦ x * R) (𝓝 (0 : ℝ)) (𝓝 (0 * R)) :=
      Filter.Tendsto.mul_const R Filter.tendsto_id
    rwa [zero_mul] at ht
  exact tendsto_nhdsWithin_iff.mpr
    ⟨h0.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ mul_pos hx hR⟩

private lemma tendsto_mul_log_mul_nhdsGT_zero (R : ℝ) (hR : 0 < R) :
    Filter.Tendsto (fun x : ℝ ↦ x * Real.log (x * R)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hR_ne : R ≠ 0 := hR.ne'
  have h0 : Filter.Tendsto (fun y : ℝ ↦ y * Real.log y) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [mul_comm] using Real.continuous_mul_log.tendsto (0 : ℝ)
  have hcomp := (h0.comp ((tendsto_mul_R_nhdsGT R hR).mono_right nhdsWithin_le_nhds)).div_const R
  rw [zero_div] at hcomp
  refine hcomp.congr fun x ↦ ?_
  dsimp only [Function.comp_apply]
  field_simp [hR_ne]

private lemma tendsto_sin_div_mul_nhdsGT_zero (R : ℝ) (hR : 0 < R) :
    Filter.Tendsto (fun x : ℝ ↦ Real.sin (x * R) / x) (𝓝[>] (0 : ℝ)) (𝓝 R) := by
  have hsl : Filter.Tendsto (slope Real.sin 0) (𝓝[≠] (0 : ℝ)) (𝓝 (Real.cos 0)) :=
    (Real.hasDerivAt_sin 0).tendsto_slope
  rw [Real.cos_zero] at hsl
  have hmap : Filter.Tendsto (fun x : ℝ ↦ x * R) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    (tendsto_mul_R_nhdsGT R hR).mono_right (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)
  have hcomp := (hsl.comp hmap).const_mul R
  rw [mul_one] at hcomp
  refine hcomp.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun x hx ↦ ?_)
  have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
  change R * slope Real.sin 0 (x * R) = Real.sin (x * R) / x
  rw [slope_def_field, Real.sin_zero, sub_zero, sub_zero]
  field_simp [hx0, hR.ne']

private lemma tendsto_cos_sub_one_div_nhdsGT_zero (R : ℝ) (hR : 0 < R) :
    Filter.Tendsto (fun x : ℝ ↦ (Real.cos (x * R) - 1) / x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsl : Filter.Tendsto (slope Real.cos 0) (𝓝[≠] (0 : ℝ)) (𝓝 (-Real.sin 0)) :=
    (Real.hasDerivAt_cos 0).tendsto_slope
  rw [Real.sin_zero, neg_zero] at hsl
  have hmap : Filter.Tendsto (fun x : ℝ ↦ x * R) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    (tendsto_mul_R_nhdsGT R hR).mono_right (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)
  have hcomp := (hsl.comp hmap).const_mul R
  rw [mul_zero] at hcomp
  refine hcomp.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun x hx ↦ ?_)
  have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
  change R * slope Real.cos 0 (x * R) = (Real.cos (x * R) - 1) / x
  rw [slope_def_field, Real.cos_zero, sub_zero]
  field_simp [hx0, hR.ne']

/-- Leading-order inner-region friction ratio limit (`eq01:required_friction`, `main.tex` line
1143): as $\epsilon \to 0^+$, $|\vec{F}| / N \to h / a_p$ along the inner solution at fixed
$I > 0$, $|s| = 1$, $\zeta \in \mathbb{R}$, $T \in \mathbb{R}$. -/
theorem tendsto_innerFrictionRatio (can : RockingCan) {I s : ℝ} (hI : 0 < I) (hs : |s| = 1)
    (ζ T : ℝ) :
    let φ : ℝ → ℝ := fun ε ↦ Real.sqrt ε * innerMatchedPhi can.aP I T
    let Φ : ℝ := innerPhiDeriv can.aP I T / Real.sqrt (can.aP + 1)
    let Ψ : ℝ → ℝ := fun ε ↦ can.psiSeriesTrunc (ζ * Real.sqrt ε) (s * Real.sqrt ε) (φ ε)
    let Θ : ℝ → ℝ := fun ε ↦ can.thetaSeriesTrunc (ζ * Real.sqrt ε) (s * Real.sqrt ε) (φ ε)
    let dΦ : ℝ → ℝ := fun ε ↦ can.nondimPhiRHS (Ψ ε) (Θ ε) (φ ε)
    let dΨ : ℝ → ℝ := fun ε ↦ can.nondimPsiRHS (Ψ ε) (Θ ε) Φ (φ ε) / Real.sin (φ ε)
    let dΘ : ℝ → ℝ := fun ε ↦ can.nondimThetaRHS (Ψ ε) (Θ ε) Φ (φ ε) / Real.sin (φ ε)
    Filter.Tendsto (fun ε ↦ can.nondimFrictionRatio (dΨ ε) (dΘ ε) (dΦ ε) (Ψ ε) (Θ ε) Φ (φ ε))
      (𝓝[>] 0) (𝓝 (can.h / can.aP)) := by
  intro φ Φ Ψ Θ dΦ dΨ dΘ
  let R : ℝ := innerMatchedPhi can.aP I T
  have hR_pos : 0 < R := by
    rw [show R = innerMatchedPhi can.aP I T from rfl, innerMatchedPhi_def]
    exact Real.sqrt_pos.mpr (by positivity [can.aP_pos])
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  have haP1 : 0 < can.aP + 1 := by linarith [can.aP_pos]
  let S : ℝ → ℝ := fun x ↦ Real.sin (x * R) / x
  let C1 : ℝ → ℝ := fun x ↦ (Real.cos (x * R) - 1) / x
  let U : ℝ → ℝ := fun x ↦ x * can.psiSeriesTrunc (ζ * x) (s * x) (x * R)
  let Psum : ℝ → ℝ := fun x ↦
    can.psiSeriesTrunc (ζ * x) (s * x) (x * R) + can.thetaSeriesTrunc (ζ * x) (s * x) (x * R)
  let Dse : ℝ → ℝ := fun x ↦
    (((can.aP - can.cP) * S x * (1 + x * C1 x) + can.cP * S x) * U x ^ 2 -
      can.h * (3 * C1 x + 2 * x * C1 x ^ 2) * U x ^ 2 -
      (can.cP * x * S x + can.h * (1 + x * C1 x)) * Psum x * U x +
      x * (can.h * x * S x - (1 + x * C1 x))) / (can.aP + 1)
  let Lse : ℝ → ℝ := fun x ↦
    -(x * S x + can.h * (1 + x * C1 x)) * Dse x -
      (C1 x * U x ^ 2 - can.h * S x * U x ^ 2 + Psum x * U x) -
      x * ((1 + x * C1 x) - can.h * x * S x) * Φ ^ 2
  let Mse : ℝ → ℝ := fun x ↦
    -x * can.k * Φ * (can.a * U x * S x + can.c * can.h * (U x * C1 x + Psum x))
  let Nse : ℝ → ℝ := fun x ↦
    x + Dse x * ((1 + x * C1 x) - can.h * x * S x) -
      x * Φ ^ 2 * (x * S x + can.h * (1 + x * C1 x))
  have hS : Filter.Tendsto S (𝓝[>] (0 : ℝ)) (𝓝 R) := tendsto_sin_div_mul_nhdsGT_zero R hR_pos
  have hC1 : Filter.Tendsto C1 (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_cos_sub_one_div_nhdsGT_zero R hR_pos
  have hlog : Filter.Tendsto (fun x : ℝ ↦ x * Real.log (x * R)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_mul_log_mul_nhdsGT_zero R hR_pos
  have hid : Filter.Tendsto (fun x : ℝ ↦ x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have hlog2 : Filter.Tendsto (fun x : ℝ ↦ x ^ 2 * Real.log (x * R)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hid.mul hlog
    rw [zero_mul] at h
    exact h.congr fun x ↦ by ring
  have hU : Filter.Tendsto U (𝓝[>] (0 : ℝ)) (𝓝 (s / R ^ 2)) := by
    have heq : U =ᶠ[𝓝[>] (0 : ℝ)] fun x ↦
        s / R ^ 2 - s * can.k * can.h / R * x + ζ * x ^ 2 +
          (-s * ((can.k * can.h) ^ 2 - can.k) / 2) * (x ^ 2 * Real.log (x * R)) +
          (-s * can.k * can.h * ((can.k * can.h) ^ 2 - can.k) / 6 * R) *
            (x * (x ^ 2 * Real.log (x * R))) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
      dsimp only [U]
      rw [can.psiSeriesTrunc_def, Psi00_def, PsiL0_def, PsiL1_def]
      field_simp [hx0, hR_ne]; ring
    have hlim : Filter.Tendsto (fun x : ℝ ↦
        s / R ^ 2 - s * can.k * can.h / R * x + ζ * x ^ 2 +
          (-s * ((can.k * can.h) ^ 2 - can.k) / 2) * (x ^ 2 * Real.log (x * R)) +
          (-s * can.k * can.h * ((can.k * can.h) ^ 2 - can.k) / 6 * R) *
            (x * (x ^ 2 * Real.log (x * R)))) (𝓝[>] (0 : ℝ)) (𝓝 (s / R ^ 2)) := by
      have hp1 := (tendsto_const_nhds (x := s / R ^ 2)).sub (hid.const_mul (s * can.k * can.h / R))
      have hp2 := hp1.add ((hid.pow 2).const_mul ζ)
      have hp3 := hp2.add (hlog2.const_mul (-s * ((can.k * can.h) ^ 2 - can.k) / 2))
      have hp4 := hp3.add
        ((hid.mul hlog2).const_mul (-s * can.k * can.h * ((can.k * can.h) ^ 2 - can.k) / 6 * R))
      simpa using hp4
    exact hlim.congr' heq.symm
  have hPsum : Filter.Tendsto Psum (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let c₀ : ℝ := can.Theta00 ζ s + Psi00 ζ
    let l₀ : ℝ := can.ThetaL0 s + can.PsiL0 s
    let l₁ : ℝ := can.ThetaL1 s + can.PsiL1 s
    have h1 : Psum =ᶠ[𝓝[>] (0 : ℝ)] fun x ↦
        (can.Theta00 (ζ * x) (s * x) + Psi00 (ζ * x)) +
          (can.ThetaL0 (s * x) + can.PsiL0 (s * x)) * Real.log (x * R) +
          (can.ThetaL1 (s * x) + can.PsiL1 (s * x)) * (x * R * Real.log (x * R)) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
      dsimp only [Psum]
      rw [can.psiSeriesTrunc_def, can.thetaSeriesTrunc_def]
      field_simp [hx0, hR_ne]; ring
    have heq : Psum =ᶠ[𝓝[>] (0 : ℝ)] fun x ↦
        c₀ * x + l₀ * (x * Real.log (x * R)) + (l₁ * R) * (x ^ 2 * Real.log (x * R)) := by
      refine h1.trans (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [c₀, l₀, l₁]
      rw [Psi00_def, PsiL0_def, PsiL1_def, Theta00_def, ThetaL0_def, ThetaL1_def,
        Psi00_def, PsiL0_def, PsiL1_def, Theta00_def, ThetaL0_def, ThetaL1_def]
      ring
    have hlim : Filter.Tendsto (fun x : ℝ ↦
        c₀ * x + l₀ * (x * Real.log (x * R)) + (l₁ * R) * (x ^ 2 * Real.log (x * R)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((hid.const_mul c₀).add (hlog.const_mul l₀)).add (hlog2.const_mul (l₁ * R))
    exact hlim.congr' heq.symm
  have hDlim : Filter.Tendsto Dse (𝓝[>] (0 : ℝ))
      (𝓝 (can.aP * R * (s / R ^ 2) ^ 2 / (can.aP + 1))) := by
    have hnum : Filter.Tendsto (fun x : ℝ ↦
        (((can.aP - can.cP) * S x * (1 + x * C1 x) + can.cP * S x) * U x ^ 2 -
          can.h * (3 * C1 x + 2 * x * C1 x ^ 2) * U x ^ 2 -
          (can.cP * x * S x + can.h * (1 + x * C1 x)) * Psum x * U x +
          x * (can.h * x * S x - (1 + x * C1 x))))
        (𝓝[>] (0 : ℝ)) (𝓝 (can.aP * R * (s / R ^ 2) ^ 2)) := by
      have ha2 : Filter.Tendsto (fun x ↦
          ((can.aP - can.cP) * S x * (1 + x * C1 x) + can.cP * S x) * U x ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (can.aP * R * (s / R ^ 2) ^ 2)) := by
        have h' := ((((hS.const_mul (can.aP - can.cP)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).add (hid.mul hC1))).add
          (hS.const_mul can.cP)).mul (hU.pow 2))
        convert h' using 2; ring
      have hb : Filter.Tendsto (fun x ↦
          can.h * (3 * C1 x + 2 * x * C1 x ^ 2) * U x ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h' := (((hC1.const_mul 3).add ((hid.const_mul 2).mul (hC1.pow 2))).const_mul can.h).mul
          (hU.pow 2)
        simpa using h'
      have hc : Filter.Tendsto (fun x ↦
          (can.cP * x * S x + can.h * (1 + x * C1 x)) * Psum x * U x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h' := ((((hid.const_mul can.cP).mul hS).add
          (((tendsto_const_nhds (x := (1 : ℝ))).add (hid.mul hC1)).const_mul can.h)).mul
          hPsum).mul hU
        simpa using h'
      have hd : Filter.Tendsto (fun x ↦ x * (can.h * x * S x - (1 + x * C1 x)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h' := hid.mul (((hid.const_mul can.h).mul hS).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).add (hid.mul hC1)))
        simpa using h'
      simpa using ((ha2.sub hb).sub hc).add hd
    exact hnum.div_const (can.aP + 1)
  let c0 : ℝ := R * (s / R ^ 2) ^ 2 / (can.aP + 1)
  have hc0_eq : c0 = 1 / ((can.aP + 1) * R ^ 3) := by
    dsimp only [c0]
    rw [div_pow, hs2]
    field_simp [hR_ne, haP1.ne']
  have hc0_pos : 0 < c0 := by
    rw [hc0_eq]; exact div_pos one_pos (mul_pos haP1 (pow_pos hR_pos 3))
  have hLlim : Filter.Tendsto Lse (𝓝[>] (0 : ℝ)) (𝓝 (can.h * c0)) := by
    have h1 := ((hid.mul hS).add (((tendsto_const_nhds (x := (1 : ℝ))).add
      (hid.mul hC1)).const_mul can.h)).neg.mul hDlim
    have h2 := ((hC1.mul (hU.pow 2)).sub ((hS.const_mul can.h).mul (hU.pow 2))).add (hPsum.mul hU)
    have h3 := (hid.mul (((tendsto_const_nhds (x := (1 : ℝ))).add (hid.mul hC1)).sub
      ((hid.const_mul can.h).mul hS))).mul_const (Φ ^ 2)
    have htot := (h1.sub h2).sub h3
    convert htot using 2
    dsimp only [c0]; field_simp [haP1.ne', hR_ne]; ring
  have hMlim : Filter.Tendsto Mse (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h' := (((hid.neg.const_mul can.k).mul_const Φ).mul
      (((hU.const_mul can.a).mul hS).add
        (((hU.mul hC1).add hPsum).const_mul (can.c * can.h))))
    have hfun : (fun x : ℝ ↦ can.k * -x * Φ *
        (can.a * U x * S x + can.c * can.h * (U x * C1 x + Psum x))) = Mse := by
      ext x; dsimp only [Mse]; ring
    rw [← hfun]
    simpa using h'
  have hNlim : Filter.Tendsto Nse (𝓝[>] (0 : ℝ)) (𝓝 (can.aP * c0)) := by
    have h1 := hid.add (hDlim.mul (((tendsto_const_nhds (x := (1 : ℝ))).add (hid.mul hC1)).sub
      ((hid.const_mul can.h).mul hS)))
    have h2 := (hid.mul_const (Φ ^ 2)).mul ((hid.mul hS).add
      (((tendsto_const_nhds (x := (1 : ℝ))).add (hid.mul hC1)).const_mul can.h))
    have htot := h1.sub h2
    convert htot using 2
    dsimp only [c0]; ring
  have hRatio_x : Filter.Tendsto
      (fun x ↦ Real.sqrt (Lse x ^ 2 + Mse x ^ 2) / Nse x) (𝓝[>] (0 : ℝ))
      (𝓝 (can.h / can.aP)) := by
    have hsq := ((Real.continuous_sqrt.tendsto _).comp ((hLlim.pow 2).add (hMlim.pow 2))).div
      hNlim (mul_pos can.aP_pos hc0_pos).ne'
    have hlim_eq : Real.sqrt ((can.h * c0) ^ 2 + 0 ^ 2) / (can.aP * c0) = can.h / can.aP := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (mul_pos can.h_pos hc0_pos).le]
      field_simp [can.aP_pos.ne', hc0_pos.ne']
    rwa [hlim_eq] at hsq
  have hRatio_eps := hRatio_x.comp tendsto_sqrt_nhdsGT_zero
  refine hRatio_eps.congr' ?_
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ Real.sqrt ε * R < Real.pi := by
    have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.sqrt ε < Real.pi / R :=
      (tendsto_sqrt_nhdsGT_zero.mono_right nhdsWithin_le_nhds).eventually
        (eventually_lt_nhds (div_pos Real.pi_pos hR_pos))
    filter_upwards [self_mem_nhdsWithin, hlt] with ε hε hεpi
    exact ⟨hε, (lt_div_iff₀ hR_pos).mp hεpi⟩
  filter_upwards [hsmall] with ε ⟨hε, hpi⟩
  let x : ℝ := Real.sqrt ε
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hε
  have hx0 : x ≠ 0 := hx_pos.ne'
  have hsin_pos : 0 < Real.sin (x * R) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hx_pos hR_pos) hpi
  have hsin0 : Real.sin (x * R) ≠ 0 := hsin_pos.ne'
  have hφ_eq : φ ε = x * R := rfl
  have hsin_eq : Real.sin (φ ε) = x * S x := by
    rw [hφ_eq]; dsimp only [S]; rw [mul_div_cancel₀ _ hx0]
  have hcos_eq : Real.cos (φ ε) = 1 + x * C1 x := by
    rw [hφ_eq]; dsimp only [C1]; rw [mul_div_cancel₀ _ hx0]; ring
  have hΨ_eq : Ψ ε = U x / x := by
    dsimp only [Ψ, U, φ, x]; rw [mul_div_cancel_left₀ _ hx0]
  have hΘ_eq : Θ ε = Psum x - U x / x := by
    dsimp only [Θ, Psum, U, φ, x]; field_simp [hx0]; ring
  have hD_eq : x * dΦ ε = Dse x := by
    dsimp only [dΦ, Dse]
    rw [nondimPhiRHS_def, Real.cos_two_mul, hsin_eq, hcos_eq, hΨ_eq, hΘ_eq]
    field_simp [hx0, haP1.ne']; ring
  have hL_eq : x * can.nondimAccelL (dΦ ε) Φ (Ψ ε) (Θ ε) (φ ε) = Lse x := by
    dsimp only [Lse]
    rw [nondimAccelL_def, ← hD_eq, hsin_eq, hcos_eq, hΨ_eq, hΘ_eq]
    field_simp [hx0]; ring
  have hM_eq : x * can.nondimAccelM (dΨ ε) (dΘ ε) Φ (Ψ ε) (φ ε) = Mse x := by
    dsimp only [Mse, dΨ, dΘ]
    have hscφ : Real.sin (φ ε) ^ 2 + Real.cos (φ ε) ^ 2 = 1 := Real.sin_sq_add_cos_sq (φ ε)
    have hsinφ0 : Real.sin (φ ε) ≠ 0 := by rw [hφ_eq]; exact hsin0
    have hdenk : can.a + can.c * can.aP ≠ 0 := can.denom_k_pos.ne'
    have hstep : can.nondimAccelM (can.nondimPsiRHS (Ψ ε) (Θ ε) Φ (φ ε) / Real.sin (φ ε))
        (can.nondimThetaRHS (Ψ ε) (Θ ε) Φ (φ ε) / Real.sin (φ ε)) Φ (Ψ ε) (φ ε) =
        -can.k * Φ * (can.a * Ψ ε * Real.sin (φ ε) +
          can.c * can.h * (Ψ ε * Real.cos (φ ε) + Θ ε)) := by
      rw [nondimAccelM_def, nondimPsiRHS_def, nondimThetaRHS_def, Real.sin_two_mul,
        can.k_def, can.cP_def, can.aP_def]
      field_simp [hsinφ0, hdenk]
      linear_combination -(2 * Φ * Ψ ε) * hscφ
    rw [hstep, hsin_eq, hcos_eq, hΨ_eq, hΘ_eq]
    field_simp [hx0]; ring
  have hN_eq : x * can.nondimNormalForce (dΦ ε) Φ (φ ε) = Nse x := by
    dsimp only [Nse]
    rw [nondimNormalForce_def, ← hD_eq, hsin_eq, hcos_eq]
    ring
  dsimp only [Function.comp_apply]
  change Real.sqrt (Lse x ^ 2 + Mse x ^ 2) / Nse x =
    can.nondimFrictionRatio (dΨ ε) (dΘ ε) (dΦ ε) (Ψ ε) (Θ ε) Φ (φ ε)
  rw [nondimFrictionRatio_def, ← hL_eq, ← hM_eq, ← hN_eq]
  have hsq_pull : (x * can.nondimAccelL (dΦ ε) Φ (Ψ ε) (Θ ε) (φ ε)) ^ 2 +
      (x * can.nondimAccelM (dΨ ε) (dΘ ε) Φ (Ψ ε) (φ ε)) ^ 2 =
      x ^ 2 * (can.nondimAccelL (dΦ ε) Φ (Ψ ε) (Θ ε) (φ ε) ^ 2 +
        can.nondimAccelM (dΨ ε) (dΘ ε) Φ (Ψ ε) (φ ε) ^ 2) := by ring
  rw [hsq_pull, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx_pos.le,
    mul_div_mul_left _ _ hx0]

/-- Exact uniform solid cylinder friction ratio (`main.tex` line 1155 corrected for cylinder
height $2H$, $A = m (3 R^2 + 4 H^2) / 12$): $h / a_p = 12 h / (3 + 16 h^2)$. -/
theorem uniformSolidCylinder_frictionRatio_eq {m H R g : ℝ} (hm : 0 < m) (hH : 0 < H)
    (hR : 0 < R) (hg : 0 < g) :
    let can := uniformSolidCylinder m H R g hm hH hR hg
    can.h / can.aP = 12 * can.h / (3 + 16 * can.h ^ 2) := by
  intro can
  have hden : 3 + 16 * (H / R) ^ 2 ≠ 0 := by positivity
  rw [aP_def, uniformSolidCylinder_a, uniformSolidCylinder_h]
  field_simp [hden]
  ring

end RockingCan

/-- Global maximum of the true uniform-solid-cylinder friction ratio $12 h / (3 + 16 h^2) \le
\sqrt{3} / 2$ for $h > 0$, with equality iff $h = \sqrt{3} / 4$ (`0.433 < \sqrt{3}/4 < 0.434`,
`0.866 < \sqrt{3}/2 < 0.867`). -/
theorem uniformSolidCylinder_frictionRatio_le {h : ℝ} (hh : 0 < h) :
    12 * h / (3 + 16 * h ^ 2) ≤ Real.sqrt 3 / 2 ∧
      (12 * h / (3 + 16 * h ^ 2) = Real.sqrt 3 / 2 ↔ h = Real.sqrt 3 / 4) := by
  have hden : 0 < 3 + 16 * h ^ 2 := by positivity
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdiff : Real.sqrt 3 / 2 - 12 * h / (3 + 16 * h ^ 2) =
      Real.sqrt 3 * (4 * h - Real.sqrt 3) ^ 2 / (2 * (3 + 16 * h ^ 2)) := by
    field_simp [hden.ne']
    nlinarith [hs3]
  constructor
  · have hnn : 0 ≤ Real.sqrt 3 / 2 - 12 * h / (3 + 16 * h ^ 2) := by
      rw [hdiff]; positivity
    linarith
  · rw [← sub_eq_zero, show 12 * h / (3 + 16 * h ^ 2) - Real.sqrt 3 / 2 =
      -(Real.sqrt 3 / 2 - 12 * h / (3 + 16 * h ^ 2)) by ring, hdiff, neg_eq_zero,
      div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff]
    have hs30 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h2d : 2 * (3 + 16 * h ^ 2) ≠ 0 := by positivity
    simp only [hs30, false_or, h2d, or_false]
    constructor <;> intro heq <;> linarith

/-- Global maximum of the printed formula $12 h / (3 + 13 h^2) \le 6 / \sqrt{39}$ from `main.tex`
line 1155, with equality iff $h = \sqrt{39} / 13$ (`0.96 < 6 / \sqrt{39} < 0.961`,
`0.48 < \sqrt{39} / 13 < 0.481`). -/
theorem printedUniformCylinderFrictionRatio_le {h : ℝ} (hh : 0 < h) :
    12 * h / (3 + 13 * h ^ 2) ≤ 6 / Real.sqrt 39 ∧
      (12 * h / (3 + 13 * h ^ 2) = 6 / Real.sqrt 39 ↔ h = Real.sqrt 39 / 13) ∧
      (0.96 : ℝ) < 6 / Real.sqrt 39 ∧ 6 / Real.sqrt 39 < 0.961 ∧
      (0.48 : ℝ) < Real.sqrt 39 / 13 ∧ Real.sqrt 39 / 13 < 0.481 := by
  have hden : 0 < 3 + 13 * h ^ 2 := by positivity
  have hs39_pos : 0 < Real.sqrt 39 := Real.sqrt_pos.mpr (by norm_num)
  have hs39 : Real.sqrt 39 ^ 2 = 39 := Real.sq_sqrt (by norm_num)
  have hdiff : 6 / Real.sqrt 39 - 12 * h / (3 + 13 * h ^ 2) =
      6 * (13 * h - Real.sqrt 39) ^ 2 / (13 * Real.sqrt 39 * (3 + 13 * h ^ 2)) := by
    field_simp [hs39_pos.ne', hden.ne']
    nlinarith [hs39]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnn : 0 ≤ 6 / Real.sqrt 39 - 12 * h / (3 + 13 * h ^ 2) := by
      rw [hdiff]; positivity
    linarith
  · rw [← sub_eq_zero, show 12 * h / (3 + 13 * h ^ 2) - 6 / Real.sqrt 39 =
      -(6 / Real.sqrt 39 - 12 * h / (3 + 13 * h ^ 2)) by ring, hdiff, neg_eq_zero,
      div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff]
    have hd0 : 13 * Real.sqrt 39 * (3 + 13 * h ^ 2) ≠ 0 := by positivity
    simp only [OfNat.ofNat_ne_zero, false_or, hd0, or_false]
    constructor <;> intro heq <;> linarith
  · rw [lt_div_iff₀ hs39_pos]
    have hlt : Real.sqrt 39 < 6 / 0.96 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  · rw [div_lt_iff₀ hs39_pos]
    have hgt : 6 / 0.961 < Real.sqrt 39 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith
  · have hgt : 0.48 * 13 < Real.sqrt 39 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  · have hlt : Real.sqrt 39 < 0.481 * 13 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

/-- Discrepancy in `main.tex` line 1155: for a uniform solid cylinder of height $2H$ and radius
$R$ with $h = H/R = 1$, the true friction ratio $12 / 19$ disagrees with the printed $12 / 16$. -/
theorem printedUniformCylinderFrictionRatio_ne {m H R g : ℝ} (hm : 0 < m) (hH : 0 < H)
    (hR : 0 < R) (hg : 0 < g) (hEq : H = R) :
    let can := RockingCan.uniformSolidCylinder m H R g hm hH hR hg
    can.h / can.aP ≠ 12 * can.h / (3 + 13 * can.h ^ 2) := by
  intro can
  rw [RockingCan.uniformSolidCylinder_frictionRatio_eq hm hH hR hg,
    RockingCan.uniformSolidCylinder_h, hEq, div_self hR.ne']
  norm_num

end FrictionRatio

/-! ### Unconditional Non-Degenerate Joint Witness -/

section JointNonVacuity

/-- Unconditional non-degenerate joint non-vacuity witness instantiating `RockingCan.benchmarkCan`
with strictly positive SI geometry/inertia, $0 < \phi_0 < \phi^*$, $I = \pi / 50 > 0$,
$\epsilon > 0$, $s = 1$, $a_p > 0$, $|\Delta\psi| > \pi$, and $h / a_p > 0$. -/
theorem rockingCan_joint_nonvacuity :
    let can := RockingCan.benchmarkCan
    let φ₀ := benchmarkInitialCondition 2
    let I := Real.pi / 50
    let ε := (143 : ℝ) / 10 ^ 12
    let s : ℝ := 1
    0 < can.mass ∧ 0 < can.halfHeight ∧ 0 < can.radius ∧
      0 < can.transverseInertia ∧ 0 < can.axialInertia ∧ 0 < can.gravity ∧
      φ₀ ∈ Set.Ioo 0 can.balancingAngle ∧ 0 < I ∧ 0 < ε ∧ |s| = 1 ∧
      0 < can.aP ∧ Real.pi < |angleOfTurn can.aP s| ∧ 0 < can.h / can.aP ∧
      can.nondimPhiRHS 0 0 can.balancingAngle = 0 := by
  refine ⟨RockingCan.benchmarkCan.mass_pos, RockingCan.benchmarkCan.halfHeight_pos,
    RockingCan.benchmarkCan.radius_pos, RockingCan.benchmarkCan.transverseInertia_pos,
    RockingCan.benchmarkCan.axialInertia_pos, RockingCan.benchmarkCan.gravity_pos,
    ⟨benchmarkInitialCondition_nutation_mem_Ioo.1, ?_⟩,
    by positivity, by positivity, by norm_num, RockingCan.benchmarkCan.aP_pos,
    pi_lt_abs_angleOfTurn RockingCan.benchmarkCan.aP_pos (by norm_num),
    div_pos RockingCan.benchmarkCan.h_pos RockingCan.benchmarkCan.aP_pos, ?_⟩
  · have hφ0 : benchmarkInitialCondition 2 = Real.pi / 100 := by
      simp [benchmarkInitialCondition_def]
    have hpi : Real.pi / 100 < Real.pi / 6 := by linarith [Real.pi_pos]
    have h16 : Real.pi / 6 < RockingCan.benchmarkCan.balancingAngle := by
      rw [RockingCan.balancingAngle_def, ← Real.arctan_inv_sqrt_three, Real.arctan_lt_arctan_iff,
        RockingCan.h_def, RockingCan.benchmarkCan_halfHeight, RockingCan.benchmarkCan_radius]
      have hs3_gt : 109 / 74 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      rw [inv_lt_iff_one_lt_mul₀ hs3_pos]
      nlinarith [show (1 / ((545 / 10000 : ℝ) / (37 / 1000))) = 74 / 109 by norm_num]
    linarith
  · rw [RockingCan.nondimPhiRHS_zero_zero, RockingCan.balancingAngle_def, Real.sin_arctan,
      Real.cos_arctan]
    have hh : RockingCan.benchmarkCan.h ≠ 0 := RockingCan.benchmarkCan.h_pos.ne'
    have hsq : Real.sqrt (1 + (1 / RockingCan.benchmarkCan.h) ^ 2) ≠ 0 := by positivity
    field_simp [hh, hsq]; ring

end JointNonVacuity

end Papers.arxiv_2302_08335
