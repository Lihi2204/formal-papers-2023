module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. J. Gutierrez Guillen, E. Aldo Arroyo, P.
   Mardesic, D. Sugny, "Signatures of physical constraints in rotating rigid bodies",
   arXiv:2302.01758 (v1), https://arxiv.org/abs/2302.01758v1, DOI:
   https://doi.org/10.1088/1751-8121/acded5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01758.EllipticIntegral

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Integrals.SqrtQuadratic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Montgomery Phase for Oscillating and Rotating Trajectories

This module formalizes the signed reduced phase-space derivatives (Section 3, Eqs. (8)–(9)) and
the complete Montgomery phase analysis for both oscillating and rotating trajectories (Section 4,
Eqs. (10)–(14), Theorems 1 and 2) of `arXiv:2302.01758v1`:

* Signed reduced phase-space derivative identities (`dtheta_dphi_eq_pos_or_neg`,
  `dpsi_dphi_eq_pos_or_neg`, Eqs. (8)–(9)).
* Oscillating Montgomery phase `montgomeryPhaseOsc` (Eq. (10)), its half-interval symmetry
  (Eq. (11)), its representation $2 F_{a,b}(-bu, u)$ with $u = -c/b$ (Eqs. (12)–(13)), strict
  monotonicity in $c \in (-b, 0)$, and **Theorem 1**:
  $$\inf_{c \in (-b, 0)} \Delta\phi_{\mathrm{osc}}(a,b,c) = 2\pi\mathcal{I}(a,b),$$
  together with the physicality equivalence $I.\mathrm{IsPhysical} \iff \inf_{c \in (-b,0)}
  \Delta\phi_{\mathrm{osc}} \ge 2\pi$.
* Rotating Montgomery phase `montgomeryPhaseRot` (Eq. (14)), its strict anti-monotonicity on
  $(0, a)$, the exact integral evaluation at $c = a$ (Eq. (14b)), and **Theorem 2**:
  $$\inf_{c \in (0, a)} \Delta\phi_{\mathrm{rot}}(a,b,c) = 2\pi\mathcal{J}(a,b).$$

## Main declarations

* `Papers.arxiv_2302_01758.dtheta_dphi_eq_pos_or_neg`,
  `Papers.arxiv_2302_01758.dpsi_dphi_eq_pos_or_neg`: Eqs. (8)–(9).
* `Papers.arxiv_2302_01758.oscTurningAngle`, `Papers.arxiv_2302_01758.montgomeryPhaseOsc`:
  oscillating turning-point angle $\varepsilon^* = \arcsin\sqrt{-c/b}$ and Montgomery phase
  $\Delta\phi_{\mathrm{osc}}(a,b,c)$.
* `Papers.arxiv_2302_01758.sInf_montgomeryPhaseOsc`,
  `Papers.arxiv_2302_01758.isPhysical_iff_two_pi_le_sInf_montgomeryPhaseOsc`: Theorem 1.
* `Papers.arxiv_2302_01758.montgomeryPhaseRot`,
  `Papers.arxiv_2302_01758.sInf_montgomeryPhaseRot`: rotating Montgomery phase and Theorem 2.

## Source correspondence

* `file_01_02_23.tex` (`arXiv:2302.01758v1`):
  - Section 3, Eqs. (8)–(9): `dtheta_dphi_eq_pos_or_neg`,
    `dpsi_dphi_eq_pos_or_neg`.
  - Section 4, Eqs. (10)–(13) & Theorem 1:
    `oscTurningAngle`, `montgomeryPhaseOsc`, `montgomeryPhaseOsc_eq_four_mul_halfTreIntegral`,
    `montgomeryPhaseOsc_eq_two_mul_incompleteEllipticF`, `sInf_montgomeryPhaseOsc`,
    `isPhysical_iff_two_pi_le_sInf_montgomeryPhaseOsc`.
  - Section 4, Eq. (14) & Theorem 2: `montgomeryPhaseRot`,
    `integral_one_div_add_mul_cos_sq`, `tendsto_montgomeryPhaseRot_nhdsLT`,
    `sInf_montgomeryPhaseRot`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_01758

open Real MeasureTheory intervalIntegral Filter Set
open scoped Topology

/-! ### Signed reduced phase-space derivatives (Section 3, Eqs. (8)–(9)) -/

/-- **Equation (8)**: Expressing $\dot{\theta}/\dot{\phi}$ in terms of
$(a, b, c, \psi)$ up to the sign of $\sin\theta$. -/
theorem dtheta_dphi_eq_pos_or_neg (I : RigidBodyMoments) {c θ ψ : ℝ} (hc_le : c ≤ I.paramA)
    (hc : c = I.paramA - sin θ ^ 2 * (I.paramA + I.paramB * cos ψ ^ 2)) :
    let rhs := (I.paramB * √(I.paramA - c) * sin ψ * cos ψ) /
      ((1 - I.paramB * cos ψ ^ 2) * √(I.paramA + I.paramB * cos ψ ^ 2))
    ((1 / I.Iy - 1 / I.Ix) * sin θ * sin ψ * cos ψ) /
        (1 / I.Iy * sin ψ ^ 2 + 1 / I.Ix * cos ψ ^ 2) = rhs ∨
      ((1 / I.Iy - 1 / I.Ix) * sin θ * sin ψ * cos ψ) /
        (1 / I.Iy * sin ψ ^ 2 + 1 / I.Ix * cos ψ ^ 2) = -rhs := by
  rw [theta_dot_div_phi_dot I θ ψ]
  set a := I.paramA
  set b := I.paramB
  have ha : 0 < a := I.paramA_pos
  have hb : 0 < b := I.paramB_pos
  have hab : 0 < a + b * cos ψ ^ 2 := by positivity
  have hsq : sin θ ^ 2 = (a - c) / (a + b * cos ψ ^ 2) :=
    (sin_theta_sq_and_cos_theta_sq ha hb hc).1
  have habs : |sin θ| = √(a - c) / √(a + b * cos ψ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_div (sub_nonneg.2 hc_le)]
  rcases abs_cases (sin θ) with ⟨hpos, _⟩ | ⟨hneg, _⟩
  · left
    rw [← hpos, habs]
    have h1 : 1 - b * cos ψ ^ 2 ≠ 0 :=
      (one_sub_mul_cos_sq_pos I.paramB_pos I.paramB_lt_one ψ).ne'
    have h2 : √(a + b * cos ψ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hab).ne'
    field_simp
  · right
    have hsin : sin θ = -(√(a - c) / √(a + b * cos ψ ^ 2)) := by linarith
    rw [hsin]
    have h1 : 1 - b * cos ψ ^ 2 ≠ 0 :=
      (one_sub_mul_cos_sq_pos I.paramB_pos I.paramB_lt_one ψ).ne'
    have h2 : √(a + b * cos ψ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hab).ne'
    field_simp

/-- **Equation (9)**: Expressing $\dot{\psi}/\dot{\phi}$ in terms of
$(a, b, c, \psi)$ up to the sign of $\cos\theta$. -/
theorem dpsi_dphi_eq_pos_or_neg (I : RigidBodyMoments) {c θ ψ : ℝ}
    (hc_ge : -(I.paramB * cos ψ ^ 2) ≤ c)
    (hc : c = I.paramA - sin θ ^ 2 * (I.paramA + I.paramB * cos ψ ^ 2)) :
    let rhs := √((I.paramA + I.paramB * cos ψ ^ 2) * (c + I.paramB * cos ψ ^ 2)) /
      (1 - I.paramB * cos ψ ^ 2)
    ((1 / I.Iz - 1 / I.Iy * sin ψ ^ 2 - 1 / I.Ix * cos ψ ^ 2) * cos θ) /
        (1 / I.Iy * sin ψ ^ 2 + 1 / I.Ix * cos ψ ^ 2) = rhs ∨
      ((1 / I.Iz - 1 / I.Iy * sin ψ ^ 2 - 1 / I.Ix * cos ψ ^ 2) * cos θ) /
        (1 / I.Iy * sin ψ ^ 2 + 1 / I.Ix * cos ψ ^ 2) = -rhs := by
  rw [psi_dot_div_phi_dot I θ ψ]
  set a := I.paramA
  set b := I.paramB
  have ha : 0 < a := I.paramA_pos
  have hb : 0 < b := I.paramB_pos
  have hab : 0 < a + b * cos ψ ^ 2 := by positivity
  have hcb : 0 ≤ c + b * cos ψ ^ 2 := by linarith
  have hsq : cos θ ^ 2 = (c + b * cos ψ ^ 2) / (a + b * cos ψ ^ 2) :=
    (sin_theta_sq_and_cos_theta_sq ha hb hc).2
  have habs : |cos θ| = √(c + b * cos ψ ^ 2) / √(a + b * cos ψ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_div hcb]
  have hcancel : (a + b * cos ψ ^ 2) * (√(c + b * cos ψ ^ 2) / √(a + b * cos ψ ^ 2)) =
      √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) := by
    have h2 : √(a + b * cos ψ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hab).ne'
    have hsq2 : √(a + b * cos ψ ^ 2) ^ 2 = a + b * cos ψ ^ 2 := Real.sq_sqrt hab.le
    rw [Real.sqrt_mul hab.le]
    field_simp
    rw [hsq2]
    ring
  rcases abs_cases (cos θ) with ⟨hpos, _⟩ | ⟨hneg, _⟩
  · left
    rw [← hpos, habs, hcancel]
  · right
    have hcos : cos θ = -(√(c + b * cos ψ ^ 2) / √(a + b * cos ψ ^ 2)) := by linarith
    rw [hcos, mul_neg, neg_div, hcancel]

/-! ### Oscillating trajectories and Theorem 1 -/

/-- Turning-point angle $\varepsilon^*(b, c) = \arcsin\sqrt{-c / b}$ bounding the oscillating
evolution $\psi \in [-\pi/2 + \varepsilon^*, \pi/2 - \varepsilon^*]$. -/
noncomputable def oscTurningAngle (b c : ℝ) : ℝ :=
  arcsin √(-c / b)

/-- For $b > 0$ and $c \in (-b, 0)$, the turning-point angle $\varepsilon^*(b,c)$ lies in
$(0, \pi/2)$ and satisfies $\sin^2(\varepsilon^*(b,c)) = -c/b$. -/
theorem oscTurningAngle_mem_Ioo {b c : ℝ} (hb : 0 < b) (hc_lo : -b < c) (hc_hi : c < 0) :
    oscTurningAngle b c ∈ Ioo 0 (π / 2) := by
  unfold oscTurningAngle
  have hpos : 0 < -c / b := div_pos (neg_pos.2 hc_hi) hb
  have hlt1 : -c / b < 1 := by
    rw [div_lt_one hb]
    linarith
  have hsq_pos : 0 < √(-c / b) := Real.sqrt_pos.2 hpos
  have hsq_lt1 : √(-c / b) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    linarith
  exact ⟨arcsin_pos.2 hsq_pos, arcsin_lt_pi_div_two.2 hsq_lt1⟩

theorem sin_sq_oscTurningAngle {b c : ℝ} (hb : 0 < b) (hc_lo : -b < c) (hc_hi : c < 0) :
    sin (oscTurningAngle b c) ^ 2 = -c / b := by
  unfold oscTurningAngle
  have hnonneg : 0 ≤ -c / b := div_nonneg (neg_nonneg.2 hc_hi.le) hb.le
  have hle1 : -c / b ≤ 1 := by
    rw [div_le_one hb]
    linarith
  have hsq0 : 0 ≤ √(-c / b) := Real.sqrt_nonneg _
  rw [sin_arcsin (by linarith) (Real.sqrt_le_one.2 hle1), Real.sq_sqrt hnonneg]

theorem cos_sq_oscTurningAngle_sub {b c : ℝ} (hb : 0 < b) (hc_lo : -b < c) (hc_hi : c < 0) :
    cos (π / 2 - oscTurningAngle b c) ^ 2 = -c / b := by
  rw [cos_pi_div_two_sub, sin_sq_oscTurningAngle hb hc_lo hc_hi]

/-- Montgomery phase $\Delta\phi_{\mathrm{osc}}(a,b,c)$ for oscillating trajectories
(Eq. (10)):
$$\Delta\phi_{\mathrm{osc}}(a,b,c) = 2 \int_{-\pi/2 + \varepsilon^*}^{\pi/2 - \varepsilon^*}
\frac{1 - b\cos^2\psi}{\sqrt{(a+b\cos^2\psi)(c+b\cos^2\psi)}}\,d\psi.$$ -/
noncomputable def montgomeryPhaseOsc (a b c : ℝ) : ℝ :=
  2 * ∫ ψ in (-(π / 2) + oscTurningAngle b c)..(π / 2 - oscTurningAngle b c),
    trigIntegrand a b c ψ

/-- Definitional expansion of `montgomeryPhaseOsc`. -/
theorem montgomeryPhaseOsc_def (a b c : ℝ) :
    montgomeryPhaseOsc a b c =
      2 * ∫ ψ in (-(π / 2) + oscTurningAngle b c)..(π / 2 - oscTurningAngle b c),
        trigIntegrand a b c ψ :=
  rfl

/-- Evenness of $\psi \mapsto h_{a,b,c}(\psi)$. -/
theorem trigIntegrand_neg (a b c ψ : ℝ) :
    trigIntegrand a b c (-ψ) = trigIntegrand a b c ψ := by
  rw [trigIntegrand_def, trigIntegrand_def, cos_neg]

/-- Integrability of `trigIntegrand a b c` on `[0, π/2 - ε*(b,c)]` for $a > 0$, $b \in (0, 1)$,
and $c \in (-b, 0)$. -/
theorem intervalIntegrable_trigIntegrand_osc {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hc_lo : -b < c) (hc_hi : c < 0) :
    IntervalIntegrable (trigIntegrand a b c) volume 0 (π / 2 - oscTurningAngle b c) := by
  have hε := oscTurningAngle_mem_Ioo hb0 hc_lo hc_hi
  set L := π / 2 - oscTurningAngle b c
  have hL0 : 0 < L := sub_pos.2 hε.2
  have hLhalf : L < π / 2 := sub_lt_self _ hε.1
  have hL2 : L < 2 := by linarith [Real.pi_lt_four]
  have hcosL : 0 < cos L := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hLhalf⟩
  have hcos_sq_L : b * cos L ^ 2 = -c := by
    rw [cos_sq_oscTurningAngle_sub hb0 hc_lo hc_hi]
    field_simp
  set K := (2 / √a) * (π / √(b * (2 * L * cos L) * (2 - L)))
  have hK : 0 < K := by positivity
  have hbase : IntervalIntegrable
      (fun ψ ↦ K * (1 / √((ψ - (L - 2)) * (L - ψ)))) volume 0 L :=
    ((TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub (a := L - 2) (b := L)).mono_set (by
      rw [uIcc_of_le (by linarith : L - 2 ≤ L), uIcc_of_le hL0.le]
      exact Icc_subset_Icc_left (by linarith))).const_mul K
  refine hbase.mono_fun' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    have hfn : trigIntegrand a b c = fun ψ ↦
        (1 - b * cos ψ ^ 2) / √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) :=
      funext fun ψ ↦ trigIntegrand_def a b c ψ
    rw [hfn]
    fun_prop
  · refine ae_restrict_of_forall_mem measurableSet_uIoc fun ψ hψ ↦ ?_
    rw [uIoc_of_le hL0.le] at hψ
    obtain ⟨hψ0, hψL⟩ := hψ
    dsimp only
    by_cases hEq : ψ = L
    · rw [hEq]
      have hzero : c + b * cos L ^ 2 = 0 := by linarith
      rw [trigIntegrand_def, hzero, mul_zero, Real.sqrt_zero, div_zero, norm_zero]
      positivity
    · have hψ_lt : ψ < L := lt_of_le_of_ne hψL hEq
      have hcosψ : cos L ≤ cos ψ := Real.cos_le_cos_of_nonneg_of_le_pi hψ0.le
        (by linarith [Real.pi_pos]) hψ_lt.le
      have hsub_cos : 2 * (L / π) * ((L - ψ) / π) ≤ cos ψ - cos L := by
        rw [cos_sub_cos]
        have h1 : 0 ≤ (ψ + L) / 2 := by linarith
        have h2 : (ψ + L) / 2 ≤ π / 2 := by linarith
        have h3 : 0 ≤ (L - ψ) / 2 := by linarith
        have h4 : (L - ψ) / 2 ≤ π / 2 := by linarith
        have hs1 : L / π ≤ sin ((ψ + L) / 2) := by
          have := Real.mul_le_sin h1 h2
          have hle : L / π ≤ 2 / π * ((ψ + L) / 2) := by
            have heq : L / π = 2 / π * (L / 2) := by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        have hs2 : (L - ψ) / π ≤ sin ((L - ψ) / 2) := by
          have := Real.mul_le_sin h3 h4
          have heq : (L - ψ) / π = 2 / π * ((L - ψ) / 2) := by ring
          linarith
        have hneg : -2 * sin ((ψ + L) / 2) * sin ((ψ - L) / 2) =
            2 * sin ((ψ + L) / 2) * sin ((L - ψ) / 2) := by
          have harg : (ψ - L) / 2 = -((L - ψ) / 2) := by ring
          rw [harg, Real.sin_neg]
          ring
        rw [hneg]
        have hs1_nonneg : 0 ≤ L / π := by positivity
        have hs2_nonneg : 0 ≤ (L - ψ) / π := by positivity
        nlinarith
      have hcb_lo : b * (2 * L * cos L / π ^ 2) * (L - ψ) ≤ c + b * cos ψ ^ 2 := by
        have hdiff : c + b * cos ψ ^ 2 = b * ((cos ψ + cos L) * (cos ψ - cos L)) := by
          linarith [show cos ψ ^ 2 - cos L ^ 2 = (cos ψ + cos L) * (cos ψ - cos L) by ring]
        rw [hdiff]
        have hsum : cos L ≤ cos ψ + cos L := by linarith
        have hprod : cos L * (2 * (L / π) * ((L - ψ) / π)) ≤
            (cos ψ + cos L) * (cos ψ - cos L) := by
          nlinarith [show 0 ≤ 2 * (L / π) * ((L - ψ) / π) by positivity]
        calc b * (2 * L * cos L / π ^ 2) * (L - ψ)
            = b * (cos L * (2 * (L / π) * ((L - ψ) / π))) := by ring
          _ ≤ b * ((cos ψ + cos L) * (cos ψ - cos L)) := mul_le_mul_of_nonneg_left hprod hb0.le
      have hcb_pos : 0 < c + b * cos ψ ^ 2 := by
        have : 0 < b * (2 * L * cos L / π ^ 2) * (L - ψ) := by positivity
        linarith
      have hab_pos : 0 < a + b * cos ψ ^ 2 := by positivity
      have hnum_nonneg : 0 ≤ 1 - b * cos ψ ^ 2 := by nlinarith [cos_sq_le_one ψ]
      have hnum_le : 1 - b * cos ψ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (cos ψ)]
      have hval_nonneg : 0 ≤ trigIntegrand a b c ψ := by
        rw [trigIntegrand_def]
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hval_nonneg, trigIntegrand_def]
      have h2L_le : ψ - (L - 2) ≤ 2 := by linarith
      have hc_le : √(b * (2 * L * cos L) * (2 - L)) / π *
          √((ψ - (L - 2)) * (L - ψ)) ≤ 2 * √(c + b * cos ψ ^ 2) := by
        have hpi_eq : √(b * (2 * L * cos L) * (2 - L)) / π =
            √(b * (2 * L * cos L / π ^ 2) * (2 - L)) := by
          rw [show b * (2 * L * cos L / π ^ 2) * (2 - L) =
              (b * (2 * L * cos L) * (2 - L)) / π ^ 2 by ring,
            Real.sqrt_div (by positivity), Real.sqrt_sq Real.pi_pos.le]
        have h4 : (2 : ℝ) = √4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        rw [hpi_eq, ← Real.sqrt_mul (by positivity)]
        conv_rhs => rw [h4, ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have h1 : (ψ - (L - 2)) * (L - ψ) ≤ 2 * (L - ψ) := by nlinarith
        have h2 : 0 ≤ b * (2 * L * cos L / π ^ 2) := by positivity
        have h3 : 0 ≤ b * (2 * L * cos L / π ^ 2) * (L - ψ) := by positivity
        have h4_le : 2 * (2 - L) ≤ 4 := by linarith
        calc b * (2 * L * cos L / π ^ 2) * (2 - L) * ((ψ - (L - 2)) * (L - ψ))
            ≤ b * (2 * L * cos L / π ^ 2) * (2 - L) * (2 * (L - ψ)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = b * (2 * L * cos L / π ^ 2) * (L - ψ) * (2 * (2 - L)) := by ring
          _ ≤ b * (2 * L * cos L / π ^ 2) * (L - ψ) * 4 :=
                mul_le_mul_of_nonneg_left h4_le h3
          _ ≤ (c + b * cos ψ ^ 2) * 4 := by nlinarith
          _ = 4 * (c + b * cos ψ ^ 2) := by ring
      have hden_ge : √a * (√(b * (2 * L * cos L) * (2 - L)) / π *
          √((ψ - (L - 2)) * (L - ψ))) ≤
          2 * √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) := by
        rw [Real.sqrt_mul hab_pos.le]
        have ha_le : √a ≤ √(a + b * cos ψ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [mul_nonneg hb0.le (sq_nonneg (cos ψ))])
        have h1 : √a * (√(b * (2 * L * cos L) * (2 - L)) / π *
            √((ψ - (L - 2)) * (L - ψ))) ≤
            √(a + b * cos ψ ^ 2) * (2 * √(c + b * cos ψ ^ 2)) :=
          mul_le_mul ha_le hc_le (by positivity) (Real.sqrt_nonneg _)
        linarith
      have hrad_pos : 0 < √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) := by positivity
      have hpsi_pos : 0 < (ψ - (L - 2)) * (L - ψ) := by nlinarith
      have h2Lcos_pos : 0 < b * (2 * L * cos L) * (2 - L) := by positivity
      have hsq_2L : 0 < √(b * (2 * L * cos L) * (2 - L)) := Real.sqrt_pos.2 h2Lcos_pos
      have hsq_psi : 0 < √((ψ - (L - 2)) * (L - ψ)) := Real.sqrt_pos.2 hpsi_pos
      calc (1 - b * cos ψ ^ 2) / √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2))
          ≤ 1 / √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) :=
            div_le_div_of_nonneg_right hnum_le hrad_pos.le
        _ = 2 / (2 * √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2))) := by ring
        _ ≤ 2 / (√a * (√(b * (2 * L * cos L) * (2 - L)) / π *
              √((ψ - (L - 2)) * (L - ψ)))) :=
            div_le_div_of_nonneg_left zero_le_two
              (mul_pos (Real.sqrt_pos.2 ha)
                (mul_pos (div_pos hsq_2L Real.pi_pos) hsq_psi)) hden_ge
        _ = K * (1 / √((ψ - (L - 2)) * (L - ψ))) := by
            unfold K
            have ha0 : √a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
            have hbL0 : √(b * (2 * L * cos L) * (2 - L)) ≠ 0 := hsq_2L.ne'
            have hpi0 : π ≠ 0 := Real.pi_pos.ne'
            have hpsi0 : √((ψ - (L - 2)) * (L - ψ)) ≠ 0 := hsq_psi.ne'
            field_simp

/-- Symmetric integrability of `trigIntegrand a b c` on `[-π/2 + ε*(b,c), 0]`. -/
theorem intervalIntegrable_trigIntegrand_osc_neg {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0) :
    IntervalIntegrable (trigIntegrand a b c) volume (-(π / 2) + oscTurningAngle b c) 0 := by
  have hε := oscTurningAngle_mem_Ioo hb0 hc_lo hc_hi
  set L := π / 2 - oscTurningAngle b c
  have hL0 : 0 < L := sub_pos.2 hε.2
  have hLhalf : L < π / 2 := sub_lt_self _ hε.1
  have hL2 : L < 2 := by linarith [Real.pi_lt_four]
  have hcosL : 0 < cos L := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hLhalf⟩
  have hcos_sq_L : b * cos L ^ 2 = -c := by
    rw [cos_sq_oscTurningAngle_sub hb0 hc_lo hc_hi]
    field_simp
  have heq : -(π / 2) + oscTurningAngle b c = -L := by unfold L; ring
  rw [heq]
  set K := (2 / √a) * (π / √(b * (2 * L * cos L) * (2 - L)))
  have hbase : IntervalIntegrable
      (fun ψ ↦ K * (1 / √((ψ - -L) * (2 - L - ψ)))) volume (-L) 0 :=
    ((TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub (a := -L) (b := 2 - L)).mono_set (by
      rw [uIcc_of_le (by linarith : -L ≤ 2 - L), uIcc_of_le (by linarith : -L ≤ 0)]
      exact Icc_subset_Icc_right (by linarith))).const_mul K
  refine hbase.mono_fun' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    have hfn : trigIntegrand a b c = fun ψ ↦
        (1 - b * cos ψ ^ 2) / √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) :=
      funext fun ψ ↦ trigIntegrand_def a b c ψ
    rw [hfn]
    fun_prop
  · refine ae_restrict_of_forall_mem measurableSet_uIoc fun ψ hψ ↦ ?_
    rw [uIoc_of_le (by linarith : -L ≤ 0)] at hψ
    obtain ⟨hψL, hψ0⟩ := hψ
    dsimp only
    have hrad_eq : (-ψ - (L - 2)) * (L - -ψ) = (ψ - -L) * (2 - L - ψ) := by ring
    rw [← trigIntegrand_neg a b c ψ, ← hrad_eq]
    by_cases hEq : -ψ = L
    · rw [hEq]
      have hzero : c + b * cos L ^ 2 = 0 := by linarith
      rw [trigIntegrand_def, hzero, mul_zero, Real.sqrt_zero, div_zero, norm_zero]
      positivity
    · have hψ_lt : -ψ < L := lt_of_le_of_ne (neg_le.2 hψL.le) hEq
      have hψ0' : 0 ≤ -ψ := neg_nonneg.2 hψ0
      have hcosψ : cos L ≤ cos (-ψ) := Real.cos_le_cos_of_nonneg_of_le_pi hψ0'
        (by linarith [Real.pi_pos]) hψ_lt.le
      have hsub_cos : 2 * (L / π) * ((L - -ψ) / π) ≤ cos (-ψ) - cos L := by
        rw [cos_sub_cos]
        have h1 : 0 ≤ (-ψ + L) / 2 := by linarith
        have h2 : (-ψ + L) / 2 ≤ π / 2 := by linarith
        have h3 : 0 ≤ (L - -ψ) / 2 := by linarith
        have h4 : (L - -ψ) / 2 ≤ π / 2 := by linarith
        have hs1 : L / π ≤ sin ((-ψ + L) / 2) := by
          have := Real.mul_le_sin h1 h2
          have hle : L / π ≤ 2 / π * ((-ψ + L) / 2) := by
            have heq' : L / π = 2 / π * (L / 2) := by ring
            rw [heq']
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        have hs2 : (L - -ψ) / π ≤ sin ((L - -ψ) / 2) := by
          have := Real.mul_le_sin h3 h4
          have heq' : (L - -ψ) / π = 2 / π * ((L - -ψ) / 2) := by ring
          linarith
        have hneg : -2 * sin ((-ψ + L) / 2) * sin ((-ψ - L) / 2) =
            2 * sin ((-ψ + L) / 2) * sin ((L - -ψ) / 2) := by
          have harg : (-ψ - L) / 2 = -((L - -ψ) / 2) := by ring
          rw [harg, Real.sin_neg]
          ring
        rw [hneg]
        have hs1_nonneg : 0 ≤ L / π := by positivity
        have hs2_nonneg : 0 ≤ (L - -ψ) / π := by positivity
        nlinarith
      have hcb_lo : b * (2 * L * cos L / π ^ 2) * (L - -ψ) ≤ c + b * cos (-ψ) ^ 2 := by
        have hdiff : c + b * cos (-ψ) ^ 2 = b * ((cos (-ψ) + cos L) * (cos (-ψ) - cos L)) := by
          linarith [show cos (-ψ) ^ 2 - cos L ^ 2 = (cos (-ψ) + cos L) * (cos (-ψ) - cos L) by ring]
        rw [hdiff]
        have hsum : cos L ≤ cos (-ψ) + cos L := by linarith
        have hprod : cos L * (2 * (L / π) * ((L - -ψ) / π)) ≤
            (cos (-ψ) + cos L) * (cos (-ψ) - cos L) := by
          nlinarith [show 0 ≤ 2 * (L / π) * ((L - -ψ) / π) by positivity]
        calc b * (2 * L * cos L / π ^ 2) * (L - -ψ)
            = b * (cos L * (2 * (L / π) * ((L - -ψ) / π))) := by ring
          _ ≤ b * ((cos (-ψ) + cos L) * (cos (-ψ) - cos L)) :=
              mul_le_mul_of_nonneg_left hprod hb0.le
      have hcb_pos : 0 < c + b * cos (-ψ) ^ 2 := by
        have : 0 < b * (2 * L * cos L / π ^ 2) * (L - -ψ) := by positivity
        linarith
      have hab_pos : 0 < a + b * cos (-ψ) ^ 2 := by positivity
      have hnum_nonneg : 0 ≤ 1 - b * cos (-ψ) ^ 2 := by nlinarith [cos_sq_le_one (-ψ)]
      have hnum_le : 1 - b * cos (-ψ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (cos (-ψ))]
      have hval_nonneg : 0 ≤ trigIntegrand a b c (-ψ) := by
        rw [trigIntegrand_def]
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hval_nonneg, trigIntegrand_def]
      have h2L_le : -ψ - (L - 2) ≤ 2 := by linarith
      have hc_le : √(b * (2 * L * cos L) * (2 - L)) / π *
          √((-ψ - (L - 2)) * (L - -ψ)) ≤ 2 * √(c + b * cos (-ψ) ^ 2) := by
        have hpi_eq : √(b * (2 * L * cos L) * (2 - L)) / π =
            √(b * (2 * L * cos L / π ^ 2) * (2 - L)) := by
          rw [show b * (2 * L * cos L / π ^ 2) * (2 - L) =
              (b * (2 * L * cos L) * (2 - L)) / π ^ 2 by ring,
            Real.sqrt_div (by positivity), Real.sqrt_sq Real.pi_pos.le]
        have h4 : (2 : ℝ) = √4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        rw [hpi_eq, ← Real.sqrt_mul (by positivity)]
        conv_rhs => rw [h4, ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have h1 : (-ψ - (L - 2)) * (L - -ψ) ≤ 2 * (L - -ψ) := by nlinarith
        have h2 : 0 ≤ b * (2 * L * cos L / π ^ 2) := by positivity
        have h3 : 0 ≤ b * (2 * L * cos L / π ^ 2) * (L - -ψ) := by positivity
        have h4_le : 2 * (2 - L) ≤ 4 := by linarith
        calc b * (2 * L * cos L / π ^ 2) * (2 - L) * ((-ψ - (L - 2)) * (L - -ψ))
            ≤ b * (2 * L * cos L / π ^ 2) * (2 - L) * (2 * (L - -ψ)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = b * (2 * L * cos L / π ^ 2) * (L - -ψ) * (2 * (2 - L)) := by ring
          _ ≤ b * (2 * L * cos L / π ^ 2) * (L - -ψ) * 4 :=
                mul_le_mul_of_nonneg_left h4_le h3
          _ ≤ (c + b * cos (-ψ) ^ 2) * 4 := by nlinarith
          _ = 4 * (c + b * cos (-ψ) ^ 2) := by ring
      have hden_ge : √a * (√(b * (2 * L * cos L) * (2 - L)) / π *
          √((-ψ - (L - 2)) * (L - -ψ))) ≤
          2 * √((a + b * cos (-ψ) ^ 2) * (c + b * cos (-ψ) ^ 2)) := by
        rw [Real.sqrt_mul hab_pos.le]
        have ha_le : √a ≤ √(a + b * cos (-ψ) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [mul_nonneg hb0.le (sq_nonneg (cos (-ψ)))])
        have h1 : √a * (√(b * (2 * L * cos L) * (2 - L)) / π *
            √((-ψ - (L - 2)) * (L - -ψ))) ≤
            √(a + b * cos (-ψ) ^ 2) * (2 * √(c + b * cos (-ψ) ^ 2)) :=
          mul_le_mul ha_le hc_le (by positivity) (Real.sqrt_nonneg _)
        linarith
      have hrad_pos : 0 < √((a + b * cos (-ψ) ^ 2) * (c + b * cos (-ψ) ^ 2)) := by positivity
      have hpsi_pos : 0 < (-ψ - (L - 2)) * (L - -ψ) := by nlinarith
      have h2Lcos_pos : 0 < b * (2 * L * cos L) * (2 - L) := by positivity
      have hsq_2L : 0 < √(b * (2 * L * cos L) * (2 - L)) := Real.sqrt_pos.2 h2Lcos_pos
      have hsq_psi : 0 < √((-ψ - (L - 2)) * (L - -ψ)) := Real.sqrt_pos.2 hpsi_pos
      calc (1 - b * cos (-ψ) ^ 2) / √((a + b * cos (-ψ) ^ 2) * (c + b * cos (-ψ) ^ 2))
          ≤ 1 / √((a + b * cos (-ψ) ^ 2) * (c + b * cos (-ψ) ^ 2)) :=
            div_le_div_of_nonneg_right hnum_le hrad_pos.le
        _ = 2 / (2 * √((a + b * cos (-ψ) ^ 2) * (c + b * cos (-ψ) ^ 2))) := by ring
        _ ≤ 2 / (√a * (√(b * (2 * L * cos L) * (2 - L)) / π *
              √((-ψ - (L - 2)) * (L - -ψ)))) :=
            div_le_div_of_nonneg_left zero_le_two
              (mul_pos (Real.sqrt_pos.2 ha)
                (mul_pos (div_pos hsq_2L Real.pi_pos) hsq_psi)) hden_ge
        _ = K * (1 / √((-ψ - (L - 2)) * (L - -ψ))) := by
            unfold K
            have ha0 : √a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
            have hbL0 : √(b * (2 * L * cos L) * (2 - L)) ≠ 0 := hsq_2L.ne'
            have hpi0 : π ≠ 0 := Real.pi_pos.ne'
            have hpsi0 : √((-ψ - (L - 2)) * (L - -ψ)) ≠ 0 := hsq_psi.ne'
            field_simp

/-- **Equation (11)**: By symmetry of the integrand in $\psi$,
$\Delta\phi_{\mathrm{osc}}(a,b,c) = 4 I_{a,b}(c, \varepsilon^*(b,c))$. -/
theorem montgomeryPhaseOsc_eq_four_mul_halfTreIntegral {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0) :
    montgomeryPhaseOsc a b c = 4 * halfTreIntegral a b c (oscTurningAngle b c) := by
  rw [montgomeryPhaseOsc_def, halfTreIntegral_def]
  set L := π / 2 - oscTurningAngle b c
  have hneg_eq : -(π / 2) + oscTurningAngle b c = -L := by unfold L; ring
  have hint_pos := intervalIntegrable_trigIntegrand_osc ha hb0 hb1 hc_lo hc_hi
  have hint_neg := intervalIntegrable_trigIntegrand_osc_neg ha hb0 hb1 hc_lo hc_hi
  rw [hneg_eq] at hint_neg ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
  have hsymm : ∫ ψ in -L..(0 : ℝ), trigIntegrand a b c ψ =
      ∫ ψ in (0 : ℝ)..L, trigIntegrand a b c ψ := by
    have hcomp := intervalIntegral.integral_comp_neg (f := trigIntegrand a b c) (a := -L) (b := 0)
    simp only [neg_zero, neg_neg, trigIntegrand_neg] at hcomp
    exact hcomp
  rw [hsymm]
  ring

/-- **Equations (12)–(13)**: For $c \in (-b, 0)$,
$\Delta\phi_{\mathrm{osc}}(a,b,c) = 2 F_{a,b}(c, -c/b)$. -/
theorem montgomeryPhaseOsc_eq_two_mul_incompleteEllipticF {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0) :
    montgomeryPhaseOsc a b c = 2 * incompleteEllipticF a b c (-c / b) := by
  have hε := oscTurningAngle_mem_Ioo hb0 hc_lo hc_hi
  rw [montgomeryPhaseOsc_eq_four_mul_halfTreIntegral ha hb0 hb1 hc_lo hc_hi,
    show (4 : ℝ) * halfTreIntegral a b c (oscTurningAngle b c) =
      2 * (2 * halfTreIntegral a b c (oscTurningAngle b c)) by ring,
    two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 c hε.1.le hε.2.le,
    sin_sq_oscTurningAngle hb0 hc_lo hc_hi]

/-- Rewriting $\Delta\phi_{\mathrm{osc}}(a, b, -b u) = 2 F_{a,b}(-b u, u)$ for $u \in (0, 1)$. -/
theorem montgomeryPhaseOsc_neg_mul_eq {a b u : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hu0 : 0 < u) (hu1 : u < 1) :
    montgomeryPhaseOsc a b (-b * u) = 2 * incompleteEllipticF a b (-b * u) u := by
  have hc_lo : -b < -b * u := by nlinarith
  have hc_hi : -b * u < 0 := by nlinarith
  rw [montgomeryPhaseOsc_eq_two_mul_incompleteEllipticF ha hb0 hb1 hc_lo hc_hi]
  have hu : -(-b * u) / b = u := by
    have hb : b ≠ 0 := hb0.ne'
    field_simp
  rw [hu]

/-- Strict monotonicity of $c \mapsto \Delta\phi_{\mathrm{osc}}(a,b,c)$ on $(-b, 0)$. -/
theorem strictMonoOn_montgomeryPhaseOsc {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    StrictMonoOn (montgomeryPhaseOsc a b) (Ioo (-b) 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have hb : b ≠ 0 := hb0.ne'
  have hu₁ : -c₁ / b ∈ Ioc (0 : ℝ) 1 := ⟨div_pos (neg_pos.2 hc₁.2) hb0,
    (div_le_one hb0).2 (by linarith [hc₁.1])⟩
  have hu₂ : -c₂ / b ∈ Ioc (0 : ℝ) 1 := ⟨div_pos (neg_pos.2 hc₂.2) hb0,
    (div_le_one hb0).2 (by linarith [hc₂.1])⟩
  have hult : -c₂ / b < -c₁ / b := div_lt_div_of_pos_right (by linarith) hb0
  have hc1_eq : -b * (-c₁ / b) = c₁ := by field_simp
  have hc2_eq : -b * (-c₂ / b) = c₂ := by field_simp
  rw [montgomeryPhaseOsc_eq_two_mul_incompleteEllipticF ha hb0 hb1 hc₁.1 hc₁.2,
    montgomeryPhaseOsc_eq_two_mul_incompleteEllipticF ha hb0 hb1 hc₂.1 hc₂.2]
  have hanti := strictAntiOn_incompleteEllipticF_diag ha hb0 hb1 hu₂ hu₁ hult
  dsimp only at hanti
  rw [hc1_eq, hc2_eq] at hanti
  linarith

/-- Limit of $\Delta\phi_{\mathrm{osc}}(a,b,c)$ as $c \to (-b)^+$ is $2\pi\mathcal{I}(a,b)$. -/
theorem tendsto_montgomeryPhaseOsc_nhdsGT_neg {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    Tendsto (montgomeryPhaseOsc a b) (𝓝[>] (-b)) (𝓝 (2 * π * geometricConstI a b)) := by
  have hmap : Tendsto (fun c : ℝ ↦ -c / b) (𝓝[>] (-b)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Continuous (fun c : ℝ ↦ -c / b) := by fun_prop
      have hval : -(-b) / b = 1 := by field_simp [hb0.ne']
      have hlim := (hcont.tendsto (-b)).mono_left (nhdsWithin_le_nhds (s := Ioi (-b)))
      rwa [hval] at hlim
    · filter_upwards [self_mem_nhdsWithin] with c hc
      rw [mem_Ioi] at hc
      rw [mem_Iio, div_lt_one hb0]
      linarith
  have hcomp := (tendsto_incompleteEllipticF_diag_nhdsLT_one ha hb0).comp hmap
  have hcongr : (fun c ↦ 2 * incompleteEllipticF a b (-b * (-c / b)) (-c / b)) =ᶠ[𝓝[>] (-b)]
      montgomeryPhaseOsc a b := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : -b < 0)] with c hc
    have hb : b ≠ 0 := hb0.ne'
    have hceq : -b * (-c / b) = c := by field_simp
    rw [hceq, montgomeryPhaseOsc_eq_two_mul_incompleteEllipticF ha hb0 hb1 hc.1 hc.2]
  simpa [mul_assoc] using (hcomp.const_mul 2).congr' hcongr

/-- Limit of $\Delta\phi_{\mathrm{osc}}(a,b,c)$ as $c \to 0^-$ is $+\infty$. -/
theorem tendsto_montgomeryPhaseOsc_nhdsLT_zero {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    Tendsto (montgomeryPhaseOsc a b) (𝓝[<] 0) atTop := by
  have hmap : Tendsto (fun c : ℝ ↦ -c / b) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Continuous (fun c : ℝ ↦ -c / b) := by fun_prop
      have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
      simpa using hlim
    · filter_upwards [self_mem_nhdsWithin] with c hc
      rw [mem_Iio] at hc
      exact div_pos (neg_pos.2 hc) hb0
  have hcomp := (tendsto_incompleteEllipticF_diag_nhdsGT_zero ha hb0 hb1).comp hmap
  have hcongr : (fun c ↦ 2 * incompleteEllipticF a b (-b * (-c / b)) (-c / b)) =ᶠ[𝓝[<] 0]
      montgomeryPhaseOsc a b := by
    filter_upwards [Ioo_mem_nhdsLT (by linarith : -b < 0)] with c hc
    have hb : b ≠ 0 := hb0.ne'
    have hceq : -b * (-c / b) = c := by field_simp
    rw [hceq, montgomeryPhaseOsc_eq_two_mul_incompleteEllipticF ha hb0 hb1 hc.1 hc.2]
  exact (Tendsto.const_mul_atTop two_pos hcomp).congr' hcongr

/-- **Theorem 1 (`\label{th:MP}`, part 1)**: For any $(a, b) \in (0, \infty) \times (0, 1)$,
$$\inf_{c \in (-b, 0)} \Delta\phi_{\mathrm{osc}}(a,b,c) = 2\pi \mathcal{I}(a,b).$$ -/
theorem sInf_montgomeryPhaseOsc {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    sInf ((montgomeryPhaseOsc a b) '' Ioo (-b) 0) = 2 * π * geometricConstI a b := by
  have hne : ((montgomeryPhaseOsc a b) '' Ioo (-b) 0).Nonempty :=
    ⟨montgomeryPhaseOsc a b (-b / 2), -b / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hlb : ∀ y ∈ (montgomeryPhaseOsc a b) '' Ioo (-b) 0,
      2 * π * geometricConstI a b ≤ y := by
    rintro y ⟨c, hc, rfl⟩
    have hb : b ≠ 0 := hb0.ne'
    have hu0 : 0 < -c / b := div_pos (neg_pos.2 hc.2) hb0
    have hu1 : -c / b < 1 := (div_lt_one hb0).2 (by linarith [hc.1])
    have hceq : -b * (-c / b) = c := by field_simp
    have hosc := montgomeryPhaseOsc_eq_two_mul_incompleteEllipticF ha hb0 hb1 hc.1 hc.2
    nth_rw 2 [← hceq] at hosc
    rw [hosc]
    have hbnd := (incompleteEllipticF_diag_bounds ha hb0 hu0 hu1).1
    rw [diagWeight_one a b] at hbnd
    linarith
  have hbdd : BddBelow ((montgomeryPhaseOsc a b) '' Ioo (-b) 0) :=
    ⟨2 * π * geometricConstI a b, hlb⟩
  refine le_antisymm ?_ (le_csInf hne hlb)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlim := tendsto_montgomeryPhaseOsc_nhdsGT_neg ha hb0 hb1
  have hev := (hlim.eventually (eventually_lt_nhds (by linarith :
    2 * π * geometricConstI a b < 2 * π * geometricConstI a b + ε))).and
    (Ioo_mem_nhdsGT (by linarith : -b < 0))
  obtain ⟨c, hlt, hc⟩ := hev.exists
  exact (csInf_le hbdd ⟨c, hc, rfl⟩).trans hlt.le

/-- **Theorem 1 (`\label{th:MP}`, part 2)**: An asymmetric rigid body is physical
($\mathcal{I}(a,b) \ge 1$) if and only if $\inf_{c \in (-b, 0)} \Delta\phi_{\mathrm{osc}}(a,b,c)
\ge 2\pi$. -/
theorem isPhysical_iff_two_pi_le_sInf_montgomeryPhaseOsc (I : RigidBodyMoments) :
    I.IsPhysical ↔
      2 * π ≤ sInf ((montgomeryPhaseOsc I.paramA I.paramB) '' Ioo (-I.paramB) 0) := by
  rw [I.isPhysical_iff_one_le_geometricConstI,
    sInf_montgomeryPhaseOsc I.paramA_pos I.paramB_pos I.paramB_lt_one]
  constructor
  · intro h
    nlinarith [Real.pi_pos]
  · intro h
    have hpi : 0 < 2 * π := by positivity
    nlinarith

/-! ### Rotating trajectories and Theorem 2 -/

/-- Montgomery phase $\Delta\phi_{\mathrm{rot}}(a,b,c)$ for rotating trajectories
(Eq. (14)):
$$\Delta\phi_{\mathrm{rot}}(a,b,c) = 4 \int_0^{\pi/2}
\frac{1 - b\cos^2\psi}{\sqrt{(a+b\cos^2\psi)(c+b\cos^2\psi)}}\,d\psi.$$ -/
noncomputable def montgomeryPhaseRot (a b c : ℝ) : ℝ :=
  4 * ∫ ψ in (0 : ℝ)..(π / 2), trigIntegrand a b c ψ

/-- Definitional expansion of `montgomeryPhaseRot`. -/
theorem montgomeryPhaseRot_def (a b c : ℝ) :
    montgomeryPhaseRot a b c = 4 * ∫ ψ in (0 : ℝ)..(π / 2), trigIntegrand a b c ψ :=
  rfl

/-- Continuity of `trigIntegrand a b c` on `ℝ` when `a > 0`, `b > 0`, and `c > 0`. -/
theorem continuous_trigIntegrand_of_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Continuous (trigIntegrand a b c) := by
  have hfn : trigIntegrand a b c = fun ψ ↦
      (1 - b * cos ψ ^ 2) / √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) :=
    funext fun ψ ↦ trigIntegrand_def a b c ψ
  rw [hfn]
  refine Continuous.div (by fun_prop) (Continuous.sqrt (by fun_prop)) fun ψ ↦ ?_
  have hcos : 0 ≤ cos ψ ^ 2 := sq_nonneg _
  have hab : 0 < a + b * cos ψ ^ 2 := by positivity
  have hcb : 0 < c + b * cos ψ ^ 2 := by positivity
  exact (Real.sqrt_pos.2 (mul_pos hab hcb)).ne'

/-- Strict anti-monotonicity of $c \mapsto \Delta\phi_{\mathrm{rot}}(a,b,c)$ on $(0, \infty)$
for $a > 0$ and $b \in (0, 1)$. -/
theorem strictAntiOn_montgomeryPhaseRot {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    StrictAntiOn (montgomeryPhaseRot a b) (Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have hc₁0 : 0 < c₁ := hc₁
  unfold montgomeryPhaseRot
  have hlt_int : ∫ ψ in (0 : ℝ)..(π / 2), trigIntegrand a b c₂ ψ <
      ∫ ψ in (0 : ℝ)..(π / 2), trigIntegrand a b c₁ ψ := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      Real.pi_div_two_pos (continuous_trigIntegrand_of_pos ha hb0 hc₂).continuousOn
      (continuous_trigIntegrand_of_pos ha hb0 hc₁).continuousOn (fun ψ _ ↦ ?_)
      ⟨0, ⟨le_rfl, Real.pi_div_two_pos.le⟩, ?_⟩
    · rw [trigIntegrand_def, trigIntegrand_def]
      have hcos : 0 ≤ cos ψ ^ 2 := sq_nonneg _
      have hnum : 0 ≤ 1 - b * cos ψ ^ 2 := by nlinarith [cos_sq_le_one ψ]
      have hab : 0 < a + b * cos ψ ^ 2 := by positivity
      have hcb1 : 0 < c₁ + b * cos ψ ^ 2 := by positivity
      have hden1 : 0 < √((a + b * cos ψ ^ 2) * (c₁ + b * cos ψ ^ 2)) := by positivity
      refine div_le_div_of_nonneg_left hnum hden1 (Real.sqrt_le_sqrt ?_)
      nlinarith
    · rw [trigIntegrand_def, trigIntegrand_def]
      simp only [cos_zero, one_pow, mul_one]
      have hnum : 0 < 1 - b := by linarith
      have hab : 0 < a + b := by positivity
      have hcb1 : 0 < c₁ + b := by positivity
      have hden1 : 0 < √((a + b) * (c₁ + b)) := by positivity
      refine div_lt_div_of_pos_left hnum hden1 (Real.sqrt_lt_sqrt (by positivity) ?_)
      nlinarith
  linarith

/-- Trigonometric integral identity:
$\int_0^{\pi/2} \frac{1}{a + b\cos^2\psi}\,d\psi = \frac{\pi}{2\sqrt{a(a+b)}}$
for $a > 0$ and $a + b > 0$. -/
theorem integral_one_div_add_mul_cos_sq {a b : ℝ} (ha : 0 < a) (hab : 0 < a + b) :
    ∫ ψ in (0 : ℝ)..(π / 2), 1 / (a + b * cos ψ ^ 2) = π / (2 * √(a * (a + b))) := by
  have hp : 0 < √(a + b) := Real.sqrt_pos.2 hab
  have hq : 0 < √a := Real.sqrt_pos.2 ha
  have hcont_all : Continuous (fun ψ : ℝ ↦ 1 / (a + b * cos ψ ^ 2)) := by
    refine Continuous.div continuous_const (by fun_prop) fun ψ ↦ ?_
    have hcos0 : 0 ≤ cos ψ ^ 2 := sq_nonneg _
    have hcos1 : cos ψ ^ 2 ≤ 1 := cos_sq_le_one ψ
    have hpos : 0 < a + b * cos ψ ^ 2 := by
      rcases le_or_gt 0 b with hb | hb
      · positivity
      · nlinarith
    exact hpos.ne'
  have hlim_lhs : Tendsto (fun T : ℝ ↦ ∫ ψ in (0 : ℝ)..arctan T, 1 / (a + b * cos ψ ^ 2))
      atTop (𝓝 (∫ ψ in (0 : ℝ)..(π / 2), 1 / (a + b * cos ψ ^ 2))) := by
    have hcont_int : Continuous (fun x ↦ ∫ ψ in (0 : ℝ)..x, 1 / (a + b * cos ψ ^ 2)) :=
      intervalIntegral.continuous_primitive (fun x y ↦ hcont_all.intervalIntegrable x y) 0
    exact (hcont_int.tendsto (π / 2)).comp
      (tendsto_arctan_atTop.mono_right (nhdsWithin_le_nhds (s := Iio (π / 2))))
  have hlim_rhs : Tendsto (fun T : ℝ ↦ (1 / √(a * (a + b))) * arctan ((√a / √(a + b)) * T))
      atTop (𝓝 (π / (2 * √(a * (a + b))))) := by
    have hscale : Tendsto (fun T : ℝ ↦ (√a / √(a + b)) * T) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_id
    have hatan := ((tendsto_arctan_atTop.mono_right (nhdsWithin_le_nhds (s := Iio (π / 2)))).comp
      hscale).const_mul (1 / √(a * (a + b)))
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hatan
  have heq : ∀ T : ℝ, 0 < T →
      ∫ ψ in (0 : ℝ)..arctan T, 1 / (a + b * cos ψ ^ 2) =
        (1 / √(a * (a + b))) * arctan ((√a / √(a + b)) * T) := by
    intro T hT
    have hderiv_lhs : ∀ t ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun s ↦ ∫ ψ in (0 : ℝ)..arctan s, 1 / (a + b * cos ψ ^ 2))
          ((1 / (a + b * cos (arctan t) ^ 2)) * (1 / (1 + t ^ 2))) t := by
      intro t _
      have hint : IntervalIntegrable (fun ψ ↦ 1 / (a + b * cos ψ ^ 2)) volume 0 (arctan t) :=
        hcont_all.intervalIntegrable 0 (arctan t)
      have hsc : HasStrictDerivAt (fun x ↦ ∫ ψ in (0 : ℝ)..x, 1 / (a + b * cos ψ ^ 2))
          (1 / (a + b * cos (arctan t) ^ 2)) (arctan t) :=
        intervalIntegral.integral_hasStrictDerivAt_right hint
          (hcont_all.stronglyMeasurableAtFilter volume (𝓝 (arctan t)))
          hcont_all.continuousAt
      exact hsc.hasDerivAt.comp t (Real.hasDerivAt_arctan t)
    have hderiv_rhs : ∀ t ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun s ↦ (1 / √(a * (a + b))) * arctan ((√a / √(a + b)) * s))
          ((1 / (a + b * cos (arctan t) ^ 2)) * (1 / (1 + t ^ 2))) t := by
      intro t _
      have hlin : HasDerivAt (fun s ↦ (√a / √(a + b)) * s) (√a / √(a + b)) t := by
        simpa using (hasDerivAt_id t).const_mul (√a / √(a + b))
      refine ((Real.hasDerivAt_arctan ((√a / √(a + b)) * t)).comp t hlin).const_mul
        (1 / √(a * (a + b))) |>.congr_deriv ?_
      rw [Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity),
        Real.sqrt_mul ha.le]
      have hp0 : √(a + b) ≠ 0 := hp.ne'
      have hq0 : √a ≠ 0 := hq.ne'
      have h1t : 1 + t ^ 2 ≠ 0 := by positivity
      have hden : (a + b) + a * t ^ 2 ≠ 0 := by positivity
      have hden2 : a + a * t ^ 2 + b ≠ 0 := by
        have ht2 : 0 ≤ a * t ^ 2 := mul_nonneg ha.le (sq_nonneg t)
        linarith
      have hsqp : √(a + b) ^ 2 = a + b := Real.sq_sqrt hab.le
      have hsqq : √a ^ 2 = a := Real.sq_sqrt ha.le
      field_simp
      rw [hsqp, hsqq, eq_div_iff (by intro h; apply hden2; linear_combination h)]
      ring
    have hint : IntervalIntegrable
        (fun t ↦ (1 / (a + b * cos (arctan t) ^ 2)) * (1 / (1 + t ^ 2))) volume 0 T := by
      refine ((hcont_all.comp Real.continuous_arctan).mul
        (Continuous.div continuous_const (by fun_prop) fun t ↦ by positivity)).intervalIntegrable
        0 T
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_lhs hint
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_rhs hint
    simp only [arctan_zero, intervalIntegral.integral_same, sub_zero, mul_zero] at h1 h2
    rw [← h1, ← h2]
  refine tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact (heq T hT).symm

/-- **Equation (14b)**: Exact evaluation of the limiting rotating integral
$$4 \int_0^{\pi/2} \frac{1 - b\cos^2\psi}{a + b\cos^2\psi}\,d\psi = 2\pi\mathcal{J}(a,b).$$ -/
theorem montgomeryPhaseRot_limit_eq_two_pi_mul_geometricConstJ {a b : ℝ} (ha : 0 < a)
    (hab : 0 < a + b) :
    4 * ∫ ψ in (0 : ℝ)..(π / 2), (1 - b * cos ψ ^ 2) / (a + b * cos ψ ^ 2) =
      2 * π * geometricConstJ a b := by
  have hcongr : ∫ ψ in (0 : ℝ)..(π / 2), (1 - b * cos ψ ^ 2) / (a + b * cos ψ ^ 2) =
      ∫ ψ in (0 : ℝ)..(π / 2), ((1 + a) * (1 / (a + b * cos ψ ^ 2)) - 1) := by
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    have hcos0 : 0 ≤ cos ψ ^ 2 := sq_nonneg _
    have hcos1 : cos ψ ^ 2 ≤ 1 := cos_sq_le_one ψ
    have hpos : 0 < a + b * cos ψ ^ 2 := by
      rcases le_or_gt 0 b with hb | hb
      · positivity
      · nlinarith
    have hne : a + b * cos ψ ^ 2 ≠ 0 := hpos.ne'
    field_simp
    ring
  have hint1 : IntervalIntegrable (fun ψ ↦ (1 + a) * (1 / (a + b * cos ψ ^ 2)))
      volume 0 (π / 2) := by
    refine Continuous.intervalIntegrable ?_ 0 (π / 2)
    refine continuous_const.mul (Continuous.div continuous_const (by fun_prop) fun ψ ↦ ?_)
    have hcos0 : 0 ≤ cos ψ ^ 2 := sq_nonneg _
    have hcos1 : cos ψ ^ 2 ≤ 1 := cos_sq_le_one ψ
    have hpos : 0 < a + b * cos ψ ^ 2 := by
      rcases le_or_gt 0 b with hb | hb
      · positivity
      · nlinarith
    exact hpos.ne'
  rw [hcongr, intervalIntegral.integral_sub hint1 intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_one_div_add_mul_cos_sq ha hab,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, geometricConstJ_def]
  ring

/-- Limit of $\Delta\phi_{\mathrm{rot}}(a,b,c)$ as $c \to a^-$ is $2\pi\mathcal{J}(a,b)$. -/
theorem tendsto_montgomeryPhaseRot_nhdsLT {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    Tendsto (montgomeryPhaseRot a b) (𝓝[<] a) (𝓝 (2 * π * geometricConstJ a b)) := by
  have hab : 0 < a + b := by positivity
  rw [← montgomeryPhaseRot_limit_eq_two_pi_mul_geometricConstJ ha hab]
  unfold montgomeryPhaseRot
  refine Tendsto.const_mul 4 ?_
  have hnhds : Ioo (a / 2) a ∈ 𝓝[<] a := Ioo_mem_nhdsLT (by linarith)
  have hdom : IntervalIntegrable (fun _ : ℝ ↦ 1 / √(a * (a / 2))) volume 0 (π / 2) :=
    intervalIntegrable_const
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ 1 / √(a * (a / 2))) ?_ ?_ hdom ?_
  · filter_upwards [hnhds] with c hc
    exact (continuous_trigIntegrand_of_pos ha hb0 (by linarith [hc.1])).aestronglyMeasurable
  · filter_upwards [hnhds] with c hc
    refine Filter.Eventually.of_forall fun ψ _ ↦ ?_
    rw [trigIntegrand_def]
    have hc0 : 0 < c := by linarith [hc.1]
    have hc_lo : a / 2 < c := hc.1
    have hcos : 0 ≤ cos ψ ^ 2 := sq_nonneg _
    have hab_pos : 0 < a + b * cos ψ ^ 2 := by positivity
    have hcb_pos : 0 < c + b * cos ψ ^ 2 := by positivity
    have hnum_nonneg : 0 ≤ 1 - b * cos ψ ^ 2 := by nlinarith [cos_sq_le_one ψ]
    have hnum_le : 1 - b * cos ψ ^ 2 ≤ 1 := by nlinarith
    have hden_pos : 0 < √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le)]
    refine div_le_div₀ zero_le_one hnum_le (by positivity) (Real.sqrt_le_sqrt ?_)
    nlinarith
  · refine Filter.Eventually.of_forall fun ψ _ ↦ ?_
    simp_rw [trigIntegrand_def]
    have hcos : 0 ≤ cos ψ ^ 2 := sq_nonneg _
    have hab_pos : 0 < a + b * cos ψ ^ 2 := by positivity
    have hlim_den : Tendsto (fun c : ℝ ↦ √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)))
        (𝓝[<] a) (𝓝 (a + b * cos ψ ^ 2)) := by
      have hc : Continuous (fun c : ℝ ↦ √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2))) := by
        fun_prop
      have hval : √((a + b * cos ψ ^ 2) * (a + b * cos ψ ^ 2)) = a + b * cos ψ ^ 2 := by
        rw [← sq, Real.sqrt_sq hab_pos.le]
      have hlim := (hc.tendsto a).mono_left (nhdsWithin_le_nhds (s := Iio a))
      rwa [hval] at hlim
    exact tendsto_const_nhds.div hlim_den hab_pos.ne'

/-- **Theorem 2**: For any $(a, b) \in (0, \infty) \times (0, 1)$,
$$\inf_{c \in (0, a)} \Delta\phi_{\mathrm{rot}}(a,b,c) = 2\pi \mathcal{J}(a,b).$$ -/
theorem sInf_montgomeryPhaseRot {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    sInf ((montgomeryPhaseRot a b) '' Ioo 0 a) = 2 * π * geometricConstJ a b := by
  have hab : 0 < a + b := by positivity
  have hne : ((montgomeryPhaseRot a b) '' Ioo 0 a).Nonempty :=
    ⟨montgomeryPhaseRot a b (a / 2), a / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hlb : ∀ y ∈ (montgomeryPhaseRot a b) '' Ioo 0 a,
      2 * π * geometricConstJ a b ≤ y := by
    rintro y ⟨c, hc, rfl⟩
    rw [← montgomeryPhaseRot_limit_eq_two_pi_mul_geometricConstJ ha hab]
    unfold montgomeryPhaseRot
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine intervalIntegral.integral_mono_on Real.pi_div_two_pos.le
      (by
        refine Continuous.intervalIntegrable ?_ 0 (π / 2)
        refine Continuous.div (by fun_prop) (by fun_prop) fun ψ ↦ ?_
        have hcos : 0 ≤ cos ψ ^ 2 := sq_nonneg _
        have hab_pos : 0 < a + b * cos ψ ^ 2 := by positivity
        exact hab_pos.ne')
      ((continuous_trigIntegrand_of_pos ha hb0 hc.1).intervalIntegrable 0 (π / 2))
      fun ψ _ ↦ ?_
    rw [trigIntegrand_def]
    have hc0 : 0 < c := hc.1
    have hcos : 0 ≤ cos ψ ^ 2 := sq_nonneg _
    have hab_pos : 0 < a + b * cos ψ ^ 2 := by positivity
    have hcb_pos : 0 < c + b * cos ψ ^ 2 := by positivity
    have hnum_nonneg : 0 ≤ 1 - b * cos ψ ^ 2 := by nlinarith [cos_sq_le_one ψ]
    have hden_le : √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) ≤ a + b * cos ψ ^ 2 := by
      conv_rhs => rw [← Real.sqrt_sq hab_pos.le]
      refine Real.sqrt_le_sqrt ?_
      nlinarith [hc.2]
    exact div_le_div_of_nonneg_left hnum_nonneg (by positivity) hden_le
  have hbdd : BddBelow ((montgomeryPhaseRot a b) '' Ioo 0 a) :=
    ⟨2 * π * geometricConstJ a b, hlb⟩
  refine le_antisymm ?_ (le_csInf hne hlb)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlim := tendsto_montgomeryPhaseRot_nhdsLT ha hb0 hb1
  have hev := (hlim.eventually (eventually_lt_nhds (by linarith :
    2 * π * geometricConstJ a b < 2 * π * geometricConstJ a b + ε))).and
    (Ioo_mem_nhdsLT ha)
  obtain ⟨c, hlt, hc⟩ := hev.exists
  exact (csInf_le hbdd ⟨c, hc, rfl⟩).trans hlt.le

end Papers.arxiv_2302_01758
