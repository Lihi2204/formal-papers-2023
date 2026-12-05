module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Nonergodic Brownian
   oscillator: High-frequency response", arXiv:2304.07371 (v1),
   https://arxiv.org/abs/2304.07371, DOI: https://doi.org/10.1103/PhysRevE.107.044107. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07371.KernelAndGreen

import Papers.arxiv_2304_07371.GreenRegularity
import Papers.arxiv_2304_07371.LaplaceAndSpectral
import PaperLib.Analysis.LaplaceTransform.RealUniqueness
import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Homogeneous Generalized Langevin Equation for the Green's Function

This module establishes the Leibniz differentiation rule for Volterra-type parameter integrals,
parity symmetries of the Green's function $G(t)$ (Eq. (11)) and Rubin-chain dissipation
kernel $K(t)$ (Eq. (2)), initial velocity $\dot{G}(0) = 1$, and the homogeneous generalized
Langevin integro-differential equation
$$\ddot{G}(u) + \omega^2 G(u) + \int_0^u K(u - r)\dot{G}(r)\,dr = 0 \qquad (u \in \mathbb{R}).$$

## Main declarations

- `Papers.arxiv_2304_07371.hasDerivAt_integral_conv`: Leibniz differentiation of causal
  convolution integrals $u \mapsto \int_0^u \Phi(u - \tau) f(\tau)\,d\tau$.
- `Papers.arxiv_2304_07371.greenFn_neg`, `Papers.arxiv_2304_07371.deriv_greenFn_neg`,
  `Papers.arxiv_2304_07371.dissipationKernel_neg`: odd/even parity of $G$, $\dot{G}$, and $K$.
- `Papers.arxiv_2304_07371.greenFn_deriv_zero`: initial velocity $\dot{G}(0) = 1$ for
  $\omega_0 > 0, \omega > 0$.
- `Papers.arxiv_2304_07371.greenFn_satisfies_homog_gle`: homogeneous generalized Langevin
  equation for $G(u)$ on $\mathbb{R}$.

## Source correspondence

From `paper.tex` (`arXiv:2304.07371v1`, Section 2, lines 206–290):
- Eqs. (2), (9), (11): `greenFn_deriv_zero`,
  `greenFn_satisfies_homog_gle`.

## Formalization Notes

None in Section 2 (`paper.tex:206-290`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2304_07371

/-! ### Leibniz differentiation rule for convolution integrals -/

/-- Leibniz differentiation rule for causal convolution integrals
$u \mapsto \int_0^u \Phi(u - \tau) f(\tau)\,d\tau$ when $\Phi$ is $C^1$ and $f$ is continuous. -/
theorem hasDerivAt_integral_conv {Φ Φ' f : ℝ → ℝ}
    (hΦ : ∀ x : ℝ, HasDerivAt Φ (Φ' x) x) (hΦ' : Continuous Φ') (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ τ in (0 : ℝ)..u, Φ (u - τ) * f τ)
      (Φ 0 * f t + ∫ τ in (0 : ℝ)..t, Φ' (t - τ) * f τ) t := by
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun x ↦ (hΦ x).continuousAt
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨Cf, hCf⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    (f := fun τ : ℝ ↦ |f τ|) (by fun_prop)
  let Mf := max Cf 0 + 1
  have hMf : 0 < Mf := by positivity
  have hf_bd : ∀ τ ∈ uIcc (0 : ℝ) t, |f τ| ≤ Mf := by
    intro τ hτ
    have h1 := hCf τ hτ
    rw [Real.norm_eq_abs, abs_abs] at h1
    exact h1.trans ((le_max_left _ _).trans (by linarith))
  have hcont_pt : ContinuousAt (fun p : ℝ × ℝ ↦ Φ (p.1 - p.2) * f p.2) (t, t) :=
    ((hΦ_cont.comp (continuous_fst.sub continuous_snd)).mul (hf.comp continuous_snd)).continuousAt
  obtain ⟨δ₁, hδ₁, hpt⟩ := Metric.continuousAt_iff.mp hcont_pt (ε / 4) (by positivity)
  let R := |t| + 1
  have hΦ'_uc :=
    (isCompact_Icc (a := -R) (b := R)).uniformContinuousOn_of_continuous hΦ'.continuousOn
  obtain ⟨δ₂, hδ₂, huc⟩ := Metric.uniformContinuousOn_iff.mp hΦ'_uc
    (ε / (4 * Mf * R)) (by positivity)
  refine ⟨min (min (δ₁ / 2) δ₂) 1, lt_min (lt_min (half_pos hδ₁) hδ₂) zero_lt_one, fun {x'} hh ↦ ?_⟩
  let h := x' - t
  have hx' : x' = t + h := by ring
  rw [hx', Real.dist_eq, add_sub_cancel_left] at hh ⊢
  rcases eq_or_ne h 0 with hh0 | hh0
  · rw [hh0]; simpa using hε
  have hh_abs : 0 < |h| := abs_pos.mpr hh0
  have hh_lt1 : |h| < 1 := lt_of_lt_of_le hh (min_le_right _ _)
  have hh_ltδ₁ : |h| < δ₁ / 2 := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _))
  have hh_ltδ₂ : |h| < δ₂ := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_right _ _))
  have hsplit : (∫ τ in (0 : ℝ)..(t + h), Φ (t + h - τ) * f τ) -
      ∫ τ in (0 : ℝ)..t, Φ (t - τ) * f τ =
      (∫ τ in (0 : ℝ)..t, (Φ (t + h - τ) - Φ (t - τ)) * f τ) +
      ∫ τ in t..(t + h), Φ (t + h - τ) * f τ := by
    have hi1 : IntervalIntegrable (fun τ ↦ Φ (t + h - τ) * f τ) volume 0 t :=
      (by fun_prop : Continuous fun τ ↦ Φ (t + h - τ) * f τ).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun τ ↦ Φ (t + h - τ) * f τ) volume t (t + h) :=
      (by fun_prop : Continuous fun τ ↦ Φ (t + h - τ) * f τ).intervalIntegrable t (t + h)
    have hi3 : IntervalIntegrable (fun τ ↦ Φ (t - τ) * f τ) volume 0 t :=
      (by fun_prop : Continuous fun τ ↦ Φ (t - τ) * f τ).intervalIntegrable 0 t
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_right_comm,
      ← intervalIntegral.integral_sub hi1 hi3]
    congr 1; exact intervalIntegral.integral_congr fun τ _ ↦ by ring
  have htail_bd : |∫ τ in t..(t + h), (Φ (t + h - τ) * f τ - Φ 0 * f t)| ≤ (ε / 4) * |h| := by
    rw [← Real.norm_eq_abs]
    have hlen : |t + h - t| = |h| := by ring_nf
    rw [← hlen]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 4) fun τ hτ ↦ ?_
    have hτ_dist : |τ - t| ≤ |h| := by
      rcases le_total 0 h with hh0' | hh0'
      · rw [uIoc_of_le (by linarith)] at hτ
        rw [abs_of_pos (sub_pos.mpr hτ.1), abs_of_nonneg hh0']; linarith [hτ.2]
      · rw [uIoc_of_ge (by linarith)] at hτ
        rw [abs_of_nonpos (sub_nonpos.mpr hτ.2), abs_of_nonpos hh0']; linarith [hτ.1]
    have hdist_prod : dist (t + h, τ) (t, t) < δ₁ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      refine ⟨by ring_nf; linarith, by linarith⟩
    have hd := hpt hdist_prod
    rw [Real.dist_eq, sub_self] at hd
    simpa [Real.norm_eq_abs] using hd.le
  have hbulk_bd :
      |∫ τ in (0 : ℝ)..t, ((Φ (t + h - τ) - Φ (t - τ)) * f τ - h * (Φ' (t - τ) * f τ))| ≤
        (ε / 4) * |h| := by
    rw [← Real.norm_eq_abs]
    have hlen : |t - 0| ≤ R := by rw [sub_zero]; dsimp [R]; linarith
    calc ‖∫ τ in (0 : ℝ)..t, ((Φ (t + h - τ) - Φ (t - τ)) * f τ - h * (Φ' (t - τ) * f τ))‖
        ≤ (ε / (4 * Mf * R) * |h| * Mf) * |t - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
          have hτ_mem : τ ∈ uIcc (0 : ℝ) t := uIoc_subset_uIcc hτ
          let ψ : ℝ → ℝ := fun z ↦ Φ z - z * Φ' (t - τ)
          have hψ_deriv : ∀ z ∈ uIcc (t - τ) (t + h - τ),
              HasDerivWithinAt ψ (Φ' z - Φ' (t - τ)) (uIcc (t - τ) (t + h - τ)) z := by
            intro z _
            have hid : HasDerivAt (fun y : ℝ ↦ y * Φ' (t - τ)) (Φ' (t - τ)) z := by
              simpa using (hasDerivAt_id' z).mul_const (Φ' (t - τ))
            exact ((hΦ z).sub hid).hasDerivWithinAt
          have hψ_lip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            hψ_deriv (fun z hz ↦ by
              rw [Real.norm_eq_abs]
              have hz_sub : |z - (t - τ)| ≤ |h| := by
                rcases le_total 0 h with hh0' | hh0'
                · rw [uIcc_of_le (by linarith)] at hz
                  rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg hh0']; linarith [hz.2]
                · rw [uIcc_of_ge (by linarith)] at hz
                  rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos hh0']; linarith [hz.1]
              have hsub_abs : |t - τ| ≤ |t| := by
                rcases le_total 0 t with ht0 | ht0
                · rw [uIcc_of_le ht0] at hτ_mem
                  rw [abs_of_nonneg (sub_nonneg.mpr hτ_mem.2), abs_of_nonneg ht0]
                  linarith [hτ_mem.1]
                · rw [uIcc_of_ge ht0] at hτ_mem
                  rw [abs_of_nonpos (sub_nonpos.mpr hτ_mem.1), abs_of_nonpos ht0]
                  linarith [hτ_mem.2]
              have hx_icc : t - τ ∈ Icc (-R) R :=
                abs_le.mp (hsub_abs.trans (by dsimp [R]; linarith))
              have hz_icc : z ∈ Icc (-R) R := abs_le.mp (by
                calc |z| = |(z - (t - τ)) + (t - τ)| := by ring_nf
                  _ ≤ |z - (t - τ)| + |t - τ| := abs_add_le _ _
                  _ ≤ |h| + |t| := add_le_add hz_sub hsub_abs
                  _ ≤ R := by dsimp [R]; linarith)
              have hd := huc z hz_icc (t - τ) hx_icc
                (by rw [Real.dist_eq]; exact lt_of_le_of_lt hz_sub hh_ltδ₂)
              rw [Real.dist_eq] at hd
              exact hd.le)
            (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc (x := t - τ) (y := t + h - τ)
          rw [Real.norm_eq_abs, Real.norm_eq_abs] at hψ_lip
          have hψ_id :
              ψ (t + h - τ) - ψ (t - τ) = Φ (t + h - τ) - Φ (t - τ) - h * Φ' (t - τ) := by
            dsimp [ψ]; ring
          have hlen_h : |t + h - τ - (t - τ)| = |h| := by ring_nf
          rw [hψ_id, hlen_h] at hψ_lip
          have hfac : (Φ (t + h - τ) - Φ (t - τ)) * f τ - h * (Φ' (t - τ) * f τ) =
              (Φ (t + h - τ) - Φ (t - τ) - h * Φ' (t - τ)) * f τ := by ring
          rw [Real.norm_eq_abs, hfac, abs_mul]
          exact mul_le_mul hψ_lip (hf_bd τ hτ_mem) (abs_nonneg _) (by positivity)
      _ ≤ (ε / (4 * Mf * R) * |h| * Mf) * R := by gcongr
      _ = (ε / 4) * |h| := by field_simp [hMf.ne', (by positivity : R ≠ 0)]
  have htot_eq : (∫ τ in (0 : ℝ)..(t + h), Φ (t + h - τ) * f τ) -
      (∫ τ in (0 : ℝ)..t, Φ (t - τ) * f τ) -
      h • (Φ 0 * f t + ∫ τ in (0 : ℝ)..t, Φ' (t - τ) * f τ) =
      (∫ τ in (0 : ℝ)..t, ((Φ (t + h - τ) - Φ (t - τ)) * f τ - h * (Φ' (t - τ) * f τ))) +
      ∫ τ in t..(t + h), (Φ (t + h - τ) * f τ - Φ 0 * f t) := by
    have hb1 : IntervalIntegrable (fun τ ↦ (Φ (t + h - τ) - Φ (t - τ)) * f τ) volume 0 t :=
      (by fun_prop : Continuous fun τ ↦ (Φ (t + h - τ) - Φ (t - τ)) * f τ).intervalIntegrable 0 t
    have hb2 : IntervalIntegrable (fun τ ↦ h * (Φ' (t - τ) * f τ)) volume 0 t :=
      (by fun_prop : Continuous fun τ ↦ h * (Φ' (t - τ) * f τ)).intervalIntegrable 0 t
    have ht1 : IntervalIntegrable (fun τ ↦ Φ (t + h - τ) * f τ) volume t (t + h) :=
      (by fun_prop : Continuous fun τ ↦ Φ (t + h - τ) * f τ).intervalIntegrable t (t + h)
    have ht2 : IntervalIntegrable (fun _ : ℝ ↦ Φ 0 * f t) volume t (t + h) :=
      intervalIntegrable_const
    rw [hsplit, intervalIntegral.integral_sub hb1 hb2, intervalIntegral.integral_sub ht1 ht2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, htot_eq, sub_zero, abs_of_nonneg (by positivity)]
  have htri : |(∫ τ in (0 : ℝ)..t, ((Φ (t + h - τ) - Φ (t - τ)) * f τ - h * (Φ' (t - τ) * f τ))) +
      ∫ τ in t..(t + h), (Φ (t + h - τ) * f τ - Φ 0 * f t)| ≤ (ε / 2) * |h| :=
    (abs_add_le _ _).trans (by linarith)
  calc |h|⁻¹ * |_ + _| ≤ |h|⁻¹ * ((ε / 2) * |h|) := mul_le_mul_of_nonneg_left htri (by positivity)
    _ = ε / 2 := by field_simp [hh_abs.ne']
    _ < ε := half_lt_self hε

/-! ### Parity symmetries of the Green's function and dissipation kernel -/

/-- Odd symmetry $G(-u) = -G(u)$ of the Green's function for all $u \in \mathbb{R}$. -/
theorem greenFn_neg {ω₀ ω : ℝ} (u : ℝ) : greenFn ω₀ ω (-u) = -greenFn ω₀ ω u := by
  have herg : ergodicGreen ω₀ ω (-u) = -ergodicGreen ω₀ ω u := by
    rw [ergodicGreen_def, ergodicGreen_def, ← mul_neg, ← intervalIntegral.integral_neg]
    congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show x * ω₀ * -u = -(x * ω₀ * u) by ring, Real.sin_neg]; ring
  rw [greenFn_def, greenFn_def]
  split_ifs with hle
  · exact herg
  · rw [herg, show locModeFreq ω₀ ω * -u = -(locModeFreq ω₀ ω * u) by ring, Real.sin_neg]; ring

/-- Even symmetry $\dot{G}(-u) = \dot{G}(u)$ of the Green's function derivative for
$\omega_0 > 0, \omega > 0$. -/
theorem deriv_greenFn_neg {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω) (u : ℝ) :
    deriv (greenFn ω₀ ω) (-u) = deriv (greenFn ω₀ ω) u := by
  obtain ⟨hcd, _, _, _, _⟩ := greenFn_contDiff_and_bounds hω₀ hω
  have hd : HasDerivAt (fun v : ℝ ↦ -greenFn ω₀ ω (-v)) (deriv (greenFn ω₀ ω) (-u)) u := by
    have h1 := ((hcd.differentiable (by norm_num) (-u)).hasDerivAt.comp u (hasDerivAt_neg u)).neg
    refine h1.congr_deriv ?_; ring
  have heq : (fun v : ℝ ↦ -greenFn ω₀ ω (-v)) = greenFn ω₀ ω := by
    ext v; rw [greenFn_neg, neg_neg]
  rw [heq] at hd
  exact hd.unique (hcd.differentiable (by norm_num) u).hasDerivAt

private lemma deriv2_greenFn_neg {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω) (u : ℝ) :
    deriv (deriv (greenFn ω₀ ω)) (-u) = -deriv (deriv (greenFn ω₀ ω)) u := by
  obtain ⟨hcd, _, _, _, _⟩ := greenFn_contDiff_and_bounds hω₀ hω
  have hcd1 : ContDiff ℝ 1 (deriv (greenFn ω₀ ω)) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv] at hcd
    exact hcd.2.2
  have hd : HasDerivAt (fun v : ℝ ↦ deriv (greenFn ω₀ ω) (-v))
      (-deriv (deriv (greenFn ω₀ ω)) (-u)) u := by
    have h1 := (hcd1.differentiable (by norm_num) (-u)).hasDerivAt.comp u (hasDerivAt_neg u)
    refine h1.congr_deriv ?_; ring
  have heq : (fun v : ℝ ↦ deriv (greenFn ω₀ ω) (-v)) = deriv (greenFn ω₀ ω) :=
    funext (deriv_greenFn_neg hω₀ hω)
  rw [heq] at hd
  linarith [hd.unique (hcd1.differentiable (by norm_num) u).hasDerivAt]

/-- Even symmetry $K(-v) = K(v)$ of the Rubin-chain dissipation kernel for all
$\omega_0, v \in \mathbb{R}$. -/
theorem dissipationKernel_neg (ω₀ v : ℝ) : dissipationKernel ω₀ (-v) = dissipationKernel ω₀ v := by
  rw [dissipationKernel_eq_poisson, dissipationKernel_eq_poisson]
  congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [show x * ω₀ * -v = -(x * ω₀ * v) by ring, Real.cos_neg]

/-! ### Homogeneous GLE and initial velocity for the Green's function -/

private lemma greenFn_ode_all {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω) :
    deriv (greenFn ω₀ ω) 0 = 1 ∧
      ∀ u : ℝ, deriv (deriv (greenFn ω₀ ω)) u + ω ^ 2 * greenFn ω₀ ω u +
        (∫ r in (0 : ℝ)..u, dissipationKernel ω₀ (u - r) * deriv (greenFn ω₀ ω) r) = 0 := by
  obtain ⟨hcd, M₂, hM₂_nn, hG''_bdd, hG'_bdd, hG_bdd⟩ := greenFn_contDiff_and_bounds hω₀ hω
  let G := greenFn ω₀ ω
  let G' := deriv G
  let G'' := deriv G'
  have hcd1 : ContDiff ℝ 1 G' := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv] at hcd
    exact hcd.2.2
  have hdG : ∀ u, HasDerivAt G (G' u) u := fun u ↦ (hcd.differentiable (by norm_num) u).hasDerivAt
  have hdG' : ∀ u, HasDerivAt G' (G'' u) u :=
    fun u ↦ (hcd1.differentiable (by norm_num) u).hasDerivAt
  have hG''_cont : Continuous G'' := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv] at hcd1
    exact hcd1.2.2.continuous
  let C : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, dissipationKernel ω₀ (u - r) * G' r
  have hK_cont : Continuous (dissipationKernel ω₀) := by
    rw [show dissipationKernel ω₀ = fun t ↦
        ω₀ ^ 2 / 4 * (Real.besselJ 0 (ω₀ * t) + Real.besselJ 2 (ω₀ * t)) from
      funext (dissipationKernel_def ω₀)]
    have hb0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_int 0
    have hb2 : Continuous (Real.besselJ 2) := by simpa using Real.continuous_besselJ_int 2
    fun_prop
  have hC_cont : Continuous C :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun u r ↦ dissipationKernel ω₀ (u - r) * G' r)
      ((hK_cont.comp (continuous_fst.sub continuous_snd)).mul
        (hcd1.continuous.comp continuous_snd))
      continuous_id
  let H : ℝ → ℝ := fun u ↦ G'' u + ω ^ 2 * G u + C u
  have hH_cont : Continuous H := by
    dsimp [H]; exact (hG''_cont.add (continuous_const.mul hcd.continuous)).add hC_cont
  let C₀ := M₂
  let C₁ := (ω ^ 2 + dissipationKernel ω₀ 0) * |G' 0|
  let C₂ := (ω ^ 2 + dissipationKernel ω₀ 0) * M₂
  have hH_poly : ∀ u : ℝ, 0 ≤ u → |H u| ≤ C₀ + C₁ * u + C₂ * u ^ 2 := by
    intro u hu
    have hK0 : 0 ≤ dissipationKernel ω₀ 0 := by rw [dissipationKernel_zero]; positivity
    have hC_bd : |C u| ≤ dissipationKernel ω₀ 0 * (|G' 0| * u + M₂ * u ^ 2) := by
      dsimp [C]; rw [← Real.norm_eq_abs]
      have hlen : |u - 0| = u := by rw [sub_zero, abs_of_nonneg hu]
      calc ‖∫ r in (0 : ℝ)..u, dissipationKernel ω₀ (u - r) * G' r‖
          ≤ (dissipationKernel ω₀ 0 * (|G' 0| + M₂ * u)) * |u - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
            rw [uIoc_of_le hu] at hr
            rw [Real.norm_eq_abs, abs_mul]
            refine mul_le_mul (abs_dissipationKernel_le_zero ω₀ (u - r)) ?_ (abs_nonneg _) hK0
            calc |G' r| ≤ |G' 0| + M₂ * |r| := hG'_bdd r
              _ ≤ |G' 0| + M₂ * u := by rw [abs_of_pos hr.1]; gcongr; exact hr.2
        _ = dissipationKernel ω₀ 0 * (|G' 0| * u + M₂ * u ^ 2) := by rw [hlen]; ring
    dsimp [H, C₀, C₁, C₂]
    have hG_u := hG_bdd u
    rw [abs_of_nonneg hu] at hG_u
    calc |G'' u + ω ^ 2 * G u + C u|
        ≤ |G'' u| + |ω ^ 2 * G u| + |C u| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ M₂ + ω ^ 2 * (|G' 0| * u + M₂ * u ^ 2) +
            dissipationKernel ω₀ 0 * (|G' 0| * u + M₂ * u ^ 2) := by
          rw [abs_mul, abs_of_pos (sq_pos_of_pos hω)]
          gcongr; exact hG''_bdd u
      _ = M₂ + (ω ^ 2 + dissipationKernel ω₀ 0) * |G' 0| * u +
            (ω ^ 2 + dissipationKernel ω₀ 0) * M₂ * u ^ 2 := by ring
  have hH_lap : ∀ s : ℝ, 0 < s → ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * H u = 1 - G' 0 := by
    intro s hs
    have hi0 := LaplaceTransform.integrableOn_pow_mul_exp_neg hs 0
    have hi1 := LaplaceTransform.integrableOn_pow_mul_exp_neg hs 1
    have hi2 := LaplaceTransform.integrableOn_pow_mul_exp_neg hs 2
    simp only [pow_zero, one_mul, pow_one] at hi0 hi1
    have hG'_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * G' u) (Ioi 0) := by
      refine ((hi0.const_mul |G' 0|).add (hi1.const_mul M₂)).mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          hcd1.continuous.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hGu := hG'_bdd u; rw [abs_of_pos hu.out] at hGu
      calc Real.exp (-s * u) * |G' u|
          ≤ Real.exp (-s * u) * (|G' 0| + M₂ * u) :=
            mul_le_mul_of_nonneg_left hGu (Real.exp_pos _).le
        _ = |G' 0| * Real.exp (-s * u) + M₂ * (u * Real.exp (-s * u)) := by ring
    have hG''_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * G'' u) (Ioi 0) := by
      refine (hi0.const_mul M₂).mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hG''_cont.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-s * u) * |G'' u| ≤ Real.exp (-s * u) * M₂ :=
            mul_le_mul_of_nonneg_left (hG''_bdd u) (Real.exp_pos _).le
        _ = M₂ * Real.exp (-s * u) := by ring
    have hG_int := integrableOn_exp_neg_mul_greenFn hω₀ hω hs
    have hG'_lap : LaplaceTransform.realLaplaceTransform G' s = s * greenLaplace ω₀ ω s := by
      have hG_ftc : ∀ u > (0 : ℝ), G u = 0 + ∫ τ in (0 : ℝ)..u, G' τ := by
        intro u _
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hdG τ)
          (hcd1.continuous.intervalIntegrable 0 u)
        have hG0 : G 0 = 0 := greenFn_zero ω₀ ω
        linarith
      have hG_lap := (LaplaceTransform.realLaplaceTransform_add_intervalIntegral
        hcd1.continuous.aestronglyMeasurable (fun u _ ↦ hcd1.continuous.intervalIntegrable 0 u)
        hG'_int hs hG_ftc).2
      rw [LaplaceTransform.realLaplaceTransform_def G s,
        greenLaplace_eq_integral hω₀ hω hs, add_zero] at hG_lap
      field_simp [hs.ne'] at hG_lap
      linarith
    have hG''_lap :
        LaplaceTransform.realLaplaceTransform G'' s = -G' 0 + s ^ 2 * greenLaplace ω₀ ω s := by
      have hG'_ftc : ∀ u > (0 : ℝ), G' u = G' 0 + ∫ τ in (0 : ℝ)..u, G'' τ := by
        intro u _
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hdG' τ)
          (hG''_cont.intervalIntegrable 0 u)
        linarith
      have hG'_rel := (LaplaceTransform.realLaplaceTransform_add_intervalIntegral
        hG''_cont.aestronglyMeasurable (fun u _ ↦ hG''_cont.intervalIntegrable 0 u)
        hG''_int hs hG'_ftc).2
      rw [hG'_lap] at hG'_rel
      field_simp [hs.ne'] at hG'_rel
      linarith
    have hK_lap_int :
        IntegrableOn (fun v : ℝ ↦ Real.exp (-s * v) * dissipationKernel ω₀ v) (Ioi 0) := by
      refine LaplaceTransform.integrableOn_exp_neg_mul_of_bdd_Ioi
        (C := dissipationKernel ω₀ 0) (σ := 0) hK_cont.aestronglyMeasurable
        (fun v _ ↦ ?_) hs
      simpa using abs_dissipationKernel_le_zero ω₀ v
    obtain ⟨hconv_int, hconv_lap⟩ := LaplaceTransform.realLaplaceTransform_posConvolution
      hK_cont.aestronglyMeasurable hcd1.continuous.aestronglyMeasurable hK_lap_int hG'_int
    have hC_eqOn : EqOn C
        (MeasureTheory.posConvolution (dissipationKernel ω₀) G'
          (ContinuousLinearMap.mul ℝ ℝ) volume) (Ioi 0) := fun u hu ↦ by
      dsimp [C]
      rw [MeasureTheory.posConvolution_mul_eq_intervalIntegral_swap_of_nonneg
        (dissipationKernel ω₀) G' (le_of_lt hu)]
    have hC_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * C u) (Ioi 0) :=
      hconv_int.congr_fun (fun u hu ↦ by simp [hC_eqOn hu]) measurableSet_Ioi
    have hC_lap : LaplaceTransform.realLaplaceTransform C s =
        kernelLaplace ω₀ s * (s * greenLaplace ω₀ ω s) := by
      rw [LaplaceTransform.realLaplaceTransform_congr hC_eqOn s, hconv_lap,
        LaplaceTransform.realLaplaceTransform_def (dissipationKernel ω₀) s,
        kernelLaplace_eq_integral hω₀ hs, hG'_lap]
    have hfun_H : (fun u : ℝ ↦ Real.exp (-s * u) * H u) =
        fun u : ℝ ↦ Real.exp (-s * u) * G'' u +
          (ω ^ 2 * (Real.exp (-s * u) * G u) + Real.exp (-s * u) * C u) := by
      ext u; dsimp [H]; ring
    have hadd1 := integral_add hG''_int ((hG_int.const_mul (ω ^ 2)).add hC_int)
    have hadd2 := integral_add (hG_int.const_mul (ω ^ 2)) hC_int
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [LaplaceTransform.realLaplaceTransform_def] at hG''_lap hC_lap
    rw [hfun_H, hadd1, hadd2, integral_const_mul,
      hG''_lap, greenLaplace_eq_integral hω₀ hω hs, hC_lap]
    have hden_pos : 0 < s ^ 2 + s * kernelLaplace ω₀ s + ω ^ 2 := by
      have hkl : 0 ≤ kernelLaplace ω₀ s := by
        rw [kernelLaplace_def]; have : s ≤ Real.sqrt (s ^ 2 + ω₀ ^ 2) := by
          rw [Real.le_sqrt hs.le (by positivity)]; nlinarith
        linarith
      nlinarith [sq_pos_of_pos hs, sq_pos_of_pos hω]
    have halg : -G' 0 + s ^ 2 * greenLaplace ω₀ ω s +
        (ω ^ 2 * greenLaplace ω₀ ω s + kernelLaplace ω₀ s * (s * greenLaplace ω₀ ω s)) =
        -G' 0 + (s ^ 2 + s * kernelLaplace ω₀ s + ω ^ 2) * greenLaplace ω₀ ω s := by ring
    rw [halg, greenLaplace_def, mul_one_div_cancel hden_pos.ne']; ring
  have hG'0 : G' 0 = 1 := by
    have hi0 := LaplaceTransform.integrableOn_pow_mul_exp_neg zero_lt_one 0
    have hi1 := LaplaceTransform.integrableOn_pow_mul_exp_neg zero_lt_one 1
    have hi2 := LaplaceTransform.integrableOn_pow_mul_exp_neg zero_lt_one 2
    simp only [pow_zero, one_mul, pow_one, neg_one_mul] at hi0 hi1 hi2
    have hdom_int : IntegrableOn
        (fun u : ℝ ↦ (C₀ + C₁ * u + C₂ * u ^ 2) * Real.exp (-u)) (Ioi 0) := by
      have heq : (fun u : ℝ ↦ (C₀ + C₁ * u + C₂ * u ^ 2) * Real.exp (-u)) =
          (fun u : ℝ ↦ C₀ * Real.exp (-u)) +
            ((fun u : ℝ ↦ C₁ * (u * Real.exp (-u))) +
              fun u : ℝ ↦ C₂ * (u ^ 2 * Real.exp (-u))) := by
        ext u; dsimp; ring
      rw [heq]
      exact (hi0.const_mul C₀).add ((hi1.const_mul C₁).add (hi2.const_mul C₂))
    have hlim : Tendsto
        (fun n : ℕ ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * u) * H u) atTop (𝓝 0) := by
      have hdom := tendsto_integral_filter_of_dominated_convergence
        (l := (atTop : Filter ℕ))
        (F := fun (n : ℕ) (u : ℝ) ↦ Real.exp (-((n : ℝ) + 1) * u) * H u)
        (f := fun _ : ℝ ↦ (0 : ℝ))
        (fun u : ℝ ↦ (C₀ + C₁ * u + C₂ * u ^ 2) * Real.exp (-u))
        (Eventually.of_forall fun (n : ℕ) ↦
          ((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).mul hH_cont).aestronglyMeasurable)
        ?_ hdom_int ?_
      · simpa using hdom
      · filter_upwards [eventually_ge_atTop (0 : ℕ)] with n _
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-((n : ℝ) + 1) * u) ≤ Real.exp (-u) :=
          Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n, hu.out])
        calc Real.exp (-((n : ℝ) + 1) * u) * |H u|
            ≤ Real.exp (-u) * (C₀ + C₁ * u + C₂ * u ^ 2) :=
              mul_le_mul hexp_le (hH_poly u hu.out.le) (abs_nonneg _) (Real.exp_pos _).le
          _ = (C₀ + C₁ * u + C₂ * u ^ 2) * Real.exp (-u) := by ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have h0 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1) * u)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1) * u) atTop atBot :=
            Filter.Tendsto.atBot_mul_const hu.out
              (Filter.tendsto_neg_atTop_atBot.comp
                ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
                  (tendsto_const_nhds (x := (1 : ℝ)))))
          exact (Real.tendsto_exp_atBot.comp h1).congr fun n ↦ by
            simp only [Function.comp_apply]
        simpa using h0.mul_const (H u)
    have hconst : Tendsto (fun n : ℕ ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * u) * H u)
        atTop (𝓝 (1 - G' 0)) :=
      tendsto_const_nhds.congr fun n ↦ (hH_lap ((n : ℝ) + 1) (by positivity)).symm
    linarith [tendsto_nhds_unique hlim hconst]
  have hH_nonneg : ∀ u : ℝ, 0 ≤ u → H u = 0 := by
    let h : ℝ → ℝ := fun u ↦ Real.exp (-u) * H u
    have hh_bdd : ∀ u : ℝ, 0 ≤ u → |h u| ≤ C₀ + C₁ + 2 * C₂ := by
      intro u hu
      dsimp [h]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hu1 : u ≤ Real.exp u := by
        have := Real.sum_le_exp_of_nonneg hu 2
        simp [Finset.sum_range_succ] at this; linarith
      have hu2 : u ^ 2 ≤ 2 * Real.exp u := by
        have := Real.sum_le_exp_of_nonneg hu 3
        simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
      have hK0 : 0 ≤ dissipationKernel ω₀ 0 := by rw [dissipationKernel_zero]; positivity
      have hC1 : 0 ≤ C₁ := by dsimp [C₁]; positivity
      have hC2 : 0 ≤ C₂ := by dsimp [C₂]; positivity
      calc Real.exp (-u) * |H u|
          ≤ Real.exp (-u) * (C₀ + C₁ * u + C₂ * u ^ 2) :=
            mul_le_mul_of_nonneg_left (hH_poly u hu) (Real.exp_pos _).le
        _ ≤ Real.exp (-u) * (C₀ * Real.exp u + C₁ * Real.exp u + C₂ * (2 * Real.exp u)) := by
            gcongr; exact le_mul_of_one_le_right hM₂_nn (Real.one_le_exp hu)
        _ = (C₀ + C₁ + 2 * C₂) * (Real.exp (-u) * Real.exp u) := by ring
        _ = C₀ + C₁ + 2 * C₂ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hh_zero := LaplaceTransform.realLaplaceTransform_eq_zero_of_bdd
      (by fun_prop : Continuous h) hh_bdd
      (by norm_num : (0 : ℝ) < 3) zero_lt_one fun k ↦ by
        rw [LaplaceTransform.realLaplaceTransform_def]
        have heq : (fun u : ℝ ↦ Real.exp (-((3 : ℝ) + 1 * (k : ℝ)) * u) * h u) =
            fun u : ℝ ↦ Real.exp (-((k : ℝ) + 4) * u) * H u := by
          ext u; dsimp [h]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [heq, hH_lap ((k : ℝ) + 4) (by positivity), hG'0, sub_self]
    intro u hu
    exact (mul_eq_zero.mp (hh_zero u hu)).resolve_left (Real.exp_ne_zero _)
  refine ⟨hG'0, fun u ↦ ?_⟩
  rcases le_total 0 u with hu | hu
  · exact hH_nonneg u hu
  · have hneg := hH_nonneg (-u) (neg_nonneg.mpr hu)
    dsimp [H, C, G, G', G''] at hneg ⊢
    have hC_neg : ∫ r in (0 : ℝ)..(-u), dissipationKernel ω₀ (-u - r) * deriv (greenFn ω₀ ω) r =
        -∫ r in (0 : ℝ)..u, dissipationKernel ω₀ (u - r) * deriv (greenFn ω₀ ω) r := by
      have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := u)
        (fun r ↦ dissipationKernel ω₀ (-u - r) * deriv (greenFn ω₀ ω) r)).symm
      rw [neg_zero] at h
      rw [intervalIntegral.integral_symm (-u) 0, h]
      congr 1
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [show -u - -r = -(u - r) by ring, dissipationKernel_neg, deriv_greenFn_neg hω₀ hω]
    rw [deriv2_greenFn_neg hω₀ hω, greenFn_neg, hC_neg] at hneg
    linarith

/-- Initial velocity $\dot{G}(0) = 1$ of the Green's function for $\omega_0 > 0, \omega > 0$. -/
theorem greenFn_deriv_zero {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω) :
    deriv (greenFn ω₀ ω) 0 = 1 :=
  (greenFn_ode_all hω₀ hω).1

/-- Homogeneous generalized Langevin integro-differential equation satisfied by the Green's
function $G(u)$ (Eq. (11)):
$\ddot{G}(u) + \omega^2 G(u) + \int_0^u K(u - r)\dot{G}(r)\,dr = 0$ for all $u \in \mathbb{R}$. -/
theorem greenFn_satisfies_homog_gle {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω) (u : ℝ) :
    deriv (deriv (greenFn ω₀ ω)) u + ω ^ 2 * greenFn ω₀ ω u +
      (∫ r in (0 : ℝ)..u, dissipationKernel ω₀ (u - r) * deriv (greenFn ω₀ ω) r) = 0 :=
  (greenFn_ode_all hω₀ hω).2 u

end Papers.arxiv_2304_07371

end
end
