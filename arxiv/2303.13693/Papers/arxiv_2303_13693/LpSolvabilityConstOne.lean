module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13693.LpSolvability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Koppelman–Pincus Transform of $1$ and Non-Existence on $[-1, 1]$ ($p \ge 2$) (Section 2.2)

This module formalizes $L^p$ non-existence on the spectral cut $[-1, 1]$ ($p \ge 2$) and the sharp
$L^p(a, b)$ integrability characterization of `exactSol2` from Section 2.2 (,
lines 232–233) of Martin Costabel's *Convergence of a simple discretization of the finite Hilbert
transformation* (`arXiv:2303.13693v2`):

1. **Explicit Koppelman–Pincus transform of $1$ and $L^p$ non-existence on $[-1, 1]$ ($p \ge 2$)**:
   - `koppelmanPincusEquiv_const_one`: $U_{\mathrm{KP}}(1)(\xi) = \sqrt{(b - a)/2}$ almost
     everywhere on $(-1, 1)$.
   - `nonexistence_of_const_one_two`, `nonexistence_of_const_one_ge_two`, and
     `nonexistence_of_holder_const_one`: for $\lambda \in [-1, 1]$, the equation
     $(\lambda I - A_\Omega) u = 1$ admits no solution in $L^2(a, b)$, hence none in $L^p(a, b)$
     ($2 \le p \le \infty$) and none in $C^\alpha([a, b])$.
2. **Sharp $L^p(a, b)$ membership of `exactSol2`**:
   - `memLp_exactSol2_of_re_Ioo` and `memLp_exactSol2_iff`: for $1 \le p < \infty$ and
     $\sin(\pi\alpha) \ne 0$, `exactSol2 a b α ∈ L^p(a, b)` iff $-1/p < \mathrm{Re}\,\alpha < 1/p$.

## Main declarations

- `Papers.arxiv_2303_13693.koppelmanPincusEquiv_const_one`,
  `Papers.arxiv_2303_13693.nonexistence_of_const_one_two`,
  `Papers.arxiv_2303_13693.nonexistence_of_const_one_ge_two`,
  `Papers.arxiv_2303_13693.nonexistence_of_holder_const_one`.
- `Papers.arxiv_2303_13693.aestronglyMeasurable_exactSol2`,
  `Papers.arxiv_2303_13693.memLp_exactSol2_of_re_Ioo`,
  `Papers.arxiv_2303_13693.memLp_exactSol2_iff`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.2
  (, lines 232–233): non-existence on $[-1, 1]$ for $p \ge 2$ and $L^p$
  integrability threshold for `exactSol2`.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Interval Real
open MeasureTheory Set Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2303_13693

private lemma integrableOn_endpoint_inv_sqrt {a b : ℝ} (hab : a < b) :
    IntegrableOn (fun x : ℝ ↦ ((x - a) * (b - x)) ^ (-1 / 2 : ℝ)) (Ioo a b) volume := by
  set m : ℝ := (a + b) / 2
  have ham : a < m := by simp only [m]; linarith
  have hmb : m < b := by simp only [m]; linarith
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ((x - a) * (b - x)) ^ (-1 / 2 : ℝ))
      (volume.restrict (Ioo a b)) :=
    (((measurable_id.sub_const a).mul (measurable_const.sub measurable_id)).pow_const
      (-1 / 2 : ℝ)).aestronglyMeasurable
  have hsplit : Ioo a b = Ioo a m ∪ Ico m b := (Ioo_union_Ico_eq_Ioo ham hmb.le).symm
  have hL : IntegrableOn (fun x : ℝ ↦ ((x - a) * (b - x)) ^ (-1 / 2 : ℝ)) (Ioo a m) volume := by
    have hmp := measurePreserving_add_right volume a
    have hpre : (fun u : ℝ ↦ u + a) ⁻¹' Ioo a m = Ioo (0 : ℝ) (m - a) := by
      ext u; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hr : IntegrableOn (fun x : ℝ ↦ (x - a) ^ (-1 / 2 : ℝ)) (Ioo a m) volume := by
      rw [← hmp.integrableOn_comp_preimage (Homeomorph.addRight a).measurableEmbedding, hpre]
      have hcomp : IntegrableOn (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) (m - a)) ↔
          IntegrableOn (fun x : ℝ ↦ ((fun y : ℝ ↦ (y - a) ^ (-1 / 2 : ℝ)) ∘ fun u ↦ u + a) x)
            (Ioo (0 : ℝ) (m - a)) :=
        integrableOn_congr_fun (fun u _ ↦ by simp) measurableSet_Ioo
      rw [← hcomp, intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr ham)]
      norm_num
    refine (hr.const_mul ((b - m) ^ (-1 / 2 : ℝ))).mono'
      (hmeas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hmb.le) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hbx : 0 < b - x := sub_pos.mpr (hx.2.trans hmb)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_pos hxa hbx).le _),
      Real.mul_rpow hxa.le hbx.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hxa.le _)
    exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hmb) (by linarith [hx.2]) (by norm_num)
  have hR : IntegrableOn (fun x : ℝ ↦ ((x - a) * (b - x)) ^ (-1 / 2 : ℝ)) (Ico m b) volume := by
    rw [integrableOn_Ico_iff_integrableOn_Ioo]
    have hmp := Measure.measurePreserving_sub_left volume b
    have hpre : (fun u : ℝ ↦ b - u) ⁻¹' Ioo m b = Ioo (0 : ℝ) (b - m) := by
      ext u; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hr : IntegrableOn (fun x : ℝ ↦ (b - x) ^ (-1 / 2 : ℝ)) (Ioo m b) volume := by
      rw [← hmp.integrableOn_comp_preimage (Homeomorph.subLeft b).measurableEmbedding, hpre]
      have hcomp : IntegrableOn (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) (b - m)) ↔
          IntegrableOn (fun x : ℝ ↦ ((fun y : ℝ ↦ (b - y) ^ (-1 / 2 : ℝ)) ∘ fun u ↦ b - u) x)
            (Ioo (0 : ℝ) (b - m)) :=
        integrableOn_congr_fun (fun u _ ↦ by simp) measurableSet_Ioo
      rw [← hcomp, intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hmb)]
      norm_num
    refine (hr.const_mul ((m - a) ^ (-1 / 2 : ℝ))).mono'
      (hmeas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left ham.le) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxa : 0 < x - a := sub_pos.mpr (ham.trans hx.1)
    have hbx : 0 < b - x := sub_pos.mpr hx.2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_pos hxa hbx).le _), Real.mul_rpow hxa.le hbx.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hbx.le _)
    exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ham) (by linarith [hx.1]) (by norm_num)
  exact (hL.union hR).mono_set hsplit.le

private lemma star_ofReal_cpow {r : ℝ} (hr : 0 < r) (w : ℂ) :
    star ((r : ℂ) ^ w) = (r : ℂ) ^ (star w) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero hrC, Complex.cpow_def_of_ne_zero hrC,
    ← Complex.ofReal_log hr.le, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal]

private lemma sin_pi_half_sub_I_log_ratio {ξ : ℝ} (hξ1 : -1 < ξ) (hξ2 : ξ < 1) :
    Complex.sin (Real.pi * ((1 / 2 : ℂ) -
        Complex.I * ((Real.log ((ξ + 1) / (1 - ξ)) / (2 * Real.pi) : ℝ) : ℂ))) =
      ((Real.sqrt (1 - ξ ^ 2))⁻¹ : ℝ) := by
  set t : ℝ := Real.log ((ξ + 1) / (1 - ξ)) / 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg : (Real.pi : ℂ) * ((1 / 2 : ℂ) -
      Complex.I * ((Real.log ((ξ + 1) / (1 - ξ)) / (2 * Real.pi) : ℝ) : ℂ)) =
      (Real.pi / 2 : ℂ) - Complex.I * (t : ℂ) := by
    dsimp [t]; push_cast; field_simp [hpi]
  rw [harg, Complex.sin_pi_div_two_sub, Complex.cos]
  have h1 : Complex.I * (t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) := by
    push_cast; linear_combination (t : ℂ) * Complex.I_sq
  have h2 : -(Complex.I * (t : ℂ)) * Complex.I = (t : ℂ) := by
    linear_combination -(t : ℂ) * Complex.I_sq
  rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  set s : ℝ := Real.exp t
  have hs_pos : 0 < s := Real.exp_pos t
  have h1p : 0 < ξ + 1 := by linarith
  have h1m : 0 < 1 - ξ := by linarith
  have hq : 0 < (ξ + 1) / (1 - ξ) := div_pos h1p h1m
  have hs_eq : s = Real.sqrt ((ξ + 1) / (1 - ξ)) := by
    dsimp [s, t]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq]
    ring_nf
  have hs_sq : s ^ 2 = (ξ + 1) / (1 - ξ) := by
    rw [hs_eq, Real.sq_sqrt hq.le]
  have h1sq : 0 < 1 - ξ ^ 2 := by nlinarith
  have hexp_inv : Real.exp (-t) = s⁻¹ := Real.exp_neg t
  have hval : (Real.exp (-t) + Real.exp t) / 2 = (Real.sqrt (1 - ξ ^ 2))⁻¹ := by
    rw [hexp_inv, ← show s = Real.exp t from rfl]
    have hnum : s⁻¹ + s = (s ^ 2 + 1) / s := by field_simp [hs_pos.ne']; ring
    have htop : s ^ 2 + 1 = 2 / (1 - ξ) := by
      rw [hs_sq]; field_simp [h1m.ne']; ring
    have hs_div : s = Real.sqrt (ξ + 1) / Real.sqrt (1 - ξ) := by
      rw [hs_eq, Real.sqrt_div h1p.le]
    have hprod : Real.sqrt (1 - ξ) * Real.sqrt (ξ + 1) = Real.sqrt (1 - ξ ^ 2) := by
      rw [← Real.sqrt_mul h1m.le]
      congr 1; ring
    rw [hnum, htop, hs_div]
    have hsq1 : Real.sqrt (ξ + 1) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
    have hsq2 : Real.sqrt (1 - ξ) ≠ 0 := (Real.sqrt_pos.mpr h1m).ne'
    have hsq12 : Real.sqrt (1 - ξ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1sq).ne'
    calc (2 / (1 - ξ)) / (Real.sqrt (ξ + 1) / Real.sqrt (1 - ξ)) / 2
        = ((1 - ξ)⁻¹) * (Real.sqrt (1 - ξ) / Real.sqrt (ξ + 1)) := by
          field_simp [h1m.ne', hsq1, hsq2]
      _ = ((Real.sqrt (1 - ξ) ^ 2)⁻¹) * (Real.sqrt (1 - ξ) / Real.sqrt (ξ + 1)) := by
          rw [Real.sq_sqrt h1m.le]
      _ = (Real.sqrt (1 - ξ) * Real.sqrt (ξ + 1))⁻¹ := by
          field_simp [hsq1, hsq2]
      _ = (Real.sqrt (1 - ξ ^ 2))⁻¹ := by rw [hprod]
  rw [← Complex.ofReal_add, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, hval]

/-- Explicit Koppelman–Pincus transform of the constant function `1`:
`(koppelmanPincusEquiv hab (oneLp a b) : ℝ → ℂ) ξ = √((b - a) / 2)` for almost every
`ξ ∈ (-1, 1)`. -/
theorem koppelmanPincusEquiv_const_one {a b : ℝ} (hab : a < b) :
    (koppelmanPincusEquiv hab ((memLp_const_one_Ioo a b 2).toLp (fun _ : ℝ ↦ (1 : ℂ))) :
        ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun _ : ℝ ↦ (Real.sqrt ((b - a) / 2) : ℂ) := by
  let oneLp : L2Interval a b := (memLp_const_one_Ioo a b 2).toLp (fun _ : ℝ ↦ (1 : ℂ))
  have hwt : IntegrableOn
      (fun x : ℝ ↦ ((x - a) * (b - x)) ^ (-1 / 2 : ℝ) * ‖(oneLp : ℝ → ℂ) x‖)
      (Ioo a b) volume := by
    refine (integrableOn_endpoint_inv_sqrt hab).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      (memLp_const_one_Ioo a b 2).coeFn_toLp] with x _ hx1
    rw [hx1, norm_one, mul_one]
  have hkp := koppelmanPincusEquiv_apply_ae hab oneLp hwt
  filter_upwards [hkp, ae_restrict_mem measurableSet_Ioo] with ξ hξ_eq hξ
  rw [hξ_eq]
  have hint_one : (∫ x in Ioo a b, star (genEigenfun a b ξ x) * (oneLp : ℝ → ℂ) x) =
      ∫ x in Ioo a b, star (genEigenfun a b ξ x) := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (memLp_const_one_Ioo a b 2).coeFn_toLp] with x hx1 hx
    rw [hx1 hx, mul_one]
  rw [hint_one]
  set γ : ℝ := Real.log ((ξ + 1) / (1 - ξ)) / (2 * Real.pi)
  set α : ℂ := (1 / 2 : ℂ) - Complex.I * (γ : ℂ)
  set c : ℝ := (1 / Real.pi) * Real.sqrt ((b - a) / 2)
  have hstar_eq : EqOn (fun x : ℝ ↦ star (genEigenfun a b ξ x))
      (fun x : ℝ ↦ (c : ℂ) * lpEigenfun a b (1 - α) x) (Ioo a b) := by
    intro x hx
    dsimp only
    rw [genEigenfun_eq_mul_lpEigenfun hx, star_mul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def]
    have hα_conj : star α = 1 - α := by
      apply Complex.ext <;> simp [α]
      norm_num
    have hstar_lp : star (lpEigenfun a b α x) = lpEigenfun a b (1 - α) x := by
      rw [lpEigenfun_def, star_mul, star_ofReal_cpow (sub_pos.mpr hx.1),
        star_ofReal_cpow (sub_pos.mpr hx.2), star_neg, star_sub, star_one, hα_conj, mul_comm]
      exact (lpEigenfun_def a b (1 - α) x).symm
    rw [hstar_lp, mul_comm]
  have hcongr_int : (∫ x in Ioo a b, star (genEigenfun a b ξ x)) =
      (c : ℂ) * ∫ x in Ioo a b, lpEigenfun a b (1 - α) x := by
    rw [setIntegral_congr_fun measurableSet_Ioo hstar_eq, integral_const_mul]
  have hbeta := (integral_Ioo_lpEigenfun_one_sub hab (by simp [α] : 0 < α.re)
    (by simp [α]; norm_num : α.re < 1)).2
  have hsin := sin_pi_half_sub_I_log_ratio hξ.1 hξ.2
  have h1sq : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
  have hsq_ne : (Real.sqrt (1 - ξ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1sq).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hcongr_int, hbeta, hsin]
  dsimp [c]
  push_cast
  field_simp [hpi, hsq_ne]

/-- Non-existence of $L^2(a, b)$ solutions for $f \equiv 1$ and $\lambda \in [-1, 1]$
(Section 2.2, lines 232–233). -/
theorem nonexistence_of_const_one_two {a b : ℝ} (hab : a < b) {lam : ℂ}
    (hlam : lam ∈ unitRealIntervalℂ) :
    ¬ ∃ u : L2Interval a b,
        (lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b) u =
          (memLp_const_one_Ioo a b 2).toLp (fun _ : ℝ ↦ (1 : ℂ)) := by
  rintro ⟨u, hu⟩
  rcases hlam with ⟨r, hr, rfl⟩
  set g : L2Interval (-1) 1 := koppelmanPincusEquiv hab u
  set C : ℝ := Real.sqrt ((b - a) / 2)
  have hC : 0 < C := Real.sqrt_pos.mpr (by linarith)
  have hkp_eq : ((r : ℂ) • (1 : L2Interval (-1) 1 →L[ℂ] L2Interval (-1) 1) - multXiOp) g =
      koppelmanPincusEquiv hab
        ((memLp_const_one_Ioo a b 2).toLp (fun _ : ℝ ↦ (1 : ℂ))) := by
    have hcon := congrArg (koppelmanPincusEquiv hab) hu
    simpa only [sub_apply, smul_apply, ContinuousLinearMap.one_def, id_apply, map_sub, map_smul,
      koppelmanPincusEquiv_finiteHilbertOp_apply hab] using hcon
  have hg_l2 : IntegrableOn (fun ξ : ℝ ↦ ‖(g : ℝ → ℂ) ξ‖ ^ 2) (Ioo (-1 : ℝ) 1) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hpow_ae : (fun ξ : ℝ ↦ |ξ - r| ^ (-2 : ℝ)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun ξ : ℝ ↦ C⁻¹ ^ 2 * ‖(g : ℝ → ℂ) ξ‖ ^ 2 := by
    filter_upwards [Lp.coeFn_sub ((r : ℂ) • g) (multXiOp g), Lp.coeFn_smul (r : ℂ) g,
      ae_multXiOp g, koppelmanPincusEquiv_const_one hab,
      ae_restrict_of_ae (Measure.ae_ne volume r)] with ξ h1 h2 h3 h4 hne
    have hLHS : (((r : ℂ) • (1 : L2Interval (-1) 1 →L[ℂ] L2Interval (-1) 1) - multXiOp) g :
        ℝ → ℂ) ξ = ((r - ξ : ℝ) : ℂ) * (g : ℝ → ℂ) ξ := by
      change ((((r : ℂ) • g - multXiOp g : L2Interval (-1) 1) : ℝ → ℂ) ξ) = _
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
      push_cast; ring
    have hRHS : (((r : ℂ) • (1 : L2Interval (-1) 1 →L[ℂ] L2Interval (-1) 1) - multXiOp) g :
        ℝ → ℂ) ξ = (C : ℂ) := by
      rw [hkp_eq, h4]
    have hnorm : |ξ - r| * ‖(g : ℝ → ℂ) ξ‖ = C := by
      have hn := congrArg norm (hLHS.symm.trans hRHS)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
        Complex.norm_real, Real.norm_of_nonneg hC.le] at hn
      exact hn
    have habs_pos : 0 < |ξ - r| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hdiv : |ξ - r|⁻¹ = C⁻¹ * ‖(g : ℝ → ℂ) ξ‖ := by
      calc |ξ - r|⁻¹ = (|ξ - r| * ‖(g : ℝ → ℂ) ξ‖) * (C⁻¹ * |ξ - r|⁻¹) := by
              rw [hnorm]; field_simp [hC.ne', habs_pos.ne']
        _ = C⁻¹ * ‖(g : ℝ → ℂ) ξ‖ := by field_simp [habs_pos.ne']
    have hrpow : |ξ - r| ^ (-2 : ℝ) = (|ξ - r|⁻¹) ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg habs_pos.le,
        Real.rpow_natCast, inv_pow]
    rw [hrpow, hdiv, mul_pow]
  have hint_abs : IntegrableOn (fun ξ : ℝ ↦ |ξ - r| ^ (-2 : ℝ)) (Ioo (-1 : ℝ) 1) volume :=
    (hg_l2.const_mul (C⁻¹ ^ 2)).congr (Filter.EventuallyEq.symm hpow_ae)
  rcases lt_or_eq_of_le hr.2 with hr_lt | rfl
  · have hsub : Ioo r 1 ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo_left hr.1
    have hsub_int : IntegrableOn (fun ξ : ℝ ↦ (ξ - r) ^ (-2 : ℝ)) (Ioo r 1) volume := by
      refine (hint_abs.mono_set hsub).congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [abs_of_pos (sub_pos.mpr hξ.1)]
    have hmp := measurePreserving_add_right volume r
    have hpre : (fun u : ℝ ↦ u + r) ⁻¹' Ioo r 1 = Ioo (0 : ℝ) (1 - r) := by
      ext u; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hzero : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Ioo (0 : ℝ) (1 - r)) volume := by
      rw [← hpre]
      have hcong : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) ((fun u : ℝ ↦ u + r) ⁻¹' Ioo r 1) ↔
          IntegrableOn ((fun ξ : ℝ ↦ (ξ - r) ^ (-2 : ℝ)) ∘ fun u : ℝ ↦ u + r)
            ((fun u : ℝ ↦ u + r) ⁻¹' Ioo r 1) :=
        integrableOn_congr_fun (fun u _ ↦ by simp)
          (measurableSet_Ioo.preimage (measurable_id.add_const r))
      rw [hcong, hmp.integrableOn_comp_preimage (Homeomorph.addRight r).measurableEmbedding]
      exact hsub_int
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hr_lt)] at hzero
    norm_num at hzero
  · have hsub_int : IntegrableOn (fun ξ : ℝ ↦ (1 - ξ) ^ (-2 : ℝ)) (Ioo (-1 : ℝ) 1) volume := by
      refine hint_abs.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [abs_of_neg (sub_neg.mpr hξ.2), neg_sub]
    have hmp := Measure.measurePreserving_sub_left volume (1 : ℝ)
    have hpre : (fun u : ℝ ↦ (1 : ℝ) - u) ⁻¹' Ioo (-1 : ℝ) 1 = Ioo (0 : ℝ) 2 := by
      ext u; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hzero : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Ioo (0 : ℝ) 2) volume := by
      rw [← hpre]
      have hcong :
          IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) ((fun u : ℝ ↦ (1 : ℝ) - u) ⁻¹' Ioo (-1 : ℝ) 1) ↔
          IntegrableOn ((fun ξ : ℝ ↦ (1 - ξ) ^ (-2 : ℝ)) ∘ fun u : ℝ ↦ (1 : ℝ) - u)
            ((fun u : ℝ ↦ (1 : ℝ) - u) ⁻¹' Ioo (-1 : ℝ) 1) :=
        integrableOn_congr_fun (fun u _ ↦ by simp)
          (measurableSet_Ioo.preimage (measurable_const.sub measurable_id))
      rw [hcong, hmp.integrableOn_comp_preimage (Homeomorph.subLeft 1).measurableEmbedding]
      exact hsub_int
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)] at hzero
    norm_num at hzero

/-- Non-existence in $L^p(a, b)$ ($2 \le p \le \infty$) for $f \equiv 1$ and $\lambda \in [-1, 1]$
(Section 2.2, lines 232–233). -/
theorem nonexistence_of_const_one_ge_two {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    {lam : ℂ} (hlam : lam ∈ unitRealIntervalℂ) :
    ¬ ∃ u : ℝ → ℂ, ∃ hu : MemLp u p (volume.restrict (Ioo a b)),
        (lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b)
          ((memLp_two_of_le_Ioo hp2 hu).toLp u) =
          (memLp_const_one_Ioo a b 2).toLp (fun _ : ℝ ↦ (1 : ℂ)) := by
  rintro ⟨u, hu, heq⟩
  exact nonexistence_of_const_one_two hab hlam ⟨(memLp_two_of_le_Ioo hp2 hu).toLp u, heq⟩

/-- Non-existence of Hölder-continuous solutions $u \in C^\alpha([a, b])$ ($0 < \alpha \le 1$)
to $(\lambda I - A_\Omega) u = 1$ when $\lambda \in [-1, 1]$. -/
theorem nonexistence_of_holder_const_one {a b : ℝ} (hab : a < b) {K α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {lam : ℂ} (hlam : lam ∈ unitRealIntervalℂ) :
    ¬ ∃ u : ℝ → ℂ, HolderOnWith K α u (Icc a b) ∧
        ∀ x ∈ Ioo a b, lam * u x - finiteHilbertApply a b u x = 1 := by
  rintro ⟨u, hu, hsie⟩
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu.continuousOn hα0)
  have hu_mem : MemLp u 2 (volume.restrict (Ioo a b)) :=
    MemLp.of_bound
      (((hu.continuousOn hα0).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      M (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            exact hM x (Ioo_subset_Icc_self hx))
  have hbr := finiteHilbertOp_ae_eq_finiteHilbertApply hab hα0 hα1 hu hu_mem
  apply nonexistence_of_const_one_two hab hlam
  refine ⟨hu_mem.toLp u, Lp.ext ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    Lp.coeFn_sub (lam • hu_mem.toLp u) (finiteHilbertOp a b (hu_mem.toLp u)),
    Lp.coeFn_smul lam (hu_mem.toLp u), hu_mem.coeFn_toLp, hbr,
    (memLp_const_one_Ioo a b 2).coeFn_toLp] with x hx ha hb hc hd hone
  change ((((lam • hu_mem.toLp u - finiteHilbertOp a b (hu_mem.toLp u) :
    L2Interval a b) : ℝ → ℂ) x)) = _
  rw [ha, Pi.sub_apply, hb, Pi.smul_apply, smul_eq_mul, hc, hd, hsie x hx, hone]

/-! ### 4. Sharp $L^p$ Solvability vs. Spectral Lens Non-Existence for $f \equiv 1$ -/

private lemma integrableOn_Ioo_rpow_sub_left_iff' {a m s : ℝ} (ham : a < m) :
    IntegrableOn (fun x : ℝ ↦ (x - a) ^ s) (Ioo a m) ↔ -1 < s := by
  have hmp := measurePreserving_add_right volume a
  have hpre : (fun u : ℝ ↦ u + a) ⁻¹' Ioo a m = Ioo (0 : ℝ) (m - a) := by
    ext u; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hcomp : IntegrableOn (fun x : ℝ ↦ (x - a) ^ s) (Ioo a m) ↔
      IntegrableOn (fun u : ℝ ↦ u ^ s) (Ioo (0 : ℝ) (m - a)) := by
    rw [← hmp.integrableOn_comp_preimage (Homeomorph.addRight a).measurableEmbedding, hpre]
    exact integrableOn_congr_fun (fun u _ ↦ by simp) measurableSet_Ioo
  rw [hcomp, intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr ham)]

private lemma integrableOn_Ioo_sub_right_rpow_iff' {m b s : ℝ} (hmb : m < b) :
    IntegrableOn (fun x : ℝ ↦ (b - x) ^ s) (Ioo m b) ↔ -1 < s := by
  have hmp := Measure.measurePreserving_sub_left volume b
  have hpre : (fun u : ℝ ↦ b - u) ⁻¹' Ioo m b = Ioo (0 : ℝ) (b - m) := by
    ext u; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hcomp : IntegrableOn (fun x : ℝ ↦ (b - x) ^ s) (Ioo m b) ↔
      IntegrableOn (fun u : ℝ ↦ u ^ s) (Ioo (0 : ℝ) (b - m)) := by
    rw [← hmp.integrableOn_comp_preimage (Homeomorph.subLeft b).measurableEmbedding, hpre]
    exact integrableOn_congr_fun (fun u _ ↦ by simp) measurableSet_Ioo
  rw [hcomp, intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hmb)]

theorem aestronglyMeasurable_exactSol2 {a b : ℝ} (α : ℂ) :
    AEStronglyMeasurable (exactSol2 a b α) (volume.restrict (Ioo a b)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
  intro x hx
  have hpos : 0 < (x - a) / (b - x) := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  have hd : DifferentiableAt ℂ (fun w : ℂ ↦ ((w - a) / (b - w)) ^ α) (x : ℂ) :=
    DifferentiableAt.cpow_const
      ((differentiableAt_id.sub (differentiableAt_const _)).div
        ((differentiableAt_const _).sub differentiableAt_id)
        (by exact_mod_cast (sub_pos.mpr hx.2).ne'))
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by exact_mod_cast hpos)))
  have hcomp : ContinuousAt (fun t : ℝ ↦ (((t - a) / (b - t) : ℝ) : ℂ) ^ α) x := by
    convert hd.continuousAt.comp Complex.continuous_ofReal.continuousAt using 2 with t
    push_cast; rfl
  exact (continuousAt_const.mul hcomp).continuousWithinAt

/-- Sufficient $L^p(a, b)$ integrability condition for `exactSol2 a b α` ($1 \le p < \infty$,
$-\frac{1}{p} < \mathrm{Re}\,\alpha < \frac{1}{p}$). -/
theorem memLp_exactSol2_of_re_Ioo {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {α : ℂ} (hlo : -1 / p.toReal < α.re) (hhi : α.re < 1 / p.toReal) :
    MemLp (exactSol2 a b α) p (volume.restrict (Ioo a b)) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hp_top
  have hp_ne0 : p ≠ 0 := by positivity
  have hmeas : AEStronglyMeasurable (exactSol2 a b α) (volume.restrict (Ioo a b)) :=
    aestronglyMeasurable_exactSol2 α
  rw [← integrable_norm_rpow_iff hmeas hp_ne0 hp_top]
  change IntegrableOn (fun x : ℝ ↦ ‖exactSol2 a b α x‖ ^ p.toReal) (Ioo a b)
  set m : ℝ := (a + b) / 2
  have ham : a < m := by simp only [m]; linarith
  have hmb : m < b := by simp only [m]; linarith
  set C0 : ℝ := ‖-2 * Complex.I * Complex.sin (Real.pi * α)‖ ^ p.toReal
  have hC0_nn : 0 ≤ C0 := Real.rpow_nonneg (norm_nonneg _) _
  have hnorm_formula : ∀ x ∈ Ioo a b,
      ‖exactSol2 a b α x‖ ^ p.toReal =
        C0 * ((x - a) ^ (α.re * p.toReal) * (b - x) ^ (-α.re * p.toReal)) := by
    intro x hx
    have hpos : 0 < (x - a) / (b - x) := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    have hxa : 0 ≤ x - a := (sub_pos.mpr hx.1).le
    have hbx : 0 ≤ b - x := (sub_pos.mpr hx.2).le
    rw [exactSol2_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
      Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le,
      Real.div_rpow hxa hbx, div_eq_mul_inv, ← Real.rpow_neg hbx]
    congr 1; congr 1; ring_nf
  have hpowL : IntegrableOn (fun x : ℝ ↦ (x - a) ^ (α.re * p.toReal)) (Ioo a m) := by
    rw [integrableOn_Ioo_rpow_sub_left_iff' ham]
    have h1 := (div_lt_iff₀ hp_pos).mp hlo
    linarith
  have hpowR : IntegrableOn (fun x : ℝ ↦ (b - x) ^ (-α.re * p.toReal)) (Ioo m b) := by
    rw [integrableOn_Ioo_sub_right_rpow_iff' hmb]
    have h1 := (lt_div_iff₀ hp_pos).mp hhi
    linarith
  have hunion : Ioo a b = Ioo a m ∪ Ico m b := (Ioo_union_Ico_eq_Ioo ham hmb.le).symm
  rw [hunion, integrableOn_union]
  constructor
  · set CL : ℝ := C0 * max ((b - a) ^ (-α.re * p.toReal)) ((b - m) ^ (-α.re * p.toReal))
    refine (hpowL.const_mul CL).mono' ?_ ?_
    · exact (Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable
        (hmeas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hmb.le) le_rfl)).norm
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hxb : x < b := hx.2.trans hmb
      have hxa_nn : 0 ≤ (x - a) ^ (α.re * p.toReal) := Real.rpow_nonneg (sub_pos.mpr hx.1).le _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (exactSol2 a b α x)) p.toReal),
        hnorm_formula x ⟨hx.1, hxb⟩]
      have hbd : (b - x) ^ (-α.re * p.toReal) ≤
          max ((b - a) ^ (-α.re * p.toReal)) ((b - m) ^ (-α.re * p.toReal)) := by
        rcases le_total 0 (-α.re * p.toReal) with hpow | hpow
        · exact (Real.rpow_le_rpow (sub_pos.mpr hxb).le (by linarith [hx.1]) hpow).trans
            (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hmb) (by linarith [hx.2]) hpow).trans
            (le_max_right _ _)
      calc C0 * ((x - a) ^ (α.re * p.toReal) * (b - x) ^ (-α.re * p.toReal))
          ≤ C0 * ((x - a) ^ (α.re * p.toReal) *
              max ((b - a) ^ (-α.re * p.toReal)) ((b - m) ^ (-α.re * p.toReal))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd hxa_nn) hC0_nn
        _ = CL * (x - a) ^ (α.re * p.toReal) := by simp only [CL]; ring
  · rw [integrableOn_Ico_iff_integrableOn_Ioo]
    set CR : ℝ := C0 * max ((b - a) ^ (α.re * p.toReal)) ((m - a) ^ (α.re * p.toReal))
    refine (hpowR.const_mul CR).mono' ?_ ?_
    · exact (Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable
        (hmeas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left ham.le) le_rfl)).norm
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hax : a < x := ham.trans hx.1
      have hbx_nn : 0 ≤ (b - x) ^ (-α.re * p.toReal) := Real.rpow_nonneg (sub_pos.mpr hx.2).le _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (exactSol2 a b α x)) p.toReal),
        hnorm_formula x ⟨hax, hx.2⟩]
      have hbd : (x - a) ^ (α.re * p.toReal) ≤
          max ((b - a) ^ (α.re * p.toReal)) ((m - a) ^ (α.re * p.toReal)) := by
        rcases le_total 0 (α.re * p.toReal) with hpow | hpow
        · exact (Real.rpow_le_rpow (sub_pos.mpr hax).le (by linarith [hx.2]) hpow).trans
            (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ham) (by linarith [hx.1]) hpow).trans
            (le_max_right _ _)
      calc C0 * ((x - a) ^ (α.re * p.toReal) * (b - x) ^ (-α.re * p.toReal))
          ≤ C0 * (max ((b - a) ^ (α.re * p.toReal)) ((m - a) ^ (α.re * p.toReal)) *
              (b - x) ^ (-α.re * p.toReal)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbd hbx_nn) hC0_nn
        _ = CR * (b - x) ^ (-α.re * p.toReal) := by simp only [CR]; ring

/-- Sharp $L^p(a, b)$ membership criterion for `exactSol2 a b α` ($1 \le p < \infty$,
$\sin(\pi\alpha) \ne 0$): `MemLp (exactSol2 a b α) p (Ioo a b) ↔ -1 / p < Re α < 1 / p`. -/
theorem memLp_exactSol2_iff {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {α : ℂ} (hsin : Complex.sin (Real.pi * α) ≠ 0) :
    MemLp (exactSol2 a b α) p (volume.restrict (Ioo a b)) ↔
      -1 / p.toReal < α.re ∧ α.re < 1 / p.toReal := by
  refine ⟨fun hmem ↦ ?_, fun ⟨h1, h2⟩ ↦ memLp_exactSol2_of_re_Ioo hab hp1 hp_top h1 h2⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hp_top
  have hp_ne0 : p ≠ 0 := by positivity
  have hmeas := aestronglyMeasurable_exactSol2 (a := a) (b := b) α
  rw [← integrable_norm_rpow_iff hmeas hp_ne0 hp_top] at hmem
  change IntegrableOn (fun x : ℝ ↦ ‖exactSol2 a b α x‖ ^ p.toReal) (Ioo a b) at hmem
  set m : ℝ := (a + b) / 2
  have ham : a < m := by simp only [m]; linarith
  have hmb : m < b := by simp only [m]; linarith
  have hc_ne : (-2 * Complex.I * Complex.sin (Real.pi * α)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hsin
  set C0 : ℝ := ‖-2 * Complex.I * Complex.sin (Real.pi * α)‖ ^ p.toReal
  have hC0_pos : 0 < C0 := Real.rpow_pos_of_pos (norm_pos_iff.mpr hc_ne) _
  have hnorm_formula : ∀ x ∈ Ioo a b,
      ‖exactSol2 a b α x‖ ^ p.toReal =
        C0 * ((x - a) ^ (α.re * p.toReal) * (b - x) ^ (-α.re * p.toReal)) := by
    intro x hx
    have hpos : 0 < (x - a) / (b - x) := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    have hxa : 0 ≤ x - a := (sub_pos.mpr hx.1).le
    have hbx : 0 ≤ b - x := (sub_pos.mpr hx.2).le
    rw [exactSol2_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
      Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le,
      Real.div_rpow hxa hbx, div_eq_mul_inv, ← Real.rpow_neg hbx]
    congr 1; congr 1; ring_nf
  have hunion : Ioo a b = Ioo a m ∪ Ico m b := (Ioo_union_Ico_eq_Ioo ham hmb.le).symm
  rw [hunion, integrableOn_union] at hmem
  rcases hmem with ⟨hL_int, hR_int⟩
  set cL : ℝ := C0 * min ((b - a) ^ (-α.re * p.toReal)) ((b - m) ^ (-α.re * p.toReal))
  have hcL : 0 < cL := mul_pos hC0_pos (lt_min (Real.rpow_pos_of_pos (sub_pos.mpr hab) _)
    (Real.rpow_pos_of_pos (sub_pos.mpr hmb) _))
  have hpowL : IntegrableOn (fun x : ℝ ↦ (x - a) ^ (α.re * p.toReal)) (Ioo a m) := by
    have h1 : IntegrableOn (fun x : ℝ ↦ cL * (x - a) ^ (α.re * p.toReal)) (Ioo a m) := by
      refine hL_int.mono' ?_ ?_
      · exact (((continuousOn_id.sub continuousOn_const).rpow_const fun x (hx : x ∈ Ioo a m) ↦
          Or.inl (sub_ne_zero.mpr hx.1.ne')).const_mul cL).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hxb : x < b := hx.2.trans hmb
        rw [Real.norm_of_nonneg (mul_nonneg hcL.le (Real.rpow_nonneg (sub_pos.mpr hx.1).le _)),
          hnorm_formula x ⟨hx.1, hxb⟩]
        dsimp only [cL]; rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC0_pos.le
        rw [mul_comm ((x - a) ^ (α.re * p.toReal))]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sub_pos.mpr hx.1).le _)
        rcases le_total 0 (-α.re * p.toReal) with hpow | hpow
        · exact (min_le_right _ _).trans
            (Real.rpow_le_rpow (sub_pos.mpr hmb).le (by linarith [hx.2]) hpow)
        · exact (min_le_left _ _).trans
            (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hxb) (by linarith [hx.1]) hpow)
    have h2 : IntegrableOn (fun x : ℝ ↦ cL⁻¹ * (cL * (x - a) ^ (α.re * p.toReal))) (Ioo a m) :=
      h1.const_mul cL⁻¹
    simpa [hcL.ne'] using h2
  rw [integrableOn_Ioo_rpow_sub_left_iff' ham] at hpowL
  set cR : ℝ := C0 * min ((b - a) ^ (α.re * p.toReal)) ((m - a) ^ (α.re * p.toReal))
  have hcR : 0 < cR := mul_pos hC0_pos (lt_min (Real.rpow_pos_of_pos (sub_pos.mpr hab) _)
    (Real.rpow_pos_of_pos (sub_pos.mpr ham) _))
  have hpowR : IntegrableOn (fun x : ℝ ↦ (b - x) ^ (-α.re * p.toReal)) (Ioo m b) := by
    have h1 : IntegrableOn (fun x : ℝ ↦ cR * (b - x) ^ (-α.re * p.toReal)) (Ioo m b) := by
      refine (hR_int.mono_set Ioo_subset_Ico_self).mono' ?_ ?_
      · exact (((continuousOn_const.sub continuousOn_id).rpow_const fun x (hx : x ∈ Ioo m b) ↦
          Or.inl (sub_ne_zero.mpr hx.2.ne')).const_mul cR).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hax : a < x := ham.trans hx.1
        rw [Real.norm_of_nonneg (mul_nonneg hcR.le (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)),
          hnorm_formula x ⟨hax, hx.2⟩]
        dsimp only [cR]; rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC0_pos.le
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
        rcases le_total 0 (α.re * p.toReal) with hpow | hpow
        · exact (min_le_right _ _).trans
            (Real.rpow_le_rpow (sub_pos.mpr ham).le (by linarith [hx.1]) hpow)
        · exact (min_le_left _ _).trans
            (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hax) (by linarith [hx.2]) hpow)
    have h2 : IntegrableOn (fun x : ℝ ↦ cR⁻¹ * (cR * (b - x) ^ (-α.re * p.toReal))) (Ioo m b) :=
      h1.const_mul cR⁻¹
    simpa [hcR.ne'] using h2
  rw [integrableOn_Ioo_sub_right_rpow_iff' hmb] at hpowR
  exact ⟨(div_lt_iff₀ hp_pos).mpr (by linarith), (lt_div_iff₀ hp_pos).mpr (by linarith)⟩

end Papers.arxiv_2303_13693
