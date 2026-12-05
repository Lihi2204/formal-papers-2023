module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, "Schatten-von Neumann
   classes with more subtle asymptotics than one of the power type", arXiv:2303.11627v1,
   https://arxiv.org/abs/2303.11627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11627.WeightedOperatorCalc
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

/-!
# Subtle Symbol Asymptotics and Counting-Function Implications

Formalization of the holomorphic symbols $\psi(z) = z^\xi \ln z \ln\ln z$ and
$\varphi(z) = \psi(z)^\kappa$ (Section 3.3) and the counting-function implications
`\label{eq11}` and `\label{eq11a}` (Section 3.5) from M. V. Kukushkin,
*Schatten-von Neumann classes with more subtle asymptotics than one of the power type*
(`arXiv:2303.11627v1`).

## Main declarations

- Section 3.3 symbols: `psiFun`, `phiFun`, `norm_psiFun_sq`, `tendsto_arg_psiFun_sub`,
  `psiFun_sector_eventually`, `re_phiFun_asymp`, `logPowDeriv_re_phiFun_isLittleO`.
- Section 3.5 counting asymptotics: `countingFun_div_rpow_tendsto_zero_of_isLittleO`,
  `singularValue_isLittleO_of_logPowDeriv`,
  `log_mul_countingFun_div_rpow_tendsto_zero_of_logPowDeriv`.

## Source correspondence

`main.tex` (`arXiv:2303.11627v1`, compiled lines 1–1487):
- Section 3.3 (lines 583–641): `psiFun`, `phiFun`, and asymptotic estimates.
- Section 3.5 (lines 814–836, 883; `\label{eq11}`): counting-function limits.

## Formalization Notes

- Section 3.3 (lines 600–605): the sector ratio is printed inverted as
  $\mathrm{Re}\,\psi(z)/\mathrm{Im}\,\psi(z) < (1+\varepsilon)\tan(\xi\theta)$; the valid bound
  controls $|\mathrm{Im}\,\psi(z)| / \mathrm{Re}\,\psi(z)$ (`psiFun_sector_eventually`).
-/

open scoped InnerProductSpace NNReal ENNReal
open Filter Set Topology

namespace Papers.arxiv_2303_11627

public section

/-! ### 3. Holomorphic symbols $\psi(z) = z^\xi \ln z \ln\ln z$ and $\varphi(z) = \psi(z)^\kappa$ -/

/-- The auxiliary holomorphic symbol $\psi(z) = z^\xi \ln z \cdot \ln\ln z$ of Section 3.3. -/
noncomputable def psiFun (ξ : ℝ) (z : ℂ) : ℂ :=
  z ^ (ξ : ℂ) * Complex.log z * Complex.log (Complex.log z)

/-- Unfolding lemma for `psiFun`. -/
theorem psiFun_def (ξ : ℝ) (z : ℂ) :
    psiFun ξ z = z ^ (ξ : ℂ) * Complex.log z * Complex.log (Complex.log z) := by rfl

/-- The operator-calculus symbol $\varphi(z) = \psi(z)^\kappa$ of Section 3.3. -/
noncomputable def phiFun (ξ κ : ℝ) (z : ℂ) : ℂ :=
  (psiFun ξ z) ^ (κ : ℂ)

/-- Unfolding lemma for `phiFun`. -/
theorem phiFun_def (ξ κ : ℝ) (z : ℂ) : phiFun ξ κ z = (psiFun ξ z) ^ (κ : ℂ) := by rfl

private theorem norm_cpow_ofReal {z : ℂ} (hz : z ≠ 0) (ξ : ℝ) : ‖z ^ (ξ : ℂ)‖ = ‖z‖ ^ ξ := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz), Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re]

/-- Exact squared modulus of $\psi(z)$ for $|z| > 1$ (Section 3.3, line 615). -/
theorem norm_psiFun_sq {ξ : ℝ} {z : ℂ} (hz : 1 < ‖z‖) :
    ‖psiFun ξ z‖ ^ 2 =
      ‖z‖ ^ (2 * ξ) * (Real.log ‖z‖ ^ 2 + z.arg ^ 2) *
        (Real.log ‖Complex.log z‖ ^ 2 + (Complex.log z).arg ^ 2) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hsq : ‖z ^ (ξ : ℂ)‖ ^ 2 = ‖z‖ ^ (2 * ξ) := by
    rw [norm_cpow_ofReal hz0, ← Real.rpow_natCast (‖z‖ ^ ξ) 2, ← Real.rpow_mul (norm_nonneg z)]
    push_cast; ring_nf
  have hlog (w : ℂ) : ‖Complex.log w‖ ^ 2 = Real.log ‖w‖ ^ 2 + w.arg ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.log_re, Complex.log_im, sq, sq]
  rw [psiFun, norm_mul, norm_mul, mul_pow, mul_pow, hsq, hlog z, hlog (Complex.log z)]

private theorem abs_arg_le_abs_im_div_re {w : ℂ} (hre : 0 < w.re) :
    |w.arg| ≤ |w.im| / w.re := by
  have hw0 : w ≠ 0 := fun h ↦ hre.ne' (by simp [h])
  have hlt : |w.arg| < Real.pi / 2 := by
    rw [Complex.arg_of_re_nonneg hre.le, abs_lt]
    have hdiv : |w.im / ‖w‖| < 1 := by
      rw [abs_div, abs_of_pos (norm_pos_iff.mpr hw0), div_lt_one (norm_pos_iff.mpr hw0)]
      exact Complex.abs_im_lt_norm.mpr hre.ne'
    exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hdiv).1,
      Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hdiv).2⟩
  have harg : w.arg = Real.arctan (w.im / w.re) := by
    rw [← Complex.tan_arg w, Real.arctan_tan (abs_lt.mp hlt).1 (abs_lt.mp hlt).2]
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (Real.hasDerivAt_arctan' t).hasDerivWithinAt)
    (fun t _ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ (by nlinarith))
    convex_univ (mem_univ 0) (mem_univ (w.im / w.re))
  rw [harg]; simpa [Real.arctan_zero, Real.norm_eq_abs, abs_of_pos hre] using hlip

private theorem arg_psiFun_eq {ξ θ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hθ : θ < Real.pi / 2) {z : ℂ} (hz : z ∈ Complex.closedSector θ)
    (hnorm : Real.exp (Real.exp 2) < ‖z‖) :
    (psiFun ξ z).arg = ξ * z.arg + (Complex.log z).arg + (Complex.log (Complex.log z)).arg ∧
      |(Complex.log z).arg| ≤ θ / Real.log ‖z‖ ∧
      |(Complex.log (Complex.log z)).arg| ≤ (Real.pi / 2) / Real.log (Real.log ‖z‖) ∧
      psiFun ξ z ≠ 0 := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans hnorm)
  have hargz : |z.arg| ≤ θ := (Complex.mem_closedSector_iff.mp hz).resolve_left hz0
  have hlogz_gt : Real.exp 2 < Real.log ‖z‖ := by
    rw [← Real.log_exp (Real.exp 2)]; exact Real.log_lt_log (Real.exp_pos _) hnorm
  have hlogz_gt2 : 2 < Real.log ‖z‖ :=
    (by linarith [Real.add_one_lt_exp (two_ne_zero : (2 : ℝ) ≠ 0)] :
      (2 : ℝ) < Real.exp 2).trans hlogz_gt
  have hllz_gt2 : 2 < Real.log (Real.log ‖z‖) := by
    rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2) hlogz_gt
  have hlogz_re : 0 < (Complex.log z).re := by rw [Complex.log_re]; linarith
  have hlogz_ne : Complex.log z ≠ 0 := fun h ↦ hlogz_re.ne' (by simp [h])
  have hllz_re_ge : Real.log (Real.log ‖z‖) ≤ (Complex.log (Complex.log z)).re := by
    rw [Complex.log_re]
    exact Real.log_le_log (by linarith)
      ((Complex.log_re z).symm.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
  have hllz_re : 0 < (Complex.log (Complex.log z)).re := by linarith
  have hllz_ne : Complex.log (Complex.log z) ≠ 0 := fun h ↦ hllz_re.ne' (by simp [h])
  have hb1 : |(Complex.log z).arg| ≤ θ / Real.log ‖z‖ := by
    have h := abs_arg_le_abs_im_div_re hlogz_re
    rw [Complex.log_re, Complex.log_im] at h
    exact h.trans (div_le_div_of_nonneg_right hargz (by linarith))
  have hb1_lt : |(Complex.log z).arg| < Real.pi / 4 :=
    hb1.trans_lt (((div_lt_div_of_pos_right hθ (by linarith)).trans
      (div_lt_div_of_pos_left Real.pi_div_two_pos two_pos hlogz_gt2)).trans_eq (by ring))
  have hb2 : |(Complex.log (Complex.log z)).arg| ≤ (Real.pi / 2) / Real.log (Real.log ‖z‖) := by
    have h := abs_arg_le_abs_im_div_re hllz_re; rw [Complex.log_im] at h
    exact h.trans ((div_le_div_of_nonneg_right (hb1_lt.le.trans (by linarith [Real.pi_pos]))
      hllz_re.le).trans (div_le_div_of_nonneg_left Real.pi_div_two_pos.le (by linarith) hllz_re_ge))
  have hb2_lt : |(Complex.log (Complex.log z)).arg| < Real.pi / 4 :=
    hb2.trans_lt ((div_lt_div_of_pos_left Real.pi_div_two_pos two_pos hllz_gt2).trans_eq (by ring))
  have hcpow_ne : z ^ (ξ : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hz0]; exact Complex.exp_ne_zero _
  have hξz_lt : |ξ * z.arg| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hξ0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hξ1).trans_lt (hargz.trans_lt hθ)
  have hcpow_arg : (z ^ (ξ : ℂ)).arg = ξ * z.arg := by
    rw [Complex.cpow_def_of_ne_zero hz0, Complex.arg_exp]
    have him : (Complex.log z * (ξ : ℂ)).im = ξ * z.arg := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Complex.log_im, mul_comm]
    rw [him, toIocMod_eq_self]
    exact ⟨by linarith [(abs_lt.mp hξz_lt).1, Real.pi_pos],
      by linarith [(abs_lt.mp hξz_lt).2, Real.pi_pos]⟩
  have hmul1 : (z ^ (ξ : ℂ) * Complex.log z).arg = ξ * z.arg + (Complex.log z).arg := by
    rw [Complex.arg_mul hcpow_ne hlogz_ne, hcpow_arg]; rw [hcpow_arg]
    exact ⟨by linarith [(abs_lt.mp hξz_lt).1, (abs_lt.mp hb1_lt).1, Real.pi_pos],
      by linarith [(abs_lt.mp hξz_lt).2, (abs_lt.mp hb1_lt).2, Real.pi_pos]⟩
  have hmul2 : (psiFun ξ z).arg =
      ξ * z.arg + (Complex.log z).arg + (Complex.log (Complex.log z)).arg := by
    rw [psiFun, Complex.arg_mul (mul_ne_zero hcpow_ne hlogz_ne) hllz_ne, hmul1]; rw [hmul1]
    exact ⟨by linarith [(abs_lt.mp hξz_lt).1, (abs_lt.mp hb1_lt).1, (abs_lt.mp hb2_lt).1],
      by linarith [(abs_lt.mp hξz_lt).2, (abs_lt.mp hb1_lt).2, (abs_lt.mp hb2_lt).2]⟩
  exact ⟨hmul2, hb1, hb2, mul_ne_zero (mul_ne_zero hcpow_ne hlogz_ne) hllz_ne⟩

/-- Uniform argument asymptotics on $\mathfrak{L}_0(\theta)$ (Section 3.3, line 623):
$|\arg\psi(z) - \xi\arg z| \to 0$ uniformly on $z \in \mathfrak{L}_0(\theta)$ as
$|z| \to \infty$. -/
theorem tendsto_arg_psiFun_sub {ξ θ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hθ : θ < Real.pi / 2) :
    ∀ ε > 0, ∃ R : ℝ,
      ∀ z ∈ Complex.closedSector θ, R < ‖z‖ → |(psiFun ξ z).arg - ξ * z.arg| < ε := by
  intro ε hε
  let M : ℝ := max 2 (Real.pi / ε)
  refine ⟨Real.exp (Real.exp M), fun z hz hnorm ↦ ?_⟩
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMpos : 0 < M := by linarith
  obtain ⟨harg, hb1, hb2, _⟩ := arg_psiFun_eq hξ0 hξ1 hθ hz
    ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hM2)).trans_lt hnorm)
  have hlogz_gt : Real.exp M < Real.log ‖z‖ := by
    rw [← Real.log_exp (Real.exp M)]; exact Real.log_lt_log (Real.exp_pos _) hnorm
  have hlogz : M < Real.log ‖z‖ :=
    (by linarith [Real.add_one_le_exp M] : M < Real.exp M).trans hlogz_gt
  have hllz : M < Real.log (Real.log ‖z‖) := by
    rw [← Real.log_exp M]; exact Real.log_lt_log (Real.exp_pos _) hlogz_gt
  have hdiv : (Real.pi / 2) / M ≤ ε / 2 := by
    rw [div_le_iff₀ hMpos]; linarith [(div_le_iff₀ hε).mp (le_max_right 2 (Real.pi / ε))]
  rw [show (psiFun ξ z).arg - ξ * z.arg =
    (Complex.log z).arg + (Complex.log (Complex.log z)).arg by linarith]
  calc |(Complex.log z).arg + (Complex.log (Complex.log z)).arg|
      ≤ |(Complex.log z).arg| + |(Complex.log (Complex.log z)).arg| := abs_add_le _ _
    _ ≤ θ / Real.log ‖z‖ + (Real.pi / 2) / Real.log (Real.log ‖z‖) := add_le_add hb1 hb2
    _ < (Real.pi / 2) / M + (Real.pi / 2) / M := add_lt_add
        ((div_lt_div_of_pos_right hθ (by linarith)).trans
          (div_lt_div_of_pos_left Real.pi_div_two_pos hMpos hlogz))
        (div_lt_div_of_pos_left Real.pi_div_two_pos hMpos hllz)
    _ ≤ ε / 2 + ε / 2 := add_le_add hdiv hdiv
    _ = ε := add_halves ε

/-- Asymptotic sector preservation for $\psi(z)$ (repairing the inverted $\mathrm{Re}/\mathrm{Im}$
ratio on lines 600–605). -/
theorem psiFun_sector_eventually {ξ θ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2) :
    ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Complex.closedSector θ, R < ‖z‖ →
      0 < (psiFun ξ z).re ∧ |(psiFun ξ z).im| ≤ (Real.tan (ξ * θ) + ε) * (psiFun ξ z).re := by
  intro ε hε
  have hξθ : ξ * θ < Real.pi / 2 := (mul_le_of_le_one_left hθ0 hξ1).trans_lt hθ
  have hcont : ContinuousAt Real.tan (ξ * θ) := Real.continuousAt_tan.mpr
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_nonneg hξ0.le hθ0], hξθ⟩).ne'
  obtain ⟨δ₁, hδ₁, htan_near⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let δ := min (δ₁ / 2) ((Real.pi / 2 - ξ * θ) / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos (by linarith))
  obtain ⟨R₁, hR₁⟩ := tendsto_arg_psiFun_sub hξ0 hξ1 hθ δ hδ
  refine ⟨max R₁ (Real.exp (Real.exp 2)), fun z hz hnorm ↦ ?_⟩
  have hnorm2 : Real.exp (Real.exp 2) < ‖z‖ := (le_max_right _ _).trans_lt hnorm
  obtain ⟨_, _, _, hpsi_ne⟩ := arg_psiFun_eq hξ0 hξ1 hθ hz hnorm2
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans hnorm2)
  have hargz : |z.arg| ≤ θ := (Complex.mem_closedSector_iff.mp hz).resolve_left hz0
  have harg_le : |(psiFun ξ z).arg| ≤ ξ * θ + δ := by
    have h1 := abs_add_le ((psiFun ξ z).arg - ξ * z.arg) (ξ * z.arg)
    rw [sub_add_cancel] at h1
    have h2 : |ξ * z.arg| ≤ ξ * θ := by
      rw [abs_mul, abs_of_pos hξ0]; exact mul_le_mul_of_nonneg_left hargz hξ0.le
    linarith [hR₁ z hz ((le_max_left _ _).trans_lt hnorm)]
  have hα_lt : ξ * θ + δ < Real.pi / 2 :=
    by linarith [min_le_right (δ₁ / 2) ((Real.pi / 2 - ξ * θ) / 2)]
  have hα0 : 0 ≤ ξ * θ + δ := by linarith [mul_nonneg hξ0.le hθ0, hδ.le]
  have hmem := Complex.mem_closedSector_iff.mpr (Or.inr harg_le)
  have hre_pos : 0 < (psiFun ξ z).re := by
    have hlt := harg_le.trans_lt hα_lt
    have hcos := Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2⟩
    have := mul_pos hcos (norm_pos_iff.mpr hpsi_ne)
    rwa [Complex.cos_arg hpsi_ne, div_mul_cancel₀ _ (norm_pos_iff.mpr hpsi_ne).ne'] at this
  have htan_le : Real.tan (ξ * θ + δ) ≤ Real.tan (ξ * θ) + ε := by
    have h := htan_near (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁))
    rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
  exact ⟨hre_pos,
    ((mem_closedSector_iff_tan hα0 hα_lt).mp hmem).2.trans
      (mul_le_mul_of_nonneg_right htan_le hre_pos.le)⟩

/-- Asymptotic two-sided estimate (`\label{eq4}`, Section 3.3 lines 581 and 625–641): if
$\lambda_n \in \mathfrak{L}_0(\theta)$ with $|\lambda_n| \asymp (n + 1)^{1/\xi}$ and
$\xi \kappa \theta < \pi / 2$, then
$\mathrm{Re}\,\varphi(\lambda_n) \asymp ((n + 1)\ln(n + 1)\ln\ln(n + 1))^\kappa$. -/
theorem re_phiFun_asymp {ξ θ κ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2) (hκ : 0 < κ) (hξκθ : ξ * κ * θ < Real.pi / 2)
    {lam : ℕ → ℂ} (hsec : ∀ n, lam n ∈ Complex.closedSector θ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hnorm_bd : ∀ n : ℕ, c₁ * (n + 1 : ℝ) ^ (1 / ξ) ≤ ‖lam n‖ ∧
      ‖lam n‖ ≤ c₂ * (n + 1 : ℝ) ^ (1 / ξ)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      C₁ * ((n + 1 : ℝ) * Real.log (n + 1) * Real.log (Real.log (n + 1))) ^ κ ≤
        (phiFun ξ κ (lam n)).re ∧
      (phiFun ξ κ (lam n)).re ≤
        C₂ * ((n + 1 : ℝ) * Real.log (n + 1) * Real.log (Real.log (n + 1))) ^ κ := by
  let δ := (Real.pi / 2 - ξ * κ * θ) / (2 * κ)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  let α := ξ * κ * θ + κ * δ
  have hα_lt : α < Real.pi / 2 := by
    have : κ * δ = (Real.pi / 2 - ξ * κ * θ) / 2 := by dsimp only [δ]; field_simp
    dsimp only [α]; linarith
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, show 0 ≤ α by dsimp only [α]; positivity], hα_lt⟩
  obtain ⟨R_arg, hR_arg⟩ := tendsto_arg_psiFun_sub hξ0 hξ1 hθ δ hδ
  have hnorm_t : Tendsto (fun n : ℕ ↦ ‖lam n‖) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hnorm_bd n).1)
      (((tendsto_rpow_atTop (one_div_pos.mpr hξ0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop hc₁)
  have hlogn_t : Tendsto (fun n : ℕ ↦ Real.log (n + 1 : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlln_t : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n + 1 : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogn_t
  obtain ⟨N₀, hN₀⟩ := ((hnorm_t.eventually_gt_atTop (max R_arg (Real.exp (Real.exp 2)))).and <|
    (hlogn_t.eventually_gt_atTop (Real.exp 2)).and <|
    ((hlogn_t.const_mul_atTop (one_div_pos.mpr hξ0)).eventually_ge_atTop
      (2 * (|Real.log c₁| + |Real.log c₂| + θ))).and
    (hlln_t.eventually_ge_atTop
      (2 * (|Real.log (1 / (2 * ξ))| + |Real.log (2 / ξ)| + Real.pi / 2)))).exists_forall_of_atTop
  refine ⟨Real.cos α * (c₁ ^ ξ * (1 / (2 * ξ)) * (1 / 2)) ^ κ, by positivity,
    (c₂ ^ ξ * (2 / ξ) * 3) ^ κ, by positivity, N₀, fun n hn ↦ ?_⟩
  obtain ⟨hR, hlogn_e2, hlog_dom, hll_dom⟩ := hN₀ n hn
  have hnorm2 : Real.exp (Real.exp 2) < ‖lam n‖ := (le_max_right _ _).trans_lt hR
  obtain ⟨_, _, _, hpsi_ne⟩ := arg_psiFun_eq hξ0 hξ1 hθ (hsec n) hnorm2
  have hz0 : lam n ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans hnorm2)
  have hargz : |(lam n).arg| ≤ θ := (Complex.mem_closedSector_iff.mp (hsec n)).resolve_left hz0
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n + 1 : ℝ) := (Real.exp_pos 2).trans hlogn_e2
  have hlln_pos : 0 < Real.log (Real.log (n + 1 : ℝ)) := by
    have : 2 < Real.log (Real.log (n + 1 : ℝ)) := by
      rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2) hlogn_e2
    linarith
  have hnorm_xi_lo : c₁ ^ ξ * (n + 1 : ℝ) ≤ ‖lam n‖ ^ ξ := by
    rw [show c₁ ^ ξ * (n + 1 : ℝ) = (c₁ * (n + 1 : ℝ) ^ (1 / ξ)) ^ ξ by
      rw [Real.mul_rpow hc₁.le (by positivity), ← Real.rpow_mul hn_pos.le,
        one_div_mul_cancel hξ0.ne', Real.rpow_one]]
    exact Real.rpow_le_rpow (by positivity) (hnorm_bd n).1 hξ0.le
  have hnorm_xi_hi : ‖lam n‖ ^ ξ ≤ c₂ ^ ξ * (n + 1 : ℝ) := by
    refine (Real.rpow_le_rpow (norm_nonneg _) (hnorm_bd n).2 hξ0.le).trans_eq ?_
    rw [Real.mul_rpow hc₂.le (by positivity), ← Real.rpow_mul hn_pos.le,
      one_div_mul_cancel hξ0.ne', Real.rpow_one]
  have hlog_z_lo : 1 / (2 * ξ) * Real.log (n + 1 : ℝ) ≤ Real.log ‖lam n‖ := by
    have h1 := Real.log_le_log (by positivity) (hnorm_bd n).1
    rw [Real.log_mul hc₁.ne' (Real.rpow_pos_of_pos hn_pos _).ne', Real.log_rpow hn_pos] at h1
    rw [show 1 / (2 * ξ) = (1 / ξ) / 2 by ring]
    linarith [neg_abs_le (Real.log c₁), abs_nonneg (Real.log c₂)]
  have hlog_z_hi : Real.log ‖lam n‖ + θ ≤ (2 / ξ) * Real.log (n + 1 : ℝ) := by
    have h1 := Real.log_le_log (norm_pos_iff.mpr hz0) (hnorm_bd n).2
    rw [Real.log_mul hc₂.ne' (Real.rpow_pos_of_pos hn_pos _).ne', Real.log_rpow hn_pos] at h1
    have h2 : Real.log c₂ + θ ≤ 1 / ξ * Real.log (n + 1 : ℝ) := by
      linarith [le_abs_self (Real.log c₂), abs_nonneg (Real.log c₁),
        abs_nonneg (Real.log c₂), hlog_dom, hθ0]
    linarith [show (2 / ξ) * Real.log (n + 1 : ℝ) =
      1 / ξ * Real.log (n + 1 : ℝ) + 1 / ξ * Real.log (n + 1 : ℝ) by ring]
  have hnorm_log_lo : 1 / (2 * ξ) * Real.log (n + 1 : ℝ) ≤ ‖Complex.log (lam n)‖ :=
    hlog_z_lo.trans
      ((Complex.log_re _).symm.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
  have hre_l : 0 < Real.log ‖lam n‖ :=
    (mul_pos (by positivity : 0 < 1 / (2 * ξ)) hlogn_pos).trans_le hlog_z_lo
  have hnorm_log_hi : ‖Complex.log (lam n)‖ ≤ (2 / ξ) * Real.log (n + 1 : ℝ) := by
    have htri := Complex.norm_le_abs_re_add_abs_im (Complex.log (lam n))
    rw [Complex.log_re, Complex.log_im, abs_of_pos hre_l] at htri; linarith
  have hlog_ll_lo : Real.log (1 / (2 * ξ)) + Real.log (Real.log (n + 1 : ℝ)) ≤
      Real.log ‖Complex.log (lam n)‖ := by
    rw [← Real.log_mul (by positivity) hlogn_pos.ne']
    exact Real.log_le_log (by positivity) hnorm_log_lo
  have hll_lo : (1 / 2) * Real.log (Real.log (n + 1 : ℝ)) ≤
      ‖Complex.log (Complex.log (lam n))‖ := by
    have hre := (Complex.log_re _).symm.trans_le
      ((le_abs_self _).trans (Complex.abs_re_le_norm (Complex.log (Complex.log (lam n)))))
    linarith [neg_abs_le (Real.log (1 / (2 * ξ))), abs_nonneg (Real.log (2 / ξ)), Real.pi_pos]
  have hll_hi : ‖Complex.log (Complex.log (lam n))‖ ≤ 3 * Real.log (Real.log (n + 1 : ℝ)) := by
    have h1 :
        Real.log ‖Complex.log (lam n)‖ ≤ Real.log (2 / ξ) + Real.log (Real.log (n + 1 : ℝ)) := by
      rw [← Real.log_mul (by positivity) hlogn_pos.ne']
      exact Real.log_le_log (lt_of_lt_of_le (by positivity) hnorm_log_lo) hnorm_log_hi
    have htri := Complex.norm_le_abs_re_add_abs_im (Complex.log (Complex.log (lam n)))
    have hre_pos : 0 < Real.log ‖Complex.log (lam n)‖ := by
      linarith [neg_abs_le (Real.log (1 / (2 * ξ))), abs_nonneg (Real.log (2 / ξ)), Real.pi_pos]
    have harg_le : |(Complex.log (lam n)).arg| ≤ Real.pi / 2 := by
      rw [Complex.arg_of_re_nonneg (by rw [Complex.log_re]; exact hre_l.le), abs_le]
      exact ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    rw [Complex.log_re, Complex.log_im, abs_of_pos hre_pos] at htri
    linarith [le_abs_self (Real.log (2 / ξ)), abs_nonneg (Real.log (1 / (2 * ξ)))]
  have hpsi_eq : ‖psiFun ξ (lam n)‖ =
      ‖lam n‖ ^ ξ * ‖Complex.log (lam n)‖ * ‖Complex.log (Complex.log (lam n))‖ := by
    rw [psiFun, norm_mul, norm_mul, norm_cpow_ofReal hz0]
  have hpsi_lo : (c₁ ^ ξ * (1 / (2 * ξ)) * (1 / 2)) *
      ((n + 1 : ℝ) * Real.log (n + 1) * Real.log (Real.log (n + 1))) ≤ ‖psiFun ξ (lam n)‖ := by
    rw [hpsi_eq]
    linarith [mul_le_mul (mul_le_mul hnorm_xi_lo hnorm_log_lo (by positivity) (by positivity))
      hll_lo (by positivity) (by positivity)]
  have hpsi_hi : ‖psiFun ξ (lam n)‖ ≤ (c₂ ^ ξ * (2 / ξ) * 3) *
      ((n + 1 : ℝ) * Real.log (n + 1) * Real.log (Real.log (n + 1))) := by
    rw [hpsi_eq]
    linarith [mul_le_mul (mul_le_mul hnorm_xi_hi hnorm_log_hi (norm_nonneg _) (by positivity))
      hll_hi (norm_nonneg _) (by positivity)]
  have hre_phi : (phiFun ξ κ (lam n)).re =
      ‖psiFun ξ (lam n)‖ ^ κ * Real.cos (κ * (psiFun ξ (lam n)).arg) := by
    rw [phiFun, Complex.cpow_def_of_ne_zero hpsi_ne, Complex.exp_re]
    have hre_m :
        (Complex.log (psiFun ξ (lam n)) * (κ : ℂ)).re = Real.log ‖psiFun ξ (lam n)‖ * κ := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re]
    have him_m : (Complex.log (psiFun ξ (lam n)) * (κ : ℂ)).im = κ * (psiFun ξ (lam n)).arg := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Complex.log_im, mul_comm]
    rw [hre_m, him_m, Real.rpow_def_of_pos (norm_pos_iff.mpr hpsi_ne)]
  have harg_phi : |κ * (psiFun ξ (lam n)).arg| ≤ α := by
    have h1 := hR_arg (lam n) (hsec n) ((le_max_left _ _).trans_lt hR)
    have h2 : |(psiFun ξ (lam n)).arg| ≤ ξ * θ + δ := by
      have ha := abs_add_le ((psiFun ξ (lam n)).arg - ξ * (lam n).arg) (ξ * (lam n).arg)
      rw [sub_add_cancel] at ha
      have hb : |ξ * (lam n).arg| ≤ ξ * θ := by
        rw [abs_mul, abs_of_pos hξ0]; exact mul_le_mul_of_nonneg_left hargz hξ0.le
      linarith
    rw [abs_mul, abs_of_pos hκ]; dsimp only [α]; nlinarith
  have hcos_ge : Real.cos α ≤ Real.cos (κ * (psiFun ξ (lam n)).arg) := by
    rw [← Real.cos_abs (κ * (psiFun ξ (lam n)).arg)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) harg_phi
  rw [hre_phi]
  refine ⟨?_, ?_⟩
  · calc Real.cos α * (c₁ ^ ξ * (1 / (2 * ξ)) * (1 / 2)) ^ κ *
          ((n + 1 : ℝ) * Real.log (n + 1) * Real.log (Real.log (n + 1))) ^ κ
        = Real.cos α * ((c₁ ^ ξ * (1 / (2 * ξ)) * (1 / 2)) *
            ((n + 1 : ℝ) * Real.log (n + 1) * Real.log (Real.log (n + 1)))) ^ κ := by
          rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ Real.cos (κ * (psiFun ξ (lam n)).arg) * ‖psiFun ξ (lam n)‖ ^ κ :=
          mul_le_mul hcos_ge (Real.rpow_le_rpow (by positivity) hpsi_lo hκ.le)
            (by positivity) (hcosα.le.trans hcos_ge)
      _ = ‖psiFun ξ (lam n)‖ ^ κ * Real.cos (κ * (psiFun ξ (lam n)).arg) := mul_comm _ _
  · calc ‖psiFun ξ (lam n)‖ ^ κ * Real.cos (κ * (psiFun ξ (lam n)).arg)
        ≤ ‖psiFun ξ (lam n)‖ ^ κ := mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.cos_le_one _)
      _ ≤ (c₂ ^ ξ * (2 / ξ) * 3) ^ κ *
            ((n + 1 : ℝ) * Real.log (n + 1) * Real.log (Real.log (n + 1))) ^ κ :=
          (Real.rpow_le_rpow (norm_nonneg _) hpsi_hi hκ.le).trans_eq
            (Real.mul_rpow (by positivity) (by positivity))

/-- Consequence of `re_phiFun_asymp`: $\mathrm{Re}\,\varphi(\lambda_n)$ satisfies condition
`\label{eq2}`, i.e. $(\ln^{1+\kappa} x)'_{\mathrm{Re}\,\varphi(\lambda_n)} = o((n+1)^{-\kappa})$. -/
theorem logPowDeriv_re_phiFun_isLittleO {ξ θ κ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2) (hκ : 0 < κ) (hξκθ : ξ * κ * θ < Real.pi / 2)
    {lam : ℕ → ℂ} (hsec : ∀ n, lam n ∈ Complex.closedSector θ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hnorm_bd : ∀ n : ℕ, c₁ * (n + 1 : ℝ) ^ (1 / ξ) ≤ ‖lam n‖ ∧
      ‖lam n‖ ≤ c₂ * (n + 1 : ℝ) ^ (1 / ξ)) :
    (fun n : ℕ ↦ logPowDeriv κ (phiFun ξ κ (lam n)).re) =o[atTop]
      (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-κ)) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, N₀, hN₀⟩ :=
    re_phiFun_asymp hξ0 hξ1 hθ0 hθ hκ hξκθ hsec hc₁ hc₂ hnorm_bd
  exact logPowDeriv_isLittleO_of_asymp hκ le_rfl hC₁ hC₂
    (eventually_atTop.mpr ⟨N₀, fun n hn ↦ by simpa using hN₀ n hn⟩)

/-! ### 4. Section 3.5 counting-function asymptotics -/

section CountingAsymptotics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Implication `\label{eq11}` (Section 3.5, line 835): $s_m(B) = o((m + 1)^{-1/\rho})$ implies
$n_B(r) / r^\rho \to 0$ as $r \to \infty$. -/
theorem countingFun_div_rpow_tendsto_zero_of_isLittleO {B : H →L[ℂ] H}
    (hB : IsCompactOperator B) {ρ : ℝ} (hρ : 0 < ρ)
    (ho : (fun m : ℕ ↦ (B.singularValue m : ℝ)) =o[atTop] (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-1 / ρ))) :
    Tendsto (fun r : ℝ ↦ countingFun B r / r ^ ρ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ := (ε / 2) ^ (1 / ρ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (half_pos hε) _
  obtain ⟨M, hM⟩ := (Asymptotics.isLittleO_iff.mp ho hδ).exists_forall_of_atTop
  obtain ⟨R₀, hR₀⟩ := ((tendsto_const_nhds (x := (M : ℝ)).div_atTop
    (tendsto_rpow_atTop hρ)).eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨max 1 R₀, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (countingFun_nonneg B r) (by positivity)),
    countingFun_of_pos B hr0]
  set k := (B.singularValueCount r⁻¹).toNat
  by_cases hk : k ≤ M
  · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)).trans_lt
      (hR₀ r ((le_max_right _ _).trans hr))
  · push Not at hk; let m := k - 1
    have hkm : m + 1 = k := Nat.sub_add_cancel (Nat.one_le_of_lt hk)
    have hlt : (m : ℕ∞) < B.singularValueCount r⁻¹ := by
      rw [← ENat.natCast_toNat (singularValueCount_ne_top_of_isCompact hB (inv_pos.mpr hr0))]
      exact Nat.cast_lt.mpr (by omega)
    have hsv_le := hM m (Nat.le_sub_one_of_lt hk)
    rw [Real.norm_of_nonneg (B.singularValue m).coe_nonneg,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hsv_le
    have hpow := Real.rpow_lt_rpow (inv_nonneg.mpr hr0.le)
      ((ContinuousLinearMap.lt_singularValueCount_iff.mp hlt).trans_le hsv_le) hρ
    rw [Real.inv_rpow hr0.le, Real.mul_rpow hδ.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (half_pos hε).le, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hρ.ne', Real.rpow_one, neg_div, neg_mul, one_div_mul_cancel hρ.ne',
      Real.rpow_neg_one] at hpow
    have hbd : (k : ℝ) / r ^ ρ < ε / 2 := by
      rw [show (k : ℝ) = (m + 1 : ℝ) by exact_mod_cast hkm.symm,
        div_lt_iff₀ (Real.rpow_pos_of_pos hr0 ρ)]
      have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have := mul_lt_mul_of_pos_right hpow (mul_pos (Real.rpow_pos_of_pos hr0 ρ) hm_pos)
      field_simp at this; linarith
    exact hbd.trans (half_lt_self hε)

/-- Line 883 of Section 3.5: $(\ln^{1+1/\rho} x)'_{s_m(B)^{-1}} = o((m + 1)^{-1/\rho})$ implies
$s_m(B) = o((m + 1)^{-1/\rho})$. -/
theorem singularValue_isLittleO_of_logPowDeriv {B : H →L[ℂ] H}
    (hB : IsCompactOperator B) {ρ : ℝ} (hρ : 0 < ρ)
    (ho : (fun m : ℕ ↦ logPowDeriv (1 / ρ) (B.singularValue m : ℝ)⁻¹) =o[atTop]
      (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-1 / ρ))) :
    (fun m : ℕ ↦ (B.singularValue m : ℝ)) =o[atTop] (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-1 / ρ)) := by
  have htend : Tendsto (fun m : ℕ ↦ (B.singularValue m : ℝ)) atTop (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp hB.tendsto_singularValue
  refine (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).trans_isLittleO ho
  filter_upwards [htend.eventually (gt_mem_nhds (inv_pos.mpr (Real.exp_pos 1)))] with m hm
  rw [one_mul, Real.norm_of_nonneg (B.singularValue m).coe_nonneg]
  rcases eq_or_lt_of_le (B.singularValue m).coe_nonneg with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · have hinv : Real.exp 1 < (B.singularValue m : ℝ)⁻¹ :=
      (lt_inv_comm₀ hpos (Real.exp_pos 1)).mp hm
    have hlog : 1 < Real.log (B.singularValue m : ℝ)⁻¹ := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hinv
    have hlp_nn : 0 ≤ logPowDeriv (1 / ρ) (B.singularValue m : ℝ)⁻¹ := by
      rw [logPowDeriv_def]; positivity
    rw [Real.norm_of_nonneg hlp_nn, logPowDeriv_def, div_inv_eq_mul]
    have h1 : 1 ≤ (1 + 1 / ρ) * (Real.log (B.singularValue m : ℝ)⁻¹) ^ (1 / ρ) :=
      one_le_mul_of_one_le_of_one_le (by linarith [one_div_pos.mpr hρ])
        (Real.one_lt_rpow hlog (one_div_pos.mpr hρ)).le
    exact le_mul_of_one_le_left hpos.le h1

private theorem antitoneOn_log_div_rpow {ρ : ℝ} (hρ : 0 < ρ) :
    AntitoneOn (fun t : ℝ ↦ Real.log t / t ^ ρ) (Set.Ici (Real.exp (1 / ρ))) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
  · intro t ht; have ht0 : 0 < t := (Real.exp_pos _).trans_le ht
    exact ((Real.continuousAt_log ht0.ne').div
      (Real.continuousAt_rpow_const _ _ (Or.inl ht0.ne'))
      (Real.rpow_pos_of_pos ht0 ρ).ne').continuousWithinAt
  · intro t ht; have ht0 : 0 < t := (Real.exp_pos _).trans_le (interior_subset ht)
    exact ((Real.hasDerivAt_log ht0.ne').div
      (Real.hasDerivAt_rpow_const (Or.inl ht0.ne'))
      (Real.rpow_pos_of_pos ht0 ρ).ne').differentiableAt.differentiableWithinAt
  · intro t ht; have ht_ge : Real.exp (1 / ρ) ≤ t := interior_subset ht
    have ht0 : 0 < t := (Real.exp_pos _).trans_le ht_ge
    have hhd : HasDerivAt (fun x : ℝ ↦ Real.log x / x ^ ρ)
        ((t⁻¹ * t ^ ρ - Real.log t * (ρ * t ^ (ρ - 1))) / (t ^ ρ) ^ 2) t :=
      (Real.hasDerivAt_log ht0.ne').div (Real.hasDerivAt_rpow_const (Or.inl ht0.ne'))
        (Real.rpow_pos_of_pos ht0 ρ).ne'
    rw [hhd.deriv]; refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hlog : 1 / ρ ≤ Real.log t := by
      rw [← Real.log_exp (1 / ρ)]; exact Real.log_le_log (Real.exp_pos _) ht_ge
    have h1 : 1 ≤ ρ * Real.log t := by
      have := mul_le_mul_of_nonneg_left hlog hρ.le; rwa [mul_one_div_cancel hρ.ne'] at this
    have hpow : t⁻¹ * t ^ ρ = t ^ (ρ - 1) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0]; ring_nf
    rw [hpow, show t ^ (ρ - 1) - Real.log t * (ρ * t ^ (ρ - 1)) =
      t ^ (ρ - 1) * (1 - ρ * Real.log t) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht0.le _) (by linarith)

/-- Implication `\label{eq11a}` (Section 3.5, lines 826–831):
$(\ln^{1+1/\rho} x)'_{s_m(B)^{-1}} = o((m + 1)^{-1/\rho})$ implies
$\ln r \cdot n_B(r) / r^\rho \to 0$ as $r \to \infty$. -/
theorem log_mul_countingFun_div_rpow_tendsto_zero_of_logPowDeriv {B : H →L[ℂ] H}
    (hB : IsCompactOperator B) {ρ : ℝ} (hρ : 0 < ρ)
    (ho : (fun m : ℕ ↦ logPowDeriv (1 / ρ) (B.singularValue m : ℝ)⁻¹) =o[atTop]
      (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-1 / ρ))) :
    Tendsto (fun r : ℝ ↦ Real.log r * (countingFun B r / r ^ ρ)) atTop (𝓝 0) := by
  have htend_sv : Tendsto (fun m : ℕ ↦ (B.singularValue m : ℝ)) atTop (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp hB.tendsto_singularValue
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ := (ε / 2) ^ (1 / ρ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (half_pos hε) _
  obtain ⟨M, hM⟩ := ((htend_sv.eventually (gt_mem_nhds (inv_pos.mpr (Real.exp_pos (1 / ρ))))).and
    (Asymptotics.isLittleO_iff.mp ho hδ)).exists_forall_of_atTop
  have hMr_t : Tendsto (fun r : ℝ ↦ (M : ℝ) * (Real.log r / r ^ ρ)) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop hρ).tendsto_div_nhds_zero).const_mul (M : ℝ)
  obtain ⟨R₀, hR₀⟩ := (hMr_t.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨max (Real.exp (1 / ρ)) R₀, fun r hr ↦ ?_⟩
  have hr_exp : Real.exp (1 / ρ) ≤ r := (le_max_left _ _).trans hr
  have hr1 : 1 < r := (Real.one_lt_exp_iff.mpr (one_div_pos.mpr hρ)).trans_le hr_exp
  have hr0 : 0 < r := zero_lt_one.trans hr1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.log_nonneg hr1.le)
    (div_nonneg (countingFun_nonneg B r) (by positivity))), countingFun_of_pos B hr0]
  set k := (B.singularValueCount r⁻¹).toNat
  by_cases hk : k ≤ M
  · calc Real.log r * ((k : ℝ) / r ^ ρ) = (k : ℝ) * (Real.log r / r ^ ρ) := by ring
      _ ≤ (M : ℝ) * (Real.log r / r ^ ρ) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
          (div_nonneg (Real.log_nonneg hr1.le) (by positivity))
      _ < ε := hR₀ r ((le_max_right _ _).trans hr)
  · push Not at hk; let m := k - 1
    have hkm : m + 1 = k := Nat.sub_add_cancel (Nat.one_le_of_lt hk)
    obtain ⟨hsv_small, hlp_le⟩ := hM m (Nat.le_sub_one_of_lt hk)
    have hlt : (m : ℕ∞) < B.singularValueCount r⁻¹ := by
      rw [← ENat.natCast_toNat (singularValueCount_ne_top_of_isCompact hB (inv_pos.mpr hr0))]
      exact Nat.cast_lt.mpr (by omega)
    have hsv_gt : r⁻¹ < (B.singularValue m : ℝ) :=
      ContinuousLinearMap.lt_singularValueCount_iff.mp hlt
    have hsv_pos : 0 < (B.singularValue m : ℝ) := (inv_pos.mpr hr0).trans hsv_gt
    set x := (B.singularValue m : ℝ)⁻¹
    have hx_exp : Real.exp (1 / ρ) < x := (lt_inv_comm₀ hsv_pos (Real.exp_pos _)).mp hsv_small
    have hx_lt_r : x < r := (inv_lt_comm₀ hr0 hsv_pos).mp hsv_gt
    have hx_pos : 0 < x := (Real.exp_pos _).trans hx_exp
    have hlogx : 0 < Real.log x := (one_div_pos.mpr hρ).trans
      (by rw [← Real.log_exp (1 / ρ)]; exact Real.log_lt_log (Real.exp_pos _) hx_exp)
    rw [Real.norm_of_nonneg (by rw [logPowDeriv_def]; positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hlp_le
    have hcore : (m + 1 : ℝ) ^ (1 / ρ) * ((Real.log x) ^ (1 / ρ) / x) ≤ δ := by
      calc (m + 1 : ℝ) ^ (1 / ρ) * ((Real.log x) ^ (1 / ρ) / x)
          ≤ (m + 1 : ℝ) ^ (1 / ρ) * logPowDeriv (1 / ρ) x := by
            rw [logPowDeriv_def]; gcongr
            exact le_mul_of_one_le_left (by positivity) (by linarith [one_div_pos.mpr hρ])
        _ ≤ (m + 1 : ℝ) ^ (1 / ρ) * (δ * (m + 1 : ℝ) ^ (-1 / ρ)) := by gcongr
        _ = δ := by
            rw [← mul_assoc, mul_comm ((m + 1 : ℝ) ^ (1 / ρ)) δ, mul_assoc,
              ← Real.rpow_add (by positivity : (0 : ℝ) < (m + 1 : ℝ)),
              neg_div, add_neg_cancel, Real.rpow_zero, mul_one]
    have hpow := Real.rpow_le_rpow (by positivity) hcore hρ.le
    rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow (by positivity) hx_pos.le,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hlogx.le,
      ← Real.rpow_mul (half_pos hε).le, one_div_mul_cancel hρ.ne', Real.rpow_one,
      Real.rpow_one, Real.rpow_one] at hpow
    calc Real.log r * ((k : ℝ) / r ^ ρ) = (m + 1 : ℝ) * (Real.log r / r ^ ρ) := by
          rw [show (k : ℝ) = (m + 1 : ℝ) by exact_mod_cast hkm.symm]; ring
      _ ≤ (m + 1 : ℝ) * (Real.log x / x ^ ρ) :=
          mul_le_mul_of_nonneg_left (antitoneOn_log_div_rpow hρ hx_exp.le hr_exp hx_lt_r.le)
            (by positivity)
      _ ≤ ε / 2 := hpow
      _ < ε := half_lt_self hε

end CountingAsymptotics

end

end Papers.arxiv_2303_11627
