module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Selimis, Kostas P. Peppas, George
   C. Alexandropoulos, Fotis I. Lazarakis, "On the Performance Analysis of RIS-Empowered
   Communications Over Nakagami-m Fading", arXiv:2309.11893 (v1),
   https://arxiv.org/abs/2309.11893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# System and Channel Models for RIS-Empowered Communications

This module formalizes the mathematical definitions and structural inequalities of Sections I
(Footnote 1) and II of Selimis, Peppas, Alexandropoulos, and Lazarakis,
*On the Performance Analysis of RIS-Empowered Communications Over Nakagami-$m$ Fading*
(`arXiv:2309.11893v1`).

## Main declarations

- `hankelTransform`: Zero-order Hankel transform $\Phi_X(\omega) = \int_0^\infty J_0(\omega x)
  f_X(x)\,\mathrm{d}x$ (Section I, Footnote 1), with parity, normalization at $\omega = 0$,
  and uniform bound $|\Phi_X(\omega)| \le 1$.
- `pathLossOmega` & `cosineLawSqDistance`: Pathloss spread parameter
  $\Omega_\ell = (\lambda/(4\pi))^2 r_\ell^{-\alpha}$ and triangle cosine-law squared distance
  $r_{h_d}^2 = r_{h_n}^2 + r_{g_n}^2 - 2 r_{h_n} r_{g_n} \cos \psi_n$ (Section II).
- `receivedSignal`: Dual-hop RIS baseband received signal model (Eq. (1)).
- `rpsSNR` & `opsSNR`: End-to-end SNR under Random Phase Shifting (Eq. (2))
  and Optimal Phase Shifting (Eq. (3)).
- `rpsSNR_le_opsSNR`, `rpsSNR_eq_opsSNR_of_const_phase`, `opsSNR_noDirect_le_cauchy_schwarz`:
  Pointwise SNR domination $\gamma_R \le \gamma_C$, coherent equality condition, and Cauchy–Schwarz
  upper bound.

## Source correspondence

- Section I, Footnote 1 (`RISCOMMLsubmitted.tex:65`): `hankelTransform`.
- Section II (`RISCOMMLsubmitted.tex:67-91`), Eqs. (1)–(3): `pathLossOmega`,
  `cosineLawSqDistance`, `receivedSignal`, `rpsSNR`, `opsSNR`.

## Formalization Notes

None in the definitions of Section II; note that in `RISCOMMLsubmitted.tex:85` the prose writes
$\phi_d = \theta_{g_n} - \theta_d$ as a typographical slip for the direct-link residual phase
$\theta_{h_d} - \theta_d$, which does not affect `rpsSNR` parameterized directly by $\phi_d$.
-/

namespace Papers.arxiv_2309_11893

open MeasureTheory Set Real

public section

/-! ### Hankel Transform of a Probability Density (Section I, Footnote 1) -/

/-- Zero-order Hankel transform $\Phi_X(\omega) = \int_0^\infty J_0(\omega x) f_X(x)\,\mathrm{d}x$
of a real-valued density function `f` on `(0, ∞)` (Section I, Footnote 1). -/
@[expose, nolint defsWithUnderscore]
noncomputable def hankelTransform (f : ℝ → ℝ) (ω : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), Real.besselJ 0 (ω * x) * f x

/-- Unfolding lemma for `hankelTransform`. -/
theorem hankelTransform_def (f : ℝ → ℝ) :
    hankelTransform f = fun ω ↦ ∫ x in Ioi (0 : ℝ), Real.besselJ 0 (ω * x) * f x :=
  rfl

/-- Evaluation lemma for `hankelTransform`. -/
@[simp]
theorem hankelTransform_apply (f : ℝ → ℝ) (ω : ℝ) :
    hankelTransform f ω = ∫ x in Ioi (0 : ℝ), Real.besselJ 0 (ω * x) * f x :=
  rfl

/-- At $\omega = 0$, the Hankel transform equals $\int_0^\infty f(x)\,\mathrm{d}x$
since $J_0(0) = 1$. -/
theorem hankelTransform_zero (f : ℝ → ℝ) :
    hankelTransform f 0 = ∫ x in Ioi (0 : ℝ), f x := by
  simp [hankelTransform_apply]

/-- Even symmetry $\Phi_f(-\omega) = \Phi_f(\omega)$ inherited from $J_0(-u) = J_0(u)$. -/
theorem hankelTransform_neg (f : ℝ → ℝ) (ω : ℝ) :
    hankelTransform f (-ω) = hankelTransform f ω := by
  simp only [hankelTransform_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  have h0 : Real.besselJ 0 (-ω * x) = Real.besselJ 0 (ω * x) := by
    rw [Real.besselJ_def, Real.besselJ_def]
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, neg_mul, neg_div, neg_sq,
      Complex.ofReal_zero, Complex.cpow_zero]
  rw [h0]

/-- Uniform bound $|\Phi_f(\omega)| \le 1$ for any integrable non-negative density `f` on `(0, ∞)`
with unit total mass $\int_0^\infty f(x)\,\mathrm{d}x = 1$. -/
theorem abs_hankelTransform_le_one {f : ℝ → ℝ} (hf_nonneg : ∀ x > 0, 0 ≤ f x)
    (hf_int : IntegrableOn f (Ioi 0)) (hf_mass : ∫ x in Ioi (0 : ℝ), f x = 1) (ω : ℝ) :
    |hankelTransform f ω| ≤ 1 := by
  rw [hankelTransform_apply]
  have h_bound : ∀ x ∈ Ioi (0 : ℝ), ‖Real.besselJ 0 (ω * x) * f x‖ ≤ f x := by
    intro x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nonneg x hx)]
    have hj0 : |Real.besselJ 0 (ω * x)| ≤ 1 := by
      simpa using Real.abs_besselJ_int_le_one 0 (ω * x)
    calc |Real.besselJ 0 (ω * x)| * f x
      _ ≤ 1 * f x := mul_le_mul_of_nonneg_right hj0 (hf_nonneg x hx)
      _ = f x := one_mul _
  have h_le := norm_integral_le_of_norm_le hf_int
    (ae_restrict_of_forall_mem measurableSet_Ioi h_bound)
  rw [Real.norm_eq_abs] at h_le
  exact h_le.trans_eq hf_mass

/-! ### Pathloss Spread and Triangle Geometry (Section II) -/

/-- Pathloss spread parameter $\Omega_\ell = \zeta r_\ell^{-\alpha}$ where
$\zeta = (\lambda / (4\pi))^2$ is the reference pathloss factor at $1\text{ m}$ (Section II). -/
@[expose, nolint defsWithUnderscore]
noncomputable def pathLossOmega (wavelength distance alpha : ℝ) : ℝ :=
  (wavelength / (4 * Real.pi)) ^ 2 * distance ^ (-alpha)

/-- Unfolding lemma for `pathLossOmega`. -/
theorem pathLossOmega_def (wavelength distance alpha : ℝ) :
    pathLossOmega wavelength distance alpha =
      (wavelength / (4 * Real.pi)) ^ 2 * distance ^ (-alpha) :=
  rfl

/-- Positivity of `pathLossOmega` for positive carrier wavelength and link distance. -/
theorem pathLossOmega_pos {wavelength distance : ℝ} (hw : 0 < wavelength) (hd : 0 < distance)
    (alpha : ℝ) : 0 < pathLossOmega wavelength distance alpha := by
  unfold pathLossOmega
  have hζ : 0 < (wavelength / (4 * Real.pi)) ^ 2 := by positivity
  exact mul_pos hζ (rpow_pos_of_pos hd (-alpha))

/-- Squared direct-link distance
$r_{h_d}^2 = r_{h_n}^2 + r_{g_n}^2 - 2 r_{h_n} r_{g_n} \cos(\psi_n)$
from the triangle cosine law (Section II). -/
@[expose, nolint defsWithUnderscore]
noncomputable def cosineLawSqDistance (rH rG psi : ℝ) : ℝ :=
  rH ^ 2 + rG ^ 2 - 2 * rH * rG * Real.cos psi

/-- Unfolding lemma for `cosineLawSqDistance`. -/
theorem cosineLawSqDistance_def (rH rG psi : ℝ) :
    cosineLawSqDistance rH rG psi = rH ^ 2 + rG ^ 2 - 2 * rH * rG * Real.cos psi :=
  rfl

/-- Lower triangle inequality $(r_h - r_g)^2 \le r_{h_d}^2$ when $r_h, r_g \ge 0$. -/
theorem sub_sq_le_cosineLawSqDistance {rH rG : ℝ} (hrH : 0 ≤ rH) (hrG : 0 ≤ rG) (psi : ℝ) :
    (rH - rG) ^ 2 ≤ cosineLawSqDistance rH rG psi := by
  unfold cosineLawSqDistance
  have hcos : Real.cos psi ≤ 1 := Real.cos_le_one psi
  have hprod : 0 ≤ 2 * rH * rG := by positivity
  nlinarith

/-- Nonnegativity of `cosineLawSqDistance` for nonnegative link distances $r_h, r_g \ge 0$. -/
theorem cosineLawSqDistance_nonneg {rH rG : ℝ} (hrH : 0 ≤ rH) (hrG : 0 ≤ rG) (psi : ℝ) :
    0 ≤ cosineLawSqDistance rH rG psi :=
  le_trans (sq_nonneg (rH - rG)) (sub_sq_le_cosineLawSqDistance hrH hrG psi)

/-- Upper triangle inequality $r_{h_d}^2 \le (r_h + r_g)^2$ when $r_h, r_g \ge 0$. -/
theorem cosineLawSqDistance_le_add_sq {rH rG : ℝ} (hrH : 0 ≤ rH) (hrG : 0 ≤ rG) (psi : ℝ) :
    cosineLawSqDistance rH rG psi ≤ (rH + rG) ^ 2 := by
  unfold cosineLawSqDistance
  have hcos : -1 ≤ Real.cos psi := Real.neg_one_le_cos psi
  have hprod : 0 ≤ 2 * rH * rG := by positivity
  nlinarith

/-! ### Baseband Signal and End-to-End SNR Models (Section II, Eqs. (1)–(3)) -/

/-- Baseband received signal $y = \sqrt{P} x \left(\sum_{n \in s} h_n g_n r_n + h_d\right) + v$
at the destination node $\mathcal{D}$ (Section II, Eq. (1)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def receivedSignal {ι : Type*} (s : Finset ι) (P : ℝ) (x : ℂ)
    (h g r : ι → ℂ) (hd v : ℂ) : ℂ :=
  (Real.sqrt P : ℂ) * x * ((∑ n ∈ s, h n * g n * r n) + hd) + v

/-- Unfolding lemma for `receivedSignal`. -/
theorem receivedSignal_def {ι : Type*} (s : Finset ι) (P : ℝ) (x : ℂ) (h g r : ι → ℂ)
    (hd v : ℂ) :
    receivedSignal s P x h g r hd v =
      (Real.sqrt P : ℂ) * x * ((∑ n ∈ s, h n * g n * r n) + hd) + v :=
  rfl

/-- Polar decomposition of the effective cascaded channel in Eq. (1): when
$h_n = |h_n| e^{\jmath \theta_{h_n}}$, $g_n = |g_n| e^{\jmath \theta_{g_n}}$,
$r_n = e^{-\jmath \theta_n}$, and $h_d = |h_d| e^{\jmath \phi_d}$, the effective channel
equals $\sum_{n \in s} |h_n||g_n| e^{\jmath(\theta_{h_n} + \theta_{g_n} - \theta_n)} +
|h_d| e^{\jmath \phi_d}$. -/
theorem effectiveChannel_polar {ι : Type*} (s : Finset ι)
    (absH absG θH θG θR : ι → ℝ) (absHd phiD : ℝ) :
    (∑ n ∈ s,
        ((absH n : ℂ) * Complex.exp (Complex.I * θH n)) *
        ((absG n : ℂ) * Complex.exp (Complex.I * θG n)) *
        Complex.exp (-(Complex.I * θR n))) +
      (absHd : ℂ) * Complex.exp (Complex.I * phiD) =
    (∑ n ∈ s,
        ((absH n * absG n : ℝ) : ℂ) *
        Complex.exp (Complex.I * (θH n + θG n - θR n))) +
      (absHd : ℂ) * Complex.exp (Complex.I * phiD) := by
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hexp :
      Complex.exp (Complex.I * θH n) * Complex.exp (Complex.I * θG n) *
        Complex.exp (-(Complex.I * θR n)) =
      Complex.exp (Complex.I * (θH n + θG n - θR n)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  calc
    (absH n : ℂ) * Complex.exp (Complex.I * θH n) *
        ((absG n : ℂ) * Complex.exp (Complex.I * θG n)) *
        Complex.exp (-(Complex.I * θR n))
      = ((absH n : ℂ) * (absG n : ℂ)) *
          (Complex.exp (Complex.I * θH n) * Complex.exp (Complex.I * θG n) *
            Complex.exp (-(Complex.I * θR n))) := by ring
    _ = ((absH n * absG n : ℝ) : ℂ) *
          Complex.exp (Complex.I * (θH n + θG n - θR n)) := by rw [hexp, Complex.ofReal_mul]

/-- End-to-end SNR
$\gamma_R = \rho \left| \sum_{n \in s} |h_n| |g_n| \exp(\jmath \phi_n) +
|h_d| \exp(\jmath \phi_d) \right|^2$
under Random Phase Shifting (RPS), where $\rho = P / \sigma_n^2$
(Section II, Eq. (2)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rpsSNR {ι : Type*} (s : Finset ι) (ρ : ℝ) (absH absG phi : ι → ℝ)
    (absHd phiD : ℝ) : ℝ :=
  ρ * ‖(∑ n ∈ s, ((absH n * absG n : ℝ) : ℂ) * Complex.exp (Complex.I * phi n)) +
    (absHd : ℂ) * Complex.exp (Complex.I * phiD)‖ ^ 2

/-- Unfolding lemma for `rpsSNR`. -/
theorem rpsSNR_def {ι : Type*} (s : Finset ι) (ρ : ℝ) (absH absG phi : ι → ℝ)
    (absHd phiD : ℝ) :
    rpsSNR s ρ absH absG phi absHd phiD =
      ρ * ‖(∑ n ∈ s, ((absH n * absG n : ℝ) : ℂ) * Complex.exp (Complex.I * phi n)) +
        (absHd : ℂ) * Complex.exp (Complex.I * phiD)‖ ^ 2 :=
  rfl

/-- End-to-end SNR $\gamma_C = \rho \left( \sum_{n \in s} |h_n| |g_n| + |h_d| \right)^2$ under
Optimal Phase Shifting (OPS) with perfect CSI phase alignment (Section II, Eq. (3)). -/
@[expose, nolint defsWithUnderscore]
def opsSNR {ι : Type*} (s : Finset ι) (ρ : ℝ) (absH absG : ι → ℝ) (absHd : ℝ) : ℝ :=
  ρ * ((∑ n ∈ s, absH n * absG n) + absHd) ^ 2

/-- Unfolding lemma for `opsSNR`. -/
theorem opsSNR_def {ι : Type*} (s : Finset ι) (ρ : ℝ) (absH absG : ι → ℝ) (absHd : ℝ) :
    opsSNR s ρ absH absG absHd = ρ * ((∑ n ∈ s, absH n * absG n) + absHd) ^ 2 :=
  rfl

/-- Nonnegativity of `rpsSNR` when $\rho \ge 0$. -/
theorem rpsSNR_nonneg {ι : Type*} (s : Finset ι) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (absH absG phi : ι → ℝ) (absHd phiD : ℝ) :
    0 ≤ rpsSNR s ρ absH absG phi absHd phiD := by
  unfold rpsSNR
  positivity

/-- Nonnegativity of `opsSNR` when $\rho \ge 0$. -/
theorem opsSNR_nonneg {ι : Type*} (s : Finset ι) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (absH absG : ι → ℝ) (absHd : ℝ) :
    0 ≤ opsSNR s ρ absH absG absHd := by
  unfold opsSNR
  positivity

private lemma norm_ofReal_mul_exp_I_mul (a θ : ℝ) :
    ‖(a : ℂ) * Complex.exp (Complex.I * θ)‖ = |a| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hθ : Complex.I * (θ : ℂ) = ((θ : ℂ) * Complex.I) := mul_comm _ _
  rw [hθ, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Pointwise SNR domination $\gamma_R \le \gamma_C$: for every realization of nonnegative channel
envelopes $|h_n|, |g_n|, |h_d| \ge 0$ and arbitrary phases $\phi_n, \phi_d \in \mathbb{R}$,
the RPS end-to-end SNR never exceeds the OPS end-to-end SNR (Section II, Eqs. (2)–(3)). -/
theorem rpsSNR_le_opsSNR {ι : Type*} (s : Finset ι) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {absH absG : ι → ℝ} (hH : ∀ n ∈ s, 0 ≤ absH n) (hG : ∀ n ∈ s, 0 ≤ absG n)
    (phi : ι → ℝ) {absHd : ℝ} (hHd : 0 ≤ absHd) (phiD : ℝ) :
    rpsSNR s ρ absH absG phi absHd phiD ≤ opsSNR s ρ absH absG absHd := by
  unfold rpsSNR opsSNR
  refine mul_le_mul_of_nonneg_left ?_ hρ
  have h_tri :
      ‖(∑ n ∈ s, ((absH n * absG n : ℝ) : ℂ) * Complex.exp (Complex.I * phi n)) +
          (absHd : ℂ) * Complex.exp (Complex.I * phiD)‖ ≤
        (∑ n ∈ s, absH n * absG n) + absHd := by
    calc
      ‖(∑ n ∈ s, ((absH n * absG n : ℝ) : ℂ) * Complex.exp (Complex.I * phi n)) +
          (absHd : ℂ) * Complex.exp (Complex.I * phiD)‖
        ≤ ‖∑ n ∈ s, ((absH n * absG n : ℝ) : ℂ) * Complex.exp (Complex.I * phi n)‖ +
            ‖(absHd : ℂ) * Complex.exp (Complex.I * phiD)‖ := norm_add_le _ _
      _ ≤ (∑ n ∈ s, ‖((absH n * absG n : ℝ) : ℂ) * Complex.exp (Complex.I * phi n)‖) +
            ‖(absHd : ℂ) * Complex.exp (Complex.I * phiD)‖ := by
          gcongr
          exact norm_sum_le s _
      _ = (∑ n ∈ s, |absH n * absG n|) + |absHd| := by
          simp only [norm_ofReal_mul_exp_I_mul]
      _ = (∑ n ∈ s, absH n * absG n) + absHd := by
          rw [abs_of_nonneg hHd]
          congr 1
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          exact abs_of_nonneg (mul_nonneg (hH n hn) (hG n hn))
  have h_nonneg :
      0 ≤ ‖(∑ n ∈ s, ((absH n * absG n : ℝ) : ℂ) * Complex.exp (Complex.I * phi n)) +
        (absHd : ℂ) * Complex.exp (Complex.I * phiD)‖ := norm_nonneg _
  exact sq_le_sq' (by linarith) h_tri

/-- Coherent phase alignment achieves the upper bound $\gamma_R = \gamma_C$ whenever all phase
shifts equal a common phase $\phi_n = \phi_d$ (Section II, Eqs. (2)–(3)). -/
theorem rpsSNR_eq_opsSNR_of_const_phase {ι : Type*} (s : Finset ι) (ρ : ℝ)
    {absH absG : ι → ℝ} (hH : ∀ n ∈ s, 0 ≤ absH n) (hG : ∀ n ∈ s, 0 ≤ absG n)
    {absHd : ℝ} (hHd : 0 ≤ absHd) (phiD : ℝ) :
    rpsSNR s ρ absH absG (fun _ ↦ phiD) absHd phiD = opsSNR s ρ absH absG absHd := by
  unfold rpsSNR opsSNR
  congr 1
  have h_factor :
      (∑ n ∈ s, ((absH n * absG n : ℝ) : ℂ) * Complex.exp (Complex.I * phiD)) +
        (absHd : ℂ) * Complex.exp (Complex.I * phiD) =
      (((∑ n ∈ s, absH n * absG n) + absHd : ℝ) : ℂ) * Complex.exp (Complex.I * phiD) := by
    rw [← Finset.sum_mul, ← add_mul]
    push_cast
    rfl
  rw [h_factor, norm_ofReal_mul_exp_I_mul, abs_of_nonneg]
  exact add_nonneg (Finset.sum_nonneg fun n hn ↦ mul_nonneg (hH n hn) (hG n hn)) hHd

/-- Cauchy–Schwarz quadratic upper bound $\gamma_C \le \rho \cdot |s| \cdot \sum_{n \in s}
|h_n|^2 |g_n|^2$ in the absence of a direct link ($|h_d| = 0$). -/
theorem opsSNR_noDirect_le_cauchy_schwarz {ι : Type*} (s : Finset ι) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (absH absG : ι → ℝ) :
    opsSNR s ρ absH absG 0 ≤ ρ * (s.card : ℝ) * ∑ n ∈ s, (absH n * absG n) ^ 2 := by
  unfold opsSNR
  rw [add_zero, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hρ
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun n ↦ absH n * absG n)
  simpa using hcs

/-! ### Intended-Domain Non-Vacuity Witness (Section V Parameters) -/

/-- Concrete intended-domain witness with $N = 4$ RIS elements, $r_h = r_g = 20\text{ m}$,
pathloss exponent $\alpha = 2.5$, and distinct non-degenerate phases showing
$0 < \gamma_R < \gamma_C$. -/
theorem intendedDomain_systemModel_witness :
    let s : Finset (Fin 4) := Finset.univ
    let Ω := pathLossOmega (3e8 / 2.45e9) 20 2.5
    let absH : Fin 4 → ℝ := fun _ ↦ Real.sqrt Ω
    let absG : Fin 4 → ℝ := fun _ ↦ Real.sqrt Ω
    let phi : Fin 4 → ℝ := fun i ↦ if i.val % 2 = 0 then 0 else Real.pi / 2
    0 < Ω ∧
      0 < rpsSNR s 100 absH absG phi 0 0 ∧
      rpsSNR s 100 absH absG phi 0 0 < opsSNR s 100 absH absG 0 := by
  dsimp only
  have hΩ : 0 < pathLossOmega (3e8 / 2.45e9) 20 2.5 :=
    pathLossOmega_pos (by norm_num) (by norm_num) 2.5
  set Ω := pathLossOmega (3e8 / 2.45e9) 20 2.5
  have hsq : Real.sqrt Ω * Real.sqrt Ω = Ω := Real.mul_self_sqrt hΩ.le
  have hrps :
      rpsSNR (Finset.univ : Finset (Fin 4)) 100 (fun _ ↦ Real.sqrt Ω) (fun _ ↦ Real.sqrt Ω)
        (fun i ↦ if i.val % 2 = 0 then 0 else Real.pi / 2) 0 0 = 800 * Ω ^ 2 := by
    unfold rpsSNR
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    rw [← Complex.ofReal_mul, hsq]
    have hpi2 : Complex.I * ((Real.pi : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hpi2, Complex.exp_ofReal_mul_I]
    simp only [Real.cos_pi_div_two, Complex.ofReal_zero, Real.sin_pi_div_two, Complex.ofReal_one,
      zero_add, one_mul]
    have hsum :
        (Ω : ℂ) + (Ω : ℂ) * Complex.I + (Ω : ℂ) + (Ω : ℂ) * Complex.I =
          (2 * Ω : ℝ) + (2 * Ω : ℝ) * Complex.I := by
      push_cast; ring
    rw [hsum, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    ring
  have hops :
      opsSNR (Finset.univ : Finset (Fin 4)) 100 (fun _ ↦ Real.sqrt Ω) (fun _ ↦ Real.sqrt Ω) 0 =
        1600 * Ω ^ 2 := by
    unfold opsSNR
    rw [Fin.sum_univ_four]
    simp only [hsq, add_zero]
    ring
  refine ⟨hΩ, ?_, ?_⟩
  · rw [hrps]; positivity
  · rw [hrps, hops]; nlinarith [sq_pos_of_pos hΩ]

end

end Papers.arxiv_2309_11893
