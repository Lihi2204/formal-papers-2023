module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan V. Fyodorov, "On the density of complex
   eigenvalues of Wigner reaction matrix in a disordered or chaotic system with absorption",
   arXiv:2308.05682 (v1), https://arxiv.org/abs/2308.05682. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05682.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind

/-!
# Quasi-One-Dimensional Remark 3 Scales and Appendix B Bessel Identities

Formalization of Remark 3 and Appendix B of Yan V. Fyodorov (`arXiv:2308.05682v1`):
the quasi-1D level spacing $\Delta_\xi = (4\pi^2 D\nu^2)^{-1} = D / \xi^2$, reflection modulus
bounds $0 \le r < 1$, modified Bessel derivative and integral identities, Gradshteyn–Ryzhik
identities `5.54` and `8.846.14`, and large-$\kappa$ exponential decay bounds.

## Main declarations

- `quasiOneDim_levelSpacing_eq`: quasi-1D level spacing identity
  $\Delta_\xi = (4\pi^2 D \nu^2)^{-1} = D / \xi^2$ for $\xi = 2\pi \nu D$.
- `reflectionModulus_nonneg_and_lt_one`: bounds $0 \le r < 1$ and
  $0 < r \leftrightarrow 1 < x$ for $r = (x - 1)/(x + 1)$ on $x \ge 1$.
- `deriv_rpow_mul_besselK_one`, `deriv_rpow_mul_besselK_two`: Gradshteyn–Ryzhik `8.846.14`
  identities for $z K_1(z)$ and $z^2 K_2(z)$.
- `deriv_opfQuasiOneDim_kappa`: $\kappa$-derivative of $\mathcal{F}^{(1d)}(\lambda, x)$
  (Eq. `\ref{difident1}`).
- `integral_besselI_zero_sqrt`: $\int_{-1}^1 I_0(\kappa\sqrt{(\lambda + 1)/2})\,d\lambda
  = \frac{4}{\kappa} I_1(\kappa)$ (Eq. `\ref{deri2}`).
- `legendreDiffOp_besselK_zero`: Legendre operator action on $K_0(\kappa\sqrt{(x + 1)/2})$
  (Eq. `\ref{deri3}`).
- `gradshteyn_ryzhik_5_54`: Gradshteyn–Ryzhik `5.54` identity (Eq. `\ref{GRident}`).

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Remark 3 (Eqs. `\ref{zeromode}`, `\ref{pq_def}`, `\ref{kappa-def}`, `\ref{singlechan1d}`) and
  Appendix B (Eqs. `\ref{difident1}`, `\ref{deri1}`, `\ref{deri2}`, `\ref{deri3}`,
  `\ref{GRident}`).

## Formalization notes

- None.
-/

namespace Papers.arxiv_2308_05682

public section

/-! ### Quasi-1D Energy Scale and Reflection Coefficient Modulus (Remark 3) -/

/-- Remark 3 (Eq. `\ref{kappa-def}`): for diffusion constant $D > 0$, mean level density $\nu > 0$,
and localization length $\xi = 2\pi\nu D$, the localization-length level spacing satisfies
$\Delta_\xi = (4\pi^2 D \nu^2)^{-1} = D / \xi^2$. -/
theorem quasiOneDim_levelSpacing_eq {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) :
    let ξ := 2 * Real.pi * ν * D
    (4 * Real.pi ^ 2 * D * ν ^ 2)⁻¹ = D / ξ ^ 2 := by
  dsimp only; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hD.ne', hν.ne', hpi]; ring

/-- Remark 3 (Eq. `\ref{singlechan1d}`): for $x \ge 1$, the reflection coefficient modulus
$r = (x - 1)/(x + 1)$ satisfies $0 \le r < 1$, with $0 < r$ if and only if $1 < x$. -/
theorem reflectionModulus_nonneg_and_lt_one {x : ℝ} (hx : 1 ≤ x) :
    (0 ≤ reflectionModulus x ∧ reflectionModulus x < 1) ∧
      (0 < reflectionModulus x ↔ 1 < x) := by
  rw [reflectionModulus_def]; have hx1 : 0 < x + 1 := by linarith
  refine ⟨⟨div_nonneg (by linarith) hx1.le, (div_lt_one hx1).mpr (by linarith)⟩, ?_⟩
  rw [div_pos_iff_of_pos_right hx1]; constructor <;> intro h <;> linarith

/-! ### Modified Bessel Derivative Helpers -/

/-- Derivative of $I_0$ at $z \in \mathbb{R}$: $\frac{d}{dz} I_0(z) = I_1(z)$. -/
lemma hasDerivAt_besselI_zero (z : ℝ) :
    HasDerivAt (Real.besselI 0) (Real.besselI 1 z) z := by
  have h := Real.hasDerivAt_besselI_int 0 z
  simp only [Int.cast_zero, zero_sub, zero_add] at h
  have hneg : Real.besselI (-1 : ℝ) z = Real.besselI 1 z := by simpa using Real.besselI_neg_int 1 z
  rw [hneg] at h; convert h using 1; ring

/-- Derivative of $t I_1(t)$: $\frac{d}{dt}(t I_1(t)) = t I_0(t)$. -/
lemma hasDerivAt_mul_besselI_one (z : ℝ) :
    HasDerivAt (fun t ↦ t * Real.besselI 1 t) (z * Real.besselI 0 z) z := by
  have hI := Real.hasDerivAt_besselI_int 1 z
  simp only [Int.cast_one, sub_self, one_add_one_eq_two] at hI
  have hrec := Real.two_mul_self_mul_besselI 1 z; norm_num at hrec
  have hmul := (hasDerivAt_id z).mul hI; simp only [id_eq, one_mul] at hmul
  exact hmul.congr_deriv (by linear_combination (1 / 2 : ℝ) * hrec)

private lemma hasDerivAt_mul_besselI_two (z : ℝ) :
    HasDerivAt (fun t ↦ t * Real.besselI 2 t) (z * Real.besselI 1 z - Real.besselI 2 z) z := by
  have hI := Real.hasDerivAt_besselI_int 2 z; norm_num at hI
  have hrec := Real.two_mul_self_mul_besselI 2 z; norm_num at hrec
  have hmul := (hasDerivAt_id z).mul hI; simp only [id_eq, one_mul] at hmul
  exact hmul.congr_deriv (by linear_combination (1 / 2 : ℝ) * hrec)

/-- Derivative of $K_0$ on $(0, \infty)$: $\frac{d}{dz} K_0(z) = -K_1(z)$. -/
lemma hasDerivAt_besselK_zero {z : ℝ} (hz : 0 < z) :
    HasDerivAt (Real.besselK 0) (-Real.besselK 1 z) z := by
  have h := Real.hasDerivAt_besselK 0 hz; simp only [zero_sub, zero_add] at h
  rw [Real.besselK_neg_left 1 z] at h; convert h using 1; ring

/-- Derivative of $K_1$ on $(0, \infty)$: $\frac{d}{dz} K_1(z) = \frac{1}{z} K_1(z) - K_2(z)$. -/
lemma hasDerivAt_besselK_one {z : ℝ} (hz : 0 < z) :
    HasDerivAt (Real.besselK 1) ((1 / z) * Real.besselK 1 z - Real.besselK 2 z) z := by
  have h := Real.hasDerivAt_besselK 1 hz; simp only [sub_self, one_add_one_eq_two] at h
  have hrec := Real.besselK_add_one_sub_besselK_sub_one 1 hz
  simp only [one_add_one_eq_two, sub_self] at hrec
  have h1 := congrArg (fun u ↦ (1 / 2 : ℝ) * u) hrec; field_simp [hz.ne'] at h1
  convert h using 1; field_simp [hz.ne']; linarith

/-- Derivative of $t K_1(t)$ on $(0, \infty)$: $\frac{d}{dt}(t K_1(t)) = -t K_0(t)$. -/
lemma hasDerivAt_mul_besselK_one {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t ↦ t * Real.besselK 1 t) (-z * Real.besselK 0 z) z := by
  have hmul := (hasDerivAt_id z).mul (Real.hasDerivAt_besselK 1 hz)
  simp only [id_eq, one_mul, sub_self, one_add_one_eq_two] at hmul
  have hrec := Real.besselK_add_one_sub_besselK_sub_one 1 hz
  simp only [one_add_one_eq_two, sub_self] at hrec
  have h1 := congrArg (fun u ↦ (1 / 2 : ℝ) * z * u) hrec; field_simp [hz.ne'] at h1
  exact hmul.congr_deriv (by linear_combination -(1 / 2 : ℝ) * h1)

private lemma hasDerivAt_mul_besselK_two {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t ↦ t * Real.besselK 2 t) (-z * Real.besselK 1 z - Real.besselK 2 z) z := by
  have hmul := (hasDerivAt_id z).mul (Real.hasDerivAt_besselK 2 hz); norm_num at hmul
  have hrec := Real.besselK_add_one_sub_besselK_sub_one 2 hz; norm_num at hrec
  have h1 := congrArg (fun u ↦ (1 / 2 : ℝ) * z * u) hrec; field_simp [hz.ne'] at h1
  exact hmul.congr_deriv (by linear_combination -(1 / 2 : ℝ) * h1)

/-- Derivative of $t^2 K_2(t)$ on $(0, \infty)$: $\frac{d}{dt}(t^2 K_2(t)) = -t^2 K_1(t)$. -/
lemma hasDerivAt_sq_mul_besselK_two {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t ↦ t ^ 2 * Real.besselK 2 t) (-z ^ 2 * Real.besselK 1 z) z := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z := by
    convert hasDerivAt_pow 2 z using 1; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hmul := hpow.mul (Real.hasDerivAt_besselK 2 hz); norm_num at hmul
  have hrec := Real.besselK_add_one_sub_besselK_sub_one 2 hz; norm_num at hrec
  have h1 := congrArg (fun u ↦ (1 / 2 : ℝ) * z ^ 2 * u) hrec; field_simp [hz.ne'] at h1
  convert hmul using 1; linear_combination (1 / 2 : ℝ) * z * h1

/-- Positivity of `quasiOneDimParam κ t = κ * sqrt((t + 1) / 2)` for $\kappa > 0$ and $t > -1$. -/
lemma quasiOneDimParam_pos {κ t : ℝ} (hκ : 0 < κ) (ht : -1 < t) :
    0 < quasiOneDimParam κ t := by
  rw [quasiOneDimParam_def]; exact mul_pos hκ (Real.sqrt_pos.mpr (by linarith))

/-- Derivative of $\sqrt{(x + 1) / 2}$ for $x > -1$. -/
lemma hasDerivAt_sqrt_half_add_one {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun u : ℝ ↦ Real.sqrt ((u + 1) / 2)) (1 / (4 * Real.sqrt ((x + 1) / 2))) x := by
  have hpos : 0 < (x + 1) / 2 := by linarith
  have h1 : HasDerivAt (fun u : ℝ ↦ (u + 1) / 2) (1 / 2) x := by
    simpa using ((hasDerivAt_id x).add_const (1 : ℝ)).div_const (2 : ℝ)
  exact ((Real.hasDerivAt_sqrt hpos.ne').comp x h1).congr_deriv (by ring)

/-- Derivative of `quasiOneDimParam κ` at $x > -1$. -/
lemma hasDerivAt_quasiOneDimParam_x (κ : ℝ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun u ↦ quasiOneDimParam κ u) (κ / (4 * Real.sqrt ((x + 1) / 2))) x := by
  rw [show (fun u : ℝ ↦ quasiOneDimParam κ u) = fun u : ℝ ↦ κ * Real.sqrt ((u + 1) / 2) from
    funext fun u ↦ quasiOneDimParam_def κ u]
  convert (hasDerivAt_sqrt_half_add_one hx).const_mul κ using 1; ring

/-! ### Appendix B: Bessel Derivative and Integral Identities -/

/-- Gradshteyn–Ryzhik `8.846.14` ($p = 1$, Appendix B): for $z > 0$,
$\frac{d}{dz}(z K_1(z)) = -z K_0(z)$. -/
theorem deriv_rpow_mul_besselK_one {z : ℝ} (hz : 0 < z) :
    deriv (fun t ↦ t * Real.besselK 1 t) z = -z * Real.besselK 0 z :=
  (hasDerivAt_mul_besselK_one hz).deriv

/-- Gradshteyn–Ryzhik `8.846.14` ($p = 2$, Appendix B): for $z > 0$,
$\frac{d}{dz}(z^2 K_2(z)) = -z^2 K_1(z)$. -/
theorem deriv_rpow_mul_besselK_two {z : ℝ} (hz : 0 < z) :
    deriv (fun t ↦ t ^ 2 * Real.besselK 2 t) z = -z ^ 2 * Real.besselK 1 z :=
  (hasDerivAt_sq_mul_besselK_two hz).deriv

/-- Appendix B (Eq. `\ref{difident1}`): for $\kappa > 0$, $\lambda > -1$, and $x > 1$,
$\frac{\partial}{\partial \kappa}\mathcal{F}^{(1d)}(\lambda, x)
= -\frac{\kappa}{2}(x - \lambda) K_0\!\left(\kappa\sqrt{\frac{x + 1}{2}}\right)
I_0\!\left(\kappa\sqrt{\frac{\lambda + 1}{2}}\right)$. -/
theorem deriv_opfQuasiOneDim_kappa {κ lam x : ℝ} (hκ : 0 < κ) (hlam : -1 < lam) (hx : 1 < x) :
    deriv (fun κ' ↦ opfQuasiOneDim κ' lam x) κ =
      -(κ / 2) * (x - lam) * Real.besselK 0 (quasiOneDimParam κ x) *
        Real.besselI 0 (quasiOneDimParam κ lam) := by
  set sx : ℝ := Real.sqrt ((x + 1) / 2)
  set slam : ℝ := Real.sqrt ((lam + 1) / 2)
  have hsx_sq : sx ^ 2 = (x + 1) / 2 := Real.sq_sqrt (by linarith)
  have hslam_sq : slam ^ 2 = (lam + 1) / 2 := Real.sq_sqrt (by linarith)
  have ha_pos : 0 < κ * sx := mul_pos hκ (Real.sqrt_pos.mpr (by linarith))
  have hda : HasDerivAt (fun κ' : ℝ ↦ κ' * sx) sx κ := by simpa using (hasDerivAt_id κ).mul_const sx
  have hdb : HasDerivAt (fun κ' : ℝ ↦ κ' * slam) slam κ := by
    simpa using (hasDerivAt_id κ).mul_const slam
  have hK0 := by simpa [Function.comp_def] using (hasDerivAt_besselK_zero ha_pos).comp κ hda
  have hbI1 := by simpa [Function.comp_def] using (hasDerivAt_mul_besselI_one (κ * slam)).comp κ hdb
  have haK1 := by simpa [Function.comp_def] using (hasDerivAt_mul_besselK_one ha_pos).comp κ hda
  have hI0 := by simpa [Function.comp_def] using (hasDerivAt_besselI_zero (κ * slam)).comp κ hdb
  have hfun : (fun κ' ↦ opfQuasiOneDim κ' lam x) =
      ((fun κ' : ℝ ↦ Real.besselK 0 (κ' * sx)) *
          fun κ' : ℝ ↦ κ' * slam * Real.besselI 1 (κ' * slam)) +
        ((fun κ' : ℝ ↦ κ' * sx * Real.besselK 1 (κ' * sx)) *
          fun κ' : ℝ ↦ Real.besselI 0 (κ' * slam)) := by
    ext κ'
    simp only [Pi.add_apply, Pi.mul_apply, opfQuasiOneDim_def, quasiOneDimParam_def, sx, slam]
    ring
  rw [hfun, quasiOneDimParam_def, quasiOneDimParam_def]
  convert ((hK0.mul hbI1).add (haK1.mul hI0)).deriv using 1
  have hdiff : sx ^ 2 - slam ^ 2 = (x - lam) / 2 := by linarith
  calc -(κ / 2) * (x - lam) * Real.besselK 0 (κ * sx) * Real.besselI 0 (κ * slam)
      = -κ * (sx ^ 2 - slam ^ 2) * Real.besselK 0 (κ * sx) * Real.besselI 0 (κ * slam) := by
          rw [hdiff]; ring
    _ = _ := by ring

/-- Appendix B (Eqs. `\ref{deri1}` to `\ref{deri2}`): for $\kappa > 0$,
$\int_{-1}^1 I_0\!\left(\kappa\sqrt{\frac{\lambda + 1}{2}}\right)\,d\lambda
= \frac{4}{\kappa} I_1(\kappa)$. -/
theorem integral_besselI_zero_sqrt {κ : ℝ} (hκ : 0 < κ) :
    ∫ lam in (-1 : ℝ)..1, Real.besselI 0 (quasiOneDimParam κ lam) =
      (4 / κ) * Real.besselI 1 κ := by
  let F : ℝ → ℝ := fun lam ↦
    (4 / κ ^ 2) * (quasiOneDimParam κ lam * Real.besselI 1 (quasiOneDimParam κ lam))
  have hI0_cont : Continuous (Real.besselI 0) := by exact_mod_cast Real.continuous_besselI_natCast 0
  have hI1_cont : Continuous (Real.besselI 1) := by exact_mod_cast Real.continuous_besselI_natCast 1
  have hF_cont : Continuous F := by
    have hq : Continuous (fun lam : ℝ ↦ quasiOneDimParam κ lam) := by
      rw [show (fun lam : ℝ ↦ quasiOneDimParam κ lam) = fun lam ↦ κ * Real.sqrt ((lam + 1) / 2) from
        funext fun lam ↦ quasiOneDimParam_def κ lam]
      fun_prop
    exact continuous_const.mul (hq.mul (hI1_cont.comp hq))
  have hderiv : ∀ lam ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt F (Real.besselI 0 (quasiOneDimParam κ lam)) lam := by
    intro lam hlam
    set s : ℝ := Real.sqrt ((lam + 1) / 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith [hlam.1])
    convert ((hasDerivAt_mul_besselI_one (quasiOneDimParam κ lam)).comp lam
      (hasDerivAt_quasiOneDimParam_x κ hlam.1)).const_mul (4 / κ ^ 2) using 1
    · ext t; simp [F]
    · rw [quasiOneDimParam_def]
      change Real.besselI 0 (κ * s) =
        (4 / κ ^ 2) * ((κ * s * Real.besselI 0 (κ * s)) * (κ / (4 * s)))
      field_simp [hκ.ne', hs_pos.ne']
  have hint : IntervalIntegrable (fun lam : ℝ ↦ Real.besselI 0 (quasiOneDimParam κ lam))
      MeasureTheory.volume (-1) 1 := by
    refine Continuous.intervalIntegrable ?_ (-1) 1
    rw [show (fun lam : ℝ ↦ Real.besselI 0 (quasiOneDimParam κ lam)) =
      fun lam ↦ Real.besselI 0 (κ * Real.sqrt ((lam + 1) / 2)) from
      funext fun lam ↦ by rw [quasiOneDimParam_def]]
    exact hI0_cont.comp (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (-1 : ℝ) < 1)
    hderiv hint (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)]
  have hF1 : F 1 = (4 / κ) * Real.besselI 1 κ := by
    dsimp [F]; rw [quasiOneDimParam_def]
    have hsq : Real.sqrt (((1 : ℝ) + 1) / 2) = 1 := by norm_num
    rw [hsq, mul_one]; field_simp [hκ.ne']
  have hFm1 : F (-1) = 0 := by
    dsimp [F]; rw [quasiOneDimParam_def]
    have hsq : Real.sqrt (((-1 : ℝ) + 1) / 2) = 0 := by norm_num
    rw [hsq, mul_zero, zero_mul, mul_zero]
  rw [hF1, hFm1, sub_zero]

/-- Appendix B (Eqs. `\ref{deri2}` to `\ref{deri3}`): for $\kappa > 0$ and $x > 1$,
$\mathcal{L}_x\!\left[K_0\!\left(\kappa\sqrt{\frac{x + 1}{2}}\right)\right]
= \frac{\partial}{\partial x}\!\left[\sqrt{\frac{x + 1}{2}}\,\frac{1 - x}{2}\,\kappa\,
K_1\!\left(\kappa\sqrt{\frac{x + 1}{2}}\right)\right]$. -/
theorem legendreDiffOp_besselK_zero {κ x : ℝ} (hκ : 0 < κ) (hx : 1 < x) :
    legendreDiffOp (fun x' ↦ Real.besselK 0 (quasiOneDimParam κ x')) x =
      deriv (fun x' ↦ Real.sqrt ((x' + 1) / 2) * ((1 - x') / 2) * κ *
        Real.besselK 1 (quasiOneDimParam κ x')) x := by
  rw [legendreDiffOp_def]
  have hev : (fun t : ℝ ↦ (t ^ 2 - 1) * deriv (fun x' ↦ Real.besselK 0 (quasiOneDimParam κ x')) t)
      =ᶠ[nhds x] fun t : ℝ ↦ Real.sqrt ((t + 1) / 2) * ((1 - t) / 2) * κ *
        Real.besselK 1 (quasiOneDimParam κ t) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    set s : ℝ := Real.sqrt ((t + 1) / 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = (t + 1) / 2 := Real.sq_sqrt (by linarith)
    have hK : HasDerivAt (fun u : ℝ ↦ Real.besselK 0 (quasiOneDimParam κ u))
        (-Real.besselK 1 (quasiOneDimParam κ t) * (κ / (4 * s))) t :=
      (hasDerivAt_besselK_zero (quasiOneDimParam_pos hκ (by linarith))).comp t
        (hasDerivAt_quasiOneDimParam_x κ (by linarith))
    rw [hK.deriv]
    change (t ^ 2 - 1) * (-Real.besselK 1 (quasiOneDimParam κ t) * (κ / (4 * s))) =
      s * ((1 - t) / 2) * κ * Real.besselK 1 (quasiOneDimParam κ t)
    field_simp [hs_pos.ne']; rw [hs_sq]; ring
  exact hev.deriv_eq

/-- Gradshteyn–Ryzhik `5.54` (Appendix B, Eq. `\ref{GRident}`): for $\kappa > 0$ and $x > 1$,
$\frac{1 - x}{2}\kappa I_1(\kappa) K_1\!\left(\kappa\sqrt{\frac{x + 1}{2}}\right)
= \frac{\partial}{\partial\kappa}\!\left[\kappa I_2(\kappa)
K_1\!\left(\kappa\sqrt{\frac{x + 1}{2}}\right)
+ \sqrt{\frac{x + 1}{2}}\kappa I_1(\kappa)
K_2\!\left(\kappa\sqrt{\frac{x + 1}{2}}\right)\right]$. -/
theorem gradshteyn_ryzhik_5_54 {κ x : ℝ} (hκ : 0 < κ) (hx : 1 < x) :
    ((1 - x) / 2) * κ * Real.besselI 1 κ * Real.besselK 1 (quasiOneDimParam κ x) =
      deriv (fun κ' ↦ κ' * Real.besselI 2 κ' * Real.besselK 1 (quasiOneDimParam κ' x) +
        Real.sqrt ((x + 1) / 2) * κ' * Real.besselI 1 κ' *
          Real.besselK 2 (quasiOneDimParam κ' x)) κ := by
  set s : ℝ := Real.sqrt ((x + 1) / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = (x + 1) / 2 := Real.sq_sqrt (by linarith)
  have ha_pos : 0 < κ * s := mul_pos hκ hs_pos
  have hda : HasDerivAt (fun κ' : ℝ ↦ κ' * s) s κ := by simpa using (hasDerivAt_id κ).mul_const s
  have hK1 : HasDerivAt (fun κ' : ℝ ↦ Real.besselK 1 (κ' * s))
      (((1 / (κ * s)) * Real.besselK 1 (κ * s) - Real.besselK 2 (κ * s)) * s) κ := by
    simpa [Function.comp_def] using (hasDerivAt_besselK_one ha_pos).comp κ hda
  have haK2 : HasDerivAt (fun κ' : ℝ ↦ κ' * s * Real.besselK 2 (κ' * s))
      ((-(κ * s) * Real.besselK 1 (κ * s) - Real.besselK 2 (κ * s)) * s) κ := by
    simpa [Function.comp_def] using (hasDerivAt_mul_besselK_two ha_pos).comp κ hda
  have hI1 : HasDerivAt (Real.besselI 1) (Real.besselI 2 κ + 1 / κ * Real.besselI 1 κ) κ := by
    convert Real.hasDerivAt_besselI 1 hκ.ne' using 1; norm_num
  have htot := ((hasDerivAt_mul_besselI_two κ).mul hK1).add (hI1.mul haK2)
  have hfun : (fun κ' ↦ κ' * Real.besselI 2 κ' * Real.besselK 1 (quasiOneDimParam κ' x) +
      Real.sqrt ((x + 1) / 2) * κ' * Real.besselI 1 κ' *
        Real.besselK 2 (quasiOneDimParam κ' x)) =
      ((fun t ↦ t * Real.besselI 2 t) * fun κ' ↦ Real.besselK 1 (κ' * s)) +
        (Real.besselI 1 * fun κ' ↦ κ' * s * Real.besselK 2 (κ' * s)) := by
    ext κ'; dsimp only [Pi.add_apply, Pi.mul_apply, s]; rw [quasiOneDimParam_def]; ring
  rw [hfun, htot.deriv, quasiOneDimParam_def]
  change ((1 - x) / 2) * κ * Real.besselI 1 κ * Real.besselK 1 (κ * s) =
    ((κ * Real.besselI 1 κ - Real.besselI 2 κ) * Real.besselK 1 (κ * s) +
      (κ * Real.besselI 2 κ) *
        (((1 / (κ * s)) * Real.besselK 1 (κ * s) - Real.besselK 2 (κ * s)) * s)) +
      ((Real.besselI 2 κ + 1 / κ * Real.besselI 1 κ) * (κ * s * Real.besselK 2 (κ * s)) +
        Real.besselI 1 κ *
          ((-(κ * s) * Real.besselK 1 (κ * s) - Real.besselK 2 (κ * s)) * s))
  have h1x : 1 - s ^ 2 = (1 - x) / 2 := by linarith
  rw [← h1x]; field_simp [hκ.ne', hs_pos.ne']; ring

/-! ### Asymptotic Bounds for Large $\kappa$ -/

/-- Nonnegativity and exponential upper bound $0 \le I_n(y) \le e^y$ for $n \in \mathbb{N}$ and
$y \ge 0$. -/
lemma besselI_natCast_nonneg_and_le_exp (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ Real.besselI n y ∧ Real.besselI n y ≤ Real.exp y := by
  have hsum := Real.hasSum_besselI_natCast n y
  refine ⟨hsum.nonneg fun j ↦ by positivity, ?_⟩
  refine le_of_tendsto' hsum.tendsto_sum_nat fun N ↦ ?_
  have hterm : ∀ j : ℕ,
      (y / 2) ^ (2 * j + n) / ((j.factorial : ℝ) * ((j + n).factorial : ℝ)) ≤
        y ^ (2 * j + n) / (((2 * j + n).factorial : ℕ) : ℝ) := by
    intro j
    have hch_nat :
        (2 * j + n).factorial = (2 * j + n).choose j * j.factorial * (j + n).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ 2 * j + n)
      rw [show 2 * j + n - j = j + n by omega] at h; exact h.symm
    have hch_le : ((2 * j + n).choose j : ℝ) ≤ (2 : ℝ) ^ (2 * j + n) := by
      exact_mod_cast (Nat.choose_le_two_pow (n := 2 * j + n) (k := j))
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hfac_eq : (((2 * j + n).factorial : ℕ) : ℝ) =
        ((2 * j + n).choose j : ℝ) * (j.factorial : ℝ) * ((j + n).factorial : ℝ) := by
      exact_mod_cast hch_nat
    rw [hfac_eq, mul_assoc ((2 * j + n).choose j : ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hch_le (by positivity))
      (pow_nonneg hy (2 * j + n))
  calc ∑ j ∈ Finset.range N,
        (y / 2) ^ (2 * j + n) / ((j.factorial : ℝ) * ((j + n).factorial : ℝ))
      ≤ ∑ j ∈ Finset.range N, y ^ (2 * j + n) / (((2 * j + n).factorial : ℕ) : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ ≤ ∑ i ∈ Finset.range (2 * N + n), y ^ i / (i.factorial : ℝ) := by
        rw [← Finset.sum_image (f := fun i : ℕ ↦ y ^ i / (i.factorial : ℝ))
          (g := fun j : ℕ ↦ 2 * j + n) (fun a _ b _ h ↦ by dsimp only at h; omega)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦ by positivity
        intro m hm; rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj ⊢; omega
    _ ≤ Real.exp y := Real.sum_le_exp_of_nonneg hy (2 * N + n)

/-- Exponential decay bound $0 \le K_0(z) \le \sqrt{\pi / 2}\,e^{-z}$ for $z \ge 1$. -/
lemma besselK_zero_le_exp_neg {z : ℝ} (hz : 1 ≤ z) :
    0 ≤ Real.besselK 0 z ∧ Real.besselK 0 z ≤ Real.sqrt (Real.pi / 2) * Real.exp (-z) := by
  have hz0 : 0 < z := by linarith
  have hmono : Real.besselK 0 z ≤ Real.besselK (1 / 2) z :=
    Real.besselK_mono_left hz0 le_rfl (by norm_num)
  refine ⟨(Real.besselK_pos 0 hz0).le, hmono.trans ?_⟩
  rw [Real.besselK_one_half hz0]
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two (by linarith)))
    (Real.exp_nonneg _)

/-- Exponential decay bound $0 \le K_1(z) \le 2\sqrt{\pi / 2}\,e^{-z}$ for $z \ge 1$. -/
lemma besselK_one_le_exp_neg {z : ℝ} (hz : 1 ≤ z) :
    0 ≤ Real.besselK 1 z ∧ Real.besselK 1 z ≤ 2 * Real.sqrt (Real.pi / 2) * Real.exp (-z) := by
  have hz0 : 0 < z := by linarith
  have hmono : Real.besselK 1 z ≤ Real.besselK (3 / 2) z :=
    Real.besselK_mono_left hz0 zero_le_one (by norm_num)
  refine ⟨(Real.besselK_pos 1 hz0).le, hmono.trans ?_⟩
  rw [Real.besselK_three_halves hz0]
  have h1 : Real.sqrt (Real.pi / (2 * z)) ≤ Real.sqrt (Real.pi / 2) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two (by linarith))
  have h2 : 1 + 1 / z ≤ 2 := by have : 1 / z ≤ 1 := (div_le_one hz0).mpr hz; linarith
  exact (mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)) h2
    (by positivity) (by positivity)).trans_eq (by ring)

/-- Exponential decay bound $0 \le K_2(z) \le 6\sqrt{\pi / 2}\,e^{-z}$ for $z \ge 1$. -/
lemma besselK_two_le_exp_neg {z : ℝ} (hz : 1 ≤ z) :
    0 ≤ Real.besselK 2 z ∧ Real.besselK 2 z ≤ 6 * Real.sqrt (Real.pi / 2) * Real.exp (-z) := by
  have hz0 : 0 < z := by linarith
  refine ⟨(Real.besselK_pos 2 hz0).le, ?_⟩
  have hrec := Real.besselK_add_one_sub_besselK_sub_one 1 hz0
  simp only [one_add_one_eq_two, sub_self] at hrec
  have hK0 := (besselK_zero_le_exp_neg hz).2
  have hK1 := (besselK_one_le_exp_neg hz).2
  have h1z : 2 * 1 / z ≤ 2 := by rw [div_le_iff₀ hz0]; linarith
  have hterm := mul_le_mul h1z hK1 (Real.besselK_pos 1 hz0).le zero_le_two
  have hsq : 0 ≤ Real.sqrt (Real.pi / 2) * Real.exp (-z) := by positivity
  linarith

/-- Decay of $\kappa^n e^{-\delta \kappa} \to 0$ as $\kappa \to \infty$ for $\delta > 0$. -/
lemma tendsto_pow_mul_exp_neg_mul_atTop (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun κ : ℝ ↦ κ ^ n * Real.exp (-δ * κ)) Filter.atTop (nhds 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (Filter.tendsto_id.const_mul_atTop hδ)
  have h2 : (fun κ : ℝ ↦ δ⁻¹ ^ n * ((δ * κ) ^ n * Real.exp (-(δ * κ)))) =
      fun κ : ℝ ↦ κ ^ n * Real.exp (-δ * κ) := by
    ext κ; rw [← mul_assoc, mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne',
      one_pow, one_mul, neg_mul]
  rw [← h2]; simpa using h1.const_mul (δ⁻¹ ^ n)

end

end Papers.arxiv_2308_05682
