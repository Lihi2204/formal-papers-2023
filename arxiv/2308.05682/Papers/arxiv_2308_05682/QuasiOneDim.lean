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
import Papers.arxiv_2308_05682.QuasiOneDimBessel
import Papers.arxiv_2308_05682.SigmaModel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Single-Channel Quasi-One-Dimensional Eigenvalue Density

Exact evaluation of the single-channel ($M = 1$) Wigner reaction matrix complex eigenvalue density
$\rho_{1d, M=1}(u, v)$ for a disordered quasi-one-dimensional wire with absorption, together with
differentiation under the integral sign, $\kappa \to \infty$ asymptotics, positivity
$\rho_{1d, M=1}(u, v) > 0$, and a joint witness.

## Main declarations

- `deriv_connectedDensity_quasiOneDim_sub_eq_zero`,
  `tendsto_connectedDensity_quasiOneDim_sub_atTop`, `connectedDensity_quasiOneDimOneChannel`:
  equality of $\rho^{(con)}_{1d, M=1}(u, v)$ and $\rho_{1d, M=1}(u, v)$ (Eq. `\ref{singlechan1d}`).
- `densityQuasiOneDimOneChannel_pos`: strict positivity $\rho_{1d, M=1}(u, v) > 0$ for
  $\kappa, \gamma, v > 0$.
- `quasiOneDimOneChannel_witness`: joint non-vacuity witness at
  $(\kappa, \gamma, u, v) = (1, 1, 1, 1)$.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Remark 3 (Eq. `\ref{singlechan1d}`) and Appendix B.

## Formalization notes

- None.
-/

namespace Papers.arxiv_2308_05682

public section

/-! ### Explicit Radial Derivatives and Smoothness for Differentiation Under the Integral -/

private noncomputable def opfQuasiOneDimDx (κ lam x : ℝ) : ℝ :=
  let sx := Real.sqrt ((x + 1) / 2)
  let a := quasiOneDimParam κ x
  let b := quasiOneDimParam κ lam
  (-(κ / (4 * sx)) * Real.besselK 1 a * (b * Real.besselI 1 b)) -
    (κ ^ 2 / 4) * Real.besselK 0 a * Real.besselI 0 b

private noncomputable def opfQuasiOneDimDx2 (κ lam x : ℝ) : ℝ :=
  let sx := Real.sqrt ((x + 1) / 2)
  let a := quasiOneDimParam κ x
  let b := quasiOneDimParam κ lam
  ((κ ^ 2 / (16 * sx ^ 2)) * Real.besselK 2 a * (b * Real.besselI 1 b)) +
    (κ ^ 3 / (16 * sx)) * Real.besselK 1 a * Real.besselI 0 b

private noncomputable def quasiOneDimIntegrand (κ x lam : ℝ) : ℝ :=
  opfQuasiOneDim κ lam x / (x - lam)

private noncomputable def quasiOneDimIntegrandDx (κ x lam : ℝ) : ℝ :=
  (opfQuasiOneDimDx κ lam x * (x - lam) - opfQuasiOneDim κ lam x) / (x - lam) ^ 2

private noncomputable def quasiOneDimLegendreIntegrand (κ x lam : ℝ) : ℝ :=
  (x ^ 2 - 1) * quasiOneDimIntegrandDx κ x lam

private noncomputable def quasiOneDimLegendreIntegrandDx (κ x lam : ℝ) : ℝ :=
  2 * x * quasiOneDimIntegrandDx κ x lam +
    (x ^ 2 - 1) *
      (((opfQuasiOneDimDx2 κ lam x * (x - lam) - 2 * opfQuasiOneDimDx κ lam x) / (x - lam) ^ 2) +
        2 * opfQuasiOneDim κ lam x / (x - lam) ^ 3)

private noncomputable def quasiOneDimLegendreIntegrandDκ (κ x lam : ℝ) : ℝ :=
  let sx := Real.sqrt ((x + 1) / 2)
  let slam := Real.sqrt ((lam + 1) / 2)
  let a := quasiOneDimParam κ x
  let b := quasiOneDimParam κ lam
  let dF := -(κ / 2) * (x - lam) * Real.besselK 0 a * Real.besselI 0 b
  let dFx :=
    (-(1 / (4 * sx)) * Real.besselK 1 a * (b * Real.besselI 1 b)) -
      (κ / (4 * sx)) * (((1 / a) * Real.besselK 1 a - Real.besselK 2 a) * sx) *
        (b * Real.besselI 1 b) -
      (κ / (4 * sx)) * Real.besselK 1 a * ((b * Real.besselI 0 b) * slam) -
      ((κ / 2) * Real.besselK 0 a * Real.besselI 0 b +
        (κ ^ 2 / 4) * (-Real.besselK 1 a * sx) * Real.besselI 0 b +
        (κ ^ 2 / 4) * Real.besselK 0 a * (Real.besselI 1 b * slam))
  let dFxx :=
    ((κ / (8 * sx ^ 2)) * Real.besselK 2 a * (b * Real.besselI 1 b) +
      (κ ^ 2 / (16 * sx ^ 2)) * (((2 / a) * Real.besselK 2 a - Real.besselK 3 a) * sx) *
        (b * Real.besselI 1 b) +
      (κ ^ 2 / (16 * sx ^ 2)) * Real.besselK 2 a * ((b * Real.besselI 0 b) * slam)) +
    ((3 * κ ^ 2 / (16 * sx)) * Real.besselK 1 a * Real.besselI 0 b +
      (κ ^ 3 / (16 * sx)) * (((1 / a) * Real.besselK 1 a - Real.besselK 2 a) * sx) *
        Real.besselI 0 b +
      (κ ^ 3 / (16 * sx)) * Real.besselK 1 a * (Real.besselI 1 b * slam))
  2 * x * ((dFx * (x - lam) - dF) / (x - lam) ^ 2) +
    (x ^ 2 - 1) *
      (((dFxx * (x - lam) - 2 * dFx) / (x - lam) ^ 2) + 2 * dF / (x - lam) ^ 3)

private lemma hasDerivAt_opfQuasiOneDim_x {κ x : ℝ} (hκ : 0 < κ) (hx : 1 < x) (lam : ℝ) :
    HasDerivAt (fun x' ↦ opfQuasiOneDim κ lam x') (opfQuasiOneDimDx κ lam x) x := by
  set sx : ℝ := Real.sqrt ((x + 1) / 2)
  have hsx_pos : 0 < sx := Real.sqrt_pos.mpr (by linarith)
  have ha_pos : 0 < quasiOneDimParam κ x := quasiOneDimParam_pos hκ (by linarith)
  have ha := hasDerivAt_quasiOneDimParam_x κ (by linarith : -1 < x)
  have hK0 : HasDerivAt (fun u : ℝ ↦ Real.besselK 0 (quasiOneDimParam κ u))
      (-Real.besselK 1 (quasiOneDimParam κ x) * (κ / (4 * sx))) x :=
    (hasDerivAt_besselK_zero ha_pos).comp x ha
  have haK1 : HasDerivAt
      (fun u : ℝ ↦ quasiOneDimParam κ u * Real.besselK 1 (quasiOneDimParam κ u))
      ((-quasiOneDimParam κ x * Real.besselK 0 (quasiOneDimParam κ x)) * (κ / (4 * sx))) x :=
    (hasDerivAt_mul_besselK_one ha_pos).comp x ha
  convert (hK0.mul_const (quasiOneDimParam κ lam * Real.besselI 1 (quasiOneDimParam κ lam))).add
      (haK1.mul_const (Real.besselI 0 (quasiOneDimParam κ lam))) using 1
  · ext x'; simp only [Pi.add_apply, opfQuasiOneDim_def]; ring
  · simp only [opfQuasiOneDimDx, quasiOneDimParam_def]
    change (-(κ / (4 * sx)) * Real.besselK 1 (κ * sx) *
        (κ * Real.sqrt ((lam + 1) / 2) * Real.besselI 1 (κ * Real.sqrt ((lam + 1) / 2)))) -
        (κ ^ 2 / 4) * Real.besselK 0 (κ * sx) * Real.besselI 0 (κ * Real.sqrt ((lam + 1) / 2)) =
      (-Real.besselK 1 (κ * sx) * (κ / (4 * sx))) *
        (κ * Real.sqrt ((lam + 1) / 2) * Real.besselI 1 (κ * Real.sqrt ((lam + 1) / 2))) +
        (-(κ * sx) * Real.besselK 0 (κ * sx) * (κ / (4 * sx))) *
          Real.besselI 0 (κ * Real.sqrt ((lam + 1) / 2))
    field_simp [hsx_pos.ne']; ring

private lemma hasDerivAt_opfQuasiOneDimDx_x {κ x : ℝ} (hκ : 0 < κ) (hx : 1 < x) (lam : ℝ) :
    HasDerivAt (fun x' ↦ opfQuasiOneDimDx κ lam x') (opfQuasiOneDimDx2 κ lam x) x := by
  set sx : ℝ := Real.sqrt ((x + 1) / 2)
  have hsx_pos : 0 < sx := Real.sqrt_pos.mpr (by linarith)
  have ha_pos : 0 < quasiOneDimParam κ x := quasiOneDimParam_pos hκ (by linarith)
  have ha := hasDerivAt_quasiOneDimParam_x κ (by linarith : -1 < x)
  have hinv_s : HasDerivAt (fun u : ℝ ↦ -(κ / (4 * Real.sqrt ((u + 1) / 2))))
      (κ / (16 * sx ^ 3)) x := by
    convert ((hasDerivAt_const x κ).div
      ((hasDerivAt_sqrt_half_add_one (by linarith : -1 < x)).const_mul 4) (by positivity)).neg
      using 1
    dsimp [sx]; field_simp [hsx_pos.ne']; ring
  have hK1 : HasDerivAt (fun u : ℝ ↦ Real.besselK 1 (quasiOneDimParam κ u))
      (((1 / quasiOneDimParam κ x) * Real.besselK 1 (quasiOneDimParam κ x) -
        Real.besselK 2 (quasiOneDimParam κ x)) * (κ / (4 * sx))) x :=
    (hasDerivAt_besselK_one ha_pos).comp x ha
  have hK0 : HasDerivAt (fun u : ℝ ↦ Real.besselK 0 (quasiOneDimParam κ u))
      (-Real.besselK 1 (quasiOneDimParam κ x) * (κ / (4 * sx))) x :=
    (hasDerivAt_besselK_zero ha_pos).comp x ha
  convert ((hinv_s.mul hK1).mul_const
        (quasiOneDimParam κ lam * Real.besselI 1 (quasiOneDimParam κ lam))).sub
      ((hK0.const_mul (κ ^ 2 / 4)).mul_const (Real.besselI 0 (quasiOneDimParam κ lam))) using 1
  · ext x'; dsimp only [Pi.sub_apply, Pi.mul_apply, opfQuasiOneDimDx]
  · simp only [opfQuasiOneDimDx2, quasiOneDimParam_def]
    change ((κ ^ 2 / (16 * sx ^ 2)) * Real.besselK 2 (κ * sx) *
        (κ * Real.sqrt ((lam + 1) / 2) * Real.besselI 1 (κ * Real.sqrt ((lam + 1) / 2)))) +
        (κ ^ 3 / (16 * sx)) * Real.besselK 1 (κ * sx) *
          Real.besselI 0 (κ * Real.sqrt ((lam + 1) / 2)) =
      ((κ / (16 * sx ^ 3)) * Real.besselK 1 (κ * sx) +
          -(κ / (4 * sx)) * (((1 / (κ * sx)) * Real.besselK 1 (κ * sx) -
            Real.besselK 2 (κ * sx)) * (κ / (4 * sx)))) *
        (κ * Real.sqrt ((lam + 1) / 2) * Real.besselI 1 (κ * Real.sqrt ((lam + 1) / 2))) -
        ((κ ^ 2 / 4) * (-Real.besselK 1 (κ * sx) * (κ / (4 * sx)))) *
          Real.besselI 0 (κ * Real.sqrt ((lam + 1) / 2))
    field_simp [hκ.ne', hsx_pos.ne']; ring

private lemma hasDerivAt_quasiOneDimIntegrand_x {κ x lam : ℝ} (hκ : 0 < κ) (hx : 1 < x)
    (hlam : lam ≤ 1) :
    HasDerivAt (fun x' ↦ quasiOneDimIntegrand κ x' lam) (quasiOneDimIntegrandDx κ x lam) x := by
  convert (hasDerivAt_opfQuasiOneDim_x hκ hx lam).div
    ((hasDerivAt_id x).sub_const lam) (by simp only [id_eq]; linarith) using 1
  · ext x'; simp [quasiOneDimIntegrand]
  · dsimp [quasiOneDimIntegrandDx]; ring

private lemma hasDerivAt_quasiOneDimIntegrandDx_x {κ x lam : ℝ} (hκ : 0 < κ) (hx : 1 < x)
    (hlam : lam ≤ 1) :
    HasDerivAt (fun x' ↦ quasiOneDimIntegrandDx κ x' lam)
      (((opfQuasiOneDimDx2 κ lam x * (x - lam) - 2 * opfQuasiOneDimDx κ lam x) / (x - lam) ^ 2) +
        2 * opfQuasiOneDim κ lam x / (x - lam) ^ 3) x := by
  have hxl : x - lam ≠ 0 := by linarith
  have hnum : HasDerivAt (fun t : ℝ ↦ opfQuasiOneDimDx κ lam t * (t - lam) - opfQuasiOneDim κ lam t)
      (opfQuasiOneDimDx2 κ lam x * (x - lam)) x := by
    convert ((hasDerivAt_opfQuasiOneDimDx_x hκ hx lam).mul ((hasDerivAt_id x).sub_const lam)).sub
      (hasDerivAt_opfQuasiOneDim_x hκ hx lam) using 1
    · ext t; simp
    · simp only [id_eq, mul_one]; ring
  have hden : HasDerivAt (fun t : ℝ ↦ (t - lam) ^ 2) (2 * (x - lam)) x := by
    have hc := (hasDerivAt_pow 2 (x - lam)).comp x ((hasDerivAt_id x).sub_const lam)
    simp only [Function.comp_def, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq,
      mul_one] at hc
    exact hc
  convert hnum.div hden (pow_ne_zero 2 hxl) using 1
  · ext t; simp [quasiOneDimIntegrandDx]
  · field_simp [hxl]; ring

private lemma hasDerivAt_quasiOneDimLegendreIntegrand_x {κ x lam : ℝ} (hκ : 0 < κ) (hx : 1 < x)
    (hlam : lam ≤ 1) :
    HasDerivAt (fun x' ↦ quasiOneDimLegendreIntegrand κ x' lam)
      (quasiOneDimLegendreIntegrandDx κ x lam) x := by
  have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * x) x := by
    convert (hasDerivAt_pow 2 x).sub_const (1 : ℝ) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  convert hx2.mul (hasDerivAt_quasiOneDimIntegrandDx_x hκ hx hlam) using 1
  · ext t; dsimp [quasiOneDimLegendreIntegrand]
  · dsimp [quasiOneDimLegendreIntegrandDx]

private lemma hasDerivAt_quasiOneDimLegendreIntegrandDx_κ {κ x : ℝ} (hκ : 0 < κ) (hx : 1 < x)
    {lam : ℝ} (hlam : -1 < lam) (hlam1 : lam ≤ 1) :
    HasDerivAt (fun κ' ↦ quasiOneDimLegendreIntegrandDx κ' x lam)
      (quasiOneDimLegendreIntegrandDκ κ x lam) κ := by
  have hxl : x - lam ≠ 0 := by linarith
  set sx : ℝ := Real.sqrt ((x + 1) / 2)
  set slam : ℝ := Real.sqrt ((lam + 1) / 2)
  have hsx_pos : 0 < sx := Real.sqrt_pos.mpr (by linarith)
  have ha_pos : 0 < quasiOneDimParam κ x := quasiOneDimParam_pos hκ (by linarith)
  have hda : HasDerivAt (fun κ' : ℝ ↦ quasiOneDimParam κ' x) sx κ := by
    rw [show (fun κ' : ℝ ↦ quasiOneDimParam κ' x) = fun κ' ↦ κ' * sx from
      funext fun κ' ↦ quasiOneDimParam_def κ' x]
    simpa using (hasDerivAt_id κ).mul_const sx
  have hdb : HasDerivAt (fun κ' : ℝ ↦ quasiOneDimParam κ' lam) slam κ := by
    rw [show (fun κ' : ℝ ↦ quasiOneDimParam κ' lam) = fun κ' ↦ κ' * slam from
      funext fun κ' ↦ quasiOneDimParam_def κ' lam]
    simpa using (hasDerivAt_id κ).mul_const slam
  have hK0 : HasDerivAt (fun κ' : ℝ ↦ Real.besselK 0 (quasiOneDimParam κ' x))
      (-Real.besselK 1 (quasiOneDimParam κ x) * sx) κ := by
    simpa [Function.comp_def] using (hasDerivAt_besselK_zero ha_pos).comp κ hda
  have hK1 : HasDerivAt (fun κ' : ℝ ↦ Real.besselK 1 (quasiOneDimParam κ' x))
      (((1 / quasiOneDimParam κ x) * Real.besselK 1 (quasiOneDimParam κ x) -
        Real.besselK 2 (quasiOneDimParam κ x)) * sx) κ := by
    simpa [Function.comp_def] using (hasDerivAt_besselK_one ha_pos).comp κ hda
  have hK2 : HasDerivAt (fun κ' : ℝ ↦ Real.besselK 2 (quasiOneDimParam κ' x))
      (((2 / quasiOneDimParam κ x) * Real.besselK 2 (quasiOneDimParam κ x) -
        Real.besselK 3 (quasiOneDimParam κ x)) * sx) κ := by
    have h2 := Real.hasDerivAt_besselK 2 ha_pos; norm_num at h2
    have hrec := Real.besselK_add_one_sub_besselK_sub_one 2 ha_pos; norm_num at hrec
    have h1 := congrArg (fun u ↦ (1 / 2 : ℝ) * u) hrec; field_simp [ha_pos.ne'] at h1
    have hK2' : HasDerivAt (Real.besselK 2) ((2 / quasiOneDimParam κ x) *
        Real.besselK 2 (quasiOneDimParam κ x) - Real.besselK 3 (quasiOneDimParam κ x))
        (quasiOneDimParam κ x) := by
      convert h2 using 1; field_simp [ha_pos.ne']; linarith
    simpa [Function.comp_def] using hK2'.comp κ hda
  have hI0 : HasDerivAt (fun κ' : ℝ ↦ Real.besselI 0 (quasiOneDimParam κ' lam))
      (Real.besselI 1 (quasiOneDimParam κ lam) * slam) κ := by
    simpa [Function.comp_def] using (hasDerivAt_besselI_zero (quasiOneDimParam κ lam)).comp κ hdb
  have hbI1 : HasDerivAt
      (fun κ' : ℝ ↦ quasiOneDimParam κ' lam * Real.besselI 1 (quasiOneDimParam κ' lam))
      ((quasiOneDimParam κ lam * Real.besselI 0 (quasiOneDimParam κ lam)) * slam) κ := by
    simpa [Function.comp_def] using (hasDerivAt_mul_besselI_one (quasiOneDimParam κ lam)).comp κ hdb
  have hpow2 : HasDerivAt (fun κ' : ℝ ↦ κ' ^ 2) (2 * κ) κ := by
    convert hasDerivAt_pow 2 κ using 1; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hc1 : HasDerivAt (fun κ' : ℝ ↦ -(κ' / (4 * sx))) (-(1 / (4 * sx))) κ := by
    convert ((hasDerivAt_id κ).div_const (4 * sx)).neg using 1; ext κ'; simp
  have hc2 : HasDerivAt (fun κ' : ℝ ↦ κ' ^ 2 / 4) (κ / 2) κ := by
    convert hpow2.div_const 4 using 1; ring
  have hc3 : HasDerivAt (fun κ' : ℝ ↦ κ' ^ 2 / (16 * sx ^ 2)) (κ / (8 * sx ^ 2)) κ := by
    convert hpow2.div_const (16 * sx ^ 2) using 1; ring
  have hc4 : HasDerivAt (fun κ' : ℝ ↦ κ' ^ 3 / (16 * sx)) (3 * κ ^ 2 / (16 * sx)) κ := by
    have hp : HasDerivAt (fun κ' : ℝ ↦ κ' ^ 3) (3 * κ ^ 2) κ := by
      convert hasDerivAt_pow 3 κ using 1
    exact hp.div_const (16 * sx)
  have hdF : HasDerivAt (fun κ' : ℝ ↦ opfQuasiOneDim κ' lam x)
      (-(κ / 2) * (x - lam) * Real.besselK 0 (quasiOneDimParam κ x) *
        Real.besselI 0 (quasiOneDimParam κ lam)) κ := by
    rw [← deriv_opfQuasiOneDim_kappa hκ hlam hx]
    have haK1 : HasDerivAt
        (fun κ' : ℝ ↦ quasiOneDimParam κ' x * Real.besselK 1 (quasiOneDimParam κ' x))
        ((-quasiOneDimParam κ x * Real.besselK 0 (quasiOneDimParam κ x)) * sx) κ := by
      simpa [Function.comp_def] using (hasDerivAt_mul_besselK_one ha_pos).comp κ hda
    have hdiff : DifferentiableAt ℝ (fun κ' ↦ opfQuasiOneDim κ' lam x) κ := by
      rw [show (fun κ' ↦ opfQuasiOneDim κ' lam x) = fun κ' ↦
        Real.besselK 0 (quasiOneDimParam κ' x) *
          (quasiOneDimParam κ' lam * Real.besselI 1 (quasiOneDimParam κ' lam)) +
        (quasiOneDimParam κ' x * Real.besselK 1 (quasiOneDimParam κ' x)) *
          Real.besselI 0 (quasiOneDimParam κ' lam) from
        funext fun κ' ↦ by simp only [opfQuasiOneDim_def]; ring]
      exact (hK0.differentiableAt.mul hbI1.differentiableAt).add
        (haK1.differentiableAt.mul hI0.differentiableAt)
    exact hdiff.hasDerivAt
  have hdFx := ((hc1.mul hK1).mul hbI1).sub ((hc2.mul hK0).mul hI0)
  have hdFxx := ((hc3.mul hK2).mul hbI1).add ((hc4.mul hK1).mul hI0)
  have h1 := ((hdFx.mul_const (x - lam)).sub hdF).div_const ((x - lam) ^ 2)
  have h2 := (((hdFxx.mul_const (x - lam)).sub (hdFx.const_mul 2)).div_const ((x - lam) ^ 2)).add
    ((hdF.const_mul 2).div_const ((x - lam) ^ 3))
  convert (h1.const_mul (2 * x)).add (h2.const_mul (x ^ 2 - 1)) using 1
  · ext κ'
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, quasiOneDimLegendreIntegrandDx,
      quasiOneDimIntegrandDx, opfQuasiOneDimDx, opfQuasiOneDimDx2, sx]
  · simp only [Pi.mul_apply, quasiOneDimLegendreIntegrandDκ, sx, slam]
    field_simp [hκ.ne', hsx_pos.ne', hxl]; ring

/-! ### Differentiation Under the Integral Helpers -/

private lemma hasDerivAt_intervalIntegral_of_continuousOn {g g' : ℝ → ℝ → ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo a b)
    (hg_cont : ContinuousOn (Function.uncurry g) (Set.Icc a b ×ˢ Set.Icc (-1 : ℝ) 1))
    (hg'_cont : ContinuousOn (Function.uncurry g') (Set.Icc a b ×ˢ Set.Icc (-1 : ℝ) 1))
    (hderiv : ∀ lam ∈ Set.Ioc (-1 : ℝ) 1, ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s ↦ g s lam) (g' t lam) t) :
    HasDerivAt (fun t ↦ ∫ lam in (-1 : ℝ)..1, g t lam)
      (∫ lam in (-1 : ℝ)..1, g' t₀ lam) t₀ := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1)
  have hμ_fin : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  obtain ⟨B0, hB0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg'_cont
  set B : ℝ := max B0 0
  have hs_mem : Set.Ioo a b ∈ nhds t₀ := Ioo_mem_nhds ht₀.1 ht₀.2
  have hg_lam_cont : ∀ t ∈ Set.Icc a b, ContinuousOn (g t) (Set.Icc (-1) 1) := fun t ht ↦
    hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hlam ↦ ⟨ht, hlam⟩
  have hF_meas : ∀ᶠ t in nhds t₀, MeasureTheory.AEStronglyMeasurable (g t) μ :=
    Filter.eventually_of_mem hs_mem fun t ht ↦
      ((hg_lam_cont t (Set.Ioo_subset_Icc_self ht)).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : MeasureTheory.Integrable (g t₀) μ :=
    ((hg_lam_cont t₀ (Set.Ioo_subset_Icc_self ht₀)).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (g' t₀) μ :=
    ((hg'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hlam ↦ ⟨Set.Ioo_subset_Icc_self ht₀, hlam⟩).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ lam ∂μ, ∀ t ∈ Set.Ioo a b, ‖g' t lam‖ ≤ B := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun lam hlam t ht ↦ ?_; rw [Real.norm_eq_abs]
    exact (hB0 (t, lam) ⟨Set.Ioo_subset_Icc_self ht, Set.Ioc_subset_Icc_self hlam⟩).trans
      (le_max_left _ _)
  have h_diff : ∀ᵐ lam ∂μ, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s ↦ g s lam) (g' t lam) t := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]; exact Filter.Eventually.of_forall hderiv
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas hF_int
    hF'_meas h_bound (MeasureTheory.integrable_const B) h_diff).2
  have heq : (fun t ↦ ∫ lam in (-1 : ℝ)..1, g t lam) = fun t ↦ ∫ lam, g t lam ∂μ :=
    funext fun _ ↦ intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)
  rw [heq, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact hmain

private lemma continuousOn_besselK_param (m : ℝ) {κ₁ κ₂ x₁ x₂ : ℝ} (hκ₁ : 0 < κ₁) (hx₁ : 1 < x₁) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ Real.besselK m (quasiOneDimParam p.1 p.2.1))
      (Set.Icc κ₁ κ₂ ×ˢ Set.Icc x₁ x₂ ×ˢ Set.Icc (-1 : ℝ) 1) := by
  have hq : Continuous (fun p : ℝ × ℝ × ℝ ↦ quasiOneDimParam p.1 p.2.1) := by
    rw [show (fun p : ℝ × ℝ × ℝ ↦ quasiOneDimParam p.1 p.2.1) =
      fun p ↦ p.1 * Real.sqrt ((p.2.1 + 1) / 2) from funext fun p ↦ quasiOneDimParam_def p.1 p.2.1]
    fun_prop
  exact (Real.contDiffOn_besselK_Ioi m).continuousOn.comp hq.continuousOn fun p hp ↦
    quasiOneDimParam_pos (lt_of_lt_of_le hκ₁ hp.1.1) (by linarith [lt_of_lt_of_le hx₁ hp.2.1.1])

private lemma continuous_besselI_param (n : ℕ) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.besselI n (quasiOneDimParam p.1 p.2.2)) := by
  have hq : Continuous (fun p : ℝ × ℝ × ℝ ↦ quasiOneDimParam p.1 p.2.2) := by
    rw [show (fun p : ℝ × ℝ × ℝ ↦ quasiOneDimParam p.1 p.2.2) =
      fun p ↦ p.1 * Real.sqrt ((p.2.2 + 1) / 2) from funext fun p ↦ quasiOneDimParam_def p.1 p.2.2]
    fun_prop
  exact (Real.continuous_besselI_natCast n).comp hq

private lemma continuousOn_quasiOneDim_box {κ₁ κ₂ x₁ x₂ : ℝ} (hκ₁ : 0 < κ₁) (hx₁ : 1 < x₁) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ quasiOneDimIntegrand p.1 p.2.1 p.2.2)
      (Set.Icc κ₁ κ₂ ×ˢ Set.Icc x₁ x₂ ×ˢ Set.Icc (-1 : ℝ) 1) ∧
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ quasiOneDimIntegrandDx p.1 p.2.1 p.2.2)
      (Set.Icc κ₁ κ₂ ×ˢ Set.Icc x₁ x₂ ×ˢ Set.Icc (-1 : ℝ) 1) ∧
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ quasiOneDimLegendreIntegrand p.1 p.2.1 p.2.2)
      (Set.Icc κ₁ κ₂ ×ˢ Set.Icc x₁ x₂ ×ˢ Set.Icc (-1 : ℝ) 1) ∧
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ quasiOneDimLegendreIntegrandDx p.1 p.2.1 p.2.2)
      (Set.Icc κ₁ κ₂ ×ˢ Set.Icc x₁ x₂ ×ˢ Set.Icc (-1 : ℝ) 1) ∧
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ quasiOneDimLegendreIntegrandDκ p.1 p.2.1 p.2.2)
      (Set.Icc κ₁ κ₂ ×ˢ Set.Icc x₁ x₂ ×ˢ Set.Icc (-1 : ℝ) 1) := by
  let S := Set.Icc κ₁ κ₂ ×ˢ Set.Icc x₁ x₂ ×ˢ Set.Icc (-1 : ℝ) 1
  have hK0 := continuousOn_besselK_param 0 (κ₂ := κ₂) (x₂ := x₂) hκ₁ hx₁
  have hK1 := continuousOn_besselK_param 1 (κ₂ := κ₂) (x₂ := x₂) hκ₁ hx₁
  have hK2 := continuousOn_besselK_param 2 (κ₂ := κ₂) (x₂ := x₂) hκ₁ hx₁
  have hK3 := continuousOn_besselK_param 3 (κ₂ := κ₂) (x₂ := x₂) hκ₁ hx₁
  have hI0 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ Real.besselI 0 (quasiOneDimParam p.1 p.2.2)) S := by
    exact_mod_cast (continuous_besselI_param 0).continuousOn
  have hI1 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ Real.besselI 1 (quasiOneDimParam p.1 p.2.2)) S := by
    exact_mod_cast (continuous_besselI_param 1).continuousOn
  have hκ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.1) S := continuous_fst.continuousOn
  have hx : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.2.1) S :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hlam : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.2.2) S :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hc1 : ContinuousOn (fun _ : ℝ × ℝ × ℝ ↦ (1 : ℝ)) S := continuousOn_const
  have hsx := ((hx.add hc1).div_const 2).sqrt
  have hslam := ((hlam.add hc1).div_const 2).sqrt
  have hqa : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ quasiOneDimParam p.1 p.2.1) S := by
    rw [show (fun p : ℝ × ℝ × ℝ ↦ quasiOneDimParam p.1 p.2.1) =
      fun p ↦ p.1 * Real.sqrt ((p.2.1 + 1) / 2) from funext fun p ↦ quasiOneDimParam_def p.1 p.2.1]
    exact hκ.mul hsx
  have hqb : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ quasiOneDimParam p.1 p.2.2) S := by
    rw [show (fun p : ℝ × ℝ × ℝ ↦ quasiOneDimParam p.1 p.2.2) =
      fun p ↦ p.1 * Real.sqrt ((p.2.2 + 1) / 2) from funext fun p ↦ quasiOneDimParam_def p.1 p.2.2]
    exact hκ.mul hslam
  have hxl_ne : ∀ p ∈ S, p.2.1 - p.2.2 ≠ 0 := fun p hp ↦ by
    have := lt_of_lt_of_le hx₁ hp.2.1.1; linarith [hp.2.2.2]
  have hsx_ne : ∀ p ∈ S, Real.sqrt ((p.2.1 + 1) / 2) ≠ 0 := fun p hp ↦ by
    have := lt_of_lt_of_le hx₁ hp.2.1.1; exact (Real.sqrt_pos.mpr (by linarith)).ne'
  have ha_ne : ∀ p ∈ S, quasiOneDimParam p.1 p.2.1 ≠ 0 := fun p hp ↦
    (quasiOneDimParam_pos (lt_of_lt_of_le hκ₁ hp.1.1)
      (by linarith [lt_of_lt_of_le hx₁ hp.2.1.1])).ne'
  have hF : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ opfQuasiOneDim p.1 p.2.2 p.2.1) S := by
    simp only [opfQuasiOneDim_def]; exact ((hK0.mul hqb).mul hI1).add ((hqa.mul hK1).mul hI0)
  have hFx : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ opfQuasiOneDimDx p.1 p.2.2 p.2.1) S :=
    (((hκ.div (hsx.const_mul 4) fun p hp ↦ mul_ne_zero (by norm_num) (hsx_ne p hp)).neg.mul
      hK1).mul (hqb.mul hI1)).sub (((hκ.pow 2).div_const 4 |>.mul hK0).mul hI0)
  have hFxx : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ opfQuasiOneDimDx2 p.1 p.2.2 p.2.1) S :=
    ((((hκ.pow 2).div ((hsx.pow 2).const_mul 16)
      fun p hp ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (hsx_ne p hp))).mul hK2).mul
      (hqb.mul hI1)).add
      ((((hκ.pow 3).div (hsx.const_mul 16)
        fun p hp ↦ mul_ne_zero (by norm_num) (hsx_ne p hp)).mul hK1).mul hI0)
  have hG := hF.div (hx.sub hlam) hxl_ne
  have hGx := ((hFx.mul (hx.sub hlam)).sub hF).div ((hx.sub hlam).pow 2)
    fun p hp ↦ pow_ne_zero 2 (hxl_ne p hp)
  have hL := ((hx.pow 2).sub hc1).mul hGx
  have hLx := ((hx.const_mul 2).mul hGx).add (((hx.pow 2).sub hc1).mul
    ((((hFxx.mul (hx.sub hlam)).sub (hFx.const_mul 2)).div ((hx.sub hlam).pow 2)
      fun p hp ↦ pow_ne_zero 2 (hxl_ne p hp)).add
      ((hF.const_mul 2).div ((hx.sub hlam).pow 3) fun p hp ↦ pow_ne_zero 3 (hxl_ne p hp))))
  refine ⟨hG, hGx, hL, hLx, ?_⟩
  have hdF := ((((hκ.div_const 2).neg.mul (hx.sub hlam)).mul hK0).mul hI0)
  have hκ4s := hκ.div (hsx.const_mul 4) fun p hp ↦ mul_ne_zero (by norm_num) (hsx_ne p hp)
  have hκ2_16s2 := (hκ.pow 2).div ((hsx.pow 2).const_mul 16)
    fun p hp ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (hsx_ne p hp))
  have hκ3_16s := (hκ.pow 3).div (hsx.const_mul 16)
    fun p hp ↦ mul_ne_zero (by norm_num) (hsx_ne p hp)
  have hdK1 := ((hc1.div hqa ha_ne).mul hK1).sub hK2 |>.mul hsx
  have hdK2 := (((hc1.const_mul 2).div hqa ha_ne).mul hK2).sub hK3 |>.mul hsx
  have hdFx :=
    (((((hc1.div (hsx.const_mul 4) fun p hp ↦ mul_ne_zero (by norm_num) (hsx_ne p hp)).neg.mul
      hK1).mul (hqb.mul hI1)).sub ((hκ4s.mul hdK1).mul (hqb.mul hI1))).sub
      ((hκ4s.mul hK1).mul ((hqb.mul hI0).mul hslam))).sub
      (((((hκ.div_const 2).mul hK0).mul hI0).add
        ((((hκ.pow 2).div_const 4).mul (hK1.neg.mul hsx)).mul hI0)).add
        ((((hκ.pow 2).div_const 4).mul hK0).mul (hI1.mul hslam)))
  have hdFxx :=
    (((((hκ.div ((hsx.pow 2).const_mul 8)
      fun p hp ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (hsx_ne p hp))).mul hK2).mul
      (hqb.mul hI1)).add ((hκ2_16s2.mul hdK2).mul (hqb.mul hI1))).add
      ((hκ2_16s2.mul hK2).mul ((hqb.mul hI0).mul hslam))).add
      ((((((hκ.pow 2).const_mul 3).div (hsx.const_mul 16)
        fun p hp ↦ mul_ne_zero (by norm_num) (hsx_ne p hp)).mul hK1).mul hI0).add
        ((hκ3_16s.mul hdK1).mul hI0) |>.add
        ((hκ3_16s.mul hK1).mul (hI1.mul hslam)))
  convert ((hx.const_mul 2).mul (((hdFx.mul (hx.sub hlam)).sub hdF).div ((hx.sub hlam).pow 2)
    fun p hp ↦ pow_ne_zero 2 (hxl_ne p hp))).add (((hx.pow 2).sub hc1).mul
      ((((hdFxx.mul (hx.sub hlam)).sub (hdFx.const_mul 2)).div ((hx.sub hlam).pow 2)
        fun p hp ↦ pow_ne_zero 2 (hxl_ne p hp)).add
        ((hdF.const_mul 2).div ((hx.sub hlam).pow 3) fun p hp ↦ pow_ne_zero 3 (hxl_ne p hp))))
    using 1
  ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply,
    Pi.neg_apply, quasiOneDimLegendreIntegrandDκ]; ring

private lemma continuousAt_intervalIntegral_of_continuousOn {g : ℝ → ℝ → ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo a b)
    (hg_cont : ContinuousOn (Function.uncurry g) (Set.Icc a b ×ˢ Set.Icc (-1 : ℝ) 1)) :
    ContinuousAt (fun t ↦ ∫ lam in (-1 : ℝ)..1, g t lam) t₀ := by
  obtain ⟨B0, hB0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg_cont
  have hs_mem : Set.Ioo a b ∈ nhds t₀ := Ioo_mem_nhds ht₀.1 ht₀.2
  have hI_eq : Set.uIoc (-1 : ℝ) 1 = Set.Ioc (-1 : ℝ) 1 := Set.uIoc_of_le (by norm_num)
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ max B0 0) ?_ ?_
    intervalIntegrable_const ?_
  · refine Filter.eventually_of_mem hs_mem fun t ht ↦ ?_; rw [hI_eq]
    exact ((hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ h ↦
      ⟨Set.Ioo_subset_Icc_self ht, h⟩).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  · refine Filter.eventually_of_mem hs_mem fun t ht ↦ Filter.Eventually.of_forall fun lam hlam ↦ ?_
    rw [hI_eq] at hlam; rw [Real.norm_eq_abs]
    exact (hB0 (t, lam) ⟨Set.Ioo_subset_Icc_self ht, Set.Ioc_subset_Icc_self hlam⟩).trans
      (le_max_left _ _)
  · refine Filter.Eventually.of_forall fun lam hlam ↦ ?_; rw [hI_eq] at hlam
    exact (hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ h ↦
      ⟨h, Set.Ioc_subset_Icc_self hlam⟩).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)

private lemma contDiffAt_opfQuasiOneDim_pair {κ x lam : ℝ} (hκ : 0 < κ) (hx : 1 < x) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ opfQuasiOneDim p.1 lam p.2) (κ, x) ∧
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ opfQuasiOneDimDx p.1 lam p.2) (κ, x) := by
  have hsx : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Real.sqrt ((p.2 + 1) / 2)) (κ, x) :=
    ((contDiffAt_snd.add contDiffAt_const).div_const (2 : ℝ)).sqrt (by linarith)
  have ha : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ quasiOneDimParam p.1 p.2) (κ, x) := by
    rw [show (fun p : ℝ × ℝ ↦ quasiOneDimParam p.1 p.2) =
      fun p ↦ p.1 * Real.sqrt ((p.2 + 1) / 2) from funext fun p ↦ quasiOneDimParam_def p.1 p.2]
    exact contDiffAt_fst.mul hsx
  have ha_pos : 0 < quasiOneDimParam κ x := quasiOneDimParam_pos hκ (by linarith)
  have hK0 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Real.besselK 0 (quasiOneDimParam p.1 p.2)) (κ, x) :=
    ((Real.contDiffOn_besselK_Ioi 0).contDiffAt (isOpen_Ioi.mem_nhds ha_pos)).of_le (by simp)
      |>.comp (κ, x) ha
  have hK1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Real.besselK 1 (quasiOneDimParam p.1 p.2)) (κ, x) :=
    ((Real.contDiffOn_besselK_Ioi 1).contDiffAt (isOpen_Ioi.mem_nhds ha_pos)).of_le (by simp)
      |>.comp (κ, x) ha
  have hb : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ quasiOneDimParam p.1 lam) (κ, x) := by
    rw [show (fun p : ℝ × ℝ ↦ quasiOneDimParam p.1 lam) =
      fun p ↦ p.1 * Real.sqrt ((lam + 1) / 2) from funext fun p ↦ quasiOneDimParam_def p.1 lam]
    fun_prop
  have hI0 := (by simpa using (Real.contDiff_besselI_int 0).of_le (by simp) :
    ContDiff ℝ 2 (Real.besselI 0)).contDiffAt.comp (κ, x) hb
  have hI1 := (by simpa using (Real.contDiff_besselI_int 1).of_le (by simp) :
    ContDiff ℝ 2 (Real.besselI 1)).contDiffAt.comp (κ, x) hb
  refine ⟨?_, ?_⟩
  · simp only [opfQuasiOneDim_def]; exact ((hK0.mul hb).mul hI1).add ((ha.mul hK1).mul hI0)
  · dsimp only [opfQuasiOneDimDx]
    have hc1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ -(p.1 / (4 * Real.sqrt ((p.2 + 1) / 2)))) (κ, x) :=
      (contDiffAt_fst.div (contDiffAt_const.mul hsx)
        (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by linarith)).ne')).neg
    exact ((hc1.mul hK1).mul (hb.mul hI1)).sub
      ((((contDiffAt_fst.pow 2).div_const 4).mul hK0).mul hI0)

private lemma continuousOn_slice_fst {f : ℝ → ℝ → ℝ → ℝ} {κ x₁ x₂ : ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
      (Set.Icc κ κ ×ˢ Set.Icc x₁ x₂ ×ˢ Set.Icc (-1 : ℝ) 1)) :
    ContinuousOn (Function.uncurry (f κ)) (Set.Icc x₁ x₂ ×ˢ Set.Icc (-1 : ℝ) 1) :=
  hf.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousOn
    fun _ hq ↦ ⟨⟨le_rfl, le_rfl⟩, hq.1, hq.2⟩

private lemma legendreDiffOp_quasiOneDimIntegral {κ x : ℝ} (hκ : 0 < κ) (hx : 1 < x) :
    ContDiffAt ℝ 2 (fun x' ↦ ∫ lam in (-1 : ℝ)..1, quasiOneDimIntegrand κ x' lam) x ∧
    legendreDiffOp (fun x' ↦ ∫ lam in (-1 : ℝ)..1, quasiOneDimIntegrand κ x' lam) x =
      ∫ lam in (-1 : ℝ)..1, quasiOneDimLegendreIntegrandDx κ x lam := by
  let Φ : ℝ → ℝ := fun x' ↦ ∫ lam in (-1 : ℝ)..1, quasiOneDimIntegrand κ x' lam
  let Ψ : ℝ → ℝ := fun x' ↦ ∫ lam in (-1 : ℝ)..1, quasiOneDimIntegrandDx κ x' lam
  have hbox : ∀ x' ∈ Set.Ioo (1 : ℝ) (x + 1),
      ContinuousOn (Function.uncurry (quasiOneDimIntegrand κ))
        (Set.Icc ((1 + x') / 2) (x + 1) ×ˢ Set.Icc (-1 : ℝ) 1) ∧
      ContinuousOn (Function.uncurry (quasiOneDimIntegrandDx κ))
        (Set.Icc ((1 + x') / 2) (x + 1) ×ˢ Set.Icc (-1 : ℝ) 1) ∧
      ContinuousOn (Function.uncurry (quasiOneDimLegendreIntegrand κ))
        (Set.Icc ((1 + x') / 2) (x + 1) ×ˢ Set.Icc (-1 : ℝ) 1) ∧
      ContinuousOn (Function.uncurry (quasiOneDimLegendreIntegrandDx κ))
        (Set.Icc ((1 + x') / 2) (x + 1) ×ˢ Set.Icc (-1 : ℝ) 1) := by
    rintro x' ⟨hx'1, _⟩
    obtain ⟨hG, hGx, hL, hLx, _⟩ :=
      continuousOn_quasiOneDim_box (κ₁ := κ) (κ₂ := κ) (x₁ := (1 + x') / 2) (x₂ := x + 1)
        hκ (by linarith)
    exact ⟨continuousOn_slice_fst hG, continuousOn_slice_fst hGx,
      continuousOn_slice_fst hL, continuousOn_slice_fst hLx⟩
  have hΦ_deriv : ∀ x' ∈ Set.Ioo (1 : ℝ) (x + 1), HasDerivAt Φ (Ψ x') x' := by
    rintro x' hx'; obtain ⟨hG, hGx, _, _⟩ := hbox x' hx'
    exact hasDerivAt_intervalIntegral_of_continuousOn
      (a := (1 + x') / 2) (b := x + 1) ⟨by linarith [hx'.1], hx'.2⟩ hG hGx fun lam hlam t ht ↦
      hasDerivAt_quasiOneDimIntegrand_x hκ (by linarith [ht.1, hx'.1]) (Set.mem_Ioc.mp hlam).2
  have hLeg_deriv : ∀ x' ∈ Set.Ioo (1 : ℝ) (x + 1),
      HasDerivAt (fun t ↦ (t ^ 2 - 1) * deriv Φ t)
        (∫ lam in (-1 : ℝ)..1, quasiOneDimLegendreIntegrandDx κ x' lam) x' := by
    rintro x' hx'; obtain ⟨_, _, hL, hLx⟩ := hbox x' hx'
    have hev : (fun t ↦ (t ^ 2 - 1) * deriv Φ t) =ᶠ[nhds x']
        fun t ↦ ∫ lam in (-1 : ℝ)..1, quasiOneDimLegendreIntegrand κ t lam := by
      filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with t ht
      rw [(hΦ_deriv t ht).deriv, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun lam _ ↦ rfl
    refine (hasDerivAt_intervalIntegral_of_continuousOn
      (a := (1 + x') / 2) (b := x + 1) ⟨by linarith [hx'.1], hx'.2⟩ hL hLx fun lam hlam t ht ↦
      hasDerivAt_quasiOneDimLegendreIntegrand_x hκ (by linarith [ht.1, hx'.1])
        (Set.mem_Ioc.mp hlam).2).congr_of_eventuallyEq hev
  have hopen : IsOpen (Set.Ioo (1 : ℝ) (x + 1)) := isOpen_Ioo
  have hmem : x ∈ Set.Ioo (1 : ℝ) (x + 1) := ⟨hx, by linarith⟩
  have hc1 : ContDiffOn ℝ 1 (deriv Φ) (Set.Ioo (1 : ℝ) (x + 1)) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hopen]
    let g2 : ℝ → ℝ → ℝ := fun t lam ↦
      ((opfQuasiOneDimDx2 κ lam t * (t - lam) - 2 * opfQuasiOneDimDx κ lam t) / (t - lam) ^ 2) +
        2 * opfQuasiOneDim κ lam t / (t - lam) ^ 3
    have hg2_cont : ∀ x' ∈ Set.Ioo (1 : ℝ) (x + 1),
        ContinuousOn (Function.uncurry g2)
          (Set.Icc ((1 + x') / 2) (x + 1) ×ˢ Set.Icc (-1 : ℝ) 1) := by
      rintro x' hx'; obtain ⟨_, hGx, _, hLx⟩ := hbox x' hx'
      refine ((hLx.sub ((continuous_fst.continuousOn.const_mul 2).mul hGx)).div
        ((continuous_fst.continuousOn.pow 2).sub (continuousOn_const (c := (1 : ℝ)))) ?_).congr ?_
      · intro q hq; have hq1 : 1 < q.1 := by linarith [hq.1.1, hx'.1]
        intro h0; dsimp at h0; nlinarith
      · intro q hq; have hq_gt : 1 < q.1 := by linarith [hq.1.1, hx'.1]
        have hq1 : q.1 ^ 2 - 1 ≠ 0 := by nlinarith
        dsimp [Function.uncurry, g2, quasiOneDimLegendreIntegrandDx]; field_simp [hq1]; ring
    have hΨ_deriv : ∀ x' ∈ Set.Ioo (1 : ℝ) (x + 1),
        HasDerivAt Ψ (∫ lam in (-1 : ℝ)..1, g2 x' lam) x' := by
      rintro x' hx'; obtain ⟨_, hGx, _, _⟩ := hbox x' hx'
      exact hasDerivAt_intervalIntegral_of_continuousOn
        (g := quasiOneDimIntegrandDx κ) (g' := g2)
        (a := (1 + x') / 2) (b := x + 1) ⟨by linarith [hx'.1], hx'.2⟩
        hGx (hg2_cont x' hx') fun lam hlam t ht ↦
        hasDerivAt_quasiOneDimIntegrandDx_x hκ (by linarith [ht.1, hx'.1]) (Set.mem_Ioc.mp hlam).2
    have heq_deriv : Set.EqOn (deriv Φ) Ψ (Set.Ioo (1 : ℝ) (x + 1)) :=
      fun t ht ↦ (hΦ_deriv t ht).deriv
    refine ⟨fun t ht ↦ (hΨ_deriv t ht).differentiableAt.differentiableWithinAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (Ioo_mem_nhds ht.1 ht.2))
          fun s hs ↦ heq_deriv hs) (heq_deriv ht),
      fun h ↦ by simp at h, ?_⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    refine ContinuousOn.congr (fun t ht ↦ (continuousAt_intervalIntegral_of_continuousOn
      (a := (1 + t) / 2) (b := x + 1) ⟨by linarith [ht.1], ht.2⟩
      (hg2_cont t ht)).continuousWithinAt) fun t ht ↦ ?_
    rw [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ heq_deriv hs).deriv_eq,
      (hΨ_deriv t ht).deriv]
  have hc2 : ContDiffOn ℝ 2 Φ (Set.Ioo (1 : ℝ) (x + 1)) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hopen]
    exact ⟨fun t ht ↦ (hΦ_deriv t ht).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, hc1⟩
  refine ⟨hc2.contDiffAt (hopen.mem_nhds hmem), ?_⟩
  rw [legendreDiffOp_def]; exact (hLeg_deriv x hmem).deriv

private lemma connectedDensity_quasiOneDim_eq_integral {κ γ u v : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hv : 0 < v) (huv : u ≠ 0 ∨ v ≠ γ) :
    connectedDensity 1 (opfQuasiOneDim κ) γ u v =
      (1 / (4 * Real.pi * v ^ 2)) *
        ∫ lam in (-1 : ℝ)..1, quasiOneDimLegendreIntegrandDx κ (cartanVar γ u v) lam := by
  have hx : 1 < cartanVar γ u v :=
    one_lt_cartanVar hγ hv (fun h ↦ huv.elim (fun hu ↦ hu h.1) (fun hv' ↦ hv' h.2))
  obtain ⟨hΦ_c2, hleg⟩ := legendreDiffOp_quasiOneDimIntegral hκ hx
  rw [connectedDensity_def]
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
    iteratedDeriv_zero]
  let f : ℝ → ℝ → ℝ := fun u' v' ↦ ∫ lam in (-1 : ℝ)..1, (cartanVar γ u' v' - lam) ^ 1 *
    (opfQuasiOneDim κ lam (cartanVar γ u' v') / (cartanVar γ u' v' - lam) ^ 2)
  let g : ℝ → ℝ → ℝ := fun u' v' ↦
    ∫ lam in (-1 : ℝ)..1, quasiOneDimIntegrand κ (cartanVar γ u' v') lam
  have hpt : ∀ u' v', 0 < v' → f u' v' = g u' v' := by
    intro u' v' hv'
    have hx' : 1 ≤ cartanVar γ u' v' := one_le_cartanVar hγ hv'
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ lam : ℝ, lam ≠ 1 by
      rw [Filter.Eventually, MeasureTheory.mem_ae_iff]; simp] with lam hlam_ne hlam
    rw [Set.uIoc_of_le (by norm_num), Set.mem_Ioc] at hlam
    have hxl : cartanVar γ u' v' - lam ≠ 0 := by
      have := lt_of_le_of_ne hlam.2 hlam_ne; linarith
    dsimp [quasiOneDimIntegrand]; field_simp [hxl]
  have hcongr : planarLaplacian f u v = planarLaplacian g u v := by
    rw [planarLaplacian_def, planarLaplacian_def,
      show (fun u' ↦ f u' v) = fun u' ↦ g u' v from funext fun u' ↦ hpt u' v hv]
    have hv_eq : (fun v' ↦ deriv (f u) v') =ᶠ[nhds v] fun v' ↦ deriv (g u) v' := by
      filter_upwards [eventually_eventually_nhds.mpr (Ioi_mem_nhds hv)] with v' hv'
      exact (Filter.eventuallyEq_of_mem hv' fun v'' hv'' ↦ hpt u v'' hv'').deriv_eq
    rw [hv_eq.deriv_eq]
  change 1 / (4 * Real.pi) * planarLaplacian f u v = _
  rw [hcongr, planarLaplacian_comp_cartanVar hγ hv hΦ_c2, hleg]; ring

/-! ### Main Theorem (`singlechan1d`) -/

private lemma differentiableAt_besselK_param_x (m : ℝ) {κ x : ℝ} (hκ : 0 < κ) (hx : 1 < x) :
    DifferentiableAt ℝ (fun t ↦ Real.besselK m (quasiOneDimParam κ t)) x :=
  (((Real.contDiffOn_besselK_Ioi m).contDiffAt
    (isOpen_Ioi.mem_nhds (quasiOneDimParam_pos hκ (by linarith)))).differentiableAt (by simp)).comp
    x (hasDerivAt_quasiOneDimParam_x κ (by linarith)).differentiableAt

private lemma quasiOneDimLegendreIntegrandDκ_eq {κ x lam : ℝ} (hκ : 0 < κ) (hx : 1 < x)
    (hlam : -1 < lam) (hlam1 : lam ≤ 1) :
    quasiOneDimLegendreIntegrandDκ κ x lam =
      -(κ / 2) * Real.besselI 0 (quasiOneDimParam κ lam) *
        legendreDiffOp (fun t ↦ Real.besselK 0 (quasiOneDimParam κ t)) x := by
  have hcomm_G : ∀ t : ℝ, 1 < t →
      deriv (fun κ' ↦ quasiOneDimIntegrandDx κ' t lam) κ =
        (-(κ / 2) * Real.besselI 0 (quasiOneDimParam κ lam)) *
          deriv (fun s ↦ Real.besselK 0 (quasiOneDimParam κ s)) t := by
    intro t ht
    have hG_c2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ quasiOneDimIntegrand p.1 p.2 lam) (κ, t) := by
      rw [show (fun p : ℝ × ℝ ↦ quasiOneDimIntegrand p.1 p.2 lam) =
        fun p ↦ opfQuasiOneDim p.1 lam p.2 / (p.2 - lam) from funext fun _ ↦ rfl]
      exact (contDiffAt_opfQuasiOneDim_pair (lam := lam) hκ ht).1.div
        (contDiffAt_snd.sub contDiffAt_const) (by linarith)
    have hL_ev : (fun κ' ↦ deriv (fun s ↦ quasiOneDimIntegrand κ' s lam) t) =ᶠ[nhds κ]
        fun κ' ↦ quasiOneDimIntegrandDx κ' t lam := by
      filter_upwards [Ioi_mem_nhds hκ] with κ' hκ'
      exact (hasDerivAt_quasiOneDimIntegrand_x hκ' ht hlam1).deriv
    have hR_ev : (fun s ↦ deriv (fun κ' ↦ quasiOneDimIntegrand κ' s lam) κ) =ᶠ[nhds t]
        fun s ↦ (-(κ / 2) * Real.besselI 0 (quasiOneDimParam κ lam)) *
          Real.besselK 0 (quasiOneDimParam κ s) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [Set.mem_Ioi] at hs; have hsl : s - lam ≠ 0 := by linarith
      dsimp [quasiOneDimIntegrand]
      rw [deriv_div_const (s - lam), deriv_opfQuasiOneDim_kappa hκ hlam hs]
      field_simp [hsl]
    have hcomm0 : deriv (fun κ' ↦ deriv (fun s ↦ quasiOneDimIntegrand κ' s lam) t) κ =
        deriv (fun s ↦ deriv (fun κ' ↦ quasiOneDimIntegrand κ' s lam) κ) t :=
      deriv_deriv_comm (𝕜 := ℝ) (by simpa using hG_c2)
    rw [← hL_ev.deriv_eq, hcomm0, hR_ev.deriv_eq,
      deriv_const_mul _ (differentiableAt_besselK_param_x 0 hκ ht)]
  obtain ⟨hF_c2, hFx_c2⟩ := contDiffAt_opfQuasiOneDim_pair (lam := lam) hκ hx
  have hL_c2 :
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ quasiOneDimLegendreIntegrand p.1 p.2 lam) (κ, x) := by
    rw [show (fun p : ℝ × ℝ ↦ quasiOneDimLegendreIntegrand p.1 p.2 lam) =
      fun p ↦ (p.2 ^ 2 - 1) *
        ((opfQuasiOneDimDx p.1 lam p.2 * (p.2 - lam) - opfQuasiOneDim p.1 lam p.2) /
          (p.2 - lam) ^ 2) from funext fun _ ↦ rfl]
    exact ((contDiffAt_snd.pow 2).sub contDiffAt_const).mul
      (((hFx_c2.mul (contDiffAt_snd.sub contDiffAt_const)).sub hF_c2).div
        ((contDiffAt_snd.sub contDiffAt_const).pow 2) (pow_ne_zero 2 (by linarith)))
  have hL_ev2 : (fun κ' ↦ deriv (fun t ↦ quasiOneDimLegendreIntegrand κ' t lam) x) =ᶠ[nhds κ]
      fun κ' ↦ quasiOneDimLegendreIntegrandDx κ' x lam := by
    filter_upwards [Ioi_mem_nhds hκ] with κ' hκ'
    exact (hasDerivAt_quasiOneDimLegendreIntegrand_x hκ' hx hlam1).deriv
  have hR_ev2 : (fun t ↦ deriv (fun κ' ↦ quasiOneDimLegendreIntegrand κ' t lam) κ) =ᶠ[nhds x]
      fun t ↦ (-(κ / 2) * Real.besselI 0 (quasiOneDimParam κ lam)) *
        ((t ^ 2 - 1) * deriv (fun s ↦ Real.besselK 0 (quasiOneDimParam κ s)) t) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [Set.mem_Ioi] at ht
    obtain ⟨hF_t, hFx_t⟩ := contDiffAt_opfQuasiOneDim_pair (lam := lam) hκ ht
    have hF_d : DifferentiableAt ℝ (fun κ' ↦ opfQuasiOneDim κ' lam t) κ := by
      convert (hF_t.differentiableAt (by simp)).comp (𝕜 := ℝ) κ
        (differentiableAt_id.prodMk (differentiableAt_const t)) using 1; rfl
    have hFx_d : DifferentiableAt ℝ (fun κ' ↦ opfQuasiOneDimDx κ' lam t) κ := by
      convert (hFx_t.differentiableAt (by simp)).comp (𝕜 := ℝ) κ
        (differentiableAt_id.prodMk (differentiableAt_const t)) using 1; rfl
    have hGx_d : DifferentiableAt ℝ (fun κ' ↦ quasiOneDimIntegrandDx κ' t lam) κ := by
      dsimp [quasiOneDimIntegrandDx]
      exact ((hFx_d.mul_const (t - lam)).sub hF_d).div_const ((t - lam) ^ 2)
    dsimp [quasiOneDimLegendreIntegrand]
    rw [deriv_const_mul _ hGx_d, hcomm_G t ht]; ring
  have hleg_diff : DifferentiableAt ℝ
      (fun t ↦ (t ^ 2 - 1) * deriv (fun s ↦ Real.besselK 0 (quasiOneDimParam κ s)) t) x := by
    have hs_d : DifferentiableAt ℝ (fun t ↦ Real.sqrt ((t + 1) / 2)) x :=
      ((differentiableAt_id.add (differentiableAt_const 1)).div_const 2).sqrt (by linarith)
    have hProd_d : DifferentiableAt ℝ (fun t ↦ Real.sqrt ((t + 1) / 2) * ((1 - t) / 2) * κ *
        Real.besselK 1 (quasiOneDimParam κ t)) x :=
      ((hs_d.mul (((differentiableAt_const 1).sub differentiableAt_id).div_const 2)).mul_const
        κ).mul (differentiableAt_besselK_param_x 1 hκ hx)
    have hev_eq : (fun t ↦ (t ^ 2 - 1) * deriv (fun s ↦ Real.besselK 0 (quasiOneDimParam κ s)) t)
        =ᶠ[nhds x] fun t ↦ Real.sqrt ((t + 1) / 2) * ((1 - t) / 2) * κ *
          Real.besselK 1 (quasiOneDimParam κ t) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      rw [Set.mem_Ioi] at ht; set s : ℝ := Real.sqrt ((t + 1) / 2)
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
    exact (hProd_d.hasDerivAt.congr_of_eventuallyEq hev_eq).differentiableAt
  have hcomm1 : deriv (fun κ' ↦ deriv (fun t ↦ quasiOneDimLegendreIntegrand κ' t lam) x) κ =
      deriv (fun t ↦ deriv (fun κ' ↦ quasiOneDimLegendreIntegrand κ' t lam) κ) x :=
    deriv_deriv_comm (𝕜 := ℝ) (by simpa using hL_c2)
  rw [← (hasDerivAt_quasiOneDimLegendreIntegrandDx_κ hκ hx hlam hlam1).deriv, ← hL_ev2.deriv_eq,
    hcomm1, hR_ev2.deriv_eq, deriv_const_mul _ hleg_diff, ← legendreDiffOp_def]

private lemma hasDerivAt_quasiOneDimCartanDensity_kappa {κ x : ℝ} (hκ : 0 < κ) (hx : 1 < x) :
    HasDerivAt (fun κ' ↦ quasiOneDimCartanDensity κ' x)
      (-Real.besselI 1 κ * legendreDiffOp (fun t ↦ Real.besselK 0 (quasiOneDimParam κ t)) x) κ := by
  let H : ℝ → ℝ → ℝ := fun κ' t ↦
    Real.sqrt ((t + 1) / 2) * κ' * Real.besselI 2 κ' * Real.besselK 1 (quasiOneDimParam κ' t) +
      ((t + 1) / 2) * κ' * Real.besselI 1 κ' * Real.besselK 2 (quasiOneDimParam κ' t)
  have hI1_c : ContDiff ℝ 2 (Real.besselI 1) := by
    simpa using (Real.contDiff_besselI_int 1).of_le (by simp)
  have hI2_c : ContDiff ℝ 2 (Real.besselI 2) := by
    simpa using (Real.contDiff_besselI_int 2).of_le (by simp)
  have hH_c2 : ∀ t : ℝ, 1 < t → ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ H p.1 p.2) (κ, t) := by
    intro t ht
    have ha_pos : 0 < quasiOneDimParam κ t := quasiOneDimParam_pos hκ (by linarith)
    have hs : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Real.sqrt ((p.2 + 1) / 2)) (κ, t) :=
      ((contDiffAt_snd.add contDiffAt_const).div_const 2).sqrt (by linarith)
    have ha : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ quasiOneDimParam p.1 p.2) (κ, t) := by
      rw [show (fun p : ℝ × ℝ ↦ quasiOneDimParam p.1 p.2) =
        fun p ↦ p.1 * Real.sqrt ((p.2 + 1) / 2) from funext fun p ↦ quasiOneDimParam_def p.1 p.2]
      exact contDiffAt_fst.mul hs
    have hK1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Real.besselK 1 (quasiOneDimParam p.1 p.2)) (κ, t) :=
      ((Real.contDiffOn_besselK_Ioi 1).contDiffAt (isOpen_Ioi.mem_nhds ha_pos)).of_le (by simp)
        |>.comp (κ, t) ha
    have hK2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Real.besselK 2 (quasiOneDimParam p.1 p.2)) (κ, t) :=
      ((Real.contDiffOn_besselK_Ioi 2).contDiffAt (isOpen_Ioi.mem_nhds ha_pos)).of_le (by simp)
        |>.comp (κ, t) ha
    dsimp only [H]
    exact (((hs.mul contDiffAt_fst).mul (hI2_c.contDiffAt.comp (κ, t) contDiffAt_fst)).mul hK1).add
      (((((contDiffAt_snd.add contDiffAt_const).div_const 2).mul contDiffAt_fst).mul
        (hI1_c.contDiffAt.comp (κ, t) contDiffAt_fst)).mul hK2)
  have hHt : ∀ κ' : ℝ, 0 < κ' → deriv (fun t ↦ H κ' t) x = -quasiOneDimCartanDensity κ' x := by
    intro κ' hκ'; set s : ℝ := Real.sqrt ((x + 1) / 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have ha_pos : 0 < quasiOneDimParam κ' x := quasiOneDimParam_pos hκ' (by linarith)
    have ha := hasDerivAt_quasiOneDimParam_x κ' (by linarith : -1 < x)
    have hd1 := (((hasDerivAt_mul_besselK_one ha_pos).comp x ha).const_mul (Real.besselI 2 κ'))
    have hd2 := (((hasDerivAt_sq_mul_besselK_two ha_pos).comp x ha).const_mul
      (Real.besselI 1 κ' / κ'))
    have hev : (fun t ↦ H κ' t) =ᶠ[nhds x]
        (fun y ↦ Real.besselI 2 κ' * ((fun t ↦ t * Real.besselK 1 t) ∘ quasiOneDimParam κ') y) +
          fun y ↦ (Real.besselI 1 κ' / κ') *
            ((fun t ↦ t ^ 2 * Real.besselK 2 t) ∘ quasiOneDimParam κ') y := by
      filter_upwards [Ioi_mem_nhds hx] with t ht; rw [Set.mem_Ioi] at ht
      have hsq : Real.sqrt ((t + 1) / 2) ^ 2 = (t + 1) / 2 := Real.sq_sqrt (by linarith)
      have hs_ne : Real.sqrt ((t + 1) / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      dsimp only [H, Pi.add_apply, Function.comp_def]; rw [quasiOneDimParam_def]
      field_simp [hκ'.ne', hs_ne]
      linear_combination
        -2 * Real.besselI 1 κ' * Real.besselK 2 (Real.sqrt ((t + 1) / 2) * κ') * hsq
    rw [hev.deriv_eq, (hd1.add hd2).deriv, quasiOneDimCartanDensity_def, quasiOneDimParam_def]
    change Real.besselI 2 κ' * ((-(κ' * s) * Real.besselK 0 (κ' * s)) * (κ' / (4 * s))) +
        (Real.besselI 1 κ' / κ') * ((-(κ' * s) ^ 2 * Real.besselK 1 (κ' * s)) * (κ' / (4 * s))) =
      -((κ' ^ 2 / 4) * (Real.besselI 2 κ' * Real.besselK 0 (κ' * s) +
        Real.besselI 1 κ' * s * Real.besselK 1 (κ' * s)))
    field_simp [hκ'.ne', hs_pos.ne']; ring
  have hHκ : (fun t ↦ deriv (fun κ' ↦ H κ' t) κ) =ᶠ[nhds x]
      fun t ↦ Real.besselI 1 κ *
        (Real.sqrt ((t + 1) / 2) * ((1 - t) / 2) * κ * Real.besselK 1 (quasiOneDimParam κ t)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht; rw [Set.mem_Ioi] at ht
    have hsq : Real.sqrt ((t + 1) / 2) ^ 2 = (t + 1) / 2 := Real.sq_sqrt (by linarith)
    have hs_ne : Real.sqrt ((t + 1) / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hH_d : DifferentiableAt ℝ (fun κ' ↦ H κ' t) κ := by
      convert ((hH_c2 t ht).differentiableAt (by simp)).comp (𝕜 := ℝ) κ
        (differentiableAt_id.prodMk (differentiableAt_const t)) using 1; rfl
    have hfun : (fun κ' ↦ H κ' t) =
        fun κ' ↦ Real.sqrt ((t + 1) / 2) *
          (κ' * Real.besselI 2 κ' * Real.besselK 1 (quasiOneDimParam κ' t) +
            Real.sqrt ((t + 1) / 2) * κ' * Real.besselI 1 κ' *
              Real.besselK 2 (quasiOneDimParam κ' t)) := by
      ext κ'; dsimp only [H]
      linear_combination -κ' * Real.besselI 1 κ' * Real.besselK 2 (quasiOneDimParam κ' t) * hsq
    have hbr_d : DifferentiableAt ℝ
        (fun κ' ↦ κ' * Real.besselI 2 κ' * Real.besselK 1 (quasiOneDimParam κ' t) +
          Real.sqrt ((t + 1) / 2) * κ' * Real.besselI 1 κ' *
            Real.besselK 2 (quasiOneDimParam κ' t)) κ := by
      have hdiv : (fun κ' ↦ (Real.sqrt ((t + 1) / 2))⁻¹ * H κ' t) =
          fun κ' ↦ κ' * Real.besselI 2 κ' * Real.besselK 1 (quasiOneDimParam κ' t) +
            Real.sqrt ((t + 1) / 2) * κ' * Real.besselI 1 κ' *
              Real.besselK 2 (quasiOneDimParam κ' t) := by
        ext κ'
        rw [show H κ' t = _ from congrFun hfun κ', ← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
      rw [← hdiv]; exact hH_d.const_mul _
    rw [hfun, deriv_const_mul _ hbr_d, ← gradshteyn_ryzhik_5_54 hκ ht]; ring
  have hL_ev : (fun κ' ↦ deriv (fun t ↦ H κ' t) x) =ᶠ[nhds κ]
      fun κ' ↦ -quasiOneDimCartanDensity κ' x := by
    filter_upwards [Ioi_mem_nhds hκ] with κ' hκ'; exact hHt κ' hκ'
  have hs_d : DifferentiableAt ℝ (fun t ↦ Real.sqrt ((t + 1) / 2)) x :=
    ((differentiableAt_id.add (differentiableAt_const 1)).div_const 2).sqrt (by linarith)
  have hleg_d : DifferentiableAt ℝ
      (fun t ↦ Real.sqrt ((t + 1) / 2) * ((1 - t) / 2) * κ *
        Real.besselK 1 (quasiOneDimParam κ t)) x :=
    ((hs_d.mul (((differentiableAt_const 1).sub differentiableAt_id).div_const 2)).mul_const
      κ).mul (differentiableAt_besselK_param_x 1 hκ hx)
  have hcomm : deriv (fun κ' ↦ deriv (fun t ↦ H κ' t) x) κ =
      deriv (fun t ↦ deriv (fun κ' ↦ H κ' t) κ) x :=
    deriv_deriv_comm (𝕜 := ℝ) (by simpa using hH_c2 x hx)
  have hneg_deriv : deriv (fun κ' ↦ -quasiOneDimCartanDensity κ' x) κ =
      Real.besselI 1 κ * legendreDiffOp (fun t ↦ Real.besselK 0 (quasiOneDimParam κ t)) x := by
    rw [← hL_ev.deriv_eq, hcomm, hHκ.deriv_eq,
      deriv_const_mul _ hleg_d, legendreDiffOp_besselK_zero hκ hx]
  have hP_diff : DifferentiableAt ℝ (fun κ' ↦ quasiOneDimCartanDensity κ' x) κ := by
    have ha_pos : 0 < quasiOneDimParam κ x := quasiOneDimParam_pos hκ (by linarith)
    have ha_d : DifferentiableAt ℝ (fun κ' ↦ quasiOneDimParam κ' x) κ := by
      simp [quasiOneDimParam_def]
    have hK : ∀ m : ℝ, DifferentiableAt ℝ (fun κ' ↦ Real.besselK m (quasiOneDimParam κ' x)) κ :=
      fun m ↦ (((Real.contDiffOn_besselK_Ioi m).contDiffAt
        (isOpen_Ioi.mem_nhds ha_pos)).differentiableAt (by simp)).comp (𝕜 := ℝ) κ ha_d
    rw [show (fun κ' ↦ quasiOneDimCartanDensity κ' x) = fun κ' ↦
      (κ' ^ 2 / 4) * (Real.besselI 2 κ' * Real.besselK 0 (quasiOneDimParam κ' x) +
        Real.besselI 1 κ' * Real.sqrt ((x + 1) / 2) * Real.besselK 1 (quasiOneDimParam κ' x)) from
      funext fun κ' ↦ quasiOneDimCartanDensity_def κ' x]
    exact ((differentiableAt_id.pow 2).div_const 4).mul
      (((hI2_c.differentiable (by simp) κ).mul (hK 0)).add
        (((hI1_c.differentiable (by simp) κ).mul_const _).mul (hK 1)))
  have hneg_eq : deriv (fun κ' ↦ -quasiOneDimCartanDensity κ' x) κ =
      -deriv (fun κ' ↦ quasiOneDimCartanDensity κ' x) κ := (hP_diff.hasDerivAt.neg).deriv
  rw [hneg_eq] at hneg_deriv; convert hP_diff.hasDerivAt using 1; linarith

private lemma hasDerivAt_connectedDensity_quasiOneDim_sub {κ γ u v : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hv : 0 < v) (huv : u ≠ 0 ∨ v ≠ γ) :
    HasDerivAt (fun κ' ↦ connectedDensity 1 (opfQuasiOneDim κ') γ u v -
      densityQuasiOneDimOneChannel κ' γ u v) 0 κ := by
  set x : ℝ := cartanVar γ u v
  have hx : 1 < x :=
    one_lt_cartanVar hγ hv (fun h ↦ huv.elim (fun hu ↦ hu h.1) (fun hv' ↦ hv' h.2))
  obtain ⟨_, _, _, hLx, hLDκ⟩ :=
    continuousOn_quasiOneDim_box (κ₁ := κ / 2) (κ₂ := κ + 1) (x₁ := x) (x₂ := x)
      (by linarith) hx
  have hslice : Continuous (fun q : ℝ × ℝ ↦ (q.1, (x, q.2))) :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hint_deriv := hasDerivAt_intervalIntegral_of_continuousOn
    (g := fun κ' lam ↦ quasiOneDimLegendreIntegrandDx κ' x lam)
    (g' := fun κ' lam ↦ quasiOneDimLegendreIntegrandDκ κ' x lam)
    (a := κ / 2) (b := κ + 1) (⟨by linarith, by linarith⟩ : κ ∈ Set.Ioo (κ / 2) (κ + 1))
    (hLx.comp hslice.continuousOn fun _ hq ↦ ⟨hq.1, ⟨le_rfl, le_rfl⟩, hq.2⟩)
    (hLDκ.comp hslice.continuousOn fun _ hq ↦ ⟨hq.1, ⟨le_rfl, le_rfl⟩, hq.2⟩)
    fun lam hlam t ⟨ht1, _⟩ ↦ hasDerivAt_quasiOneDimLegendreIntegrandDx_κ (κ := t)
      (by linarith) hx (Set.mem_Ioc.mp hlam).1 (Set.mem_Ioc.mp hlam).2
  have hint_val : (∫ lam in (-1 : ℝ)..1, quasiOneDimLegendreIntegrandDκ κ x lam) =
      -2 * Real.besselI 1 κ * legendreDiffOp (fun t ↦ Real.besselK 0 (quasiOneDimParam κ t)) x := by
    have hcongr : (∫ lam in (-1 : ℝ)..1, quasiOneDimLegendreIntegrandDκ κ x lam) =
        ∫ lam in (-1 : ℝ)..1,
          (-(κ / 2) * legendreDiffOp (fun t ↦ Real.besselK 0 (quasiOneDimParam κ t)) x) *
            Real.besselI 0 (quasiOneDimParam κ lam) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ lam : ℝ, lam ≠ -1 by
        rw [Filter.Eventually, MeasureTheory.mem_ae_iff]; simp] with lam _ hlam
      rw [Set.uIoc_of_le (by norm_num), Set.mem_Ioc] at hlam
      rw [quasiOneDimLegendreIntegrandDκ_eq hκ hx hlam.1 hlam.2]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_besselI_zero_sqrt hκ]
    field_simp [hκ.ne']; ring
  have h1 : HasDerivAt (fun κ' ↦ connectedDensity 1 (opfQuasiOneDim κ') γ u v)
      ((1 / (4 * Real.pi * v ^ 2)) * (-2 * Real.besselI 1 κ *
        legendreDiffOp (fun t ↦ Real.besselK 0 (quasiOneDimParam κ t)) x)) κ := by
    refine ((hint_deriv.const_mul (1 / (4 * Real.pi * v ^ 2))).congr_of_eventuallyEq ?_).congr_deriv
      (by rw [hint_val])
    filter_upwards [Ioi_mem_nhds hκ] with κ' hκ'
    exact connectedDensity_quasiOneDim_eq_integral hκ' hγ hv huv
  have h2 : HasDerivAt (fun κ' ↦ densityQuasiOneDimOneChannel κ' γ u v)
      ((1 / (2 * Real.pi * v ^ 2)) * (-Real.besselI 1 κ *
        legendreDiffOp (fun t ↦ Real.besselK 0 (quasiOneDimParam κ t)) x)) κ := by
    rw [show (fun κ' ↦ densityQuasiOneDimOneChannel κ' γ u v) =
      fun κ' ↦ (1 / (2 * Real.pi * v ^ 2)) * quasiOneDimCartanDensity κ' x from
      funext fun κ' ↦ densityQuasiOneDimOneChannel_def κ' γ u v]
    exact (hasDerivAt_quasiOneDimCartanDensity_kappa hκ hx).const_mul (1 / (2 * Real.pi * v ^ 2))
  convert h1.sub h2 using 1; ring

/-- Eq. `\ref{singlechan1d}` (Appendix B, $\kappa$-invariance): for $\kappa > 0$, $\gamma > 0$,
$v > 0$, $(u, v) \ne (0, \gamma)$, $\rho^{(con)}_{1d, M=1}(u, v) - \rho_{1d, M=1}(u, v)$ has zero
$\kappa$-derivative. -/
theorem deriv_connectedDensity_quasiOneDim_sub_eq_zero {κ γ u v : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hv : 0 < v) (huv : u ≠ 0 ∨ v ≠ γ) :
    deriv (fun κ' ↦ connectedDensity 1 (opfQuasiOneDim κ') γ u v -
      densityQuasiOneDimOneChannel κ' γ u v) κ = 0 :=
  (hasDerivAt_connectedDensity_quasiOneDim_sub hκ hγ hv huv).deriv

private lemma abs_bessel_term {c κ x b : ℝ} {m n k j : ℕ}
    (hκ1 : 1 ≤ κ) (hx : 1 < x) (hb0 : 0 ≤ b) (hbk : b ≤ κ) (hm : m ≤ 2) (hkj : k + j ≤ 3) :
    |c * (κ ^ k * Real.besselK (m : ℝ) (quasiOneDimParam κ x) * b ^ j * Real.besselI (n : ℝ) b)| ≤
      (|c| * (6 * Real.sqrt (Real.pi / 2))) *
        (κ ^ 3 * Real.exp (-((Real.sqrt ((x + 1) / 2) - 1) * κ))) := by
  set sx : ℝ := Real.sqrt ((x + 1) / 2)
  have hsx_gt : 1 < sx := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have ha1 : 1 ≤ quasiOneDimParam κ x := by rw [quasiOneDimParam_def]; nlinarith
  have hK_bnd : 0 ≤ Real.besselK (m : ℝ) (quasiOneDimParam κ x) ∧
      Real.besselK (m : ℝ) (quasiOneDimParam κ x) ≤
        6 * Real.sqrt (Real.pi / 2) * Real.exp (-(κ * sx)) := by
    have hsq : 0 ≤ Real.sqrt (Real.pi / 2) := by positivity
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · obtain ⟨h0, h1⟩ := besselK_zero_le_exp_neg ha1; rw [Nat.cast_zero]
      refine ⟨h0, h1.trans ?_⟩; rw [quasiOneDimParam_def]; nlinarith [Real.exp_nonneg (-(κ * sx))]
    · obtain ⟨h0, h1⟩ := besselK_one_le_exp_neg ha1; rw [Nat.cast_one]
      refine ⟨h0, h1.trans ?_⟩; rw [quasiOneDimParam_def]; nlinarith [Real.exp_nonneg (-(κ * sx))]
    · obtain ⟨h0, h1⟩ := besselK_two_le_exp_neg ha1
      simp only [Nat.cast_ofNat] at h0 h1 ⊢; rw [quasiOneDimParam_def] at h0 h1 ⊢; exact ⟨h0, h1⟩
  obtain ⟨hI0, hI1⟩ := besselI_natCast_nonneg_and_le_exp n hb0
  have hI_le : Real.besselI (n : ℝ) b ≤ Real.exp κ := hI1.trans (Real.exp_le_exp.mpr hbk)
  have hpow : κ ^ k * b ^ j ≤ κ ^ 3 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hbk j) (by positivity)).trans
      ((pow_add κ k j).symm ▸ pow_le_pow_right₀ hκ1 hkj)
  have hexp : Real.exp (-(κ * sx)) * Real.exp κ = Real.exp (-((sx - 1) * κ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnn : 0 ≤ κ ^ k * Real.besselK (m : ℝ) (quasiOneDimParam κ x) *
      b ^ j * Real.besselI (n : ℝ) b := by have := hK_bnd.1; have := hI0; positivity
  rw [abs_mul, abs_of_nonneg hnn]
  refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)).trans (by rw [mul_assoc])
  calc κ ^ k * Real.besselK (m : ℝ) (quasiOneDimParam κ x) * b ^ j * Real.besselI (n : ℝ) b
      = (κ ^ k * b ^ j) * Real.besselK (m : ℝ) (quasiOneDimParam κ x) * Real.besselI (n : ℝ) b := by
        ring
    _ ≤ κ ^ 3 * (6 * Real.sqrt (Real.pi / 2) * Real.exp (-(κ * sx))) * Real.exp κ :=
        mul_le_mul (mul_le_mul hpow hK_bnd.2 hK_bnd.1 (by positivity)) hI_le hI0 (by positivity)
    _ = 6 * Real.sqrt (Real.pi / 2) * (κ ^ 3 * Real.exp (-((sx - 1) * κ))) := by
        rw [← hexp]; ring

private lemma abs_div_pow_le {num numB den denB : ℝ} {k : ℕ}
    (hnum : |num| ≤ numB) (hnumB : 0 ≤ numB) (hdenB : 0 < denB) (hden : denB ≤ den) :
    |num / den ^ k| ≤ numB / denB ^ k := by
  have hden0 : 0 ≤ den := (lt_of_lt_of_le hdenB hden).le
  rw [abs_div, abs_pow, abs_of_pos (lt_of_lt_of_le hdenB hden)]
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (div_le_div_of_nonneg_left hnumB (pow_pos hdenB k) (pow_le_pow_left₀ hdenB.le hden k))

/-- Eq. `\ref{singlechan1d}` (Appendix B, $\kappa \to \infty$ boundary condition): for $\gamma > 0$,
$v > 0$, $(u, v) \ne (0, \gamma)$, $\rho^{(con)}_{1d, M=1}(u, v) - \rho_{1d, M=1}(u, v) \to 0$
as $\kappa \to \infty$. -/
theorem tendsto_connectedDensity_quasiOneDim_sub_atTop {γ u v : ℝ}
    (hγ : 0 < γ) (hv : 0 < v) (huv : u ≠ 0 ∨ v ≠ γ) :
    Filter.Tendsto (fun κ : ℝ ↦ connectedDensity 1 (opfQuasiOneDim κ) γ u v -
      densityQuasiOneDimOneChannel κ γ u v) Filter.atTop (nhds 0) := by
  set x : ℝ := cartanVar γ u v
  have hx : 1 < x :=
    one_lt_cartanVar hγ hv (fun h ↦ huv.elim (fun hu ↦ hu h.1) (fun hv' ↦ hv' h.2))
  set sx : ℝ := Real.sqrt ((x + 1) / 2)
  have hsx_gt : 1 < sx := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  set δ : ℝ := sx - 1
  have hδ : 0 < δ := by linarith
  set K0 : ℝ := 6 * Real.sqrt (Real.pi / 2)
  let M_F : ℝ := K0 * (1 + sx)
  let M_Fx : ℝ := K0 * (1 / (4 * sx) + 1 / 4)
  let M_Fxx : ℝ := K0 * (1 / (16 * sx ^ 2) + 1 / (16 * sx))
  let M_L : ℝ := 2 * |x| * ((M_Fx * (x + 1) + M_F) / (x - 1) ^ 2) +
    |x ^ 2 - 1| * (((M_Fxx * (x + 1) + 2 * M_Fx) / (x - 1) ^ 2) + 2 * M_F / (x - 1) ^ 3)
  set C : ℝ := |1 / (4 * Real.pi * v ^ 2)| * (M_L * 2) +
    |1 / (2 * Real.pi * v ^ 2)| * ((1 / 4) * K0 * (1 + sx))
  refine squeeze_zero_norm' ?_
    (by simpa using (tendsto_pow_mul_exp_neg_mul_atTop 3 hδ).const_mul C)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with κ hκ1
  have hκ : 0 < κ := by linarith
  set E : ℝ := κ ^ 3 * Real.exp (-(δ * κ))
  have hb1 : |(1 / 4 : ℝ) *
      (κ ^ 2 * Real.besselK 0 (quasiOneDimParam κ x) * 1 * Real.besselI 2 κ)| ≤
      ((1 / 4) * K0) * E := by
    have h := abs_bessel_term (c := 1 / 4) (m := 0) (n := 2) (k := 2) (j := 0)
      hκ1 hx hκ.le le_rfl (by omega) (by omega)
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / 4)] at h
    simpa only [Nat.cast_zero, Nat.cast_ofNat, pow_zero] using h
  have hb2 : |(sx / 4) *
      (κ ^ 2 * Real.besselK 1 (quasiOneDimParam κ x) * 1 * Real.besselI 1 κ)| ≤
      ((sx / 4) * K0) * E := by
    have h := abs_bessel_term (c := sx / 4) (m := 1) (n := 1) (k := 2) (j := 0)
      hκ1 hx hκ.le le_rfl (by omega) (by omega)
    rw [abs_of_pos (by positivity : 0 < sx / 4)] at h
    simpa only [Nat.cast_one, pow_zero] using h
  have hP : ‖densityQuasiOneDimOneChannel κ γ u v‖ ≤
      (|1 / (2 * Real.pi * v ^ 2)| * ((1 / 4) * K0 * (1 + sx))) * E := by
    rw [Real.norm_eq_abs, densityQuasiOneDimOneChannel_def, quasiOneDimCartanDensity_def, abs_mul,
      show (κ ^ 2 / 4) * (Real.besselI 2 κ * Real.besselK 0 (quasiOneDimParam κ x) +
        Real.besselI 1 κ * sx * Real.besselK 1 (quasiOneDimParam κ x)) =
        (1 / 4) * (κ ^ 2 * Real.besselK 0 (quasiOneDimParam κ x) * 1 * Real.besselI 2 κ) +
        (sx / 4) * (κ ^ 2 * Real.besselK 1 (quasiOneDimParam κ x) * 1 * Real.besselI 1 κ) by ring]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hb1 hb2))
      (abs_nonneg _)).trans_eq (by ring)
  rw [connectedDensity_quasiOneDim_eq_integral hκ hγ hv huv]
  have hint : ‖∫ lam in (-1 : ℝ)..1, quasiOneDimLegendreIntegrandDx κ x lam‖ ≤ M_L * E * 2 := by
    have h2 : |1 - (-1 : ℝ)| = 2 := by norm_num
    rw [← h2]; refine intervalIntegral.norm_integral_le_of_norm_le_const fun lam hlam ↦ ?_
    rw [Set.uIoc_of_le (by norm_num), Set.mem_Ioc] at hlam
    set b : ℝ := quasiOneDimParam κ lam
    have hb0 : 0 ≤ b := by dsimp [b]; rw [quasiOneDimParam_def]; positivity
    have hbk : b ≤ κ := by
      dsimp [b]; rw [quasiOneDimParam_def]
      have : Real.sqrt ((lam + 1) / 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hlam.2]); nlinarith
    have hB : ∀ {c : ℝ} {m n k j : ℕ}, m ≤ 2 → k + j ≤ 3 →
        |c * (κ ^ k * Real.besselK (m : ℝ) (quasiOneDimParam κ x) *
          b ^ j * Real.besselI (n : ℝ) b)| ≤ (|c| * K0) * E :=
      fun hm hkj ↦ abs_bessel_term hκ1 hx hb0 hbk hm hkj
    have hF_abs : |opfQuasiOneDim κ lam x| ≤ M_F * E := by
      have h01 := hB (c := 1) (m := 0) (n := 1) (k := 0) (j := 1) (by omega) (by omega)
      have h10 := hB (c := sx) (m := 1) (n := 0) (k := 1) (j := 0) (by omega) (by omega)
      rw [abs_one] at h01; rw [abs_of_pos (by linarith : 0 < sx)] at h10
      simp only [Nat.cast_zero, Nat.cast_one, pow_zero, pow_one] at h01 h10
      rw [show opfQuasiOneDim κ lam x =
          1 * (1 * Real.besselK 0 (quasiOneDimParam κ x) * b * Real.besselI 1 b) +
          sx * (κ * Real.besselK 1 (quasiOneDimParam κ x) * 1 * Real.besselI 0 b) from by
        rw [opfQuasiOneDim_def]; dsimp only [b]; rw [quasiOneDimParam_def]; ring]
      exact (abs_add_le _ _).trans ((add_le_add h01 h10).trans_eq (by dsimp [M_F]; ring))
    have hFx_abs : |opfQuasiOneDimDx κ lam x| ≤ M_Fx * E := by
      have h11 := hB (c := -(1 / (4 * sx))) (m := 1) (n := 1) (k := 1) (j := 1)
        (by omega) (by omega)
      have h20 := hB (c := -(1 / 4)) (m := 0) (n := 0) (k := 2) (j := 0) (by omega) (by omega)
      rw [abs_neg, abs_of_pos (by positivity : 0 < 1 / (4 * sx))] at h11
      rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 4)] at h20
      simp only [Nat.cast_zero, Nat.cast_one, pow_zero, pow_one] at h11 h20
      rw [show opfQuasiOneDimDx κ lam x =
          -(1 / (4 * sx)) * (κ * Real.besselK 1 (quasiOneDimParam κ x) * b * Real.besselI 1 b) +
          -(1 / 4) * (κ ^ 2 * Real.besselK 0 (quasiOneDimParam κ x) * 1 * Real.besselI 0 b) from by
        dsimp [opfQuasiOneDimDx, b]; ring]
      exact (abs_add_le _ _).trans ((add_le_add h11 h20).trans_eq (by dsimp [M_Fx]; ring))
    have hFxx_abs : |opfQuasiOneDimDx2 κ lam x| ≤ M_Fxx * E := by
      have h21 := hB (c := 1 / (16 * sx ^ 2)) (m := 2) (n := 1) (k := 2) (j := 1)
        (by omega) (by omega)
      have h30 := hB (c := 1 / (16 * sx)) (m := 1) (n := 0) (k := 3) (j := 0) (by omega) (by omega)
      rw [abs_of_pos (by positivity : 0 < 1 / (16 * sx ^ 2))] at h21
      rw [abs_of_pos (by positivity : 0 < 1 / (16 * sx))] at h30
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one] at h21 h30
      rw [show opfQuasiOneDimDx2 κ lam x = (1 / (16 * sx ^ 2)) *
          (κ ^ 2 * Real.besselK 2 (quasiOneDimParam κ x) * b * Real.besselI 1 b) +
          (1 / (16 * sx)) *
            (κ ^ 3 * Real.besselK 1 (quasiOneDimParam κ x) * 1 * Real.besselI 0 b) from by
        dsimp [opfQuasiOneDimDx2, b]; ring]
      exact (abs_add_le _ _).trans ((add_le_add h21 h30).trans_eq (by dsimp [M_Fxx]; ring))
    have hxl_ge : x - 1 ≤ x - lam := by linarith [hlam.2]
    have hxl_abs : |x - lam| ≤ x + 1 := by rw [abs_of_pos (by linarith)]; linarith [hlam.1]
    have hxl_pos : 0 < x - 1 := by linarith
    have hE_nn : 0 ≤ E := by dsimp [E]; positivity
    have hMF_nn : 0 ≤ M_F := by dsimp [M_F, K0]; positivity
    have hMFx_nn : 0 ≤ M_Fx := by dsimp [M_Fx, K0]; positivity
    have hMFxx_nn : 0 ≤ M_Fxx := by dsimp [M_Fxx, K0]; positivity
    have hnum_Gx : |opfQuasiOneDimDx κ lam x * (x - lam) - opfQuasiOneDim κ lam x| ≤
        (M_Fx * (x + 1) + M_F) * E := by
      rw [sub_eq_add_neg]; refine ((abs_add_le _ _).trans (by rw [abs_mul, abs_neg])).trans ?_
      exact (add_le_add (mul_le_mul hFx_abs hxl_abs (abs_nonneg _) (by positivity))
        hF_abs).trans_eq (by ring)
    have hnum_Gxx : |opfQuasiOneDimDx2 κ lam x * (x - lam) - 2 * opfQuasiOneDimDx κ lam x| ≤
        (M_Fxx * (x + 1) + 2 * M_Fx) * E := by
      rw [sub_eq_add_neg]
      refine ((abs_add_le _ _).trans (by rw [abs_mul, abs_neg, abs_mul, abs_two])).trans ?_
      exact (add_le_add (mul_le_mul hFxx_abs hxl_abs (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left hFx_abs zero_le_two)).trans_eq (by ring)
    have hGx_abs :
        |quasiOneDimIntegrandDx κ x lam| ≤ ((M_Fx * (x + 1) + M_F) / (x - 1) ^ 2) * E := by
      dsimp [quasiOneDimIntegrandDx]
      simpa [div_mul_eq_mul_div] using
        abs_div_pow_le (k := 2) hnum_Gx (by positivity) hxl_pos hxl_ge
    have hGxx_abs : |((opfQuasiOneDimDx2 κ lam x * (x - lam) - 2 * opfQuasiOneDimDx κ lam x) /
        (x - lam) ^ 2) + 2 * opfQuasiOneDim κ lam x / (x - lam) ^ 3| ≤
        (((M_Fxx * (x + 1) + 2 * M_Fx) / (x - 1) ^ 2) + 2 * M_F / (x - 1) ^ 3) * E := by
      have ht1 := abs_div_pow_le (k := 2) hnum_Gxx (by positivity) hxl_pos hxl_ge
      have h2F : |2 * opfQuasiOneDim κ lam x| ≤ 2 * (M_F * E) := by
        rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left hF_abs zero_le_two
      have ht2 := abs_div_pow_le (k := 3) h2F (by positivity) hxl_pos hxl_ge
      exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    rw [Real.norm_eq_abs]; dsimp [quasiOneDimLegendreIntegrandDx]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_mul]
    have hML_step : 2 * |x| * |quasiOneDimIntegrandDx κ x lam| +
        |x ^ 2 - 1| * |((opfQuasiOneDimDx2 κ lam x * (x - lam) - 2 * opfQuasiOneDimDx κ lam x) /
          (x - lam) ^ 2) + 2 * opfQuasiOneDim κ lam x / (x - lam) ^ 3| ≤
        2 * |x| * (((M_Fx * (x + 1) + M_F) / (x - 1) ^ 2) * E) +
        |x ^ 2 - 1| * ((((M_Fxx * (x + 1) + 2 * M_Fx) / (x - 1) ^ 2) +
          2 * M_F / (x - 1) ^ 3) * E) := by gcongr
    exact hML_step.trans_eq (by dsimp [M_L]; ring)
  refine (norm_sub_le _ _).trans ?_; rw [norm_mul, Real.norm_eq_abs]
  change _ * ‖∫ lam in (-1 : ℝ)..1, quasiOneDimLegendreIntegrandDx κ x lam‖ + _ ≤ _
  have hC_step : |1 / (4 * Real.pi * v ^ 2)| *
      ‖∫ lam in (-1 : ℝ)..1, quasiOneDimLegendreIntegrandDx κ x lam‖ +
      ‖densityQuasiOneDimOneChannel κ γ u v‖ ≤
      |1 / (4 * Real.pi * v ^ 2)| * (M_L * E * 2) +
      (|1 / (2 * Real.pi * v ^ 2)| * ((1 / 4) * K0 * (1 + sx))) * E := add_le_add (by gcongr) hP
  exact hC_step.trans_eq (by simp only [C]; ring)

/-- Remark 3 (Eq. `\ref{singlechan1d}`): for a single open channel ($M = 1$) with coupling
$\gamma > 0$, quasi-1D wire parameter $\kappa > 0$, and $v > 0$, $(u, v) \ne (0, \gamma)$, the
connected $\sigma$-model eigenvalue density equals the explicit radial density
$\rho_{1d, M=1}(u, v) = \frac{1}{2\pi v^2} P_0(x_\gamma(u, v))$. -/
theorem connectedDensity_quasiOneDimOneChannel {κ γ u v : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hv : 0 < v) (huv : u ≠ 0 ∨ v ≠ γ) :
    connectedDensity 1 (opfQuasiOneDim κ) γ u v = densityQuasiOneDimOneChannel κ γ u v := by
  let D : ℝ → ℝ := fun κ' ↦
    connectedDensity 1 (opfQuasiOneDim κ') γ u v - densityQuasiOneDimOneChannel κ' γ u v
  have hconst : ∀ {κ₁ κ₂ : ℝ}, κ₁ ∈ Set.Ioi (0 : ℝ) → κ₂ ∈ Set.Ioi (0 : ℝ) → D κ₁ = D κ₂ :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun κ' hκ' ↦ (hasDerivAt_connectedDensity_quasiOneDim_sub hκ' hγ hv
        huv).differentiableAt.differentiableWithinAt)
      (fun κ' hκ' ↦ deriv_connectedDensity_quasiOneDim_sub_eq_zero hκ' hγ hv huv)
  refine sub_eq_zero.mp (tendsto_nhds_unique (f := fun n : ℕ ↦ D (max κ (n : ℝ))) ?_
    ((tendsto_connectedDensity_quasiOneDim_sub_atTop hγ hv huv).comp
      (Filter.tendsto_atTop_mono (fun n ↦ le_max_right κ (n : ℝ)) tendsto_natCast_atTop_atTop)))
  rw [show (fun n : ℕ ↦ D (max κ (n : ℝ))) = fun _ : ℕ ↦ D κ from
    funext fun n ↦ hconst (lt_of_lt_of_le hκ (le_max_left κ (n : ℝ))) hκ]
  exact tendsto_const_nhds

/-- Strict positivity of the single-channel quasi-1D eigenvalue density
$\rho_{1d, M=1}(u, v) > 0$ for all $\kappa > 0$, $\gamma > 0$, and $v > 0$. -/
theorem densityQuasiOneDimOneChannel_pos {κ γ u v : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hv : 0 < v) :
    0 < densityQuasiOneDimOneChannel κ γ u v := by
  rw [densityQuasiOneDimOneChannel_def, quasiOneDimCartanDensity_def]
  dsimp only
  set x : ℝ := cartanVar γ u v
  have hx1 : 1 ≤ x := one_le_cartanVar hγ hv
  have hsx : 0 < Real.sqrt ((x + 1) / 2) := Real.sqrt_pos.mpr (by linarith)
  have ha : 0 < quasiOneDimParam κ x := quasiOneDimParam_pos hκ (by linarith)
  have hI1 : 0 < Real.besselI 1 κ := Real.besselI_pos (by norm_num) hκ
  have hI2 : 0 < Real.besselI 2 κ := Real.besselI_pos (by norm_num) hκ
  have hK0 : 0 < Real.besselK 0 (quasiOneDimParam κ x) := Real.besselK_pos 0 ha
  have hK1 : 0 < Real.besselK 1 (quasiOneDimParam κ x) := Real.besselK_pos 1 ha
  have hpi : 0 < 1 / (2 * Real.pi * v ^ 2) := by positivity
  have hcore : 0 < (κ ^ 2 / 4) * (Real.besselI 2 κ * Real.besselK 0 (quasiOneDimParam κ x) +
      Real.besselI 1 κ * Real.sqrt ((x + 1) / 2) * Real.besselK 1 (quasiOneDimParam κ x)) := by
    positivity
  exact mul_pos hpi hcore

/-- Joint non-vacuity witness for `connectedDensity_quasiOneDimOneChannel` and
`densityQuasiOneDimOneChannel_pos` at $(\kappa, \gamma, u, v) = (1, 1, 1, 1)$. -/
theorem quasiOneDimOneChannel_witness :
    (0 < (1 : ℝ) ∧ ((1 : ℝ) ≠ 0 ∨ (1 : ℝ) ≠ 1)) ∧
      connectedDensity 1 (opfQuasiOneDim 1) 1 1 1 = densityQuasiOneDimOneChannel 1 1 1 1 ∧
      0 < densityQuasiOneDimOneChannel 1 1 1 1 :=
  ⟨⟨zero_lt_one, Or.inl one_ne_zero⟩,
    connectedDensity_quasiOneDimOneChannel zero_lt_one zero_lt_one zero_lt_one (Or.inl one_ne_zero),
    densityQuasiOneDimOneChannel_pos zero_lt_one zero_lt_one zero_lt_one⟩

end

end Papers.arxiv_2308_05682
