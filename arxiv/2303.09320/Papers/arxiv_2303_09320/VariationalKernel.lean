module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Helffer, "Stability estimates for
   semigroups in the Banach case", arXiv:2303.09320, https://arxiv.org/abs/2303.09320, DOI:
   https://doi.org/10.1007/s00028-024-00958-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09320.Defs
public import Papers.arxiv_2303_09320.SobolevDefs
public import Papers.arxiv_2303_09320.VariationalInf

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Kernel Ratio Infimum and Carathéodory Extremal Identity

Extended-real and real kernel ratios $K^p(b, \theta, v)$, infimum $K^p_{\inf}(b, \theta)$,
Hölder lower bound, Carathéodory ODE optimizer existence, and Lemma `\ref{prop3.12}`
(`\eqref{idkinfbtheta}`) for B. Helffer, *Stability estimates for semigroups in the Banach case*
(`main.tex`, Section 4.3).

## Main declarations

* `Papers.arxiv_2303_09320.kernelRatioDenom`, `Papers.arxiv_2303_09320.eKernelRatio`,
  `Papers.arxiv_2303_09320.eKernelRatioInf`: denominator integral and extended-real kernel ratio
  infimum on $\mathcal{H}^{b,q}$.
* `Papers.arxiv_2303_09320.exists_sobolevH_kernelRatio_eq`: existence of the normalized
  Carathéodory ODE optimizer $v \in \mathcal{H}^{b,q}$ attaining the Hölder bound.
* `Papers.arxiv_2303_09320.eKernelRatioInf_eq_ofReal_inv_integral`,
  `Papers.arxiv_2303_09320.kernelRatioInf_eq_of_forall_denom_pos`,
  `Papers.arxiv_2303_09320.kernelRatioInf_eq_of_ae_lt`,
  `Papers.arxiv_2303_09320.kernelRatioInf_le_inv_rpow`: Lemma `\ref{prop3.12}`
  (`\eqref{idkinfbtheta}`).

## Source correspondence (`main.tex`)

* Section 4.3, Lemma `\ref{prop3.12}`, `\eqref{Kbthetav}`, `\eqref{idkinfbtheta}` (ll. 677–736):
  `kernelRatioDenom`, `eKernelRatio`, `eKernelRatioInf`, `exists_sobolevH_kernelRatio_eq`,
  `eKernelRatioInf_eq_ofReal_inv_integral`, `kernelRatioInf_eq_of_forall_denom_pos`,
  `kernelRatioInf_eq_of_ae_lt`, `kernelRatioInf_le_inv_rpow`.

## Formalization Notes

See `README.md#formalization-notes` (Section 4.3, Lemma `\ref{prop3.12}`: the non-degeneracy
hypothesis is $\theta - |\theta'| \not\equiv 0$ rather than $\theta - \theta' \not\equiv 0$, as
shown by $\theta(s) = e^{b - s} \in \mathcal{G}^{b,p}$).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_09320

private lemma memLp_ofReal_of_integrableOn_rpow {p : ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (hp : 0 < p) (hf_meas : AEStronglyMeasurable f (volume.restrict s))
    (hf_int : IntegrableOn (fun x ↦ ‖f x‖ ^ p) s volume) :
    MemLp f (ENNReal.ofReal p) (volume.restrict s) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  refine (memLp_norm_rpow_iff (p := ENNReal.ofReal p) (q := ENNReal.ofReal p)
    hf_meas hp0 ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.div_self hp0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  exact memLp_one_iff_integrable.mpr hf_int

/-! ### Section 1: Kernel ratio definitions and Hölder lower bound -/

/-- Denominator integral appearing in `kernelRatio hb m θ v`:
$\int_0^b (|\theta(s)|^p - |\theta'(s)|^p)_+^{1/p} (|v'(s)|^q - |v(s)|^q)_+^{1/q}\,ds$. -/
def kernelRatioDenom {b p : ℝ} (hb : 0 < b) (θ : IntervalW1p 0 b p)
    (v : IntervalW1p 0 b p.conjExponent) : ℝ :=
  ∫ s in Ioo 0 b,
    max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 ^ (1 / p) *
      max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 ^
        (1 / p.conjExponent)

/-- Equational unfolding of `kernelRatioDenom`. -/
theorem kernelRatioDenom_def {b p : ℝ} (hb : 0 < b) (θ : IntervalW1p 0 b p)
    (v : IntervalW1p 0 b p.conjExponent) :
    kernelRatioDenom hb θ v = ∫ s in Ioo 0 b,
      max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 ^ (1 / p) *
        max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 ^
          (1 / p.conjExponent) := by rw [kernelRatioDenom]

/-- Extended-real ($\mathbb{R}_{\ge 0}^\infty$) kernel ratio avoiding Lean's real totalization
`x / 0 = 0` when the denominator vanishes. -/
def eKernelRatio {b p : ℝ} (hb : 0 < b) (m : ℝ → ℝ) (θ : IntervalW1p 0 b p)
    (v : IntervalW1p 0 b p.conjExponent) : ℝ≥0∞ :=
  ENNReal.ofReal ((∫ s in Ioo 0 b,
    max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 *
      m s ^ p.conjExponent) ^ (1 / p.conjExponent)) /
    ENNReal.ofReal (kernelRatioDenom hb θ v)

/-- Equational unfolding of `eKernelRatio`. -/
theorem eKernelRatio_def {b p : ℝ} (hb : 0 < b) (m : ℝ → ℝ) (θ : IntervalW1p 0 b p)
    (v : IntervalW1p 0 b p.conjExponent) :
    eKernelRatio hb m θ v =
      ENNReal.ofReal ((∫ s in Ioo 0 b,
        max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 *
          m s ^ p.conjExponent) ^ (1 / p.conjExponent)) /
        ENNReal.ofReal (kernelRatioDenom hb θ v) := by rw [eKernelRatio]

/-- Extended-real infimum $\inf_{v \in \mathcal{H}^{b,q}} K^p(b, \theta, v)$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
def eKernelRatioInf {b p : ℝ} (hb : 0 < b) (m : ℝ → ℝ) (θ : IntervalW1p 0 b p) : ℝ≥0∞ :=
  ⨅ v : sobolevH (p := p.conjExponent) hb, eKernelRatio hb m θ v.1

/-- Equational unfolding of `eKernelRatioInf`. -/
theorem eKernelRatioInf_def {b p : ℝ} (hb : 0 < b) (m : ℝ → ℝ) (θ : IntervalW1p 0 b p) :
    eKernelRatioInf hb m θ =
      ⨅ v : sobolevH (p := p.conjExponent) hb, eKernelRatio hb m θ v.1 := by rw [eKernelRatioInf]

/-- Rewriting `kernelRatio` as numerator divided by `kernelRatioDenom`. -/
theorem kernelRatio_eq_div_kernelRatioDenom {b p : ℝ} (hb : 0 < b) (m : ℝ → ℝ)
    (θ : IntervalW1p 0 b p) (v : IntervalW1p 0 b p.conjExponent) :
    kernelRatio hb m θ v =
      (∫ s in Ioo 0 b,
        max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 *
          m s ^ p.conjExponent) ^ (1 / p.conjExponent) / kernelRatioDenom hb θ v := by
  rw [kernelRatio_def, kernelRatioDenom_def]

/-- Nonnegativity of `kernelRatioDenom`. -/
theorem kernelRatioDenom_nonneg {b p : ℝ} (hb : 0 < b) (θ : IntervalW1p 0 b p)
    (v : IntervalW1p 0 b p.conjExponent) : 0 ≤ kernelRatioDenom hb θ v :=
  setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg (le_max_right _ 0) _) (Real.rpow_nonneg (le_max_right _ 0) _)

private lemma ae_deriv_expNeg_mul_w1pRep {b q : ℝ} (hb : 0 < b) (v : IntervalW1p 0 b q) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 b),
      HasDerivAt (fun r ↦ Real.exp (-r) * w1pRep hb v r)
        (Real.exp (-s) * (w1pDeriv v s - w1pRep hb v s)) s := by
  filter_upwards [ae_hasDerivAt_w1pRep hb v] with s hs
  have hexp : HasDerivAt (fun r ↦ Real.exp (-r)) (Real.exp (-s) * -1) s :=
    (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
  convert hexp.mul hs using 1; ring

private lemma deriv_eq_rep_implies_zero_end {b q : ℝ} (hb : 0 < b) {v : IntervalW1p 0 b q}
    (hv0 : w1pRep hb v 0 = 0)
    (hdiff : ∀ᵐ s ∂volume.restrict (Ioo 0 b), w1pDeriv v s = w1pRep hb v s) :
    w1pRep hb v b = 0 := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s) * w1pRep hb v s
  have hg_ac : AbsolutelyContinuousOnInterval g 0 b :=
    ((Real.contDiff_exp.comp contDiff_neg).contDiffOn.absolutelyContinuousOnInterval).mul
      (absolutelyContinuousOnInterval_w1pRep hb v)
  have hftc : ∫ s in (0 : ℝ)..b, deriv g s = g b - g 0 := hg_ac.integral_deriv_eq_sub
  have hzero : ∫ s in (0 : ℝ)..b, deriv g s = 0 := by
    rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_deriv_expNeg_mul_w1pRep hb v, hdiff] with s hd hds
    rw [hd.deriv, hds, sub_self, mul_zero]; rfl
  have hg0 : g 0 = 0 := by simp [g, hv0]
  have hgb : g b = 0 := by linarith
  exact (mul_eq_zero.mp hgb).resolve_left (Real.exp_pos _).ne'

/-- For every $v \in \mathcal{H}^{b, q}$ ($1 < q$) and continuous positive $m$ on $[0, b]$, the
weighted numerator integral $\int_0^b (|v'|^q - |v|^q)_+ m^q\,ds$ is strictly positive. -/
theorem kernelRatio_num_pos_of_mem_sobolevH {b q : ℝ} (hb : 0 < b) (hq : 1 < q) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 b)) (hm_pos : ∀ s ∈ Icc 0 b, 0 < m s)
    {v : IntervalW1p 0 b q} (hv : v ∈ sobolevH (p := q) hb) :
    0 < ∫ s in Ioo 0 b, max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 * m s ^ q := by
  rw [mem_sobolevH_iff, mem_sobolevWST_iff] at hv
  have hint := integrableOn_weighted_max_diff hb hq.le hm_cont
    (fun s hs ↦ (hm_pos s hs).le) v
  have hint' : IntegrableOn
      (fun s ↦ max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 * m s ^ q)
      (Ioo 0 b) volume := by
    simpa only [mul_comm] using hint
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 b)]
      fun s ↦ max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 * m s ^ q :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
      mul_nonneg (le_max_right _ 0) (Real.rpow_nonneg (hm_pos s (Ioo_subset_Icc_self hs)).le q)
  by_contra hnot
  have hle0 : ∫ s in Ioo 0 b, max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 * m s ^ q ≤ 0 :=
    not_lt.mp hnot
  have hzero : ∫ s in Ioo 0 b, max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 * m s ^ q = 0 :=
    le_antisymm hle0 (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (le_max_right _ 0) (Real.rpow_nonneg (hm_pos s (Ioo_subset_Icc_self hs)).le q))
  have hae_zero : (fun s ↦ max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 * m s ^ q) =ᵐ[
      volume.restrict (Ioo 0 b)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hint').mp hzero
  have hdiff_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 b), w1pDeriv v s = w1pRep hb v s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_zero, hv.2]
      with s hs hzs ⟨h0, hle⟩
    have hm_s_pos : 0 < m s ^ q := Real.rpow_pos_of_pos (hm_pos s (Ioo_subset_Icc_self hs)) q
    have hmax0 : max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 = 0 :=
      (mul_eq_zero.mp hzs).resolve_right hm_s_pos.ne'
    have hpow_eq : |w1pDeriv v s| ^ q = |w1pRep hb v s| ^ q := by
      have h1 : |w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q ≤ 0 := max_eq_right_iff.mp hmax0
      have h2 : |w1pRep hb v s| ^ q ≤ |w1pDeriv v s| ^ q := by
        rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hle)]
        exact Real.rpow_le_rpow h0 hle (by linarith)
      linarith
    have habs_eq : |w1pDeriv v s| = |w1pRep hb v s| :=
      (Real.rpow_left_inj (abs_nonneg _) (abs_nonneg _) (by linarith)).mp hpow_eq
    rwa [abs_of_nonneg (h0.trans hle), abs_of_nonneg h0] at habs_eq
  have hvb : w1pRep hb v b = 0 := deriv_eq_rep_implies_zero_end hb hv.1.1 hdiff_ae
  have hvb1 : w1pRep hb v b = 1 := hv.1.2
  linarith

private lemma kernelRatio_holder_ineq {b p : ℝ} (hb : 0 < b) (hp : 1 < p) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 b)) (hm_pos : ∀ s ∈ Icc 0 b, 0 < m s)
    (θ : IntervalW1p 0 b p) (v : IntervalW1p 0 b p.conjExponent) :
    kernelRatioDenom hb θ v ≤
      (∫ s in Ioo 0 b, max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 / m s ^ p) ^ (1 / p) *
      (∫ s in Ioo 0 b,
        max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 *
          m s ^ p.conjExponent) ^ (1 / p.conjExponent) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < p.conjExponent := hpq.symm.pos
  let q := p.conjExponent
  let f₁ : ℝ → ℝ := fun s ↦
    (1 / m s) * max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 ^ (1 / p)
  let f₂ : ℝ → ℝ := fun s ↦
    max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 ^ (1 / q) * m s
  have hm_inv_cont : ContinuousOn (fun s ↦ 1 / m s) (Icc 0 b) :=
    (continuousOn_const (c := (1 : ℝ))).div hm_cont fun s hs ↦ (hm_pos s hs).ne'
  obtain ⟨Minv, hMinv⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_inv_cont
  have hMinv_nn : 0 ≤ Minv := (norm_nonneg _).trans (hMinv 0 (left_mem_Icc.mpr hb.le))
  obtain ⟨Mm, hMm⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
  have hMm_nn : 0 ≤ Mm := (norm_nonneg _).trans (hMm 0 (left_mem_Icc.mpr hb.le))
  have hf₁_mem : MemLp f₁ (ENNReal.ofReal p) (volume.restrict (Ioo 0 b)) := by
    have hθ_rep := integrableOn_abs_rpow_w1pRep_Ioo hb hp0 θ
    have hθ_der := integrableOn_abs_rpow_w1pDeriv_Ioo hp.le θ
    have hf₁_meas : AEStronglyMeasurable f₁ (volume.restrict (Ioo 0 b)) :=
      ((hm_inv_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
        ((continuous_id.rpow_const fun _ ↦
          Or.inr (one_div_nonneg.mpr hp0.le)).comp_aestronglyMeasurable
          (continuous_max.comp_aestronglyMeasurable
            ((hθ_rep.aestronglyMeasurable.sub hθ_der.aestronglyMeasurable).prodMk
              aestronglyMeasurable_const)))
    refine memLp_ofReal_of_integrableOn_rpow hp0 hf₁_meas ?_
    have hdom : IntegrableOn (fun s ↦ Minv ^ p * (|w1pRep hb θ s| ^ p + |w1pDeriv θ s| ^ p))
        (Ioo 0 b) volume := (hθ_rep.add hθ_der).const_mul _
    refine Integrable.mono' hdom ((continuous_id.rpow_const
      fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable hf₁_meas.norm)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
    have hms := hm_pos s (Ioo_subset_Icc_self hs)
    have hf₁_nn : 0 ≤ f₁ s :=
      mul_nonneg (one_div_nonneg.mpr hms.le) (Real.rpow_nonneg (le_max_right _ 0) _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg hf₁_nn,
      Real.mul_rpow (one_div_nonneg.mpr hms.le) (Real.rpow_nonneg (le_max_right _ 0) _),
      ← Real.rpow_mul (le_max_right _ 0), one_div_mul_cancel hp0.ne', Real.rpow_one]
    have h1m_le : (1 / m s) ^ p ≤ Minv ^ p := by
      have h1 : 1 / m s ≤ Minv := by
        simpa only [Real.norm_of_nonneg (one_div_pos.mpr hms).le] using
          hMinv s (Ioo_subset_Icc_self hs)
      exact Real.rpow_le_rpow (one_div_nonneg.mpr hms.le) h1 hp0.le
    have hmax_le : max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 ≤
        |w1pRep hb θ s| ^ p + |w1pDeriv θ s| ^ p := by
      rw [max_le_iff]
      refine ⟨?_,
        add_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) p)⟩
      linarith [Real.rpow_nonneg (abs_nonneg (w1pDeriv θ s)) p]
    exact mul_le_mul h1m_le hmax_le (le_max_right _ 0) (Real.rpow_nonneg hMinv_nn p)
  have hf₂_mem : MemLp f₂ (ENNReal.ofReal q) (volume.restrict (Ioo 0 b)) := by
    have hv_rep := integrableOn_abs_rpow_w1pRep_Ioo hb hq0 v
    have hv_der := integrableOn_abs_rpow_w1pDeriv_Ioo hpq.symm.lt.le v
    have hf₂_meas : AEStronglyMeasurable f₂ (volume.restrict (Ioo 0 b)) :=
      ((continuous_id.rpow_const fun _ ↦
        Or.inr (one_div_nonneg.mpr hq0.le)).comp_aestronglyMeasurable
        (continuous_max.comp_aestronglyMeasurable
          ((hv_der.aestronglyMeasurable.sub hv_rep.aestronglyMeasurable).prodMk
            aestronglyMeasurable_const))).mul
        ((hm_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    refine memLp_ofReal_of_integrableOn_rpow hq0 hf₂_meas ?_
    have hdom : IntegrableOn (fun s ↦ (|w1pDeriv v s| ^ q + |w1pRep hb v s| ^ q) * Mm ^ q)
        (Ioo 0 b) volume := (hv_der.add hv_rep).mul_const _
    refine Integrable.mono' hdom ((continuous_id.rpow_const
      fun _ ↦ Or.inr hq0.le).comp_aestronglyMeasurable hf₂_meas.norm)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
    have hms := hm_pos s (Ioo_subset_Icc_self hs)
    have hf₂_nn : 0 ≤ f₂ s := mul_nonneg (Real.rpow_nonneg (le_max_right _ 0) _) hms.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg hf₂_nn, Real.mul_rpow (Real.rpow_nonneg (le_max_right _ 0) _) hms.le,
      ← Real.rpow_mul (le_max_right _ 0), one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hm_le : m s ^ q ≤ Mm ^ q := by
      have h1 : m s ≤ Mm := by
        simpa only [Real.norm_of_nonneg hms.le] using hMm s (Ioo_subset_Icc_self hs)
      exact Real.rpow_le_rpow hms.le h1 hq0.le
    have hmax_le : max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 ≤
        |w1pDeriv v s| ^ q + |w1pRep hb v s| ^ q := by
      rw [max_le_iff]
      refine ⟨?_,
        add_nonneg (Real.rpow_nonneg (abs_nonneg _) q) (Real.rpow_nonneg (abs_nonneg _) q)⟩
      linarith [Real.rpow_nonneg (abs_nonneg (w1pRep hb v s)) q]
    exact mul_le_mul hmax_le hm_le (Real.rpow_nonneg hms.le q)
      (add_nonneg (Real.rpow_nonneg (abs_nonneg _) q) (Real.rpow_nonneg (abs_nonneg _) q))
  have hf₁_nn : 0 ≤ᵐ[volume.restrict (Ioo 0 b)] f₁ :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
      mul_nonneg (one_div_nonneg.mpr (hm_pos s (Ioo_subset_Icc_self hs)).le)
        (Real.rpow_nonneg (le_max_right _ 0) _)
  have hf₂_nn : 0 ≤ᵐ[volume.restrict (Ioo 0 b)] f₂ :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (le_max_right _ 0) _) (hm_pos s (Ioo_subset_Icc_self hs)).le
  have hholder :=
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf₁_nn hf₂_nn hf₁_mem hf₂_mem
  have heq_lhs : kernelRatioDenom hb θ v = ∫ s in Ioo 0 b, f₁ s * f₂ s := by
    rw [kernelRatioDenom_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hms := (hm_pos s (Ioo_subset_Icc_self hs)).ne'
    dsimp only [f₁, f₂, q]
    field_simp [hms]
  have heq_p : ∫ s in Ioo 0 b, f₁ s ^ p =
      ∫ s in Ioo 0 b, max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 / m s ^ p := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hms := hm_pos s (Ioo_subset_Icc_self hs)
    dsimp only [f₁]
    rw [Real.mul_rpow (one_div_nonneg.mpr hms.le) (Real.rpow_nonneg (le_max_right _ 0) _),
      ← Real.rpow_mul (le_max_right _ 0), one_div_mul_cancel hp0.ne', Real.rpow_one,
      one_div, Real.inv_rpow hms.le, inv_mul_eq_div]
  have heq_q : ∫ s in Ioo 0 b, f₂ s ^ q =
      ∫ s in Ioo 0 b, max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 * m s ^ q := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hms := hm_pos s (Ioo_subset_Icc_self hs)
    dsimp only [f₂]
    rw [Real.mul_rpow (Real.rpow_nonneg (le_max_right _ 0) _) hms.le,
      ← Real.rpow_mul (le_max_right _ 0), one_div_mul_cancel hq0.ne', Real.rpow_one]
  rwa [← heq_lhs, heq_p, heq_q] at hholder

private lemma integral_theta_eq_integral_max_of_mem_sobolevG {b p : ℝ} (hb : 0 < b) (hp : 0 < p)
    {m : ℝ → ℝ} (θ : IntervalW1p 0 b p) (hθ : θ ∈ sobolevG (p := p) hb) :
    ∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p =
      ∫ s in Ioo 0 b, max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 / m s ^ p := by
  have hθ' := (mem_sobolevG_iff.mp hθ).2
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  rw [← ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hθ'] with s hs hder
  have hrep_nn := w1pRep_nonneg_of_mem_sobolevG hθ (Ioo_subset_Icc_self hs)
  have hpow_le : |w1pDeriv θ s| ^ p ≤ w1pRep hb θ s ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) hder hp.le
  rw [abs_of_nonneg hrep_nn, max_eq_left (sub_nonneg.mpr hpow_le)]

/-- Lower bound for `kernelRatio` (`\eqref{Kbthetav}`) via Hölder's inequality whenever the
denominator is strictly positive. -/
theorem kernelRatio_ge_of_denom_pos {b p : ℝ} (hb : 0 < b) (hp : 1 < p) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 b)) (hm_pos : ∀ s ∈ Icc 0 b, 0 < m s)
    {θ : IntervalW1p 0 b p} (hθ : θ ∈ sobolevG (p := p) hb)
    (hθ_pos : 0 < ∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p)
    (v : IntervalW1p 0 b p.conjExponent) (hdenom : 0 < kernelRatioDenom hb θ v) :
    1 / (∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p) ^ (1 / p) ≤
      kernelRatio hb m θ v := by
  have hp0 : 0 < p := by linarith
  have hholder := kernelRatio_holder_ineq hb hp hm_cont hm_pos θ v
  rw [← integral_theta_eq_integral_max_of_mem_sobolevG hb hp0 θ hθ] at hholder
  set J := ∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p
  have hJp_pos : 0 < J ^ (1 / p) := Real.rpow_pos_of_pos hθ_pos _
  rw [kernelRatio_eq_div_kernelRatioDenom, one_div, le_div_iff₀ hdenom, inv_mul_le_iff₀ hJp_pos]
  exact hholder

/-- Extended-real lower bound for `eKernelRatio` valid for all $v \in \mathcal{H}^{b,q}$ without
excluding vanishing denominators. -/
theorem eKernelRatio_ge {b p : ℝ} (hb : 0 < b) (hp : 1 < p) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 b)) (hm_pos : ∀ s ∈ Icc 0 b, 0 < m s)
    {θ : IntervalW1p 0 b p} (hθ : θ ∈ sobolevG (p := p) hb)
    (hθ_pos : 0 < ∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p)
    {v : IntervalW1p 0 b p.conjExponent} (hv : v ∈ sobolevH (p := p.conjExponent) hb) :
    ENNReal.ofReal
        (1 / (∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p) ^ (1 / p)) ≤
      eKernelRatio hb m θ v := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  rcases eq_or_lt_of_le (kernelRatioDenom_nonneg hb θ v) with h0 | hpos
  · have hnum_pos : 0 < (∫ s in Ioo 0 b,
        max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 *
          m s ^ p.conjExponent) ^ (1 / p.conjExponent) :=
      Real.rpow_pos_of_pos
        (kernelRatio_num_pos_of_mem_sobolevH hb hpq.symm.lt hm_cont hm_pos hv) _
    rw [eKernelRatio_def, ← h0, ENNReal.ofReal_zero,
      ENNReal.div_zero (ENNReal.ofReal_pos.mpr hnum_pos).ne']
    exact le_top
  · have hreal := kernelRatio_ge_of_denom_pos hb hp hm_cont hm_pos hθ hθ_pos v hpos
    rw [kernelRatio_eq_div_kernelRatioDenom] at hreal
    rw [eKernelRatio_def, ← ENNReal.ofReal_div_of_pos hpos]
    exact ENNReal.ofReal_le_ofReal hreal

/-! ### Section 2: Carathéodory ODE optimizer and Lemma `\ref{prop3.12}` -/

private lemma lipschitz_rpow_max_plus {q a x y : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) :
    |(max x 0 ^ q + a) ^ (1 / q) - (max y 0 ^ q + a) ^ (1 / q)| ≤ |x - y| := by
  have hq0 : 0 < q := by linarith
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  have h_le : ∀ u v : ℝ, u ≤ v →
      (max v 0 ^ q + a) ^ (1 / q) - (max u 0 ^ q + a) ^ (1 / q) ≤ v - u := by
    intro u v huv
    let x₁ : ℝ := max u 0
    let y₁ : ℝ := max v 0
    have hx₁ : 0 ≤ x₁ := le_max_right _ 0
    have hxy₁ : x₁ ≤ y₁ := max_le_max huv le_rfl
    let δ : ℝ := y₁ - x₁
    have hδ : 0 ≤ δ := sub_nonneg.mpr hxy₁
    have hδ_le : δ ≤ v - u := by
      dsimp only [δ, x₁, y₁]
      rcases le_total 0 u with hu0 | hu0 <;> rcases le_total 0 v with hv0 | hv0 <;>
        simp [hu0, hv0] <;> linarith
    let uVec : PiLp (ENNReal.ofReal q) (fun _ : Fin 2 ↦ ℝ) :=
      WithLp.toLp (ENNReal.ofReal q) ![x₁, a ^ (1 / q)]
    let vVec : PiLp (ENNReal.ofReal q) (fun _ : Fin 2 ↦ ℝ) :=
      WithLp.toLp (ENNReal.ofReal q) ![δ, 0]
    have hu_norm : ‖uVec‖ = (x₁ ^ q + a) ^ (1 / q) := by
      rw [PiLp.norm_eq_sum (by rw [ENNReal.toReal_ofReal hq0.le]; exact hq0),
        ENNReal.toReal_ofReal hq0.le, Fin.sum_univ_two]
      simp only [uVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_of_nonneg hx₁, Real.norm_of_nonneg (Real.rpow_nonneg ha _),
        ← Real.rpow_mul ha, one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hv_norm : ‖vVec‖ = δ := by
      rw [PiLp.norm_eq_sum (by rw [ENNReal.toReal_ofReal hq0.le]; exact hq0),
        ENNReal.toReal_ofReal hq0.le, Fin.sum_univ_two]
      simp only [vVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_of_nonneg hδ, norm_zero, Real.zero_rpow hq0.ne', add_zero,
        ← Real.rpow_mul hδ, mul_one_div_cancel hq0.ne', Real.rpow_one]
    have huv_norm : ‖uVec + vVec‖ = (y₁ ^ q + a) ^ (1 / q) := by
      rw [PiLp.norm_eq_sum (by rw [ENNReal.toReal_ofReal hq0.le]; exact hq0),
        ENNReal.toReal_ofReal hq0.le, Fin.sum_univ_two]
      have h0 : x₁ + δ = y₁ := by dsimp only [δ]; ring
      have h1 : a ^ (1 / q) + 0 = a ^ (1 / q) := add_zero _
      simp only [uVec, vVec, PiLp.add_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, h0, h1, Real.norm_of_nonneg (hx₁.trans hxy₁),
        Real.norm_of_nonneg (Real.rpow_nonneg ha _), ← Real.rpow_mul ha,
        one_div_mul_cancel hq0.ne', Real.rpow_one]
    have htri := norm_add_le uVec vVec
    rw [huv_norm, hu_norm, hv_norm] at htri
    exact (sub_le_iff_le_add'.mpr htri).trans hδ_le
  have hmono : ∀ u v : ℝ, u ≤ v →
      (max u 0 ^ q + a) ^ (1 / q) ≤ (max v 0 ^ q + a) ^ (1 / q) := fun u v huv ↦
    Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (le_max_right _ 0) q) ha)
      (add_le_add (Real.rpow_le_rpow (le_max_right _ 0) (max_le_max huv le_rfl) hq0.le) le_rfl)
      (one_div_nonneg.mpr hq0.le)
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr (hmono x y hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h_le x y hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono y x hyx)), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h_le y x hyx

private lemma exists_caratheodory_rpow_sol {b q : ℝ} (hb : 0 < b) (hq : 1 < q) {g : ℝ → ℝ}
    (hg_nn : ∀ s, 0 ≤ g s) (hg_int : IntegrableOn g (Ioo 0 b) volume) :
    ∃ (w : ℝ → ℝ) (W : IntervalW1p 0 b q),
      ContinuousOn w (Icc 0 b) ∧ w 0 = 0 ∧ MonotoneOn w (Icc 0 b) ∧
        (∀ s ∈ Icc 0 b, 0 ≤ w s) ∧
        (∀ s ∈ Icc 0 b, w s = ∫ r in (0 : ℝ)..s, (w r ^ q + g r) ^ (1 / q)) ∧
        (∀ s ∈ Icc 0 b, w1pRep hb W s = w s) ∧
        w1pDeriv W =ᵐ[volume.restrict (Ioo 0 b)] fun s ↦ (w s ^ q + g s) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hq_nn : 0 ≤ q := hq0.le
  have h1q_nn : 0 ≤ 1 / q := one_div_nonneg.mpr hq_nn
  have h1q_le : 1 / q ≤ 1 := div_le_one_of_le₀ hq.le hq_nn
  let C := C(Icc 0 b, ℝ)
  have h_integrand : ∀ (w : C) (s : ℝ), s ∈ Icc 0 b →
      IntervalIntegrable (fun r ↦ (max (w (projIcc 0 b hb.le r)) 0 ^ q + g r) ^ (1 / q))
        volume 0 s := by
    intro w s hs
    have hmeas : AEStronglyMeasurable
        (fun r ↦ (max (w (projIcc 0 b hb.le r)) 0 ^ q + g r) ^ (1 / q))
        (volume.restrict (Ioo 0 b)) := by
      have hw_cont : Continuous (fun r ↦ max (w (projIcc 0 b hb.le r)) 0 ^ q) :=
        ((w.continuous.comp continuous_projIcc).max continuous_const).rpow_const
          fun _ ↦ Or.inr hq_nn
      exact (continuous_id.rpow_const fun _ ↦ Or.inr h1q_nn).comp_aestronglyMeasurable
        ((hw_cont.aestronglyMeasurable).add hg_int.aestronglyMeasurable)
    have hint_ioo : IntegrableOn
        (fun r ↦ (max (w (projIcc 0 b hb.le r)) 0 ^ q + g r) ^ (1 / q)) (Ioo 0 b) volume := by
      have hdom : IntegrableOn (fun r ↦ ‖w‖ + 1 + g r) (Ioo 0 b) volume :=
        (integrableOn_const (by simp)).add hg_int
      refine Integrable.mono' hdom hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun r _ ↦ ?_)
      have hmax_nn : 0 ≤ max (w (projIcc 0 b hb.le r)) 0 := le_max_right _ 0
      rw [Real.norm_of_nonneg
        (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hmax_nn q) (hg_nn r)) _)]
      have h1 : (max (w (projIcc 0 b hb.le r)) 0 ^ q + g r) ^ (1 / q) ≤
          (max (w (projIcc 0 b hb.le r)) 0 ^ q) ^ (1 / q) + g r ^ (1 / q) :=
        Real.rpow_add_le_add_rpow (Real.rpow_nonneg hmax_nn q) (hg_nn r) h1q_nn h1q_le
      have h2 : (max (w (projIcc 0 b hb.le r)) 0 ^ q) ^ (1 / q) ≤ ‖w‖ := by
        rw [← Real.rpow_mul hmax_nn, mul_one_div_cancel hq0.ne', Real.rpow_one]
        exact max_le (le_trans (le_abs_self _) (w.norm_coe_le_norm _)) (norm_nonneg w)
      have h3 : g r ^ (1 / q) ≤ 1 + g r := by
        rcases le_or_gt (g r) 1 with hg1 | hg1
        · linarith [Real.rpow_le_one (hg_nn r) hg1 h1q_nn, hg_nn r]
        · have hpow := Real.rpow_le_rpow_of_exponent_le hg1.le h1q_le
          rw [Real.rpow_one] at hpow
          linarith
      linarith
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr hint_ioo).mono_set
      (by rw [uIcc_of_le hs.1, uIcc_of_le hb.le]; exact Icc_subset_Icc_right hs.2)
  let T_fun : C → ℝ → ℝ := fun w s ↦
    ∫ r in (0 : ℝ)..s, (max (w (projIcc 0 b hb.le r)) 0 ^ q + g r) ^ (1 / q)
  have hT_lip_ac : ∀ w : C, AbsolutelyContinuousOnInterval (T_fun w) 0 b := fun w ↦
    (h_integrand w b (right_mem_Icc.mpr hb.le)).absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc
  let T : C → C := fun w ↦
    ⟨fun s ↦ T_fun w s.1,
      (uIcc_of_le hb.le ▸ (hT_lip_ac w).continuousOn).comp_continuous continuous_subtype_val
        fun s ↦ s.2⟩
  have hT_step : ∀ (u v : C) (c : ℝ) (n : ℕ), 0 ≤ c →
      (∀ s : Icc 0 b, |u s - v s| ≤ c * (s.1 ^ n / (n.factorial : ℝ))) →
      ∀ s : Icc 0 b, |T u s - T v s| ≤ c * (s.1 ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    intro u v c n hc hbound s
    have hdiff_int : IntervalIntegrable (fun r ↦
        (max (u (projIcc 0 b hb.le r)) 0 ^ q + g r) ^ (1 / q) -
          (max (v (projIcc 0 b hb.le r)) 0 ^ q + g r) ^ (1 / q)) volume 0 s.1 :=
      (h_integrand u s.1 s.2).sub (h_integrand v s.1 s.2)
    have hsub_eq : T u s - T v s = ∫ r in (0 : ℝ)..s.1,
        ((max (u (projIcc 0 b hb.le r)) 0 ^ q + g r) ^ (1 / q) -
          (max (v (projIcc 0 b hb.le r)) 0 ^ q + g r) ^ (1 / q)) :=
      (intervalIntegral.integral_sub (h_integrand u s.1 s.2) (h_integrand v s.1 s.2)).symm
    have hpoly_int : IntervalIntegrable (fun r ↦ c * (r ^ n / (n.factorial : ℝ))) volume 0 s.1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 s.1)
    have hpoly_eval : ∫ r in (0 : ℝ)..s.1, c * (r ^ n / (n.factorial : ℝ)) =
        c * (s.1 ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_pow,
        zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, pow_succ']
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]
    calc |T u s - T v s|
        = ‖∫ r in (0 : ℝ)..s.1,
            ((max (u (projIcc 0 b hb.le r)) 0 ^ q + g r) ^ (1 / q) -
              (max (v (projIcc 0 b hb.le r)) 0 ^ q + g r) ^ (1 / q))‖ := by
          rw [hsub_eq, Real.norm_eq_abs]
      _ ≤ ∫ r in (0 : ℝ)..s.1,
            ‖(max (u (projIcc 0 b hb.le r)) 0 ^ q + g r) ^ (1 / q) -
              (max (v (projIcc 0 b hb.le r)) 0 ^ q + g r) ^ (1 / q)‖ :=
          intervalIntegral.norm_integral_le_integral_norm s.2.1
      _ ≤ ∫ r in (0 : ℝ)..s.1, c * (r ^ n / (n.factorial : ℝ)) := by
          refine intervalIntegral.integral_mono_on s.2.1 hdiff_int.norm hpoly_int fun r hr ↦ ?_
          have hr_mem : r ∈ Icc 0 b := ⟨hr.1, hr.2.trans s.2.2⟩
          rw [Real.norm_eq_abs]
          refine (lipschitz_rpow_max_plus hq.le (hg_nn r)).trans ?_
          simpa only [projIcc_of_mem hb.le hr_mem] using hbound ⟨r, hr_mem⟩
      _ = c * (s.1 ^ (n + 1) / ((n + 1).factorial : ℝ)) := hpoly_eval
  let seq : ℕ → C := fun n ↦ T^[n] 0
  have hseq_bound : ∀ n : ℕ, ∀ s : Icc 0 b,
      |seq (n + 1) s - seq n s| ≤ ‖seq 1 - seq 0‖ * (s.1 ^ n / (n.factorial : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro s
      simp only [seq, Function.iterate_zero, id_eq, Function.iterate_one, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact (seq 1 - seq 0).norm_coe_le_norm s
    | succ n ih =>
      intro s
      simpa only [seq, Function.iterate_succ_apply'] using
        hT_step (seq (n + 1)) (seq n) ‖seq 1 - seq 0‖ n (norm_nonneg _) ih s
  have hseq_norm_bound : ∀ n : ℕ,
      dist (seq n) (seq (n + 1)) ≤ ‖seq 1 - seq 0‖ * (b ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [dist_comm, dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
    intro s
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
    refine (hseq_bound n s).trans ?_
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ s.2.1 s.2.2 n) (Nat.cast_nonneg _)) (norm_nonneg _)
  have hsummable : Summable (fun n : ℕ ↦ ‖seq 1 - seq 0‖ * (b ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial b).mul_left _
  have hcauchy : CauchySeq seq := cauchySeq_of_dist_le_of_summable _ hseq_norm_bound hsummable
  obtain ⟨w_map, hw_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hT_cont : Continuous T := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε / (b + 1), div_pos hε (by linarith), fun v huv ↦ ?_⟩
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    intro s
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
    have h1 := hT_step v u (dist v u) 0 dist_nonneg (fun r ↦ by
      simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
        ← Real.dist_eq] using ContinuousMap.dist_apply_le_dist r) s
    rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
    calc |T v s - T u s| ≤ dist v u * s.1 := h1
      _ ≤ dist v u * b := mul_le_mul_of_nonneg_left s.2.2 dist_nonneg
      _ < (ε / (b + 1)) * (b + 1) :=
          mul_lt_mul' huv.le (lt_add_one b) hb.le (div_pos hε (by linarith))
      _ = ε := div_mul_cancel₀ ε (by linarith)
  have hw_fixed : T w_map = w_map := by
    have h1 : Tendsto (fun n ↦ T (seq n)) atTop (𝓝 (T w_map)) :=
      (hT_cont.tendsto w_map).comp hw_tendsto
    have h2 : Tendsto (fun n ↦ seq (n + 1)) atTop (𝓝 w_map) :=
      hw_tendsto.comp (tendsto_add_atTop_nat 1)
    have heq_seq : (fun n ↦ T (seq n)) = (fun n ↦ seq (n + 1)) := by
      ext n s; simp only [seq, Function.iterate_succ_apply']
    rw [heq_seq] at h1
    exact tendsto_nhds_unique h1 h2
  let w : ℝ → ℝ := fun s ↦ T_fun w_map s
  have hw_eq_map : ∀ (s : ℝ) (hs : s ∈ Icc 0 b), w s = w_map ⟨s, hs⟩ := fun s hs ↦
    congrArg (fun f : C ↦ f ⟨s, hs⟩) hw_fixed
  have hw_zero : w 0 = 0 := by simp [w, T_fun]
  have hw_mono : MonotoneOn w (Icc 0 b) := by
    intro x hx y hy hxy
    have hsub : w y - w x = ∫ r in x..y,
        (max (w_map (projIcc 0 b hb.le r)) 0 ^ q + g r) ^ (1 / q) := by
      dsimp only [w, T_fun]
      rw [sub_eq_iff_eq_add, add_comm]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (h_integrand w_map x hx)
        ((h_integrand w_map y hy).mono_set
          (by rw [uIcc_of_le hxy, uIcc_of_le hy.1]; exact Icc_subset_Icc_left hx.1))).symm
    have hnn : 0 ≤ w y - w x := by
      rw [hsub]
      exact intervalIntegral.integral_nonneg hxy fun r _ ↦
        Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (le_max_right _ 0) q) (hg_nn r)) _
    linarith
  have hw_nn : ∀ s ∈ Icc 0 b, 0 ≤ w s := fun s hs ↦
    hw_zero ▸ hw_mono (left_mem_Icc.mpr hb.le) hs hs.1
  have hw_eq_int : ∀ s ∈ Icc 0 b, w s = ∫ r in (0 : ℝ)..s, (w r ^ q + g r) ^ (1 / q) := by
    intro s hs
    dsimp only [w, T_fun]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hr
    have hr_mem : r ∈ Icc 0 b := ⟨hr.1, hr.2.trans hs.2⟩
    have hw_map_eq : w_map ⟨r, hr_mem⟩ = w r := (hw_eq_map r hr_mem).symm
    rw [projIcc_of_mem hb.le hr_mem, hw_map_eq, max_eq_left (hw_nn r hr_mem)]
  have hw_ac : AbsolutelyContinuousOnInterval w 0 b := hT_lip_ac w_map
  have hw_cont : ContinuousOn w (Icc 0 b) := uIcc_of_le hb.le ▸ hw_ac.continuousOn
  have hw'_memLp : MemLp (fun s ↦ (w s ^ q + g s) ^ (1 / q)) (ENNReal.ofReal q)
      (volume.restrict (Ioo 0 b)) := by
    have hint_rhs : IntegrableOn (fun s ↦ (w s ^ q + g s) ^ (1 / q)) (Ioo 0 b) volume := by
      have heq_on : EqOn (fun r ↦ (max (w_map (projIcc 0 b hb.le r)) 0 ^ q + g r) ^ (1 / q))
          (fun r ↦ (w r ^ q + g r) ^ (1 / q)) (Ioo 0 b) := fun r hr ↦ by
        have hr_mem := Ioo_subset_Icc_self hr
        have hw_map_eq : w_map ⟨r, hr_mem⟩ = w r := (hw_eq_map r hr_mem).symm
        dsimp only
        rw [projIcc_of_mem hb.le hr_mem, hw_map_eq, max_eq_left (hw_nn r hr_mem)]
      have h0 := h_integrand w_map b (right_mem_Icc.mpr hb.le)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le] at h0
      exact h0.congr_fun heq_on measurableSet_Ioo
    refine memLp_ofReal_of_integrableOn_rpow hq0 hint_rhs.aestronglyMeasurable ?_
    have hwq_int : IntegrableOn (fun s ↦ w s ^ q) (Ioo 0 b) volume :=
      ((hw_cont.rpow_const fun _ _ ↦ Or.inr hq_nn).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    refine (hwq_int.add hg_int).congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    dsimp only [Pi.add_apply]
    have hnn_sum : 0 ≤ w s ^ q + g s :=
      add_nonneg (Real.rpow_nonneg (hw_nn s (Ioo_subset_Icc_self hs)) q) (hg_nn s)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn_sum _), ← Real.rpow_mul hnn_sum,
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hw_deriv_ae : deriv w =ᵐ[volume.restrict (Ioo 0 b)]
      fun s ↦ (w s ^ q + g s) ^ (1 / q) := by
    have hint_rhs : IntervalIntegrable (fun s ↦ (w s ^ q + g s) ^ (1 / q)) volume 0 b := by
      have heq_on : EqOn (fun r ↦ (max (w_map (projIcc 0 b hb.le r)) 0 ^ q + g r) ^ (1 / q))
          (fun r ↦ (w r ^ q + g r) ^ (1 / q)) (Icc 0 b) := fun r hr ↦ by
        have hw_map_eq : w_map ⟨r, hr⟩ = w r := (hw_eq_map r hr).symm
        dsimp only
        rw [projIcc_of_mem hb.le hr, hw_map_eq, max_eq_left (hw_nn r hr)]
      exact (h_integrand w_map b (right_mem_Icc.mpr hb.le)).congr_ae
        (ae_restrict_of_forall_mem measurableSet_uIoc fun r hr ↦
          heq_on (Ioc_subset_Icc_self (uIoc_of_le hb.le ▸ hr)))
    have hprim : ∀ x ∈ Icc 0 b, w x = ∫ r in (0 : ℝ)..x, (w r ^ q + g r) ^ (1 / q) := hw_eq_int
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hint_rhs.ae_hasDerivAt_integral] with s hs_mem hs_int
    have hmem_u : s ∈ uIcc 0 b := uIcc_of_le hb.le ▸ Ioo_subset_Icc_self hs_mem
    have hd_prim : HasDerivAt (fun x ↦ ∫ r in (0 : ℝ)..x, (w r ^ q + g r) ^ (1 / q))
        ((w s ^ q + g s) ^ (1 / q)) s :=
      hs_int hmem_u 0 left_mem_uIcc
    exact (hd_prim.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs_mem.1 hs_mem.2) fun r hr ↦
        hprim r (Ioo_subset_Icc_self hr))).deriv
  have hdw_memLp : MemLp (deriv w) (ENNReal.ofReal q) (volume.restrict (Ioo 0 b)) :=
    hw'_memLp.ae_eq hw_deriv_ae.symm
  obtain ⟨W, ⟨hW_rep, hW_deriv⟩, _⟩ := existsUnique_intervalW1p_of_ac hb hq.le hw_ac hdw_memLp
  exact ⟨w, W, hw_cont, hw_zero, hw_mono, hw_nn, hw_eq_int, hW_rep, hW_deriv.trans hw_deriv_ae⟩

/-- Attainment of the lower bound in Lemma `\ref{prop3.12}` (`\eqref{idkinfbtheta}`): if
$\theta \in \mathcal{G}^{b, p}$ satisfies $0 < \int_0^b (\theta^p - |\theta'|^p) m^{-p}\,ds$, then
the Carathéodory ODE solution normalized at $b$ yields $v \in \mathcal{H}^{b, q}$ with positive
denominator and $K^p(b, \theta, v) = (\int_0^b (\theta^p - |\theta'|^p) m^{-p}\,ds)^{-1/p}$. -/
theorem exists_sobolevH_kernelRatio_eq {b p : ℝ} (hb : 0 < b) (hp : 1 < p) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 b)) (hm_pos : ∀ s ∈ Icc 0 b, 0 < m s)
    {θ : IntervalW1p 0 b p} (hθ : θ ∈ sobolevG (p := p) hb)
    (hθ_pos : 0 < ∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p) :
    ∃ v ∈ sobolevH (p := p.conjExponent) hb, 0 < kernelRatioDenom hb θ v ∧
      kernelRatio hb m θ v =
        1 / (∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p) ^ (1 / p) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  let q := p.conjExponent
  have hp0 : 0 < p := hpq.pos
  have hq : 1 < q := hpq.symm.lt
  have hq0 : 0 < q := hpq.symm.pos
  have hpq_exp : p + q = p * q := by
    have h1 : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
    have h2 : (1 / p + 1 / q) * (p * q) = 1 * (p * q) := congrArg (· * (p * q)) h1
    field_simp [hp0.ne', hq0.ne'] at h2
    linarith
  let g : ℝ → ℝ := fun s ↦
    if s ∈ Icc 0 b then max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 * m s ^ (-(p * q)) else 0
  have hg_nn : ∀ s, 0 ≤ g s := fun s ↦ by
    dsimp only [g]; split_ifs
    · exact mul_nonneg (le_max_right _ 0) (Real.rpow_nonneg (hm_pos s ‹_›).le _)
    · exact le_rfl
  have hm_inv_cont : ContinuousOn (fun s ↦ m s ^ (-(p * q))) (Icc 0 b) :=
    hm_cont.rpow_const fun s hs ↦ Or.inl (hm_pos s hs).ne'
  obtain ⟨Mpq, hMpq⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_inv_cont
  have hMpq_nn : 0 ≤ Mpq := (norm_nonneg _).trans (hMpq 0 (left_mem_Icc.mpr hb.le))
  have hg_int : IntegrableOn g (Ioo 0 b) volume := by
    have hθ_rep := integrableOn_abs_rpow_w1pRep_Ioo hb hp0 θ
    have hθ_der := integrableOn_abs_rpow_w1pDeriv_Ioo hp.le θ
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 b)) := by
      have hmeas_inner : AEStronglyMeasurable
          (fun s ↦ max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 * m s ^ (-(p * q)))
          (volume.restrict (Ioo 0 b)) :=
        (continuous_max.comp_aestronglyMeasurable
          ((hθ_rep.aestronglyMeasurable.sub hθ_der.aestronglyMeasurable).prodMk
            aestronglyMeasurable_const)).mul
          ((hm_inv_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      refine hmeas_inner.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
      have hs_icc := Ioo_subset_Icc_self hs
      simp only [g, hs_icc, ↓reduceIte]
    refine Integrable.mono' ((hθ_rep.add hθ_der).const_mul Mpq) hg_meas
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
    have hs_icc := Ioo_subset_Icc_self hs
    rw [Real.norm_of_nonneg (hg_nn s)]
    simp only [g, hs_icc, ↓reduceIte]
    have hmpq_le : m s ^ (-(p * q)) ≤ Mpq := by
      simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (hm_pos s hs_icc).le _)] using
        hMpq s hs_icc
    have hmax_le : max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 ≤
        |w1pRep hb θ s| ^ p + |w1pDeriv θ s| ^ p := by
      rw [max_le_iff]
      refine ⟨?_,
        add_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) p)⟩
      linarith [Real.rpow_nonneg (abs_nonneg (w1pDeriv θ s)) p]
    rw [mul_comm Mpq]
    exact mul_le_mul hmax_le hmpq_le (Real.rpow_nonneg (hm_pos s hs_icc).le _)
      (add_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) p))
  obtain ⟨w, W, hw_cont, hw0, hw_mono, hw_nn, hw_int_eq, hW_rep, hW_deriv⟩ :=
    exists_caratheodory_rpow_sol hb hq hg_nn hg_int
  have hwb_pos : 0 < w b := by
    by_contra hnot
    have hwb0 : w b = 0 := le_antisymm (not_lt.mp hnot) (hw_nn b (right_mem_Icc.mpr hb.le))
    have hw_zero_icc : ∀ s ∈ Icc 0 b, w s = 0 := fun s hs ↦
      le_antisymm (hwb0 ▸ hw_mono hs (right_mem_Icc.mpr hb.le) hs.2) (hw_nn s hs)
    have hint_g0 : ∫ s in Ioo 0 b, g s ^ (1 / q) = 0 := by
      have h0 : w b = ∫ r in (0 : ℝ)..b, (w r ^ q + g r) ^ (1 / q) :=
        hw_int_eq b (right_mem_Icc.mpr hb.le)
      rw [hwb0, intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo] at h0
      calc ∫ s in Ioo 0 b, g s ^ (1 / q)
          = ∫ s in Ioo 0 b, (w s ^ q + g s) ^ (1 / q) := by
              refine setIntegral_congr_ae measurableSet_Ioo ?_
              rw [← ae_restrict_iff' measurableSet_Ioo]
              refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
              rw [hw_zero_icc s (Ioo_subset_Icc_self hs), Real.zero_rpow hq0.ne', zero_add]
        _ = 0 := h0.symm
    have hg_q_int : IntegrableOn (fun s ↦ g s ^ (1 / q)) (Ioo 0 b) volume := by
      have heq_on : EqOn (fun r ↦ (w r ^ q + g r) ^ (1 / q))
          (fun r ↦ g r ^ (1 / q)) (Ioo 0 b) := fun r hr ↦ by
        dsimp only
        rw [hw_zero_icc r (Ioo_subset_Icc_self hr), Real.zero_rpow hq0.ne', zero_add]
      have hint_w : IntegrableOn (fun r ↦ (w r ^ q + g r) ^ (1 / q)) (Ioo 0 b) volume := by
        have hdom : IntegrableOn (fun r ↦ 1 + g r) (Ioo 0 b) volume :=
          (integrableOn_const (by simp)).add hg_int
        have hwq_aem : AEStronglyMeasurable (fun r ↦ w r ^ q) (volume.restrict (Ioo 0 b)) :=
          (continuous_id.rpow_const fun _ ↦ Or.inr hq0.le).comp_aestronglyMeasurable
            ((hw_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
        have hmeas : AEStronglyMeasurable (fun r ↦ (w r ^ q + g r) ^ (1 / q))
            (volume.restrict (Ioo 0 b)) :=
          ((continuous_id.rpow_const fun _ ↦
            Or.inr (one_div_nonneg.mpr hq0.le)).comp_aestronglyMeasurable
            (hwq_aem.add hg_int.aestronglyMeasurable)).congr
            (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
              simp only [Pi.add_apply, id_eq, hw_zero_icc r (Ioo_subset_Icc_self hr),
                Real.zero_rpow hq0.ne', zero_add])
        have h1q_le : 1 / q ≤ 1 := div_le_one_of_le₀ hq.le hq0.le
        refine Integrable.mono' hdom hmeas
          (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_)
        rw [hw_zero_icc r (Ioo_subset_Icc_self hr), Real.zero_rpow hq0.ne', zero_add,
          Real.norm_of_nonneg (Real.rpow_nonneg (hg_nn r) _)]
        rcases le_or_gt (g r) 1 with hg1 | hg1
        · linarith [Real.rpow_le_one (hg_nn r) hg1 (one_div_nonneg.mpr hq0.le), hg_nn r]
        · have hpow := Real.rpow_le_rpow_of_exponent_le hg1.le h1q_le
          rw [Real.rpow_one] at hpow
          linarith
      exact hint_w.congr_fun heq_on measurableSet_Ioo
    have hae_g0 : (fun s ↦ g s ^ (1 / q)) =ᵐ[volume.restrict (Ioo 0 b)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun s ↦ Real.rpow_nonneg (hg_nn s) _) hg_q_int).mp hint_g0
    have hint_J0 : ∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_g0, (mem_sobolevG_iff.mp hθ).2]
        with s hs hgs0 hder
      have hgs_zero : g s = 0 :=
        (Real.rpow_eq_zero (hg_nn s) (one_div_pos.mpr hq0).ne').mp (hgs0.trans (Pi.zero_apply s))
      simp only [g, Ioo_subset_Icc_self hs, ↓reduceIte] at hgs_zero
      have hmpq_pos : 0 < m s ^ (-(p * q)) :=
        Real.rpow_pos_of_pos (hm_pos s (Ioo_subset_Icc_self hs)) _
      have hmax0 : max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 = 0 :=
        (mul_eq_zero.mp hgs_zero).resolve_right hmpq_pos.ne'
      have hrep_nn := w1pRep_nonneg_of_mem_sobolevG hθ (Ioo_subset_Icc_self hs)
      have hle_p : |w1pDeriv θ s| ^ p ≤ w1pRep hb θ s ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) hder hp0.le
      rw [abs_of_nonneg hrep_nn, max_eq_left (sub_nonneg.mpr hle_p)] at hmax0
      rw [hmax0, zero_div]; rfl
    linarith
  let c : ℝ := (w b)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hwb_pos
  let v : IntervalW1p 0 b q := c • W
  have hv_rep : ∀ s ∈ Icc 0 b, w1pRep hb v s = c * w s := fun s hs ↦ by
    dsimp only [v]; rw [w1pRep_smul, hW_rep s hs]
  have hv_deriv : w1pDeriv v =ᵐ[volume.restrict (Ioo 0 b)]
      fun s ↦ c * (w s ^ q + g s) ^ (1 / q) := by
    have hd1 : ∀ᵐ s ∂volume.restrict (Ioo 0 b),
        HasDerivAt (w1pRep hb v) (w1pDeriv v s) s := ae_hasDerivAt_w1pRep hb v
    have hd2 : ∀ᵐ s ∂volume.restrict (Ioo 0 b),
        HasDerivAt (w1pRep hb v) (c * w1pDeriv W s) s := by
      filter_upwards [ae_hasDerivAt_w1pRep hb W] with s hs
      have hfun : w1pRep hb v = fun r ↦ c * w1pRep hb W r := by
        ext r; dsimp only [v]; rw [w1pRep_smul]
      rw [hfun]
      exact hs.const_mul c
    filter_upwards [hd1, hd2, hW_deriv] with s h1 h2 hWds
    rw [h1.unique h2, hWds]
  have hv_mem : v ∈ sobolevH (p := q) hb := by
    rw [mem_sobolevH_iff, mem_sobolevWST_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hv_rep 0 (left_mem_Icc.mpr hb.le), hw0, mul_zero]
    · rw [hv_rep b (right_mem_Icc.mpr hb.le)]; simp [c, inv_mul_cancel₀ hwb_pos.ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, hv_deriv] with s hs hdv
      have hs_icc := Ioo_subset_Icc_self hs
      have hws_nn := hw_nn s hs_icc
      rw [hv_rep s hs_icc, hdv]
      refine ⟨mul_nonneg hc_pos.le hws_nn, mul_le_mul_of_nonneg_left ?_ hc_pos.le⟩
      calc w s = (w s ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul hws_nn, mul_one_div_cancel hq0.ne', Real.rpow_one]
        _ ≤ (w s ^ q + g s) ^ (1 / q) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hws_nn q)
              (le_add_of_nonneg_right (hg_nn s)) (one_div_nonneg.mpr hq0.le)
  have hae_diff : ∀ᵐ s ∂volume.restrict (Ioo 0 b),
      max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 =
        c ^ q * max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 * m s ^ (-(p * q)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hv_deriv] with s hs hdv
    have hs_icc := Ioo_subset_Icc_self hs
    have hws_nn := hw_nn s hs_icc
    have hsum_nn : 0 ≤ w s ^ q + g s := add_nonneg (Real.rpow_nonneg hws_nn q) (hg_nn s)
    rw [hv_rep s hs_icc, hdv, abs_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg hsum_nn _)),
      abs_of_nonneg (mul_nonneg hc_pos.le hws_nn),
      Real.mul_rpow hc_pos.le (Real.rpow_nonneg hsum_nn _),
      Real.mul_rpow hc_pos.le hws_nn,
      ← Real.rpow_mul hsum_nn, one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hsub : c ^ q * (w s ^ q + g s) - c ^ q * w s ^ q = c ^ q * g s := by ring
    rw [hsub, max_eq_left (mul_nonneg (Real.rpow_nonneg hc_pos.le q) (hg_nn s))]
    simp only [g, hs_icc, ↓reduceIte]; ring
  set J := ∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p
  have hnum_eq : (∫ s in Ioo 0 b,
      max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 * m s ^ q) ^ (1 / q) =
      c * J ^ (1 / q) := by
    have hint_eq : ∫ s in Ioo 0 b, max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 * m s ^ q =
        c ^ q * J := by
      calc ∫ s in Ioo 0 b, max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 * m s ^ q
          = ∫ s in Ioo 0 b,
              c ^ q * (max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 / m s ^ p) := by
            refine setIntegral_congr_ae measurableSet_Ioo ?_
            rw [← ae_restrict_iff' measurableSet_Ioo]
            filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_diff] with s hs hd
            have hms := hm_pos s (Ioo_subset_Icc_self hs)
            rw [hd, mul_assoc, mul_assoc, ← Real.rpow_add hms,
              show -(p * q) + q = -p by linarith, Real.rpow_neg hms.le, ← div_eq_mul_inv]
        _ = c ^ q * J := by
            rw [integral_const_mul, ← integral_theta_eq_integral_max_of_mem_sobolevG hb hp0 θ hθ]
    rw [hint_eq, Real.mul_rpow (Real.rpow_nonneg hc_pos.le q) hθ_pos.le,
      ← Real.rpow_mul hc_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hden_eq : kernelRatioDenom hb θ v = c * J := by
    rw [kernelRatioDenom_def]
    calc ∫ s in Ioo 0 b,
          max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 ^ (1 / p) *
            max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 ^ (1 / q)
        = ∫ s in Ioo 0 b,
            c * (max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 / m s ^ p) := by
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          rw [← ae_restrict_iff' measurableSet_Ioo]
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_diff] with s hs hd
          have hms := hm_pos s (Ioo_subset_Icc_self hs)
          have hmax_nn : 0 ≤ max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 := le_max_right _ 0
          rw [hd, mul_assoc,
            Real.mul_rpow (Real.rpow_nonneg hc_pos.le q)
              (mul_nonneg hmax_nn (Real.rpow_nonneg hms.le _)),
            ← Real.rpow_mul hc_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one,
            Real.mul_rpow hmax_nn (Real.rpow_nonneg hms.le _),
            ← Real.rpow_mul hms.le]
          have hexp1 : -(p * q) * (1 / q) = -p := by field_simp [hq0.ne']
          rw [hexp1, mul_left_comm (max _ 0 ^ (1 / p)) c, ← mul_assoc]
          have hexp2 : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
          rcases eq_or_lt_of_le hmax_nn with h0 | hpos
          · rw [← h0, Real.zero_rpow (by positivity), mul_zero, zero_mul, zero_div, mul_zero]
          · rw [mul_assoc c, ← mul_assoc (max _ 0 ^ (1 / p)), ← Real.rpow_add hpos, hexp2,
              Real.rpow_one, Real.rpow_neg hms.le, ← div_eq_mul_inv]
      _ = c * J := by
          rw [integral_const_mul, ← integral_theta_eq_integral_max_of_mem_sobolevG hb hp0 θ hθ]
  have hdenom_pos : 0 < kernelRatioDenom hb θ v := by
    rw [hden_eq]; exact mul_pos hc_pos hθ_pos
  refine ⟨v, hv_mem, hdenom_pos, ?_⟩
  rw [kernelRatio_eq_div_kernelRatioDenom, hnum_eq, hden_eq,
    mul_div_mul_left _ _ hc_pos.ne']
  conv_lhs => rhs; rw [← Real.rpow_one J]
  rw [← Real.rpow_sub hθ_pos]
  have hexp3 : 1 / q - 1 = -(1 / p) := by
    have h1 : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
    linarith
  rw [hexp3, Real.rpow_neg hθ_pos.le, one_div, one_div]

/-- Lemma `\ref{prop3.12}` (`\eqref{idkinfbtheta}`) in $\mathbb{R}_{\ge 0}^\infty$: for
$\theta \in \mathcal{G}^{b, p}$ with $0 < \int_0^b (\theta^p - |\theta'|^p) m^{-p}\,ds$,
$K^p_{\inf}(b, \theta) = (\int_0^b (\theta^p - |\theta'|^p) m^{-p}\,ds)^{-1/p}$. -/
theorem eKernelRatioInf_eq_ofReal_inv_integral {b p : ℝ} (hb : 0 < b) (hp : 1 < p) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 b)) (hm_pos : ∀ s ∈ Icc 0 b, 0 < m s)
    {θ : IntervalW1p 0 b p} (hθ : θ ∈ sobolevG (p := p) hb)
    (hθ_pos : 0 < ∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p) :
    eKernelRatioInf hb m θ =
      ENNReal.ofReal
        (1 / (∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p) ^ (1 / p)) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv_mem, hdenom_pos, hval⟩ :=
      exists_sobolevH_kernelRatio_eq hb hp hm_cont hm_pos hθ hθ_pos
    refine (iInf_le _ ⟨v, hv_mem⟩).trans ?_
    rw [eKernelRatio_def, ← ENNReal.ofReal_div_of_pos hdenom_pos,
      ← kernelRatio_eq_div_kernelRatioDenom, hval]
  · exact le_iInf fun v ↦ eKernelRatio_ge hb hp hm_cont hm_pos hθ hθ_pos v.2

/-- Real-valued Lemma `\ref{prop3.12}` (`\eqref{idkinfbtheta}`) when every $v \in \mathcal{H}^{b,q}$
has strictly positive denominator `kernelRatioDenom hb θ v`. -/
theorem kernelRatioInf_eq_of_forall_denom_pos {b p : ℝ} (hb : 0 < b) (hp : 1 < p) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 b)) (hm_pos : ∀ s ∈ Icc 0 b, 0 < m s)
    {θ : IntervalW1p 0 b p} (hθ : θ ∈ sobolevG (p := p) hb)
    (hθ_pos : 0 < ∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p)
    (hdenom_all : ∀ v ∈ sobolevH (p := p.conjExponent) hb, 0 < kernelRatioDenom hb θ v) :
    kernelRatioInf hb m θ =
      1 / (∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p) ^ (1 / p) := by
  have : Nonempty (sobolevH (p := p.conjExponent) hb) :=
    let ⟨v, hv, _, _⟩ := exists_sobolevH_kernelRatio_eq hb hp hm_cont hm_pos hθ hθ_pos
    ⟨⟨v, hv⟩⟩
  have hbdd :
      BddBelow (range fun u : sobolevH (p := p.conjExponent) hb ↦ kernelRatio hb m θ u.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [kernelRatio_eq_div_kernelRatioDenom]
    exact div_nonneg (Real.rpow_nonneg
      (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ mul_nonneg (le_max_right _ 0)
        (Real.rpow_nonneg (hm_pos s (Ioo_subset_Icc_self hs)).le _)) _)
      (kernelRatioDenom_nonneg hb θ u.1)
  rw [kernelRatioInf_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv_mem, _, hval⟩ :=
      exists_sobolevH_kernelRatio_eq hb hp hm_cont hm_pos hθ hθ_pos
    exact (ciInf_le hbdd ⟨v, hv_mem⟩).trans_eq hval
  · refine le_ciInf fun v ↦ ?_
    exact kernelRatio_ge_of_denom_pos hb hp hm_cont hm_pos hθ hθ_pos v.1 (hdenom_all v.1 v.2)

/-- Real-valued Lemma `\ref{prop3.12}` (`\eqref{idkinfbtheta}`) whenever $|\theta'(s)| < \theta(s)$
almost everywhere on $(0, b)$. -/
theorem kernelRatioInf_eq_of_ae_lt {b p : ℝ} (hb : 0 < b) (hp : 1 < p) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 b)) (hm_pos : ∀ s ∈ Icc 0 b, 0 < m s)
    {θ : IntervalW1p 0 b p} (hθ : θ ∈ sobolevG (p := p) hb)
    (hstrict : ∀ᵐ s ∂volume.restrict (Ioo 0 b), |w1pDeriv θ s| < w1pRep hb θ s) :
    kernelRatioInf hb m θ =
      1 / (∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p) ^ (1 / p) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq : 1 < p.conjExponent := hpq.symm.lt
  have hq0 : 0 < p.conjExponent := hpq.symm.pos
  have hθ_pos : 0 < ∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p := by
    have hint : IntegrableOn (fun s ↦ (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p)
        (Ioo 0 b) volume := by
      have hae_eq : (fun s ↦ max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 / m s ^ p) =ᵐ[
          volume.restrict (Ioo 0 b)]
          fun s ↦ (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, (mem_sobolevG_iff.mp hθ).2]
          with s hs hder
        have hrep_nn := w1pRep_nonneg_of_mem_sobolevG hθ (Ioo_subset_Icc_self hs)
        have hpow_le : |w1pDeriv θ s| ^ p ≤ w1pRep hb θ s ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) hder hp0.le
        rw [abs_of_nonneg hrep_nn, max_eq_left (sub_nonneg.mpr hpow_le)]
      have hθ_rep := integrableOn_abs_rpow_w1pRep_Ioo hb hp0 θ
      have hθ_der := integrableOn_abs_rpow_w1pDeriv_Ioo hp.le θ
      have hm_inv_cont : ContinuousOn (fun s ↦ 1 / m s ^ p) (Icc 0 b) :=
        (continuousOn_const (c := (1 : ℝ))).div
          (hm_cont.rpow_const fun s hs ↦ Or.inl (hm_pos s hs).ne')
          fun s hs ↦ (Real.rpow_pos_of_pos (hm_pos s hs) p).ne'
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_inv_cont
      have hmeas : AEStronglyMeasurable
          (fun s ↦ max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 / m s ^ p)
          (volume.restrict (Ioo 0 b)) :=
        ((continuous_max.comp_aestronglyMeasurable
          ((hθ_rep.aestronglyMeasurable.sub hθ_der.aestronglyMeasurable).prodMk
            aestronglyMeasurable_const)).mul
          ((hm_inv_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).congr
          (ae_of_all _ fun s ↦ by
            dsimp only [Pi.mul_apply, Pi.sub_apply]
            rw [one_div, ← div_eq_mul_inv])
      refine (Integrable.mono' ((hθ_rep.add hθ_der).const_mul M) hmeas
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)).congr hae_eq
      have hs_icc := Ioo_subset_Icc_self hs
      have hms := Real.rpow_pos_of_pos (hm_pos s hs_icc) p
      rw [Real.norm_of_nonneg (div_nonneg (le_max_right _ 0) hms.le), div_eq_mul_inv, mul_comm,
        ← one_div]
      have h1m : 1 / m s ^ p ≤ M := by
        simpa only [Real.norm_of_nonneg (one_div_pos.mpr hms).le] using hM s hs_icc
      have hmax : max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 ≤
          |w1pRep hb θ s| ^ p + |w1pDeriv θ s| ^ p := by
        rw [max_le_iff]
        refine ⟨?_,
          add_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) p)⟩
        linarith [Real.rpow_nonneg (abs_nonneg (w1pDeriv θ s)) p]
      exact mul_le_mul h1m hmax (le_max_right _ 0) ((one_div_pos.mpr hms).le.trans h1m)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 b)]
        fun s ↦ (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hstrict] with s hs hlt
      exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg _) hlt.le hp0.le))
        (Real.rpow_nonneg (hm_pos s (Ioo_subset_Icc_self hs)).le p)
    by_contra hnot
    have hzero : ∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p = 0 :=
      le_antisymm (not_lt.mp hnot) (integral_nonneg_of_ae hnn)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero
    have hemp : ∀ᵐ s ∂volume.restrict (Ioo 0 b), False := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae0, hstrict] with s hs hz hlt
      have hms := Real.rpow_pos_of_pos (hm_pos s (Ioo_subset_Icc_self hs)) p
      have hdiff0 : w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p = 0 :=
        (div_eq_zero_iff.mp hz).resolve_right hms.ne'
      have hlt_p : |w1pDeriv θ s| ^ p < w1pRep hb θ s ^ p :=
        Real.rpow_lt_rpow (abs_nonneg _) hlt hp0
      linarith
    have hmeas0 : volume.restrict (Ioo 0 b) univ = 0 := by
      rw [ae_iff] at hemp
      simpa using hemp
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_zero] at hmeas0
    linarith
  refine kernelRatioInf_eq_of_forall_denom_pos hb hp hm_cont hm_pos hθ hθ_pos fun v hv ↦ ?_
  have hint_num := kernelRatio_num_pos_of_mem_sobolevH hb hq hm_cont hm_pos hv
  have hden_int : IntegrableOn (fun s ↦
      max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 ^ (1 / p) *
        max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 ^
          (1 / p.conjExponent)) (Ioo 0 b) volume := by
    have hθ_rep := integrableOn_abs_rpow_w1pRep_Ioo hb hp0 θ
    have hθ_der := integrableOn_abs_rpow_w1pDeriv_Ioo hp.le θ
    have hv_rep := integrableOn_abs_rpow_w1pRep_Ioo hb hq0 v
    have hv_der := integrableOn_abs_rpow_w1pDeriv_Ioo hpq.symm.lt.le v
    have hmeas : AEStronglyMeasurable (fun s ↦
        max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 ^ (1 / p) *
          max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 ^
            (1 / p.conjExponent)) (volume.restrict (Ioo 0 b)) :=
      ((continuous_id.rpow_const fun _ ↦
        Or.inr (one_div_nonneg.mpr hp0.le)).comp_aestronglyMeasurable
        (continuous_max.comp_aestronglyMeasurable
          ((hθ_rep.aestronglyMeasurable.sub hθ_der.aestronglyMeasurable).prodMk
            aestronglyMeasurable_const))).mul
        ((continuous_id.rpow_const fun _ ↦
          Or.inr (one_div_nonneg.mpr hq0.le)).comp_aestronglyMeasurable
          (continuous_max.comp_aestronglyMeasurable
            ((hv_der.aestronglyMeasurable.sub hv_rep.aestronglyMeasurable).prodMk
              aestronglyMeasurable_const)))
    have hdom : IntegrableOn (fun s ↦
        (|w1pRep hb θ s| ^ p + |w1pDeriv θ s| ^ p) +
          (|w1pDeriv v s| ^ p.conjExponent + |w1pRep hb v s| ^ p.conjExponent)) (Ioo 0 b) volume :=
      (hθ_rep.add hθ_der).add (hv_der.add hv_rep)
    refine Integrable.mono' hdom hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ?_)
    have ha_nn : 0 ≤ max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 := le_max_right _ 0
    have hb_nn : 0 ≤ max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 :=
      le_max_right _ 0
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ha_nn _) (Real.rpow_nonneg hb_nn _))]
    have hyoung := Real.geom_mean_le_arith_mean2_weighted
      (one_div_nonneg.mpr hp0.le) (one_div_nonneg.mpr hq0.le) ha_nn hb_nn
      (by simpa only [one_div] using hpq.inv_add_inv_eq_one)
    have ha_le : max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 ≤
        |w1pRep hb θ s| ^ p + |w1pDeriv θ s| ^ p := by
      rw [max_le_iff]
      refine ⟨?_,
        add_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) p)⟩
      linarith [Real.rpow_nonneg (abs_nonneg (w1pDeriv θ s)) p]
    have hb_le : max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 ≤
        |w1pDeriv v s| ^ p.conjExponent + |w1pRep hb v s| ^ p.conjExponent := by
      rw [max_le_iff]
      refine ⟨?_,
        add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)⟩
      linarith [Real.rpow_nonneg (abs_nonneg (w1pRep hb v s)) p.conjExponent]
    have h1p_le : 1 / p ≤ 1 := div_le_one_of_le₀ hp.le hp0.le
    have h1q_le : 1 / p.conjExponent ≤ 1 := div_le_one_of_le₀ hq.le hq0.le
    calc max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 ^ (1 / p) *
          max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 ^
            (1 / p.conjExponent)
        ≤ (1 / p) * max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 +
            (1 / p.conjExponent) *
              max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 := hyoung
      _ ≤ 1 * (|w1pRep hb θ s| ^ p + |w1pDeriv θ s| ^ p) +
            1 * (|w1pDeriv v s| ^ p.conjExponent + |w1pRep hb v s| ^ p.conjExponent) :=
          add_le_add (mul_le_mul h1p_le ha_le ha_nn zero_le_one)
            (mul_le_mul h1q_le hb_le hb_nn zero_le_one)
      _ = (|w1pRep hb θ s| ^ p + |w1pDeriv θ s| ^ p) +
            (|w1pDeriv v s| ^ p.conjExponent + |w1pRep hb v s| ^ p.conjExponent) := by ring
  by_contra hnot
  have hzero : kernelRatioDenom hb θ v = 0 :=
    le_antisymm (not_lt.mp hnot) (kernelRatioDenom_nonneg hb θ v)
  rw [kernelRatioDenom_def] at hzero
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 b)] fun s ↦
      max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 ^ (1 / p) *
        max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 ^
          (1 / p.conjExponent) :=
    ae_of_all _ fun _ ↦
      mul_nonneg (Real.rpow_nonneg (le_max_right _ 0) _) (Real.rpow_nonneg (le_max_right _ 0) _)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hden_int).mp hzero
  have hv_ae0 : ∀ᵐ s ∂volume.restrict (Ioo 0 b),
      max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 *
        m s ^ p.conjExponent = 0 := by
    filter_upwards [hae0, hstrict] with s hs hlt
    have hθ_term_pos : 0 < max (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) 0 ^ (1 / p) := by
      have hdiff_pos : 0 < |w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p := by
        rw [abs_of_nonneg ((abs_nonneg _).trans hlt.le)]
        exact sub_pos.mpr (Real.rpow_lt_rpow (abs_nonneg _) hlt hp0)
      rw [max_eq_left hdiff_pos.le]
      exact Real.rpow_pos_of_pos hdiff_pos _
    have hv_pow0 :
        max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 ^
          (1 / p.conjExponent) = 0 :=
      (mul_eq_zero.mp hs).resolve_left hθ_term_pos.ne'
    have hv_max0 :
        max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 = 0 :=
      (Real.rpow_eq_zero (le_max_right _ 0) (one_div_pos.mpr hq0).ne').mp hv_pow0
    rw [hv_max0, zero_mul]
  have hint_num0 : ∫ s in Ioo 0 b,
      max (|w1pDeriv v s| ^ p.conjExponent - |w1pRep hb v s| ^ p.conjExponent) 0 *
        m s ^ p.conjExponent = 0 := integral_eq_zero_of_ae hv_ae0
  linarith

/-- Upper bound for `kernelRatioInf` whenever $0 < \int_0^b (\theta^p - |\theta'|^p) m^{-p}\,ds$. -/
theorem kernelRatioInf_le_inv_rpow {b p : ℝ} (hb : 0 < b) (hp : 1 < p) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 b)) (hm_pos : ∀ s ∈ Icc 0 b, 0 < m s)
    {θ : IntervalW1p 0 b p} (hθ : θ ∈ sobolevG (p := p) hb)
    (hθ_pos : 0 < ∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p) :
    kernelRatioInf hb m θ ≤
      1 / (∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p) ^ (1 / p) := by
  obtain ⟨v, hv_mem, _, hval⟩ := exists_sobolevH_kernelRatio_eq hb hp hm_cont hm_pos hθ hθ_pos
  have hbdd :
      BddBelow (range fun u : sobolevH (p := p.conjExponent) hb ↦ kernelRatio hb m θ u.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [kernelRatio_eq_div_kernelRatioDenom]
    exact div_nonneg (Real.rpow_nonneg
      (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ mul_nonneg (le_max_right _ 0)
        (Real.rpow_nonneg (hm_pos s (Ioo_subset_Icc_self hs)).le _)) _)
      (kernelRatioDenom_nonneg hb θ u.1)
  rw [kernelRatioInf_def]
  exact (ciInf_le hbdd ⟨v, hv_mem⟩).trans_eq hval

end Papers.arxiv_2303_09320

end
