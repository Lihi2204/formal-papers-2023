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
public import Papers.arxiv_2303_09320.VariationalKernel

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Piecewise Sobolev Gluing and Rescaling/Translation Stability

Piecewise $W^{1,p}$ gluing for Property $(P_{a,b}^p)$ and $(P_{b,a}^q)$ with exact integral
evaluations `\eqref{eq:Iphi}`, `\eqref{eq:Ipsi}`, `\eqref{eq:Ichi}`, together with rescaling and
translation stability on $\mathcal{H}^{a,p}$ and $\mathcal{G}^{b,p}$ for B. Helffer, *Stability
estimates for semigroups in the Banach case* (`main.tex`,
Section 4.3).

## Main declarations

* `Papers.arxiv_2303_09320.piecewisePhi`, `Papers.arxiv_2303_09320.piecewisePsi`,
  `Papers.arxiv_2303_09320.exists_intervalW1p_piecewisePhi`,
  `Papers.arxiv_2303_09320.exists_intervalW1p_piecewisePsi`,
  `Papers.arxiv_2303_09320.piecewisePhi_neg_cutoff_eLpNorm_eq`,
  `Papers.arxiv_2303_09320.piecewisePsi_neg_cutoff_eLpNorm_eq`,
  `Papers.arxiv_2303_09320.piecewisePhi_piecewisePsi_denom_eq`: piecewise $W^{1,p}$ cutoffs and
  integral computations `\eqref{eq:Iphi}`–`\eqref{eq:Ichi}`.
* `Papers.arxiv_2303_09320.exists_sobolevH_rescale`,
  `Papers.arxiv_2303_09320.exists_sobolevG_shift`: rescaling and translation on
  $\mathcal{H}^{a, p}$ and $\mathcal{G}^{b, p}$.

## Source correspondence (`main.tex`)

* Section 4.3, Property $(P_{a,b}^p)$, Property $(P_{b,a}^q)$, `\eqref{eq:Iphi}`,
  `\eqref{eq:Ipsi}`, `\eqref{eq:Ichi}` (ll. 608–675): `piecewisePhi`, `piecewisePsi`,
  `exists_intervalW1p_piecewisePhi`, `exists_intervalW1p_piecewisePsi`,
  `piecewisePhi_neg_cutoff_eLpNorm_eq`, `piecewisePsi_neg_cutoff_eLpNorm_eq`,
  `piecewisePhi_piecewisePsi_denom_eq`.
* Section 4.1 & 4.3, Proposition `\ref{propminmaxp}` boundary continuity $t = a + b$ (ll. 511):
  `exists_sobolevH_rescale`, `exists_sobolevG_shift`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_09320

/-! ### Section 1: Piecewise $W^{1,p}$ gluing (`Property P_{a,b}^p` and `Property P_{b,a}^q`) -/

/-- Piecewise cutoff $\Phi$ on $[0, t]$ ($t > a + b$) satisfying Property $(P_{a,b}^p)$:
$\Phi(s) = e^a u(s)$ on $[0, a]$, $\Phi(s) = e^s$ on $[a, t - b]$, and
$\Phi(s) = e^{t - b} \theta(t - s)$ on $[t - b, t]$. -/
def piecewisePhi {a b t p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u : IntervalW1p 0 a p) (θ : IntervalW1p 0 b p) (s : ℝ) : ℝ :=
  if s ≤ a then Real.exp a * w1pRep ha u s
  else if s ≤ t - b then Real.exp s
  else Real.exp (t - b) * w1pRep hb θ (t - s)

/-- Piecewise cutoff $\Psi$ on $[0, t]$ ($t > a + b$) satisfying Property $(P_{b,a}^q)$ with
constant tail: $\Psi(s) = e^b v(s)$ on $[0, b]$, $\Psi(s) = e^s$ on $[b, t - a]$, and
$\Psi(s) = e^{t - a}$ on $[t - a, t]$. -/
def piecewisePsi {a b t q : ℝ} (hb : 0 < b) (v : IntervalW1p 0 b q) (s : ℝ) : ℝ :=
  if s ≤ b then Real.exp b * w1pRep hb v s
  else if s ≤ t - a then Real.exp s
  else Real.exp (t - a)

/-- Construction of $\Phi \in W^{1,p}(]0, t[)$ realizing `piecewisePhi` on $[0, t]$ with
$\Phi(0) = 0$ and explicit piecewise weak derivatives on $(0, a)$, $(a, t - b)$, and $(t - b,
  t)$. -/
theorem exists_intervalW1p_piecewisePhi {a b t p : ℝ} (ha : 0 < a) (hb : 0 < b) (htab : a + b < t)
    (hp : 1 ≤ p) {u : IntervalW1p 0 a p} (hu : u ∈ sobolevH (p := p) ha)
    {θ : IntervalW1p 0 b p} (hθ : θ ∈ sobolevG (p := p) hb) :
    ∃ Φ : IntervalW1p 0 t p,
      w1pRep (by linarith : 0 < t) Φ 0 = 0 ∧
      (∀ s ∈ Icc 0 t, w1pRep (by linarith : 0 < t) Φ s = piecewisePhi (t := t) ha hb u θ s) ∧
      (w1pDeriv Φ =ᵐ[volume.restrict (Ioo 0 a)] fun s ↦ Real.exp a * w1pDeriv u s) ∧
      (w1pDeriv Φ =ᵐ[volume.restrict (Ioo a (t - b))] fun s ↦ Real.exp s) ∧
      (w1pDeriv Φ =ᵐ[volume.restrict (Ioo (t - b) t)]
        fun s ↦ -(Real.exp (t - b) * w1pDeriv θ (t - s))) := by
  have ht : 0 < t := by linarith
  have hatb : a < t - b := by linarith
  have htbt : t - b < t := by linarith
  rw [mem_sobolevH_iff, mem_sobolevWST_iff] at hu
  rw [mem_sobolevG_iff] at hθ
  let φ : ℝ → ℝ := piecewisePhi (t := t) ha hb u θ
  have hφ_Icc1 : EqOn φ (fun s ↦ Real.exp a * w1pRep ha u s) (Icc 0 a) := fun s hs ↦ by
    dsimp only [φ, piecewisePhi]; exact ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h
  have hφ_Icc2 : EqOn φ Real.exp (Icc a (t - b)) := fun s hs ↦ by
    dsimp only [φ, piecewisePhi]
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), hu.1.2, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hs.2 h)]
  have hφ_Icc3 : EqOn φ (fun s ↦ Real.exp (t - b) * w1pRep hb θ (t - s)) (Icc (t - b) t) :=
    fun s hs ↦ by
      dsimp only [φ, piecewisePhi]
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hatb)),
          ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), sub_sub_cancel, hθ.1, mul_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (hatb.trans hgt))),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt))]
  have hφ_ac3_func : EqOn (fun s ↦ Real.exp (t - b) * w1pRep hb θ (t - s))
      (fun s ↦ Real.exp (t - b) * (w1pRep hb θ b - ∫ r in (t - b)..s, w1pDeriv θ (t - r)))
      (Icc (t - b) t) := fun s hs ↦ by
    dsimp only
    congr 1
    have hts_mem : t - s ∈ Icc 0 b := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
    have hint_all : IntervalIntegrable (w1pDeriv θ) volume 0 b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr (integrableOn_w1pDeriv θ)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hb.le]; exact hts_mem)))
      (hint_all.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hb.le]; exact hts_mem)))
    have hftc_all := integral_w1pDeriv_eq_sub hb θ (left_mem_Icc.mpr hb.le)
      (right_mem_Icc.mpr hb.le)
    have hftc1 := integral_w1pDeriv_eq_sub hb θ (left_mem_Icc.mpr hb.le) hts_mem
    have hsub := intervalIntegral.integral_comp_sub_left (fun r ↦ w1pDeriv θ r) t
      (a := t - b) (b := s)
    rw [sub_sub_cancel] at hsub
    rw [hsub]
    linarith
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 t := by
    rw [TauCeti.absolutelyContinuousOnInterval_iff_and (c := a)
      (by rw [uIcc_of_le ht.le]; exact ⟨ha.le, by linarith⟩)]
    refine ⟨?_, ?_⟩
    · exact ((absolutelyContinuousOnInterval_w1pRep ha u).const_mul (Real.exp a)).congr
        (uIcc_of_le ha.le ▸ hφ_Icc1.symm)
    · rw [TauCeti.absolutelyContinuousOnInterval_iff_and (c := t - b)
        (by rw [uIcc_of_le (by linarith)]; exact ⟨hatb.le, htbt.le⟩)]
      refine ⟨?_, ?_⟩
      · exact (Real.contDiff_exp.contDiffOn.absolutelyContinuousOnInterval).congr
          (uIcc_of_le hatb.le ▸ hφ_Icc2.symm)
      · have hint_θ : IntervalIntegrable (fun r ↦ w1pDeriv θ (t - r)) volume (t - b) t := by
          have h0 : IntervalIntegrable (w1pDeriv θ) volume 0 b :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr (integrableOn_w1pDeriv θ)
          have h1 := (h0.comp_sub_left t).symm
          rwa [sub_zero] at h1
        let F3 : ℝ → ℝ := fun s ↦ Real.exp (t - b) *
          ((-fun x ↦ ∫ r in (t - b)..x, w1pDeriv θ (t - r)) s + w1pRep hb θ b)
        have hac3 : AbsolutelyContinuousOnInterval F3 (t - b) t :=
          ((hint_θ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).neg.add
            contDiffOn_const.absolutelyContinuousOnInterval).const_mul (Real.exp (t - b))
        have heq3 : EqOn F3 φ (Icc (t - b) t) := fun s hs ↦ by
          dsimp only [F3, Pi.neg_apply]
          rw [neg_add_eq_sub]
          exact ((hφ_Icc3 hs).trans (hφ_ac3_func hs)).symm
        exact hac3.congr (uIcc_of_le htbt.le ▸ heq3)
  have hd1 : deriv φ =ᵐ[volume.restrict (Ioo 0 a)] fun s ↦ Real.exp a * w1pDeriv u s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_hasDerivAt_w1pRep ha u] with s hs hds
    have hev : φ =ᶠ[𝓝 s] fun r ↦ Real.exp a * w1pRep ha u r :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦
        hφ_Icc1 (Ioo_subset_Icc_self hr)
    exact hev.deriv_eq.trans (hds.const_mul (Real.exp a)).deriv
  have hd2 : deriv φ =ᵐ[volume.restrict (Ioo a (t - b))] fun s ↦ Real.exp s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hev : φ =ᶠ[𝓝 s] Real.exp :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦ hφ_Icc2
        (Ioo_subset_Icc_self hr)
    exact hev.deriv_eq.trans (Real.hasDerivAt_exp s).deriv
  have hd3 : deriv φ =ᵐ[volume.restrict (Ioo (t - b) t)]
      fun s ↦ -(Real.exp (t - b) * w1pDeriv θ (t - s)) := by
    have hae_θ : ∀ᵐ s ∂volume.restrict (Ioo (t - b) t),
        HasDerivAt (w1pRep hb θ) (w1pDeriv θ (t - s)) (t - s) := by
      have hmp := Measure.measurePreserving_sub_left volume t
      have hpre : (fun s ↦ t - s) ⁻¹' Ioo 0 b = Ioo (t - b) t := by
        ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;>
          linarith
      have hqmp : QuasiMeasurePreserving (fun s ↦ t - s)
          (volume.restrict (Ioo (t - b) t)) (volume.restrict (Ioo 0 b)) := by
        rw [← hpre]; exact (hmp.restrict_preimage measurableSet_Ioo).quasiMeasurePreserving
      exact hqmp.tendsto_ae.eventually (ae_hasDerivAt_w1pRep hb θ)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_θ] with s hs hds
    have hev : φ =ᶠ[𝓝 s] fun r ↦ Real.exp (t - b) * w1pRep hb θ (t - r) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦
        hφ_Icc3 (Ioo_subset_Icc_self hr)
    have hcomp : HasDerivAt (fun r ↦ Real.exp (t - b) * w1pRep hb θ (t - r))
        (-(Real.exp (t - b) * w1pDeriv θ (t - s))) s := by
      simpa [Function.comp_def, mul_neg, neg_mul] using
        ((hds.comp s ((hasDerivAt_id s).const_sub t)).const_mul (Real.exp (t - b)))
    exact hev.deriv_eq.trans hcomp.deriv
  have hdφ_memLp : MemLp (deriv φ) (ENNReal.ofReal p) (volume.restrict (Ioo 0 t)) := by
    have hp0 : 0 < p := by linarith
    have hlp1 : MemLp (deriv φ) (ENNReal.ofReal p) (volume.restrict (Ioo 0 a)) :=
      ((memLp_w1pDeriv hp u).const_mul (Real.exp a)).ae_eq hd1.symm
    have hlp2 : MemLp (deriv φ) (ENNReal.ofReal p) (volume.restrict (Ioo a (t - b))) := by
      have hexp_lp : MemLp Real.exp (ENNReal.ofReal p) (volume.restrict (Ioo a (t - b))) := by
        refine (integrable_norm_rpow_iff Real.continuous_exp.aestronglyMeasurable
          (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mp ?_
        rw [ENNReal.toReal_ofReal hp0.le]
        exact (Real.continuous_exp.norm.rpow_const fun _ ↦
          Or.inr hp0.le).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      exact hexp_lp.ae_eq hd2.symm
    have hlp3 : MemLp (deriv φ) (ENNReal.ofReal p) (volume.restrict (Ioo (t - b) t)) := by
      have hmp := Measure.measurePreserving_sub_left volume t
      have hpre : (fun s ↦ t - s) ⁻¹' Ioo 0 b = Ioo (t - b) t := by
        ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;>
          linarith
      have hmp_res : MeasurePreserving (fun s ↦ t - s)
          (volume.restrict (Ioo (t - b) t)) (volume.restrict (Ioo 0 b)) := by
        rw [← hpre]; exact hmp.restrict_preimage measurableSet_Ioo
      have hcomp_lp : MemLp (fun s ↦ w1pDeriv θ (t - s)) (ENNReal.ofReal p)
          (volume.restrict (Ioo (t - b) t)) :=
        (memLp_w1pDeriv hp θ).comp_measurePreserving hmp_res
      exact (hcomp_lp.const_mul (Real.exp (t - b))).neg.ae_eq hd3.symm
    have h1 := (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hlp1
    have h2 := (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hlp2
    have h3 := (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hlp3
    refine (((h1.add h2).add h3).restrict (Ioo 0 t)).ae_eq ?_
    have hnot_a : ∀ᵐ s ∂volume.restrict (Ioo 0 t), s ≠ a :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    have hnot_tb : ∀ᵐ s ∂volume.restrict (Ioo 0 t), s ≠ t - b :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnot_a, hnot_tb] with s hs hna hntb
    simp only [Pi.add_apply]
    rcases lt_trichotomy s a with hlt1 | rfl | hgt1
    · have hnotin2 : s ∉ Ioo a (t - b) := fun h ↦ not_lt.mpr hlt1.le h.1
      have hnotin3 : s ∉ Ioo (t - b) t := fun h ↦ not_lt.mpr (hlt1.le.trans hatb.le) h.1
      rw [indicator_of_mem (⟨hs.1, hlt1⟩ : s ∈ Ioo 0 a), indicator_of_notMem hnotin2,
        indicator_of_notMem hnotin3, add_zero, add_zero]
    · exact False.elim (hna rfl)
    · rcases lt_trichotomy s (t - b) with hlt2 | rfl | hgt2
      · have hnotin1 : s ∉ Ioo 0 a := fun h ↦ not_lt.mpr hgt1.le h.2
        have hnotin3 : s ∉ Ioo (t - b) t := fun h ↦ not_lt.mpr hlt2.le h.1
        rw [indicator_of_notMem hnotin1, indicator_of_mem (⟨hgt1, hlt2⟩ : s ∈ Ioo a (t - b)),
          indicator_of_notMem hnotin3, zero_add, add_zero]
      · exact False.elim (hntb rfl)
      · have hnotin1 : s ∉ Ioo 0 a := fun h ↦ not_lt.mpr (hatb.le.trans hgt2.le) h.2
        have hnotin2 : s ∉ Ioo a (t - b) := fun h ↦ not_lt.mpr hgt2.le h.2
        rw [indicator_of_notMem hnotin1, indicator_of_notMem hnotin2,
          indicator_of_mem (⟨hgt2, hs.2⟩ : s ∈ Ioo (t - b) t), zero_add, zero_add]
  obtain ⟨Φ, ⟨hΦ_rep, hΦ_deriv⟩, _⟩ := existsUnique_intervalW1p_of_ac ht hp hφ_ac hdφ_memLp
  refine ⟨Φ, ?_, hΦ_rep, ?_, ?_, ?_⟩
  · rw [hΦ_rep 0 (left_mem_Icc.mpr ht.le)]; simp [φ, piecewisePhi, ha.le, hu.1.1]
  · exact (hΦ_deriv.filter_mono
      (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono (Ioo_subset_Ioo_right (by linarith : a ≤ t))
          le_rfl)).ae_le).trans hd1
  · exact (hΦ_deriv.filter_mono
      (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono (Ioo_subset_Ioo ha.le (by linarith : t - b ≤ t))
          le_rfl)).ae_le).trans hd2
  · exact (hΦ_deriv.filter_mono
      (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono (Ioo_subset_Ioo_left (by linarith : 0 ≤ t - b))
          le_rfl)).ae_le).trans hd3

/-- Construction of $\Psi \in W^{1,q}(]0, t[)$ realizing `piecewisePsi` on $[0, t]$ with
$\Psi(0) = 0$ and explicit piecewise weak derivatives on $(0, b)$, $(b, t - a)$, and $(t - a,
  t)$. -/
theorem exists_intervalW1p_piecewisePsi {a b t q : ℝ} (ha : 0 < a) (hb : 0 < b) (htab : a + b < t)
    (hq : 1 ≤ q) {v : IntervalW1p 0 b q} (hv : v ∈ sobolevH (p := q) hb) :
    ∃ Ψ : IntervalW1p 0 t q,
      w1pRep (by linarith : 0 < t) Ψ 0 = 0 ∧
      (∀ s ∈ Icc 0 t, w1pRep (by linarith : 0 < t) Ψ s = piecewisePsi (a := a) (t := t) hb v s) ∧
      (w1pDeriv Ψ =ᵐ[volume.restrict (Ioo 0 b)] fun s ↦ Real.exp b * w1pDeriv v s) ∧
      (w1pDeriv Ψ =ᵐ[volume.restrict (Ioo b (t - a))] fun s ↦ Real.exp s) ∧
      (w1pDeriv Ψ =ᵐ[volume.restrict (Ioo (t - a) t)] 0) := by
  have ht : 0 < t := by linarith
  have hbta : b < t - a := by linarith
  have htat : t - a < t := by linarith
  rw [mem_sobolevH_iff, mem_sobolevWST_iff] at hv
  let ψ : ℝ → ℝ := piecewisePsi (a := a) (t := t) hb v
  have hψ_Icc1 : EqOn ψ (fun s ↦ Real.exp b * w1pRep hb v s) (Icc 0 b) := fun s hs ↦ by
    dsimp only [ψ, piecewisePsi]; exact ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h
  have hψ_Icc2 : EqOn ψ Real.exp (Icc b (t - a)) := fun s hs ↦ by
    dsimp only [ψ, piecewisePsi]
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), hv.1.2, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hs.2 h)]
  have hψ_Icc3 : EqOn ψ (fun _ ↦ Real.exp (t - a)) (Icc (t - a) t) := fun s hs ↦ by
    dsimp only [ψ, piecewisePsi]
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hbta)),
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (hbta.trans hgt))),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt))]
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 t := by
    rw [TauCeti.absolutelyContinuousOnInterval_iff_and (c := b)
      (by rw [uIcc_of_le ht.le]; exact ⟨hb.le, by linarith⟩)]
    refine ⟨?_, ?_⟩
    · exact ((absolutelyContinuousOnInterval_w1pRep hb v).const_mul (Real.exp b)).congr
        (uIcc_of_le hb.le ▸ hψ_Icc1.symm)
    · rw [TauCeti.absolutelyContinuousOnInterval_iff_and (c := t - a)
        (by rw [uIcc_of_le (by linarith)]; exact ⟨hbta.le, htat.le⟩)]
      refine ⟨?_, ?_⟩
      · exact (Real.contDiff_exp.contDiffOn.absolutelyContinuousOnInterval).congr
          (uIcc_of_le hbta.le ▸ hψ_Icc2.symm)
      · exact (contDiffOn_const.absolutelyContinuousOnInterval).congr
          (uIcc_of_le htat.le ▸ hψ_Icc3.symm)
  have hd1 : deriv ψ =ᵐ[volume.restrict (Ioo 0 b)] fun s ↦ Real.exp b * w1pDeriv v s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_hasDerivAt_w1pRep hb v] with s hs hds
    have hev : ψ =ᶠ[𝓝 s] fun r ↦ Real.exp b * w1pRep hb v r :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦
        hψ_Icc1 (Ioo_subset_Icc_self hr)
    exact hev.deriv_eq.trans (hds.const_mul (Real.exp b)).deriv
  have hd2 : deriv ψ =ᵐ[volume.restrict (Ioo b (t - a))] fun s ↦ Real.exp s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hev : ψ =ᶠ[𝓝 s] Real.exp :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦ hψ_Icc2
        (Ioo_subset_Icc_self hr)
    exact hev.deriv_eq.trans (Real.hasDerivAt_exp s).deriv
  have hd3 : deriv ψ =ᵐ[volume.restrict (Ioo (t - a) t)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hev : ψ =ᶠ[𝓝 s] fun _ ↦ Real.exp (t - a) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦ hψ_Icc3
        (Ioo_subset_Icc_self hr)
    exact hev.deriv_eq.trans (hasDerivAt_const s (Real.exp (t - a))).deriv
  have hdψ_memLp : MemLp (deriv ψ) (ENNReal.ofReal q) (volume.restrict (Ioo 0 t)) := by
    have hq0 : 0 < q := by linarith
    have hlp1 : MemLp (deriv ψ) (ENNReal.ofReal q) (volume.restrict (Ioo 0 b)) :=
      ((memLp_w1pDeriv hq v).const_mul (Real.exp b)).ae_eq hd1.symm
    have hlp2 : MemLp (deriv ψ) (ENNReal.ofReal q) (volume.restrict (Ioo b (t - a))) := by
      have hexp_lp : MemLp Real.exp (ENNReal.ofReal q) (volume.restrict (Ioo b (t - a))) := by
        refine (integrable_norm_rpow_iff Real.continuous_exp.aestronglyMeasurable
          (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top).mp ?_
        rw [ENNReal.toReal_ofReal hq0.le]
        exact (Real.continuous_exp.norm.rpow_const fun _ ↦
          Or.inr hq0.le).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      exact hexp_lp.ae_eq hd2.symm
    have hlp3 : MemLp (deriv ψ) (ENNReal.ofReal q) (volume.restrict (Ioo (t - a) t)) :=
      MemLp.zero.ae_eq hd3.symm
    have h1 := (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hlp1
    have h2 := (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hlp2
    have h3 := (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hlp3
    refine (((h1.add h2).add h3).restrict (Ioo 0 t)).ae_eq ?_
    have hnot_b : ∀ᵐ s ∂volume.restrict (Ioo 0 t), s ≠ b :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    have hnot_ta : ∀ᵐ s ∂volume.restrict (Ioo 0 t), s ≠ t - a :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnot_b, hnot_ta] with s hs hnb hnta
    simp only [Pi.add_apply]
    rcases lt_trichotomy s b with hlt1 | rfl | hgt1
    · have hnotin2 : s ∉ Ioo b (t - a) := fun h ↦ not_lt.mpr hlt1.le h.1
      have hnotin3 : s ∉ Ioo (t - a) t := fun h ↦ not_lt.mpr (hlt1.le.trans hbta.le) h.1
      rw [indicator_of_mem (⟨hs.1, hlt1⟩ : s ∈ Ioo 0 b), indicator_of_notMem hnotin2,
        indicator_of_notMem hnotin3, add_zero, add_zero]
    · exact False.elim (hnb rfl)
    · rcases lt_trichotomy s (t - a) with hlt2 | rfl | hgt2
      · have hnotin1 : s ∉ Ioo 0 b := fun h ↦ not_lt.mpr hgt1.le h.2
        have hnotin3 : s ∉ Ioo (t - a) t := fun h ↦ not_lt.mpr hlt2.le h.1
        rw [indicator_of_notMem hnotin1, indicator_of_mem (⟨hgt1, hlt2⟩ : s ∈ Ioo b (t - a)),
          indicator_of_notMem hnotin3, zero_add, add_zero]
      · exact False.elim (hnta rfl)
      · have hnotin1 : s ∉ Ioo 0 b := fun h ↦ not_lt.mpr (hbta.le.trans hgt2.le) h.2
        have hnotin2 : s ∉ Ioo b (t - a) := fun h ↦ not_lt.mpr hgt2.le h.2
        rw [indicator_of_notMem hnotin1, indicator_of_notMem hnotin2,
          indicator_of_mem (⟨hgt2, hs.2⟩ : s ∈ Ioo (t - a) t), zero_add, zero_add]
  obtain ⟨Ψ, ⟨hΨ_rep, hΨ_deriv⟩, _⟩ := existsUnique_intervalW1p_of_ac ht hq hψ_ac hdψ_memLp
  refine ⟨Ψ, ?_, hΨ_rep, ?_, ?_, ?_⟩
  · rw [hΨ_rep 0 (left_mem_Icc.mpr ht.le)]; simp [ψ, piecewisePsi, hb.le, hv.1.1]
  · exact (hΨ_deriv.filter_mono
      (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono (Ioo_subset_Ioo_right (by linarith : b ≤ t))
          le_rfl)).ae_le).trans hd1
  · exact (hΨ_deriv.filter_mono
      (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono (Ioo_subset_Ioo hb.le (by linarith : t - a ≤ t))
          le_rfl)).ae_le).trans hd2
  · exact (hΨ_deriv.filter_mono
      (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono (Ioo_subset_Ioo_left (by linarith : 0 ≤ t - a))
          le_rfl)).ae_le).trans hd3

/-- Evaluation of the primal negative-part norm `\eqref{eq:Iphi}` for `Φ` from
`exists_intervalW1p_piecewisePhi`. -/
theorem piecewisePhi_neg_cutoff_eLpNorm_eq {a b t p : ℝ} (ha : 0 < a) (hb : 0 < b) (htab : a + b
  < t)
    (hp : 1 < p) {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Icc 0 t)) (hm_nn : ∀ s ∈ Icc 0 t, 0 ≤ m s)
    {u : IntervalW1p 0 a p} (hu : u ∈ sobolevH (p := p) ha)
    {θ : IntervalW1p 0 b p} (hθ : θ ∈ sobolevG (p := p) hb)
    {Φ : IntervalW1p 0 t p}
    (hΦ_rep : ∀ s ∈ Icc 0 t, w1pRep (by linarith : 0 < t) Φ s = piecewisePhi (t := t) ha hb u θ s)
    (hΦ_d1 : w1pDeriv Φ =ᵐ[volume.restrict (Ioo 0 a)] fun s ↦ Real.exp a * w1pDeriv u s)
    (hΦ_d2 : w1pDeriv Φ =ᵐ[volume.restrict (Ioo a (t - b))] fun s ↦ Real.exp s)
    (hΦ_d3 : w1pDeriv Φ =ᵐ[volume.restrict (Ioo (t - b) t)]
      fun s ↦ -(Real.exp (t - b) * w1pDeriv θ (t - s))) :
    expWeightedLpNorm 0 p (Ioo 0 t)
      (fun s ↦ CutoffSign.neg.part (1 ^ p * |w1pRep (by linarith : 0 < t) Φ s| ^ p -
        |w1pDeriv Φ s| ^ p) ^ (1 / p) • m s) =
      Real.exp a *
        (∫ s in Ioo 0 a, m s ^ p * (|w1pDeriv u s| ^ p - |w1pRep ha u s| ^ p)) ^ (1 / p) := by
  have ht : 0 < t := by linarith
  have hp0 : 0 < p := by linarith
  rw [mem_sobolevH_iff] at hu
  rw [mem_sobolevG_iff] at hθ
  let g : ℝ → ℝ := fun s ↦
    CutoffSign.neg.part (1 ^ p * |w1pRep ht Φ s| ^ p - |w1pDeriv Φ s| ^ p) ^ (1 / p) • m s
  have hg_memLp : MemLp g (ENNReal.ofReal p) (volume.restrict (Ioo 0 t)) := by
    obtain ⟨Mm, hMm⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
    have hMm_nn : 0 ≤ Mm := (norm_nonneg _).trans (hMm 0 (left_mem_Icc.mpr ht.le))
    have hΦ_rep_lp := integrableOn_abs_rpow_w1pRep_Ioo ht hp0 Φ
    have hΦ_der_lp := integrableOn_abs_rpow_w1pDeriv_Ioo hp.le Φ
    have hmeas : AEStronglyMeasurable g (volume.restrict (Ioo 0 t)) := by
      dsimp only [g]
      simp only [CutoffSign.part_neg]
      exact ((continuous_id.rpow_const fun _ ↦
        Or.inr (one_div_nonneg.mpr hp0.le)).comp_aestronglyMeasurable
        (continuous_max.comp_aestronglyMeasurable
          (((hΦ_rep_lp.aestronglyMeasurable.const_mul _).sub
            hΦ_der_lp.aestronglyMeasurable).neg.prodMk aestronglyMeasurable_const))).smul
        ((hm_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hp0.le]
    refine Integrable.mono' ((hΦ_der_lp.add hΦ_rep_lp).const_mul (Mm ^ p))
      ((continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable hmeas.norm)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
    have hs_icc := Ioo_subset_Icc_self hs
    have hms_nn := hm_nn s hs_icc
    have hneg_nn : 0 ≤ CutoffSign.neg.part (1 ^ p * |w1pRep ht Φ s| ^ p - |w1pDeriv Φ s| ^ p) :=
      CutoffSign.part_nonneg .neg _
    dsimp only [g, Pi.add_apply]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hneg_nn _) hms_nn),
      Real.mul_rpow (Real.rpow_nonneg hneg_nn _) hms_nn,
      ← Real.rpow_mul hneg_nn, one_div_mul_cancel hp0.ne', Real.rpow_one, mul_comm]
    have hm_le : m s ^ p ≤ Mm ^ p := by
      have h1 : m s ≤ Mm := by simpa only [Real.norm_of_nonneg hms_nn] using hMm s hs_icc
      exact Real.rpow_le_rpow hms_nn h1 hp0.le
    have hneg_le : CutoffSign.neg.part (1 ^ p * |w1pRep ht Φ s| ^ p - |w1pDeriv Φ s| ^ p) ≤
        |w1pDeriv Φ s| ^ p + |w1pRep ht Φ s| ^ p := by
      simp only [CutoffSign.part_neg, Real.one_rpow, one_mul, neg_sub, max_le_iff]
      refine ⟨?_, add_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg
        _) p)⟩
      linarith [Real.rpow_nonneg (abs_nonneg (w1pRep ht Φ s)) p]
    exact mul_le_mul hm_le hneg_le hneg_nn (Real.rpow_nonneg hMm_nn p)
  have hnorm_eq : expWeightedLpNorm 0 p (Ioo 0 t) g = (∫ s in Ioo 0 t, ‖g s‖ ^ p) ^ (1 / p) := by
    rw [expWeightedLpNorm_zero_weight, hg_memLp.eLpNorm_eq_integral_rpow_norm
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
      ENNReal.toReal_ofReal hp0.le, one_div]
  have hae_Ioo_a : ∀ᵐ s ∂volume.restrict (Ioo 0 a),
      ‖g s‖ ^ p = Real.exp (a * p) * (m s ^ p * (|w1pDeriv u s| ^ p - |w1pRep ha u s| ^ p)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hΦ_d1, hu.2] with s hs hds ⟨hu0, huder⟩
    have hs_t : s ∈ Icc 0 t := ⟨hs.1.le, by linarith [hs.2]⟩
    have hs_a : s ∈ Icc 0 a := Ioo_subset_Icc_self hs
    have hrep_s : w1pRep ht Φ s = Real.exp a * w1pRep ha u s := by
      rw [hΦ_rep s hs_t]; dsimp only [piecewisePhi]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hs_a.2 h
    have hpow_le : |w1pRep ha u s| ^ p ≤ |w1pDeriv u s| ^ p := by
      rw [abs_of_nonneg hu0, abs_of_nonneg (hu0.trans huder)]
      exact Real.rpow_le_rpow hu0 huder hp0.le
    have hneg_eq : CutoffSign.neg.part (1 ^ p * |w1pRep ht Φ s| ^ p - |w1pDeriv Φ s| ^ p) =
        Real.exp (a * p) * (|w1pDeriv u s| ^ p - |w1pRep ha u s| ^ p) := by
      rw [hrep_s, hds, Real.one_rpow, one_mul, CutoffSign.part_neg, neg_sub,
        abs_mul, abs_mul, abs_of_pos (Real.exp_pos a),
        Real.mul_rpow (Real.exp_pos a).le (abs_nonneg _),
        Real.mul_rpow (Real.exp_pos a).le (abs_nonneg _),
        ← Real.exp_mul, ← mul_sub,
        max_eq_left (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hpow_le))]
    have hnn_rhs : 0 ≤ Real.exp (a * p) * (|w1pDeriv u s| ^ p - |w1pRep ha u s| ^ p) :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hpow_le)
    dsimp only [g]
    rw [hneg_eq, smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hnn_rhs _) (hm_nn s hs_t)),
      Real.mul_rpow (Real.rpow_nonneg hnn_rhs _) (hm_nn s hs_t),
      ← Real.rpow_mul hnn_rhs, one_div_mul_cancel hp0.ne', Real.rpow_one]
    ring
  have hae_zero_rest : ∀ᵐ s ∂volume.restrict (Ioo a t), ‖g s‖ ^ p = 0 := by
    have hnot : ∀ᵐ s ∂volume.restrict (Ioo a t), s ≠ t - b :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    have hae_θ : ∀ᵐ s ∂volume.restrict (Ioo (t - b) t),
        |w1pDeriv θ (t - s)| ≤ w1pRep hb θ (t - s) := by
      have hmp := Measure.measurePreserving_sub_left volume t
      have hpre : (fun s ↦ t - s) ⁻¹' Ioo 0 b = Ioo (t - b) t := by
        ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;>
          linarith
      have hqmp : QuasiMeasurePreserving (fun s ↦ t - s)
          (volume.restrict (Ioo (t - b) t)) (volume.restrict (Ioo 0 b)) := by
        rw [← hpre]; exact (hmp.restrict_preimage measurableSet_Ioo).quasiMeasurePreserving
      exact hqmp.ae hθ.2
    have h2' : ∀ᵐ s ∂volume.restrict (Ioo a t), s ∈ Ioo a (t - b) → w1pDeriv Φ s = Real.exp s :=
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp hΦ_d2)
    have h3' : ∀ᵐ s ∂volume.restrict (Ioo a t),
        s ∈ Ioo (t - b) t → w1pDeriv Φ s = -(Real.exp (t - b) * w1pDeriv θ (t - s)) :=
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp hΦ_d3)
    have hθ' : ∀ᵐ s ∂volume.restrict (Ioo a t),
        s ∈ Ioo (t - b) t → |w1pDeriv θ (t - s)| ≤ w1pRep hb θ (t - s) :=
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp hae_θ)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnot, h2', h3', hθ']
      with s hs hnot hd2 hd3 hθs
    have hs_t : s ∈ Icc 0 t := ⟨by linarith [hs.1], hs.2.le⟩
    have hneg0 : CutoffSign.neg.part (1 ^ p * |w1pRep ht Φ s| ^ p - |w1pDeriv Φ s| ^ p) = 0 := by
      rcases lt_or_gt_of_ne hnot with hlt | hgt
      · have hd2s := hd2 ⟨hs.1, hlt⟩
        have hreps : w1pRep ht Φ s = Real.exp s := by
          rw [hΦ_rep s hs_t]; dsimp only [piecewisePhi]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs.1)),
            ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h)]
        rw [hreps, hd2s, Real.one_rpow, one_mul, sub_self, CutoffSign.part_neg, neg_zero, max_self]
      · have hd3s := hd3 ⟨hgt, hs.2⟩
        have hθs' := hθs ⟨hgt, hs.2⟩
        have hreps : w1pRep ht Φ s = Real.exp (t - b) * w1pRep hb θ (t - s) := by
          rw [hΦ_rep s hs_t]; dsimp only [piecewisePhi]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith))),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt))]
        have hpow_le : |w1pDeriv θ (t - s)| ^ p ≤ |w1pRep hb θ (t - s)| ^ p := by
          rw [abs_of_nonneg ((abs_nonneg _).trans hθs')]
          exact Real.rpow_le_rpow (abs_nonneg _) hθs' hp0.le
        rw [hreps, hd3s, Real.one_rpow, one_mul, abs_mul, abs_neg, abs_mul,
          abs_of_pos (Real.exp_pos _), Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _),
          Real.mul_rpow (Real.exp_pos _).le (abs_nonneg (w1pDeriv θ (t - s))),
          CutoffSign.part_neg, neg_sub, max_eq_right]
        exact sub_nonpos.mpr
          (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (Real.exp_pos _).le p))
    dsimp only [g]
    rw [hneg0, Real.zero_rpow (one_div_pos.mpr hp0).ne', zero_smul, norm_zero,
      Real.zero_rpow hp0.ne']
  have hint_split : ∫ s in Ioo 0 t, ‖g s‖ ^ p =
      Real.exp (a * p) * ∫ s in Ioo 0 a, m s ^ p * (|w1pDeriv u s| ^ p - |w1pRep ha u s| ^ p) := by
    have h_ae_union : (Ioo 0 t : Set ℝ) =ᵐ[volume] Ioo 0 a ∪ Ioo a t := by
      have hne_a : ∀ᵐ s ∂volume, s ≠ a := ae_iff.mpr (by simp)
      filter_upwards [hne_a] with s hs
      simp only [mem_Ioo, mem_union]
      constructor
      · intro h
        rcases lt_or_gt_of_ne hs with hlt | hgt
        · exact Or.inl ⟨h.1, hlt⟩
        · exact Or.inr ⟨hgt, h.2⟩
      · rintro (h | h)
        · exact ⟨h.1, h.2.trans (by linarith)⟩
        · exact ⟨ha.trans h.1, h.2⟩
    have hg_int_all : IntegrableOn (fun s ↦ ‖g s‖ ^ p) (Ioo 0 t) volume := by
      have h1 :=
        hg_memLp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hp0.le] at h1
    rw [setIntegral_congr_set h_ae_union,
      setIntegral_union
        (disjoint_left.mpr fun s (hs1 : s ∈ Ioo 0 a) (hs2 : s ∈ Ioo a t) ↦
          not_lt.mpr hs1.2.le hs2.1)
        measurableSet_Ioo (hg_int_all.mono_set (Ioo_subset_Ioo_right (by linarith : a ≤ t)))
        (hg_int_all.mono_set (Ioo_subset_Ioo_left ha.le)),
      integral_eq_zero_of_ae hae_zero_rest, add_zero, integral_congr_ae hae_Ioo_a,
      integral_const_mul]
  have hint_nn : 0 ≤ ∫ s in Ioo 0 a, m s ^ p * (|w1pDeriv u s| ^ p - |w1pRep ha u s| ^ p) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hu.2] with s hs ⟨hu0, huder⟩
    have hpow : |w1pRep ha u s| ^ p ≤ |w1pDeriv u s| ^ p := by
      rw [abs_of_nonneg hu0, abs_of_nonneg (hu0.trans huder)]
      exact Real.rpow_le_rpow hu0 huder hp0.le
    exact mul_nonneg (Real.rpow_nonneg (hm_nn s ⟨hs.1.le, by linarith [hs.2]⟩) p)
      (sub_nonneg.mpr hpow)
  rw [hnorm_eq, hint_split, Real.mul_rpow (Real.exp_pos _).le hint_nn,
    ← Real.exp_mul, mul_assoc, mul_one_div_cancel hp0.ne', mul_one]

/-- Evaluation of the dual negative-part norm `\eqref{eq:Ipsi}` for `Ψ` from
`exists_intervalW1p_piecewisePsi`. -/
theorem piecewisePsi_neg_cutoff_eLpNorm_eq {a b t q : ℝ} (ha : 0 < a) (hb : 0 < b) (htab : a + b
  < t)
    (hq : 1 < q) {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Icc 0 t)) (hm_nn : ∀ s ∈ Icc 0 t, 0 ≤ m s)
    {v : IntervalW1p 0 b q} (hv : v ∈ sobolevH (p := q) hb)
    {Ψ : IntervalW1p 0 t q}
    (hΨ_rep : ∀ s ∈ Icc 0 t,
      w1pRep (by linarith : 0 < t) Ψ s = piecewisePsi (a := a) (t := t) hb v s)
    (hΨ_d1 : w1pDeriv Ψ =ᵐ[volume.restrict (Ioo 0 b)] fun s ↦ Real.exp b * w1pDeriv v s)
    (hΨ_d2 : w1pDeriv Ψ =ᵐ[volume.restrict (Ioo b (t - a))] fun s ↦ Real.exp s)
    (hΨ_d3 : w1pDeriv Ψ =ᵐ[volume.restrict (Ioo (t - a) t)] 0) :
    expWeightedLpNorm 0 q (Ioo 0 t)
      (fun s ↦ CutoffSign.neg.part (1 ^ q * |w1pRep (by linarith : 0 < t) Ψ s| ^ q -
        |w1pDeriv Ψ s| ^ q) ^ (1 / q) • m s) =
      Real.exp b *
        (∫ s in Ioo 0 b,
          max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 * m s ^ q) ^ (1 / q) := by
  have ht : 0 < t := by linarith
  have hq0 : 0 < q := by linarith
  rw [mem_sobolevH_iff] at hv
  let g : ℝ → ℝ := fun s ↦
    CutoffSign.neg.part (1 ^ q * |w1pRep ht Ψ s| ^ q - |w1pDeriv Ψ s| ^ q) ^ (1 / q) • m s
  have hg_memLp : MemLp g (ENNReal.ofReal q) (volume.restrict (Ioo 0 t)) := by
    obtain ⟨Mm, hMm⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
    have hMm_nn : 0 ≤ Mm := (norm_nonneg _).trans (hMm 0 (left_mem_Icc.mpr ht.le))
    have hΨ_rep_lp := integrableOn_abs_rpow_w1pRep_Ioo ht hq0 Ψ
    have hΨ_der_lp := integrableOn_abs_rpow_w1pDeriv_Ioo hq.le Ψ
    have hmeas : AEStronglyMeasurable g (volume.restrict (Ioo 0 t)) := by
      dsimp only [g]
      simp only [CutoffSign.part_neg]
      exact ((continuous_id.rpow_const fun _ ↦
        Or.inr (one_div_nonneg.mpr hq0.le)).comp_aestronglyMeasurable
        (continuous_max.comp_aestronglyMeasurable
          (((hΨ_rep_lp.aestronglyMeasurable.const_mul _).sub
            hΨ_der_lp.aestronglyMeasurable).neg.prodMk aestronglyMeasurable_const))).smul
        ((hm_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hq0.le]
    refine Integrable.mono' ((hΨ_der_lp.add hΨ_rep_lp).const_mul (Mm ^ q))
      ((continuous_id.rpow_const fun _ ↦ Or.inr hq0.le).comp_aestronglyMeasurable hmeas.norm)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
    have hs_icc := Ioo_subset_Icc_self hs
    have hms_nn := hm_nn s hs_icc
    have hneg_nn : 0 ≤ CutoffSign.neg.part (1 ^ q * |w1pRep ht Ψ s| ^ q - |w1pDeriv Ψ s| ^ q) :=
      CutoffSign.part_nonneg .neg _
    dsimp only [g, Pi.add_apply]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hneg_nn _) hms_nn),
      Real.mul_rpow (Real.rpow_nonneg hneg_nn _) hms_nn,
      ← Real.rpow_mul hneg_nn, one_div_mul_cancel hq0.ne', Real.rpow_one, mul_comm]
    have hm_le : m s ^ q ≤ Mm ^ q := by
      have h1 : m s ≤ Mm := by simpa only [Real.norm_of_nonneg hms_nn] using hMm s hs_icc
      exact Real.rpow_le_rpow hms_nn h1 hq0.le
    have hneg_le : CutoffSign.neg.part (1 ^ q * |w1pRep ht Ψ s| ^ q - |w1pDeriv Ψ s| ^ q) ≤
        |w1pDeriv Ψ s| ^ q + |w1pRep ht Ψ s| ^ q := by
      simp only [CutoffSign.part_neg, Real.one_rpow, one_mul, neg_sub, max_le_iff]
      refine ⟨?_, add_nonneg (Real.rpow_nonneg (abs_nonneg _) q) (Real.rpow_nonneg (abs_nonneg
        _) q)⟩
      linarith [Real.rpow_nonneg (abs_nonneg (w1pRep ht Ψ s)) q]
    exact mul_le_mul hm_le hneg_le hneg_nn (Real.rpow_nonneg hMm_nn q)
  have hnorm_eq : expWeightedLpNorm 0 q (Ioo 0 t) g = (∫ s in Ioo 0 t, ‖g s‖ ^ q) ^ (1 / q) := by
    rw [expWeightedLpNorm_zero_weight, hg_memLp.eLpNorm_eq_integral_rpow_norm
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
      ENNReal.toReal_ofReal hq0.le, one_div]
  have hae_Ioo_b : ∀ᵐ s ∂volume.restrict (Ioo 0 b),
      ‖g s‖ ^ q =
        Real.exp (b * q) * (max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 * m s ^ q) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hΨ_d1, hv.2] with s hs hds ⟨hv0, hvder⟩
    have hs_t : s ∈ Icc 0 t := ⟨hs.1.le, by linarith [hs.2]⟩
    have hs_b : s ∈ Icc 0 b := Ioo_subset_Icc_self hs
    have hrep_s : w1pRep ht Ψ s = Real.exp b * w1pRep hb v s := by
      rw [hΨ_rep s hs_t]; dsimp only [piecewisePsi]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hs_b.2 h
    have hpow_le : |w1pRep hb v s| ^ q ≤ |w1pDeriv v s| ^ q := by
      rw [abs_of_nonneg hv0, abs_of_nonneg (hv0.trans hvder)]
      exact Real.rpow_le_rpow hv0 hvder hq0.le
    have hneg_eq : CutoffSign.neg.part (1 ^ q * |w1pRep ht Ψ s| ^ q - |w1pDeriv Ψ s| ^ q) =
        Real.exp (b * q) * max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 := by
      rw [hrep_s, hds, Real.one_rpow, one_mul, CutoffSign.part_neg, neg_sub,
        abs_mul, abs_mul, abs_of_pos (Real.exp_pos b),
        Real.mul_rpow (Real.exp_pos b).le (abs_nonneg _),
        Real.mul_rpow (Real.exp_pos b).le (abs_nonneg _),
        ← Real.exp_mul, ← mul_sub,
        max_eq_left (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hpow_le)),
        max_eq_left (sub_nonneg.mpr hpow_le)]
    have hnn_rhs : 0 ≤ Real.exp (b * q) * max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 :=
      mul_nonneg (Real.exp_pos _).le (le_max_right _ 0)
    dsimp only [g]
    rw [hneg_eq, smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hnn_rhs _) (hm_nn s hs_t)),
      Real.mul_rpow (Real.rpow_nonneg hnn_rhs _) (hm_nn s hs_t),
      ← Real.rpow_mul hnn_rhs, one_div_mul_cancel hq0.ne', Real.rpow_one]
    ring
  have hae_zero_rest : ∀ᵐ s ∂volume.restrict (Ioo b t), ‖g s‖ ^ q = 0 := by
    have hnot : ∀ᵐ s ∂volume.restrict (Ioo b t), s ≠ t - a :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    have h2' : ∀ᵐ s ∂volume.restrict (Ioo b t), s ∈ Ioo b (t - a) → w1pDeriv Ψ s = Real.exp s :=
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp hΨ_d2)
    have h3' : ∀ᵐ s ∂volume.restrict (Ioo b t), s ∈ Ioo (t - a) t → w1pDeriv Ψ s = (0 : ℝ → ℝ) s :=
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp hΨ_d3)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnot, h2', h3'] with s hs hnot hd2 hd3
    have hs_t : s ∈ Icc 0 t := ⟨by linarith [hs.1], hs.2.le⟩
    have hneg0 : CutoffSign.neg.part (1 ^ q * |w1pRep ht Ψ s| ^ q - |w1pDeriv Ψ s| ^ q) = 0 := by
      rcases lt_or_gt_of_ne hnot with hlt | hgt
      · have hd2s := hd2 ⟨hs.1, hlt⟩
        have hreps : w1pRep ht Ψ s = Real.exp s := by
          rw [hΨ_rep s hs_t]; dsimp only [piecewisePsi]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs.1)),
            ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h)]
        rw [hreps, hd2s, Real.one_rpow, one_mul, sub_self, CutoffSign.part_neg, neg_zero, max_self]
      · have hd3s := hd3 ⟨hgt, hs.2⟩
        have hreps : w1pRep ht Ψ s = Real.exp (t - a) := by
          rw [hΨ_rep s hs_t]; dsimp only [piecewisePsi]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith))),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt))]
        rw [hreps, hd3s, Pi.zero_apply, abs_zero, Real.zero_rpow hq0.ne', sub_zero,
          Real.one_rpow, one_mul, CutoffSign.part_neg, max_eq_right]
        linarith [Real.rpow_nonneg (abs_nonneg (Real.exp (t - a))) q]
    dsimp only [g]
    rw [hneg0, Real.zero_rpow (one_div_pos.mpr hq0).ne', zero_smul, norm_zero,
      Real.zero_rpow hq0.ne']
  have hint_split : ∫ s in Ioo 0 t, ‖g s‖ ^ q =
      Real.exp (b * q) * ∫ s in Ioo 0 b,
        max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 * m s ^ q := by
    have h_ae_union : (Ioo 0 t : Set ℝ) =ᵐ[volume] Ioo 0 b ∪ Ioo b t := by
      have hne_b : ∀ᵐ s ∂volume, s ≠ b := ae_iff.mpr (by simp)
      filter_upwards [hne_b] with s hs
      simp only [mem_Ioo, mem_union]
      constructor
      · intro h
        rcases lt_or_gt_of_ne hs with hlt | hgt
        · exact Or.inl ⟨h.1, hlt⟩
        · exact Or.inr ⟨hgt, h.2⟩
      · rintro (h | h)
        · exact ⟨h.1, h.2.trans (by linarith)⟩
        · exact ⟨hb.trans h.1, h.2⟩
    have hg_int_all : IntegrableOn (fun s ↦ ‖g s‖ ^ q) (Ioo 0 t) volume := by
      have h1 := hg_memLp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hq0.le] at h1
    rw [setIntegral_congr_set h_ae_union,
      setIntegral_union
        (disjoint_left.mpr fun s (hs1 : s ∈ Ioo 0 b) (hs2 : s ∈ Ioo b t) ↦
          not_lt.mpr hs1.2.le hs2.1)
        measurableSet_Ioo (hg_int_all.mono_set (Ioo_subset_Ioo_right (by linarith : b ≤ t)))
        (hg_int_all.mono_set (Ioo_subset_Ioo_left hb.le)),
      integral_eq_zero_of_ae hae_zero_rest, add_zero, integral_congr_ae hae_Ioo_b,
      integral_const_mul]
  have hint_nn : 0 ≤ ∫ s in Ioo 0 b,
      max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 * m s ^ q :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (le_max_right _ 0)
        (Real.rpow_nonneg (hm_nn s ⟨hs.1.le, by linarith [hs.2]⟩) q)
  rw [hnorm_eq, hint_split, Real.mul_rpow (Real.exp_pos _).le hint_nn,
    ← Real.exp_mul, mul_assoc, mul_one_div_cancel hq0.ne', mul_one]

/-- Evaluation of the denominator integral `\eqref{eq:Ichi}` pairing `Φ` (`Property P_{a,b}^p`)
and `ι_t Ψ` (`Property P_{b,a}^q`). -/
theorem piecewisePhi_piecewisePsi_denom_eq {a b t p : ℝ} (ha : 0 < a) (hb : 0 < b) (htab : a + b
  < t)
    (hp : 1 < p) {u : IntervalW1p 0 a p} (hu : u ∈ sobolevH (p := p) ha)
    {θ : IntervalW1p 0 b p} (hθ : θ ∈ sobolevG (p := p) hb)
    {v : IntervalW1p 0 b p.conjExponent} (hv : v ∈ sobolevH (p := p.conjExponent) hb)
    {Φ : IntervalW1p 0 t p}
    (hΦ_rep : ∀ s ∈ Icc 0 t, w1pRep (by linarith : 0 < t) Φ s = piecewisePhi (t := t) ha hb u θ s)
    (hΦ_d1 : w1pDeriv Φ =ᵐ[volume.restrict (Ioo 0 a)] fun s ↦ Real.exp a * w1pDeriv u s)
    (hΦ_d2 : w1pDeriv Φ =ᵐ[volume.restrict (Ioo a (t - b))] fun s ↦ Real.exp s)
    (hΦ_d3 : w1pDeriv Φ =ᵐ[volume.restrict (Ioo (t - b) t)]
      fun s ↦ -(Real.exp (t - b) * w1pDeriv θ (t - s)))
    {Ψ : IntervalW1p 0 t p.conjExponent}
    (hΨ_rep : ∀ s ∈ Icc 0 t,
      w1pRep (by linarith : 0 < t) Ψ s = piecewisePsi (a := a) (t := t) hb v s)
    (hΨ_d1 : w1pDeriv Ψ =ᵐ[volume.restrict (Ioo 0 b)] fun s ↦ Real.exp b * w1pDeriv v s) :
    ∫ s in Ioo 0 t,
      (CutoffSign.pos.part (1 ^ p * |w1pRep (by linarith : 0 < t) Φ s| ^ p - |w1pDeriv Φ s| ^ p) ^
        (1 / p)) *
      (CutoffSign.neg.part (1 ^ p.conjExponent *
        |timeReflect t (w1pRep (by linarith : 0 < t) Ψ) s| ^ p.conjExponent -
        |timeReflect t (w1pDeriv Ψ) s| ^ p.conjExponent) ^ (1 / p.conjExponent)) =
      Real.exp t * kernelRatioDenom hb θ v := by
  have ht : 0 < t := by linarith
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < p.conjExponent := hpq.symm.pos
  let q := p.conjExponent
  rw [mem_sobolevH_iff] at hu hv
  rw [mem_sobolevG_iff] at hθ
  let F : ℝ → ℝ := fun s ↦
    (CutoffSign.pos.part (1 ^ p * |w1pRep ht Φ s| ^ p - |w1pDeriv Φ s| ^ p) ^ (1 / p)) *
    (CutoffSign.neg.part (1 ^ q * |timeReflect t (w1pRep ht Ψ) s| ^ q -
      |timeReflect t (w1pDeriv Ψ) s| ^ q) ^ (1 / q))
  have hae_zero_init : ∀ᵐ s ∂volume.restrict (Ioo 0 (t - b)), F s = 0 := by
    have hnot : ∀ᵐ s ∂volume.restrict (Ioo 0 (t - b)), s ≠ a :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    have h1' : ∀ᵐ s ∂volume.restrict (Ioo 0 (t - b)),
        s ∈ Ioo 0 a → w1pDeriv Φ s = Real.exp a * w1pDeriv u s :=
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp hΦ_d1)
    have h2' : ∀ᵐ s ∂volume.restrict (Ioo 0 (t - b)),
        s ∈ Ioo a (t - b) → w1pDeriv Φ s = Real.exp s :=
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp hΦ_d2)
    have hu' : ∀ᵐ s ∂volume.restrict (Ioo 0 (t - b)),
        s ∈ Ioo 0 a → 0 ≤ w1pRep ha u s ∧ w1pRep ha u s ≤ w1pDeriv u s :=
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp hu.2)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnot, h1', h2', hu']
      with s hs hnot hd1 hd2 hus
    have hs_t : s ∈ Icc 0 t := ⟨hs.1.le, by linarith [hs.2]⟩
    have hpos0 : CutoffSign.pos.part (1 ^ p * |w1pRep ht Φ s| ^ p - |w1pDeriv Φ s| ^ p) = 0 := by
      rcases lt_or_gt_of_ne hnot with hlt | hgt
      · obtain ⟨hu0, huder⟩ := hus ⟨hs.1, hlt⟩
        have hd1s := hd1 ⟨hs.1, hlt⟩
        have hreps : w1pRep ht Φ s = Real.exp a * w1pRep ha u s := by
          rw [hΦ_rep s hs_t]; dsimp only [piecewisePhi]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h
        have hpow_le : |w1pRep ha u s| ^ p ≤ |w1pDeriv u s| ^ p := by
          rw [abs_of_nonneg hu0, abs_of_nonneg (hu0.trans huder)]
          exact Real.rpow_le_rpow hu0 huder hp0.le
        rw [hreps, hd1s, Real.one_rpow, one_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos a),
          Real.mul_rpow (Real.exp_pos a).le (abs_nonneg _),
          Real.mul_rpow (Real.exp_pos a).le (abs_nonneg _), CutoffSign.part_pos, max_eq_right]
        exact sub_nonpos.mpr
          (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (Real.exp_pos a).le p))
      · have hd2s := hd2 ⟨hgt, hs.2⟩
        have hreps : w1pRep ht Φ s = Real.exp s := by
          rw [hΦ_rep s hs_t]; dsimp only [piecewisePhi]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)),
            ite_eq_left_iff.mpr (fun h ↦ absurd hs.2.le h)]
        rw [hreps, hd2s, Real.one_rpow, one_mul, sub_self, CutoffSign.part_pos, max_self]
    dsimp only [F]
    rw [hpos0, Real.zero_rpow (one_div_pos.mpr hp0).ne', zero_mul]
  have hae_tail : ∀ᵐ s ∂volume.restrict (Ioo (t - b) t), F s =
      Real.exp t *
        (max (|w1pRep hb θ (t - s)| ^ p - |w1pDeriv θ (t - s)| ^ p) 0 ^ (1 / p) *
          max (|w1pDeriv v (t - s)| ^ q - |w1pRep hb v (t - s)| ^ q) 0 ^ (1 / q)) := by
    have hmp := Measure.measurePreserving_sub_left volume t
    have hpre : (fun s ↦ t - s) ⁻¹' Ioo 0 b = Ioo (t - b) t := by
      ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    have hqmp : QuasiMeasurePreserving (fun s ↦ t - s)
        (volume.restrict (Ioo (t - b) t)) (volume.restrict (Ioo 0 b)) := by
      rw [← hpre]; exact (hmp.restrict_preimage measurableSet_Ioo).quasiMeasurePreserving
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hΦ_d3, hqmp.ae_eq_comp hΨ_d1,
      hqmp.ae hθ.2, hqmp.ae hv.2] with s hs hd3 hΨds hθs hvs
    have hs_t : s ∈ Icc 0 t := ⟨by linarith [hs.1], hs.2.le⟩
    have hts_t : t - s ∈ Icc 0 t := ⟨sub_nonneg.mpr hs.2.le, sub_le_self t (by linarith [hs.1])⟩
    have hts_b : t - s ∈ Icc 0 b := ⟨sub_nonneg.mpr hs.2.le, by linarith [hs.1]⟩
    have hΦ_s : w1pRep ht Φ s = Real.exp (t - b) * w1pRep hb θ (t - s) := by
      rw [hΦ_rep s hs_t]; dsimp only [piecewisePhi]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith [hs.1]))),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs.1))]
    have hΨ_ts : timeReflect t (w1pRep ht Ψ) s = Real.exp b * w1pRep hb v (t - s) := by
      rw [timeReflect_apply, hΨ_rep (t - s) hts_t]; dsimp only [piecewisePsi]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hts_b.2 h
    have hΨ_dts : timeReflect t (w1pDeriv Ψ) s = Real.exp b * w1pDeriv v (t - s) := by
      rw [timeReflect_apply]; exact hΨds
    have hθ_pow : |w1pDeriv θ (t - s)| ^ p ≤ |w1pRep hb θ (t - s)| ^ p := by
      rw [abs_of_nonneg ((abs_nonneg _).trans hθs)]
      exact Real.rpow_le_rpow (abs_nonneg _) hθs hp0.le
    have hv_pow : |w1pRep hb v (t - s)| ^ q ≤ |w1pDeriv v (t - s)| ^ q := by
      rw [abs_of_nonneg hvs.1, abs_of_nonneg (hvs.1.trans hvs.2)]
      exact Real.rpow_le_rpow hvs.1 hvs.2 hq0.le
    have hpart1 : CutoffSign.pos.part (1 ^ p * |w1pRep ht Φ s| ^ p - |w1pDeriv Φ s| ^ p) ^ (1 / p) =
        Real.exp (t - b) * max (|w1pRep hb θ (t - s)| ^ p - |w1pDeriv θ (t - s)| ^ p) 0 ^ (1 /
          p) := by
      simp only [hΦ_s, hd3, Real.one_rpow, one_mul, abs_neg, abs_mul,
        abs_of_pos (Real.exp_pos (t - b))]
      rw [Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _),
        Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _),
        ← mul_sub, CutoffSign.part_pos,
        max_eq_left (mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le p) (sub_nonneg.mpr hθ_pow)),
        max_eq_left (sub_nonneg.mpr hθ_pow),
        Real.mul_rpow (Real.rpow_nonneg (Real.exp_pos _).le p) (sub_nonneg.mpr hθ_pow),
        ← Real.rpow_mul (Real.exp_pos _).le, mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hpart2 : CutoffSign.neg.part (1 ^ q * |timeReflect t (w1pRep ht Ψ) s| ^ q -
        |timeReflect t (w1pDeriv Ψ) s| ^ q) ^ (1 / q) =
        Real.exp b * max (|w1pDeriv v (t - s)| ^ q - |w1pRep hb v (t - s)| ^ q) 0 ^ (1 / q) := by
      simp only [hΨ_ts, hΨ_dts, Real.one_rpow, one_mul, abs_mul, abs_of_pos (Real.exp_pos b)]
      rw [Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _),
        Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _),
        CutoffSign.part_neg, neg_sub, ← mul_sub,
        max_eq_left (mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le q) (sub_nonneg.mpr hv_pow)),
        max_eq_left (sub_nonneg.mpr hv_pow),
        Real.mul_rpow (Real.rpow_nonneg (Real.exp_pos _).le q) (sub_nonneg.mpr hv_pow),
        ← Real.rpow_mul (Real.exp_pos _).le, mul_one_div_cancel hq0.ne', Real.rpow_one]
    dsimp only [F]
    rw [hpart1, hpart2, show Real.exp (t - b) *
        max (|w1pRep hb θ (t - s)| ^ p - |w1pDeriv θ (t - s)| ^ p) 0 ^ (1 / p) *
        (Real.exp b * max (|w1pDeriv v (t - s)| ^ q - |w1pRep hb v (t - s)| ^ q) 0 ^ (1 / q)) =
        (Real.exp (t - b) * Real.exp b) *
          (max (|w1pRep hb θ (t - s)| ^ p - |w1pDeriv θ (t - s)| ^ p) 0 ^ (1 / p) *
            max (|w1pDeriv v (t - s)| ^ q - |w1pRep hb v (t - s)| ^ q) 0 ^ (1 / q)) by ring,
      ← Real.exp_add, sub_add_cancel]
  have hF_int : IntegrableOn F (Ioo 0 t) volume := by
    have hΦ_rep_lp := integrableOn_abs_rpow_w1pRep_Ioo ht hp0 Φ
    have hΦ_der_lp := integrableOn_abs_rpow_w1pDeriv_Ioo hp.le Φ
    have hΨ_rep_lp := integrableOn_abs_rpow_w1pRep_Ioo ht hq0 Ψ
    have hΨ_der_lp := integrableOn_abs_rpow_w1pDeriv_Ioo hpq.symm.lt.le Ψ
    have hmp := Measure.measurePreserving_sub_left volume t
    have hpre : (fun s ↦ t - s) ⁻¹' Ioo 0 t = Ioo 0 t := by
      ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    have hmp_res : MeasurePreserving (fun s ↦ t - s)
        (volume.restrict (Ioo 0 t)) (volume.restrict (Ioo 0 t)) := by
      have h1 := hmp.restrict_preimage (s := Ioo 0 t) measurableSet_Ioo
      rwa [hpre] at h1
    have hΨ_rep_refl : IntegrableOn (fun s ↦ |timeReflect t (w1pRep ht Ψ) s| ^ q)
        (Ioo 0 t) volume :=
      memLp_one_iff_integrable.mp
        (((memLp_one_iff_integrable.mpr hΨ_rep_lp).comp_measurePreserving hmp_res).ae_eq
          (ae_of_all _ fun s ↦ by simp only [Function.comp_apply, timeReflect_apply]; rfl))
    have hΨ_der_refl : IntegrableOn (fun s ↦ |timeReflect t (w1pDeriv Ψ) s| ^ q)
        (Ioo 0 t) volume :=
      memLp_one_iff_integrable.mp
        (((memLp_one_iff_integrable.mpr hΨ_der_lp).comp_measurePreserving hmp_res).ae_eq
          (ae_of_all _ fun s ↦ by simp only [Function.comp_apply, timeReflect_apply]; rfl))
    have hmeas : AEStronglyMeasurable F (volume.restrict (Ioo 0 t)) := by
      dsimp only [F]
      simp only [CutoffSign.part_pos, CutoffSign.part_neg]
      exact ((continuous_id.rpow_const fun _ ↦
        Or.inr (one_div_nonneg.mpr hp0.le)).comp_aestronglyMeasurable
        (continuous_max.comp_aestronglyMeasurable
          (((hΦ_rep_lp.aestronglyMeasurable.const_mul _).sub
            hΦ_der_lp.aestronglyMeasurable).prodMk aestronglyMeasurable_const))).mul
        ((continuous_id.rpow_const fun _ ↦
          Or.inr (one_div_nonneg.mpr hq0.le)).comp_aestronglyMeasurable
          (continuous_max.comp_aestronglyMeasurable
            (((hΨ_rep_refl.aestronglyMeasurable.const_mul _).sub
              hΨ_der_refl.aestronglyMeasurable).neg.prodMk aestronglyMeasurable_const)))
    have hdom : IntegrableOn (fun s ↦
        (|w1pRep ht Φ s| ^ p + |w1pDeriv Φ s| ^ p) +
          (|timeReflect t (w1pDeriv Ψ) s| ^ q + |timeReflect t (w1pRep ht Ψ) s| ^ q))
        (Ioo 0 t) volume := (hΦ_rep_lp.add hΦ_der_lp).add (hΨ_der_refl.add hΨ_rep_refl)
    refine Integrable.mono' hdom hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ?_)
    have ha_nn : 0 ≤ CutoffSign.pos.part (1 ^ p * |w1pRep ht Φ s| ^ p - |w1pDeriv Φ s| ^ p) :=
      CutoffSign.part_nonneg .pos _
    have hb_nn : 0 ≤ CutoffSign.neg.part (1 ^ q * |timeReflect t (w1pRep ht Ψ) s| ^ q -
        |timeReflect t (w1pDeriv Ψ) s| ^ q) := CutoffSign.part_nonneg .neg _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ha_nn _) (Real.rpow_nonneg hb_nn _))]
    have hyoung := Real.geom_mean_le_arith_mean2_weighted
      (one_div_nonneg.mpr hp0.le) (one_div_nonneg.mpr hq0.le) ha_nn hb_nn
      (by simpa only [one_div] using hpq.inv_add_inv_eq_one)
    have ha_le : CutoffSign.pos.part (1 ^ p * |w1pRep ht Φ s| ^ p - |w1pDeriv Φ s| ^ p) ≤
        |w1pRep ht Φ s| ^ p + |w1pDeriv Φ s| ^ p := by
      simp only [CutoffSign.part_pos, Real.one_rpow, one_mul, max_le_iff]
      refine ⟨?_, add_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg
        _) p)⟩
      linarith [Real.rpow_nonneg (abs_nonneg (w1pDeriv Φ s)) p]
    have hb_le : CutoffSign.neg.part (1 ^ q * |timeReflect t (w1pRep ht Ψ) s| ^ q -
        |timeReflect t (w1pDeriv Ψ) s| ^ q) ≤
        |timeReflect t (w1pDeriv Ψ) s| ^ q + |timeReflect t (w1pRep ht Ψ) s| ^ q := by
      simp only [CutoffSign.part_neg, Real.one_rpow, one_mul, neg_sub, max_le_iff]
      refine ⟨?_, add_nonneg (Real.rpow_nonneg (abs_nonneg _) q) (Real.rpow_nonneg (abs_nonneg
        _) q)⟩
      linarith [Real.rpow_nonneg (abs_nonneg (timeReflect t (w1pRep ht Ψ) s)) q]
    have h1p_le : 1 / p ≤ 1 := div_le_one_of_le₀ hp.le hp0.le
    have h1q_le : 1 / q ≤ 1 := div_le_one_of_le₀ hpq.symm.lt.le hq0.le
    calc CutoffSign.pos.part (1 ^ p * |w1pRep ht Φ s| ^ p - |w1pDeriv Φ s| ^ p) ^ (1 / p) *
          CutoffSign.neg.part (1 ^ q * |timeReflect t (w1pRep ht Ψ) s| ^ q -
            |timeReflect t (w1pDeriv Ψ) s| ^ q) ^ (1 / q)
        ≤ (1 / p) * CutoffSign.pos.part (1 ^ p * |w1pRep ht Φ s| ^ p - |w1pDeriv Φ s| ^ p) +
            (1 / q) * CutoffSign.neg.part (1 ^ q * |timeReflect t (w1pRep ht Ψ) s| ^ q -
              |timeReflect t (w1pDeriv Ψ) s| ^ q) := hyoung
      _ ≤ 1 * (|w1pRep ht Φ s| ^ p + |w1pDeriv Φ s| ^ p) +
            1 * (|timeReflect t (w1pDeriv Ψ) s| ^ q + |timeReflect t (w1pRep ht Ψ) s| ^ q) :=
          add_le_add (mul_le_mul h1p_le ha_le ha_nn zero_le_one)
            (mul_le_mul h1q_le hb_le hb_nn zero_le_one)
      _ = (|w1pRep ht Φ s| ^ p + |w1pDeriv Φ s| ^ p) +
            (|timeReflect t (w1pDeriv Ψ) s| ^ q + |timeReflect t (w1pRep ht Ψ) s| ^ q) := by ring
  have h_ae_union : (Ioo 0 t : Set ℝ) =ᵐ[volume] Ioo 0 (t - b) ∪ Ioo (t - b) t := by
    have hne_tb : ∀ᵐ s ∂volume, s ≠ t - b := ae_iff.mpr (by simp)
    filter_upwards [hne_tb] with s hs
    simp only [mem_Ioo, mem_union]
    constructor
    · intro h
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · exact Or.inl ⟨h.1, hlt⟩
      · exact Or.inr ⟨hgt, h.2⟩
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans (by linarith)⟩
      · exact ⟨(by linarith : 0 ≤ t - b).trans_lt h.1, h.2⟩
  change ∫ s in Ioo 0 t, F s = Real.exp t * kernelRatioDenom hb θ v
  rw [setIntegral_congr_set h_ae_union,
    setIntegral_union
      (disjoint_left.mpr fun s (hs1 : s ∈ Ioo 0 (t - b)) (hs2 : s ∈ Ioo (t - b) t) ↦
        not_lt.mpr hs1.2.le hs2.1)
      measurableSet_Ioo (hF_int.mono_set (Ioo_subset_Ioo_right (by linarith : t - b ≤ t)))
      (hF_int.mono_set (Ioo_subset_Ioo_left (by linarith : 0 ≤ t - b))),
    integral_eq_zero_of_ae hae_zero_init, zero_add,
    integral_congr_ae hae_tail,
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : t - b ≤ t),
    intervalIntegral.integral_comp_sub_left
      (fun r ↦ max (|w1pRep hb θ r| ^ p - |w1pDeriv θ r| ^ p) 0 ^ (1 / p) *
        max (|w1pDeriv v r| ^ q - |w1pRep hb v r| ^ q) 0 ^ (1 / q)) t,
    sub_sub_cancel, sub_self,
    intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo, kernelRatioDenom_def]

/-! ### Section 2: Rescaling and translation on $\mathcal{H}^{a, p}$ and $\mathcal{G}^{b, p}$ -/

/-- Contractive rescaling $u_c(s) = u(s / c)$ ($0 < c < 1$) maps $u \in \mathcal{H}^{a, p}$ into
$\mathcal{H}^{c a, p}$ with weak derivative $c^{-1} u'(s / c)$. -/
theorem exists_sobolevH_rescale {a p c : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (hc0 : 0 < c) (hc1 : c < 1)
    {u : IntervalW1p 0 a p} (hu : u ∈ sobolevH (p := p) ha) :
    ∃ uc : IntervalW1p 0 (c * a) p,
      uc ∈ sobolevH (p := p) (mul_pos hc0 ha) ∧
      (∀ s ∈ Icc 0 (c * a), w1pRep (mul_pos hc0 ha) uc s = w1pRep ha u (s / c)) ∧
      (w1pDeriv uc =ᵐ[volume.restrict (Ioo 0 (c * a))] fun s ↦ c⁻¹ * w1pDeriv u (s / c)) := by
  have hca : 0 < c * a := mul_pos hc0 ha
  rw [mem_sobolevH_iff, mem_sobolevWST_iff] at hu
  let f : ℝ → ℝ := fun s ↦ w1pRep ha u (s / c)
  have hf_int : IntervalIntegrable (fun r ↦ c⁻¹ * w1pDeriv u (r / c)) volume 0 (c * a) := by
    have h0 : IntervalIntegrable (w1pDeriv u) volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mpr (integrableOn_w1pDeriv u)
    have h1 := IntervalIntegrable.comp_mul_right (c := c⁻¹) h0
    simp only [zero_mul, div_inv_eq_mul, mul_comm a c] at h1
    simpa only [div_eq_mul_inv] using h1.const_mul c⁻¹
  have hf_eq_int : EqOn f (fun s ↦ ∫ r in (0 : ℝ)..s, c⁻¹ * w1pDeriv u (r / c)) (Icc 0 (c * a)) :=
    fun s hs ↦ by
      have hsc_mem : s / c ∈ Icc 0 a :=
        ⟨div_nonneg hs.1 hc0.le, (div_le_iff₀ hc0).mpr (by simpa only [mul_comm] using hs.2)⟩
      have hftc := integral_w1pDeriv_eq_sub ha u (left_mem_Icc.mpr ha.le) hsc_mem
      dsimp only [f]
      simp only [div_eq_mul_inv] at hsc_mem hftc ⊢
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_right (fun r ↦ w1pDeriv u r) (inv_ne_zero hc0.ne'),
        zero_mul, smul_eq_mul, inv_inv, ← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
      linarith [hu.1.1]
  have hf_ac : AbsolutelyContinuousOnInterval f 0 (c * a) :=
    (hf_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).congr
      (uIcc_of_le hca.le ▸ hf_eq_int.symm)
  have hqmp : QuasiMeasurePreserving (fun s : ℝ ↦ c⁻¹ • s)
      (volume.restrict (Ioo 0 (c * a))) (volume.restrict (Ioo 0 a)) := by
    have hpre : (fun s : ℝ ↦ c⁻¹ • s) ⁻¹' Ioo 0 a = Ioo 0 (c * a) := by
      ext s
      simp only [mem_preimage, mem_Ioo, smul_eq_mul, inv_mul_eq_div, div_pos_iff_of_pos_right hc0,
        div_lt_iff₀ hc0]
      constructor <;> intro h <;> refine ⟨h.1, ?_⟩ <;> linarith [h.2]
    rw [← hpre]
    exact (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hc0.ne')).restrict
      (mapsTo_preimage _ (Ioo 0 a))
  have hfd_ae : deriv f =ᵐ[volume.restrict (Ioo 0 (c * a))]
      fun s ↦ c⁻¹ * w1pDeriv u (s / c) := by
    have hae_u : ∀ᵐ s ∂volume.restrict (Ioo 0 (c * a)),
        HasDerivAt (w1pRep ha u) (w1pDeriv u (s / c)) (s / c) := by
      simpa only [smul_eq_mul, inv_mul_eq_div] using hqmp.ae (ae_hasDerivAt_w1pRep ha u)
    filter_upwards [hae_u] with s hds
    have hcomp : HasDerivAt f (w1pDeriv u (s / c) * (1 / c)) s :=
      hds.comp s ((hasDerivAt_id s).div_const c)
    rw [one_div, mul_comm] at hcomp
    exact hcomp.deriv
  have hfd_memLp : MemLp (deriv f) (ENNReal.ofReal p) (volume.restrict (Ioo 0 (c * a))) := by
    have h0 : MemLp (fun s ↦ w1pDeriv u (s / c)) (ENNReal.ofReal p)
        (volume.restrict (Ioo 0 (c * a))) := by
      have hp0 : 0 < p := by linarith
      have hmeas : AEStronglyMeasurable (fun s ↦ w1pDeriv u (s / c))
          (volume.restrict (Ioo 0 (c * a))) := by
        have h1 : AEStronglyMeasurable (w1pDeriv u ∘ fun s : ℝ ↦ c⁻¹ • s)
            (volume.restrict (Ioo 0 (c * a))) :=
          (memLp_w1pDeriv hp u).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
        exact h1.congr (ae_of_all _ fun s ↦ by
          simp [smul_eq_mul, div_eq_mul_inv, mul_comm])
      refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top).mp ?_
      rw [ENNReal.toReal_ofReal hp0.le]
      change IntegrableOn (fun x ↦ ‖w1pDeriv u (x / c)‖ ^ p) (Ioo 0 (c * a)) volume
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hca.le]
      have h_int : IntervalIntegrable (fun s ↦ ‖w1pDeriv u s‖ ^ p) volume 0 a :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mpr (by
          have h1 := (memLp_w1pDeriv hp u).integrable_norm_rpow
            (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
          rwa [ENNReal.toReal_ofReal hp0.le] at h1)
      have h_div := IntervalIntegrable.comp_mul_right (c := c⁻¹) h_int
      simp only [zero_mul, div_inv_eq_mul, mul_comm a c] at h_div
      simpa only [div_eq_mul_inv] using h_div
    exact (h0.const_mul c⁻¹).ae_eq hfd_ae.symm
  obtain ⟨uc, ⟨huc_rep, huc_deriv⟩, _⟩ := existsUnique_intervalW1p_of_ac hca hp hf_ac hfd_memLp
  have huc_deriv' : w1pDeriv uc =ᵐ[volume.restrict (Ioo 0 (c * a))]
      fun s ↦ c⁻¹ * w1pDeriv u (s / c) := huc_deriv.trans hfd_ae
  refine ⟨uc, ?_, huc_rep, huc_deriv'⟩
  rw [mem_sobolevH_iff, mem_sobolevWST_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [huc_rep 0 (left_mem_Icc.mpr hca.le)]; simp [f, hu.1.1]
  · rw [huc_rep (c * a) (right_mem_Icc.mpr hca.le)]
    simp [f, mul_div_cancel_left₀ a hc0.ne', hu.1.2]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, huc_deriv', hqmp.ae hu.2]
      with s hs hds ⟨hu0, huder⟩
    simp only [smul_eq_mul, inv_mul_eq_div] at hu0 huder
    rw [huc_rep s (Ioo_subset_Icc_self hs), hds]
    dsimp only [f]
    refine ⟨hu0, huder.trans ?_⟩
    exact le_mul_of_one_le_left (hu0.trans huder) ((one_le_inv₀ hc0).mpr hc1.le)

/-- Right-aligned restriction $\theta_{b'}(s) = \theta(s + (b - b'))$ ($0 < b' \le b$) maps
$\theta \in \mathcal{G}^{b, p}$ into $\mathcal{G}^{b', p}$ with weak derivative
$\theta'(s + (b - b'))$. -/
theorem exists_sobolevG_shift {b b' p : ℝ} (hb' : 0 < b') (hb'b : b' ≤ b) (hp : 1 ≤ p)
    {θ : IntervalW1p 0 b p} (hθ : θ ∈ sobolevG (p := p) (by linarith : 0 < b)) :
    ∃ θ' : IntervalW1p 0 b' p,
      θ' ∈ sobolevG (p := p) hb' ∧
      (∀ s ∈ Icc 0 b', w1pRep hb' θ' s = w1pRep (by linarith : 0 < b) θ (s + (b - b'))) ∧
      (w1pDeriv θ' =ᵐ[volume.restrict (Ioo 0 b')] fun s ↦ w1pDeriv θ (s + (b - b'))) := by
  have hb : 0 < b := by linarith
  rw [mem_sobolevG_iff] at hθ
  let δ : ℝ := b - b'
  let f : ℝ → ℝ := fun s ↦ w1pRep hb θ (s + δ)
  have hf_int : IntervalIntegrable (fun r ↦ w1pDeriv θ (r + δ)) volume 0 b' := by
    have h0 : IntervalIntegrable (w1pDeriv θ) volume 0 b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr (integrableOn_w1pDeriv θ)
    have h1 := IntervalIntegrable.comp_add_right h0 δ
    rw [zero_sub, sub_sub_cancel] at h1
    exact h1.mono_set (by
      rw [uIcc_of_le hb'.le, uIcc_of_le (by dsimp [δ]; linarith : -δ ≤ b')]
      exact Icc_subset_Icc_left (by dsimp [δ]; linarith))
  have hf_eq_int : EqOn f (fun s ↦ w1pRep hb θ δ + ∫ r in (0 : ℝ)..s, w1pDeriv θ (r + δ))
      (Icc 0 b') := fun s hs ↦ by
    have hδ_mem : δ ∈ Icc 0 b := ⟨sub_nonneg.mpr hb'b, sub_le_self b hb'.le⟩
    have hsδ_mem : s + δ ∈ Icc 0 b := ⟨add_nonneg hs.1 hδ_mem.1, by linarith [hs.2]⟩
    have hftc := integral_w1pDeriv_eq_sub hb θ hδ_mem hsδ_mem
    dsimp only [f]
    rw [intervalIntegral.integral_comp_add_right (fun r ↦ w1pDeriv θ r) δ, zero_add]
    linarith
  have hf_ac : AbsolutelyContinuousOnInterval f 0 b' :=
    ((contDiff_const.contDiffOn.absolutelyContinuousOnInterval).add
      (hf_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
      (uIcc_of_le hb'.le ▸ hf_eq_int.symm)
  have hmp_res : MeasurePreserving (fun s ↦ s + δ)
      (volume.restrict (Ioo 0 b')) (volume.restrict (Ioo δ b)) := by
    have hpre : (fun s ↦ s + δ) ⁻¹' Ioo δ b = Ioo 0 b' := by
      ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    rw [← hpre]
    exact (measurePreserving_add_right volume δ).restrict_preimage measurableSet_Ioo
  have hqmp : QuasiMeasurePreserving (fun s ↦ s + δ)
      (volume.restrict (Ioo 0 b')) (volume.restrict (Ioo 0 b)) :=
    hmp_res.quasiMeasurePreserving.mono_right
      (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono (Ioo_subset_Ioo_left (sub_nonneg.mpr hb'b)) le_rfl))
  have hfd_ae : deriv f =ᵐ[volume.restrict (Ioo 0 b')] fun s ↦ w1pDeriv θ (s + δ) := by
    filter_upwards [hqmp.ae (ae_hasDerivAt_w1pRep hb θ)] with s hds
    have hcomp : HasDerivAt f (w1pDeriv θ (s + δ)) s := by
      simpa [Function.comp_def] using hds.comp s ((hasDerivAt_id s).add_const δ)
    exact hcomp.deriv
  have hfd_memLp : MemLp (deriv f) (ENNReal.ofReal p) (volume.restrict (Ioo 0 b')) := by
    have h0 : MemLp (fun s ↦ w1pDeriv θ (s + δ)) (ENNReal.ofReal p)
        (volume.restrict (Ioo 0 b')) :=
      ((memLp_w1pDeriv hp θ).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_left (sub_nonneg.mpr hb'b))
          le_rfl)).comp_measurePreserving hmp_res
    exact h0.ae_eq hfd_ae.symm
  obtain ⟨θ', ⟨hθ'_rep, hθ'_deriv⟩, _⟩ := existsUnique_intervalW1p_of_ac hb' hp hf_ac hfd_memLp
  have hθ'_deriv' : w1pDeriv θ' =ᵐ[volume.restrict (Ioo 0 b')] fun s ↦ w1pDeriv θ (s + δ) :=
    hθ'_deriv.trans hfd_ae
  refine ⟨θ', ?_, hθ'_rep, hθ'_deriv'⟩
  rw [mem_sobolevG_iff]
  refine ⟨?_, ?_⟩
  · rw [hθ'_rep b' (right_mem_Icc.mpr hb'.le)]
    dsimp only [f, δ]; rw [add_sub_cancel, hθ.1]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hθ'_deriv', hqmp.ae hθ.2]
      with s hs hds hθs
    rw [hθ'_rep s (Ioo_subset_Icc_self hs), hds]
    exact hθs

end Papers.arxiv_2303_09320

end
