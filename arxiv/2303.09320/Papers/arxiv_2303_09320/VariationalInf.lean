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

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Variational Monotonicity Equivalence and Endpoint-Optimal Sobolev Bounds

Monotonicity equivalence reducing `variationalInf` from $W^{1,p}_{0,1}(]0, a[)$ to the monotone
Sobolev class $\mathcal{H}^{a,p}$ via the backward running infimum $H(s) = \inf_{r \in [s, a]}
e^{-r} |u(r)|$, together with the Section 4.2 dual lower bound `\eqref{eq:gp2}` and primal upper
bound Lemma `\ref{prop3.6}` (`\eqref{eq:gp3}`) for B. Helffer, *Stability estimates for semigroups
in the Banach case* (`main.tex`, Sections 4.1–4.3).

## Main declarations

* `Papers.arxiv_2303_09320.memLp_w1pRep_Ioo`,
  `Papers.arxiv_2303_09320.integrableOn_abs_rpow_w1pRep_Ioo`,
  `Papers.arxiv_2303_09320.integrableOn_abs_rpow_w1pDeriv_Ioo`,
  `Papers.arxiv_2303_09320.integrableOn_weighted_max_diff`: $L^p$ integrability properties of
  interval Sobolev functions on $(\sigma, \tau)$.
* `Papers.arxiv_2303_09320.sobolevH_nonempty`,
  `Papers.arxiv_2303_09320.sobolevWST_nonempty`,
  `Papers.arxiv_2303_09320.sobolev_const_one_mem_sobolevG`: nonemptiness of $\mathcal{H}^{a,p}$,
  $W^{1,p}_{0,1}(]0, a[)$, and $\mathcal{G}^{b,p}$.
* `Papers.arxiv_2303_09320.variationalInf_eq_iInf_sobolevH`: monotonicity reduction
  `\eqref{red.2}`–`\eqref{red.3}` equating `variationalInf` over $W^{1,p}_{0,1}$ and
  $\mathcal{H}^{a,p}$.
* `Papers.arxiv_2303_09320.integral_one_div_le_variationalSup`,
  `Papers.arxiv_2303_09320.variationalSup_pos`,
  `Papers.arxiv_2303_09320.variationalInf_le_inv_integral`: `\eqref{eq:gp2}`, positivity of
  $J_{\sup,p}$, and Lemma `\ref{prop3.6}` (`\eqref{eq:gp3}`).

## Source correspondence (`main.tex`)

* Section 4.1 & 4.3, `\eqref{eq:defIp}`, `\eqref{eq:defJp}`, `\eqref{red.2}`–`\eqref{red:3ap}`
  (ll. 523–532, 588–607): `sobolevH_nonempty`, `sobolevWST_nonempty`, `variationalInf_bddBelow`,
  `variationalSup_bddAbove`, `variationalInf_eq_iInf_sobolevH`.
* Section 4.2, `\eqref{eq:gp2}`, `\eqref{eq:gp3}`, Lemma `\ref{prop3.6}` (ll. 533–574):
  `sobolev_const_one_mem_sobolevG`, `integral_one_div_le_variationalSup`, `variationalSup_pos`,
  `variationalInf_le_inv_integral`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_09320

/-! ### Shared Sobolev and measure-theoretic helpers -/

private lemma ac_of_continuousOn_hasDerivAt {f : ℝ → ℝ} {σ τ p : ℝ} (hστ : σ < τ) (hp : 1 ≤ p)
    (hcont : ContinuousOn f (Icc σ τ))
    (hderiv : ∀ s ∈ Ioo σ τ, HasDerivAt f (deriv f s) s)
    (hmem : MemLp (deriv f) (ENNReal.ofReal p) (volume.restrict (Ioo σ τ))) :
    AbsolutelyContinuousOnInterval f σ τ :=
  (uIcc_of_le hστ.le ▸ hcont).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    countable_empty (fun s hs ↦ by
      rw [min_eq_left hστ.le, max_eq_right hστ.le, sdiff_empty] at hs
      exact hderiv s hs)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hστ.le).mpr
      (hmem.integrable (ENNReal.one_le_ofReal.mpr hp)))

private lemma integrableOn_norm_rpow_of_memLp {f : ℝ → ℝ} {p : ℝ} (hp : 0 < p) {s : Set ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict s)) :
    IntegrableOn (fun x ↦ ‖f x‖ ^ p) s volume := by
  have h := hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hp.le] at h

/-- Continuous representatives of $u \in W^{1,p}(]\sigma, \tau[)$ belong to $L^p(]\sigma, \tau[)$
for every real exponent $p$. -/
theorem memLp_w1pRep_Ioo {σ τ p : ℝ} (hστ : σ < τ) (u : IntervalW1p σ τ p) :
    MemLp (w1pRep hστ u) (ENNReal.ofReal p) (volume.restrict (Ioo σ τ)) :=
  (continuous_w1pRep hστ u).continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
    measurableSet_Ioo Ioo_subset_Icc_self (ENNReal.ofReal p)

/-- For $0 < p$ and $u \in W^{1,p}(]\sigma, \tau[)$, $|u|^p$ is integrable on $(\sigma, \tau)$. -/
theorem integrableOn_abs_rpow_w1pRep_Ioo {σ τ p : ℝ} (hστ : σ < τ) (hp : 0 < p)
    (u : IntervalW1p σ τ p) :
    IntegrableOn (fun s ↦ |w1pRep hστ u s| ^ p) (Ioo σ τ) volume := by
  simpa only [Real.norm_eq_abs] using integrableOn_norm_rpow_of_memLp hp (memLp_w1pRep_Ioo hστ u)

/-- For $1 \le p$ and $u \in W^{1,p}(]\sigma, \tau[)$, $|u'|^p$ is integrable on $(\sigma, \tau)$.
-/
theorem integrableOn_abs_rpow_w1pDeriv_Ioo {σ τ p : ℝ} (hp : 1 ≤ p)
    (u : IntervalW1p σ τ p) :
    IntegrableOn (fun s ↦ |w1pDeriv u s| ^ p) (Ioo σ τ) volume := by
  simpa only [Real.norm_eq_abs] using
    integrableOn_norm_rpow_of_memLp (by linarith) (memLp_w1pDeriv hp u)

/-- For $1 \le p$ and continuous nonnegative $m$ on $[0, a]$, the integrand
$m(s)^p (|u'(s)|^p - |u(s)|^p)_+$ is integrable on $(0, a)$ for every $u \in W^{1,p}(]0, a[)$. -/
theorem integrableOn_weighted_max_diff {a p : ℝ} (ha : 0 < a) (hp : 1 ≤ p)
    {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Icc 0 a)) (hm_nn : ∀ s ∈ Icc 0 a, 0 ≤ m s)
    (u : IntervalW1p 0 a p) :
    IntegrableOn (fun s ↦ m s ^ p * max (|w1pDeriv u s| ^ p - |w1pRep ha u s| ^ p) 0)
      (Ioo 0 a) volume := by
  have hp0 : 0 < p := by linarith
  have hm_p : ContinuousOn (fun s ↦ m s ^ p) (Icc 0 a) :=
    hm_cont.rpow_const fun s _ ↦ Or.inr hp0.le
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_p
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr ha.le))
  have hdu := integrableOn_abs_rpow_w1pDeriv_Ioo hp u
  have hu := integrableOn_abs_rpow_w1pRep_Ioo ha hp0 u
  have hmeas : AEStronglyMeasurable
      (fun s ↦ m s ^ p * max (|w1pDeriv u s| ^ p - |w1pRep ha u s| ^ p) 0)
      (volume.restrict (Ioo 0 a)) :=
    ((hm_p.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      (continuous_max.comp_aestronglyMeasurable
        ((hdu.aestronglyMeasurable.sub hu.aestronglyMeasurable).prodMk
          aestronglyMeasurable_const))
  refine Integrable.mono' ((hdu.add hu).const_mul M) hmeas
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
  have hm_s := hm_nn s (Ioo_subset_Icc_self hs)
  have hmp_nn : 0 ≤ m s ^ p := Real.rpow_nonneg hm_s p
  have hmax_nn : 0 ≤ max (|w1pDeriv u s| ^ p - |w1pRep ha u s| ^ p) 0 := le_max_right _ 0
  rw [Real.norm_of_nonneg (mul_nonneg hmp_nn hmax_nn)]
  have hmp_le : m s ^ p ≤ M :=
    Real.norm_of_nonneg hmp_nn ▸ hM s (Ioo_subset_Icc_self hs)
  have hmax_le : max (|w1pDeriv u s| ^ p - |w1pRep ha u s| ^ p) 0 ≤
      |w1pDeriv u s| ^ p + |w1pRep ha u s| ^ p := by
    rw [max_le_iff]
    refine ⟨?_, add_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) p)⟩
    linarith [Real.rpow_nonneg (abs_nonneg (w1pRep ha u s)) p]
  exact mul_le_mul hmp_le hmax_le hmax_nn hM_nn

/-! ### Section 1: Monotonicity equivalence for `variationalInf` (`sobolevWST` vs `sobolevH`) -/

/-- For any $a > 0$ and $1 \le p$, the monotone Sobolev class $\mathcal{H}^{a, p}$ is
nonempty, as witnessed by $u(s) = (e^s - 1)/(e^a - 1)$. -/
theorem sobolevH_nonempty {a p : ℝ} (ha : 0 < a) (hp : 1 ≤ p) :
    (sobolevH (p := p) ha).Nonempty := by
  let D : ℝ := Real.exp a - 1
  have hD_pos : 0 < D := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  let f : ℝ → ℝ := fun s ↦ (Real.exp s - 1) / D
  have hf_diff : ∀ s : ℝ, HasDerivAt f (Real.exp s / D) s := fun s ↦
    ((Real.hasDerivAt_exp s).sub_const 1).div_const D
  have hf_memLp : MemLp (deriv f) (ENNReal.ofReal p) (volume.restrict (Ioo 0 a)) := by
    have hcont : ContinuousOn (fun s ↦ Real.exp s / D) (Icc 0 a) :=
      (Real.continuous_exp.div_const D).continuousOn
    refine (hcont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self (ENNReal.ofReal p)).ae_eq (ae_of_all _ fun s ↦ ?_)
    exact (hf_diff s).deriv.symm
  have hf_ac : AbsolutelyContinuousOnInterval f 0 a :=
    ac_of_continuousOn_hasDerivAt ha hp (fun s _ ↦ (hf_diff s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hf_diff s).deriv ▸ hf_diff s) hf_memLp
  obtain ⟨u, ⟨hu_rep, hu_deriv⟩, _⟩ := existsUnique_intervalW1p_of_ac ha hp hf_ac hf_memLp
  refine ⟨u, ?_⟩
  rw [mem_sobolevH_iff, mem_sobolevWST_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hu_rep 0 (left_mem_Icc.mpr ha.le)]; simp [f]
  · rw [hu_rep a (right_mem_Icc.mpr ha.le)]; simp [f, D, div_self hD_pos.ne']
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_deriv] with s hs hds
    rw [hu_rep s (Ioo_subset_Icc_self hs), hds, (hf_diff s).deriv]
    refine ⟨div_nonneg (sub_nonneg.mpr (Real.one_le_exp hs.1.le)) hD_pos.le,
      div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hD_pos.le⟩

/-- For any $a > 0$ and $1 \le p$, the endpoint-constrained Sobolev class
$W^{1,p}_{0,1}(]0, a[)$ is nonempty. -/
theorem sobolevWST_nonempty {a p : ℝ} (ha : 0 < a) (hp : 1 ≤ p) :
    (sobolevWST (p := p) ha 0 1).Nonempty := by
  obtain ⟨u, hu⟩ := sobolevH_nonempty (p := p) ha hp
  exact ⟨u, (mem_sobolevH_iff.mp hu).1⟩

/-- The constant function $\theta \equiv 1$ belongs to $\mathcal{G}^{b, p}$ for any $b > 0$ and
$1 \le p$. -/
theorem sobolev_const_one_mem_sobolevG {b p : ℝ} (hb : 0 < b) :
    (TauCeti.W1p.const 1 : IntervalW1p 0 b p) ∈ sobolevG (p := p) hb := by
  rw [mem_sobolevG_iff]
  refine ⟨w1pRep_const hb 1 b, ?_⟩
  have h0 : w1pDeriv (TauCeti.W1p.const 1 : IntervalW1p 0 b p) =ᵐ[volume.restrict (Ioo 0 b)] 0 := by
    rw [w1pDeriv_def, TauCeti.W1p.gradient_const]; exact Lp.coeFn_zero _ _ _
  filter_upwards [h0] with s hs0
  rw [hs0, Pi.zero_apply, abs_zero, w1pRep_const]
  exact zero_le_one

/-- For any $b > 0$ and real exponent $p$, $\mathcal{G}^{b, p}$ is nonempty. -/
theorem sobolevG_nonempty {b p : ℝ} (hb : 0 < b) : (sobolevG (p := p) hb).Nonempty :=
  ⟨TauCeti.W1p.const 1, sobolev_const_one_mem_sobolevG hb⟩

/-- Lower-boundedness of the `variationalInf` integrand range for nonnegative weights $m$. -/
theorem variationalInf_bddBelow {a p : ℝ} (ha : 0 < a) (m : ℝ → ℝ)
    (hm_nn : ∀ s ∈ Ioo 0 a, 0 ≤ m s) :
    BddBelow (range fun u : sobolevWST (p := p) ha 0 1 ↦
      ∫ s in Ioo 0 a, m s ^ p * max (|w1pDeriv u.1 s| ^ p - |w1pRep ha u.1 s| ^ p) 0) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact setIntegral_nonneg measurableSet_Ioo fun s hs ↦
    mul_nonneg (Real.rpow_nonneg (hm_nn s hs) p) (le_max_right _ 0)

/-- Upper bound on `variationalInf ha p m` by evaluating at any admissible $u \in W^{1,p}_{0,1}$.
-/
theorem variationalInf_le_of_mem_sobolevWST {a p : ℝ} (ha : 0 < a) {m : ℝ → ℝ}
    (hm_nn : ∀ s ∈ Ioo 0 a, 0 ≤ m s) {u : IntervalW1p 0 a p}
    (hu : u ∈ sobolevWST (p := p) ha 0 1) :
    variationalInf ha p m ≤
      ∫ s in Ioo 0 a, m s ^ p * max (|w1pDeriv u s| ^ p - |w1pRep ha u s| ^ p) 0 := by
  rw [variationalInf_def]
  exact ciInf_le (variationalInf_bddBelow ha m hm_nn) ⟨u, hu⟩

/-- Upper-boundedness of the `variationalSup` integrand range for positive continuous weights $m$
and $0 < p$. -/
theorem variationalSup_bddAbove {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 b)) (hm_pos : ∀ s ∈ Icc 0 b, 0 < m s) :
    BddAbove (range fun θ : sobolevG (p := p) hb ↦
      ∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb θ.1 s| ^ p - |w1pDeriv θ.1 s| ^ p)) := by
  have hm_inv_cont : ContinuousOn (fun s ↦ 1 / m s ^ p) (Icc 0 b) :=
    continuousOn_const.div (hm_cont.rpow_const fun s hs ↦ Or.inl (hm_pos s hs).ne')
      fun s hs ↦ (Real.rpow_pos_of_pos (hm_pos s hs) p).ne'
  obtain ⟨M_inv, hMinv⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_inv_cont
  let M₁ : ℝ := max M_inv 1
  have hminv_le : ∀ s ∈ Icc 0 b, 1 / m s ^ p ≤ M₁ := fun s hs ↦
    (Real.norm_of_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg (hm_pos s hs).le p)) ▸
      hMinv s hs).trans (le_max_left _ 1)
  have w1pRep_le_exp : ∀ {θ : IntervalW1p 0 b p}, θ ∈ sobolevG (p := p) hb →
      ∀ s ∈ Icc 0 b, w1pRep hb θ s ≤ Real.exp b := by
    intro θ hθ s hs
    let g : ℝ → ℝ := fun r ↦ Real.exp r * w1pRep hb θ r
    have hg_ac : AbsolutelyContinuousOnInterval g 0 b :=
      (Real.contDiff_exp.contDiffOn.absolutelyContinuousOnInterval).mul
        (absolutelyContinuousOnInterval_w1pRep hb θ)
    have hsb : 0 ≤ g b - g s := by
      have hg_ac' : AbsolutelyContinuousOnInterval g s b := hg_ac.mono (by
        rw [uIcc_of_le hs.2, uIcc_of_le hb.le]; exact Icc_subset_Icc_left hs.1)
      have hg_deriv : ∀ᵐ r, r ∈ uIoc s b →
          HasDerivAt g (Real.exp r * (w1pRep hb θ r + w1pDeriv θ r)) r := by
        rw [uIoc_of_le hs.2, ← ae_restrict_iff' measurableSet_Ioc,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        refine ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hs.1) ?_
        filter_upwards [ae_hasDerivAt_w1pRep hb θ] with r hr
        convert (Real.hasDerivAt_exp r).mul hr using 1; ring
      rw [← hg_ac'.integral_eq_sub_of_ae_hasDerivAt hg_deriv,
        intervalIntegral.integral_of_le hs.2]
      refine setIntegral_nonneg_of_ae_restrict ?_
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hs.1)
        (mem_sobolevG_iff.mp hθ).2] with r hr
      exact mul_nonneg (Real.exp_pos r).le (by linarith [(abs_le.mp hr).1])
    have hgb : g b = Real.exp b := by simp [g, (mem_sobolevG_iff.mp hθ).1]
    have hgs_le : Real.exp s * w1pRep hb θ s ≤ Real.exp b := by linarith
    have hexp_ge1 : 1 ≤ Real.exp s := Real.one_le_exp hs.1
    have hrep_nn : 0 ≤ w1pRep hb θ s := w1pRep_nonneg_of_mem_sobolevG hθ hs
    nlinarith
  refine ⟨b * (M₁ * Real.exp b ^ p), ?_⟩
  rintro _ ⟨θ, rfl⟩
  have hrep_p := integrableOn_abs_rpow_w1pRep_Ioo hb hp θ.1
  have hder_p : IntegrableOn (fun s ↦ |w1pDeriv θ.1 s| ^ p) (Ioo 0 b) volume := by
    have hder_int : IntegrableOn (w1pDeriv θ.1) (Ioo 0 b) volume := integrableOn_w1pDeriv θ.1
    by_cases hp1 : 1 ≤ p
    · exact integrableOn_abs_rpow_w1pDeriv_Ioo hp1 θ.1
    · have hmeas : AEStronglyMeasurable (fun s ↦ |w1pDeriv θ.1 s| ^ p)
          (volume.restrict (Ioo 0 b)) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hp.le).comp_aestronglyMeasurable
          hder_int.aestronglyMeasurable.norm
      have hdom : IntegrableOn (fun s ↦ 1 + ‖w1pDeriv θ.1 s‖) (Ioo 0 b) volume :=
        (integrableOn_const (by simp)).add hder_int.norm
      refine Integrable.mono' hdom hmeas (ae_of_all _ fun s ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), Real.norm_eq_abs]
      rcases le_or_gt |w1pDeriv θ.1 s| 1 with hle1 | hgt1
      · linarith [Real.rpow_le_one (abs_nonneg (w1pDeriv θ.1 s)) hle1 hp.le,
          abs_nonneg (w1pDeriv θ.1 s)]
      · have h1 := Real.rpow_le_rpow_of_exponent_le hgt1.le (not_le.mp hp1).le
        rw [Real.rpow_one] at h1
        linarith [abs_nonneg (w1pDeriv θ.1 s)]
  have hint_θ : IntegrableOn (fun s ↦ (1 / m s ^ p) *
      (|w1pRep hb θ.1 s| ^ p - |w1pDeriv θ.1 s| ^ p)) (Ioo 0 b) volume := by
    refine ((hrep_p.add hder_p).const_mul M₁).mono'
      ((hm_inv_cont.mono Ioo_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioo).mul
        (hrep_p.aestronglyMeasurable.sub hder_p.aestronglyMeasurable))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
    have hm_s := hm_pos s (Ioo_subset_Icc_self hs)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg hm_s.le p))]
    have habs_sub : |(|w1pRep hb θ.1 s| ^ p - |w1pDeriv θ.1 s| ^ p)| ≤
        |w1pRep hb θ.1 s| ^ p + |w1pDeriv θ.1 s| ^ p := by
      calc |(|w1pRep hb θ.1 s| ^ p - |w1pDeriv θ.1 s| ^ p)|
          ≤ |(|w1pRep hb θ.1 s| ^ p)| + |(|w1pDeriv θ.1 s| ^ p)| := abs_sub _ _
        _ = |w1pRep hb θ.1 s| ^ p + |w1pDeriv θ.1 s| ^ p := by
            rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
              abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact mul_le_mul (hminv_le s (Ioo_subset_Icc_self hs)) habs_sub (abs_nonneg _) (by positivity)
  calc ∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb θ.1 s| ^ p - |w1pDeriv θ.1 s| ^ p)
      ≤ ∫ _ in Ioo 0 b, (M₁ * Real.exp b ^ p) := by
        have hconst_int : IntegrableOn (fun _ : ℝ ↦ M₁ * Real.exp b ^ p) (Ioo 0 b) volume :=
          (continuousOn_const.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
        refine integral_mono_ae hint_θ hconst_int ?_
        filter_upwards [(mem_sobolevG_iff.mp θ.2).2, ae_restrict_mem measurableSet_Ioo]
          with s hder_le hs
        have hrep_nn := w1pRep_nonneg_of_mem_sobolevG θ.2 (Ioo_subset_Icc_self hs)
        have hpow_le : |w1pRep hb θ.1 s| ^ p - |w1pDeriv θ.1 s| ^ p ≤ Real.exp b ^ p := by
          rw [abs_of_nonneg hrep_nn]
          have h1 := Real.rpow_le_rpow hrep_nn (w1pRep_le_exp θ.2 s (Ioo_subset_Icc_self hs)) hp.le
          have h2 : 0 ≤ |w1pDeriv θ.1 s| ^ p := Real.rpow_nonneg (abs_nonneg _) p
          linarith
        exact mul_le_mul (hminv_le s (Ioo_subset_Icc_self hs)) hpow_le
          (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg _)
            (hder_le.trans (le_abs_self _)) hp.le)) (by positivity)
    _ = b * (M₁ * Real.exp b ^ p) := by
        simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hb.le]

/-- Lower bound on `variationalSup hb p m` by evaluating at any admissible
$\theta \in \mathcal{G}^{b,p}$. -/
theorem le_variationalSup_of_mem_sobolevG {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 b)) (hm_pos : ∀ s ∈ Icc 0 b, 0 < m s)
    {θ : IntervalW1p 0 b p} (hθ : θ ∈ sobolevG (p := p) hb) :
    (∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p)) ≤
      variationalSup hb p m := by
  rw [variationalSup_def]
  exact le_ciSup (variationalSup_bddAbove hb hp hm_cont hm_pos) ⟨θ, hθ⟩

private lemma exists_sobolevH_dominating_sobolevWST {a p : ℝ} (ha : 0 < a) (hp : 1 ≤ p)
    {u : IntervalW1p 0 a p} (hu : u ∈ sobolevWST (p := p) ha 0 1) :
    ∃ v ∈ sobolevH (p := p) ha, ∀ᵐ s ∂volume.restrict (Ioo 0 a),
      |w1pDeriv v s| ^ p - |w1pRep ha v s| ^ p ≤
        max (|w1pDeriv u s| ^ p - |w1pRep ha u s| ^ p) 0 := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (-s) * w1pRep ha u s
  let h : ℝ → ℝ := fun s ↦ |f s|
  let H : ℝ → ℝ := fun s ↦ sInf (h '' Icc s a)
  let v₀ : ℝ → ℝ := fun s ↦ Real.exp s * H s
  have hh_bdd : BddBelow (range h) := ⟨0, by rintro _ ⟨r, rfl⟩; exact abs_nonneg _⟩
  have hf_ac : AbsolutelyContinuousOnInterval f 0 a :=
    ((Real.contDiff_exp.comp contDiff_neg).contDiffOn.absolutelyContinuousOnInterval).mul
      (absolutelyContinuousOnInterval_w1pRep ha u)
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp continuous_neg).mul (continuous_w1pRep ha u)
  have hh_cont : Continuous h := hf_cont.abs
  have hH_nonneg : ∀ s, 0 ≤ H s := fun s ↦
    Real.sInf_nonneg (by rintro _ ⟨r, _, rfl⟩; exact abs_nonneg _)
  have hH_le_h : ∀ s ∈ Icc 0 a, H s ≤ h s := fun s hs ↦
    csInf_le (hh_bdd.mono (image_subset_range _ _)) ⟨s, ⟨le_rfl, hs.2⟩, rfl⟩
  have hH_mono : ∀ ⦃x y : ℝ⦄, x ∈ Icc 0 a → y ∈ Icc 0 a → x ≤ y → H x ≤ H y :=
    fun _ y _ hy hxy ↦ csInf_le_csInf (hh_bdd.mono (image_subset_range _ _))
      ⟨h a, a, ⟨hy.2, le_rfl⟩, rfl⟩ (image_mono (Icc_subset_Icc_left hxy))
  have hH_attains : ∀ x ∈ Icc 0 a, ∃ s₀ ∈ Icc x a, H x = h s₀ := by
    intro x hx
    obtain ⟨s₀, hs₀_mem, hs₀_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hx.2) hh_cont.continuousOn
    refine ⟨s₀, hs₀_mem, le_antisymm
      (csInf_le (hh_bdd.mono (image_subset_range _ _)) ⟨s₀, hs₀_mem, rfl⟩)
      (le_csInf ⟨h a, a, ⟨hx.2, le_rfl⟩, rfl⟩ ?_)⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hs₀_min hr
  have hu_end := mem_sobolevWST_iff.mp hu
  have hH0 : H 0 = 0 := by
    refine le_antisymm ?_ (hH_nonneg 0)
    calc H 0 ≤ h 0 := hH_le_h 0 (left_mem_Icc.mpr ha.le)
      _ = 0 := by simp [h, f, hu_end.1]
  have hHa : H a = Real.exp (-a) := by
    have himg : h '' Icc a a = {h a} := by simp
    simp only [H, himg, csInf_singleton, h, f, hu_end.2, mul_one, abs_of_pos (Real.exp_pos (-a))]
  have hf_deriv_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 a),
      HasDerivAt f (Real.exp (-s) * (w1pDeriv u s - w1pRep ha u s)) s := by
    filter_upwards [ae_hasDerivAt_w1pRep ha u] with s hs
    have hexp : HasDerivAt (fun r ↦ Real.exp (-r)) (Real.exp (-s) * -1) s :=
      (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    convert hexp.mul hs using 1; ring
  have hf_deriv_memLp : MemLp (deriv f) (ENNReal.ofReal p) (volume.restrict (Ioo 0 a)) := by
    have hmem_rhs : MemLp (fun s ↦ Real.exp (-s) * (w1pDeriv u s - w1pRep ha u s))
        (ENNReal.ofReal p) (volume.restrict (Ioo 0 a)) := by
      have hdiff_lp : MemLp (fun s ↦ w1pDeriv u s - w1pRep ha u s)
          (ENNReal.ofReal p) (volume.restrict (Ioo 0 a)) :=
        (memLp_w1pDeriv hp u).sub (memLp_w1pRep_Ioo ha u)
      refine hdiff_lp.of_le_mul (c := 1)
        (((Real.continuous_exp.comp continuous_neg).continuousOn.mono
          Ioo_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioo).mul
          hdiff_lp.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-s)), one_mul]
      have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
      exact mul_le_of_le_one_left (abs_nonneg _) hexp_le
    exact hmem_rhs.ae_eq (hf_deriv_ae.mono fun _ hs ↦ hs.deriv.symm)
  have hint_abs_df : IntervalIntegrable (fun r ↦ |deriv f r|) volume 0 a :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mpr
      (hf_deriv_memLp.integrable (ENNReal.one_le_ofReal.mpr hp))).norm
  have hH_incr : ∀ ⦃x y : ℝ⦄, x ∈ Icc 0 a → y ∈ Icc 0 a → x ≤ y →
      H y - H x ≤ ∫ r in x..y, |deriv f r| := by
    intro x y hx hy hxy
    obtain ⟨s₀, hs₀_mem, hHx_eq⟩ := hH_attains x hx
    rcases le_or_gt y s₀ with hys | hsy
    · have hHy_le : H y ≤ h s₀ :=
        csInf_le (hh_bdd.mono (image_subset_range _ _)) ⟨s₀, ⟨hys, hs₀_mem.2⟩, rfl⟩
      have hint_nn : 0 ≤ ∫ r in x..y, |deriv f r| :=
        intervalIntegral.integral_nonneg hxy fun _ _ ↦ abs_nonneg _
      linarith
    · have hHy_le : H y ≤ h y := hH_le_h y hy
      have hsub_uIcc : uIcc s₀ y ⊆ uIcc 0 a := by
        rw [uIcc_of_le hsy.le, uIcc_of_le ha.le]
        exact Icc_subset_Icc (hx.1.trans hs₀_mem.1) hy.2
      have hftc : f y - f s₀ = ∫ r in s₀..y, deriv f r :=
        ((hf_ac.mono hsub_uIcc).integral_deriv_eq_sub).symm
      have hsub_xy : uIcc x y ⊆ uIcc 0 a := by
        rw [uIcc_of_le hxy, uIcc_of_le ha.le]
        exact Icc_subset_Icc hx.1 hy.2
      have hint_sub : ∫ r in s₀..y, |deriv f r| ≤ ∫ r in x..y, |deriv f r| :=
        intervalIntegral.integral_mono_interval hs₀_mem.1 hsy.le le_rfl
          (ae_of_all _ fun _ ↦ abs_nonneg _) (hint_abs_df.mono_set hsub_xy)
      have hnorm_le : |∫ r in s₀..y, deriv f r| ≤ ∫ r in s₀..y, |deriv f r| := by
        simpa only [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm hsy.le :
            ‖∫ r in s₀..y, deriv f r‖ ≤ ∫ r in s₀..y, ‖deriv f r‖)
      calc H y - H x ≤ h y - h s₀ := by linarith
        _ = |f y| - |f s₀| := rfl
        _ ≤ |f y - f s₀| := abs_sub_abs_le_abs_sub (f y) (f s₀)
        _ = |∫ r in s₀..y, deriv f r| := by rw [← hftc]
        _ ≤ ∫ r in s₀..y, |deriv f r| := hnorm_le
        _ ≤ ∫ r in x..y, |deriv f r| := hint_sub
  let P : ℝ → ℝ := fun x ↦ ∫ r in (0 : ℝ)..x, |deriv f r|
  have hP_sub : ∀ ⦃x y : ℝ⦄, x ∈ Icc 0 a → y ∈ Icc 0 a → x ≤ y →
      P y - P x = ∫ r in x..y, |deriv f r| := by
    intro x y hx hy hxy
    dsimp only [P]
    rw [sub_eq_iff_eq_add, add_comm]
    have h0x : uIcc 0 x ⊆ uIcc 0 a := by
      rw [uIcc_of_le hx.1, uIcc_of_le ha.le]; exact Icc_subset_Icc le_rfl hx.2
    have hxy' : uIcc x y ⊆ uIcc 0 a := by
      rw [uIcc_of_le hxy, uIcc_of_le ha.le]; exact Icc_subset_Icc hx.1 hy.2
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hint_abs_df.mono_set h0x) (hint_abs_df.mono_set hxy')).symm
  have hP_ac : AbsolutelyContinuousOnInterval P 0 a :=
    hint_abs_df.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hH_le_P_dist : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 a, dist (H x) (H y) ≤ dist (P x) (P y) := by
    intro x hx y hy
    wlog hxy : x ≤ y generalizing x y
    · simpa only [dist_comm] using this y hy x hx (le_of_not_ge hxy)
    have hP_eq := hP_sub hx hy hxy
    have hP_nn : 0 ≤ P y - P x := by
      rw [hP_eq]; exact intervalIntegral.integral_nonneg hxy fun _ _ ↦ abs_nonneg _
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (H x) (H y), abs_sub_comm (P x) (P y),
      abs_of_nonneg (sub_nonneg.mpr (hH_mono hx hy hxy)), abs_of_nonneg hP_nn, hP_eq]
    exact hH_incr hx hy hxy
  have hH_ac : AbsolutelyContinuousOnInterval H 0 a := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
      ?_ hP_ac
    rw [eventually_inf_principal]
    filter_upwards with E hE
    refine Finset.sum_le_sum fun i hi ↦ hH_le_P_dist _ (uIcc_of_le ha.le ▸ (hE.1 i hi).1) _
      (uIcc_of_le ha.le ▸ (hE.1 i hi).2)
  have hv₀_ac : AbsolutelyContinuousOnInterval v₀ 0 a :=
    (Real.contDiff_exp.contDiffOn.absolutelyContinuousOnInterval).mul hH_ac
  have hP_deriv_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 a), HasDerivAt P |deriv f s| s := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hint_abs_df] with s hs hmem
    exact hs (uIcc_of_le ha.le ▸ Ioo_subset_Icc_self hmem) 0
      (uIcc_of_le ha.le ▸ left_mem_Icc.mpr ha.le)
  have hH_diff_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 a), DifferentiableAt ℝ H s := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hH_ac.ae_differentiableAt] with s hs hmem
    exact hs (uIcc_of_le ha.le ▸ Ioo_subset_Icc_self hmem)
  have hgood_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 a),
      DifferentiableAt ℝ H s ∧ HasDerivAt P |deriv f s| s ∧
        HasDerivAt (w1pRep ha u) (w1pDeriv u s) s ∧
        HasDerivAt f (Real.exp (-s) * (w1pDeriv u s - w1pRep ha u s)) s :=
    hH_diff_ae.and (hP_deriv_ae.and ((ae_hasDerivAt_w1pRep ha u).and hf_deriv_ae))
  have hH_deriv_bounds : ∀ᵐ s ∂volume.restrict (Ioo 0 a),
      0 ≤ deriv H s ∧ deriv H s ≤ |deriv f s| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hgood_ae] with s hs ⟨hH_d, hP_d, _, _⟩
    have hH_sl : Tendsto (slope H s) (𝓝[>] s) (𝓝 (deriv H s)) :=
      (hasDerivAt_iff_tendsto_slope.mp hH_d.hasDerivAt).mono_left
        (nhdsWithin_mono s fun _ hx ↦ (mem_Ioi.mp hx).ne')
    have hP_sl : Tendsto (slope P s) (𝓝[>] s) (𝓝 |deriv f s|) :=
      (hasDerivAt_iff_tendsto_slope.mp hP_d).mono_left
        (nhdsWithin_mono s fun _ hx ↦ (mem_Ioi.mp hx).ne')
    have h0_le : 0 ≤ deriv H s := ge_of_tendsto hH_sl <| by
      filter_upwards [Ioo_mem_nhdsGT hs.2] with t ht
      rw [slope_def_field]
      have ht_mem : t ∈ Icc 0 a := ⟨hs.1.le.trans ht.1.le, ht.2.le⟩
      exact div_nonneg (sub_nonneg.mpr (hH_mono (Ioo_subset_Icc_self hs) ht_mem ht.1.le))
        (sub_nonneg.mpr ht.1.le)
    have hle_P : deriv H s ≤ |deriv f s| := le_of_tendsto_of_tendsto hH_sl hP_sl <| by
      filter_upwards [Ioo_mem_nhdsGT hs.2] with t ht
      rw [slope_def_field, slope_def_field]
      refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr ht.1.le)
      have ht_mem : t ∈ Icc 0 a := ⟨hs.1.le.trans ht.1.le, ht.2.le⟩
      have hdist := hH_le_P_dist s (Ioo_subset_Icc_self hs) t ht_mem
      have hP_mono : P s ≤ P t := by
        rw [← sub_nonneg, hP_sub (Ioo_subset_Icc_self hs) ht_mem ht.1.le]
        exact intervalIntegral.integral_nonneg ht.1.le fun _ _ ↦ abs_nonneg _
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (H s) (H t), abs_sub_comm (P s) (P t),
        abs_of_nonneg (sub_nonneg.mpr (hH_mono (Ioo_subset_Icc_self hs) ht_mem ht.1.le)),
        abs_of_nonneg (sub_nonneg.mpr hP_mono)] at hdist
      exact hdist
    exact ⟨h0_le, hle_P⟩
  have hv₀_memLp : MemLp (deriv v₀) (ENNReal.ofReal p) (volume.restrict (Ioo 0 a)) := by
    have hv₀_deriv_ae : deriv v₀ =ᵐ[volume.restrict (Ioo 0 a)]
        fun s ↦ v₀ s + Real.exp s * deriv H s := by
      filter_upwards [hgood_ae] with s ⟨hH_d, _, _, _⟩
      exact ((Real.hasDerivAt_exp s).mul hH_d.hasDerivAt).deriv
    have hv₀_cont_lp : MemLp v₀ (ENNReal.ofReal p) (volume.restrict (Ioo 0 a)) :=
      (uIcc_of_le ha.le ▸ hv₀_ac.continuousOn).memLp_restrict_of_subset_isCompact isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self (ENNReal.ofReal p)
    have hterm2 : MemLp (fun s ↦ Real.exp s * deriv H s) (ENNReal.ofReal p)
        (volume.restrict (Ioo 0 a)) := by
      refine hf_deriv_memLp.of_le_mul (c := Real.exp a)
        (((Real.continuous_exp.continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioo).mul ((aestronglyMeasurable_deriv H volume).mono_measure
            Measure.restrict_le_self)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hH_deriv_bounds] with s hs ⟨hd0, hdp⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos s),
        abs_of_nonneg hd0]
      exact mul_le_mul (Real.exp_le_exp.mpr hs.2.le) hdp hd0 (Real.exp_pos a).le
    exact (hv₀_cont_lp.add hterm2).ae_eq hv₀_deriv_ae.symm
  obtain ⟨v, ⟨hv_rep, hv_deriv⟩, _⟩ := existsUnique_intervalW1p_of_ac ha hp hv₀_ac hv₀_memLp
  have hv_mem : v ∈ sobolevH (p := p) ha := by
    rw [mem_sobolevH_iff, mem_sobolevWST_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hv_rep 0 (left_mem_Icc.mpr ha.le)]; simp [v₀, hH0]
    · rw [hv_rep a (right_mem_Icc.mpr ha.le)]
      simp only [v₀, hHa, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, hv_deriv, hgood_ae, hH_deriv_bounds]
        with s hs hdv ⟨hH_d, _, _, _⟩ ⟨hd0, _⟩
      have hv₀_d : deriv v₀ s = v₀ s + Real.exp s * deriv H s :=
        ((Real.hasDerivAt_exp s).mul hH_d.hasDerivAt).deriv
      rw [hv_rep s (Ioo_subset_Icc_self hs), hdv, hv₀_d]
      have hv₀_nn : 0 ≤ v₀ s := mul_nonneg (Real.exp_pos s).le (hH_nonneg s)
      exact ⟨hv₀_nn, le_add_of_nonneg_right (mul_nonneg (Real.exp_pos s).le hd0)⟩
  refine ⟨v, hv_mem, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hv_deriv, hgood_ae, hH_deriv_bounds]
    with s hs hdv ⟨hH_d, _, _, hf_d⟩ _
  have hv_s : w1pRep ha v s = v₀ s := hv_rep s (Ioo_subset_Icc_self hs)
  have hdv_s : w1pDeriv v s = v₀ s + Real.exp s * deriv H s := by
    have hv₀_d : deriv v₀ s = v₀ s + Real.exp s * deriv H s :=
      ((Real.hasDerivAt_exp s).mul hH_d.hasDerivAt).deriv
    rw [hdv, hv₀_d]
  rw [hv_s, hdv_s]
  rcases lt_or_eq_of_le (hH_le_h s (Ioo_subset_Icc_self hs)) with hlt | heq
  · have hev_lt : ∀ᶠ r in 𝓝 s, H r < h r :=
      Filter.Tendsto.eventually_lt hH_d.continuousAt hh_cont.continuousAt hlt
    rw [Metric.eventually_nhds_iff] at hev_lt
    obtain ⟨δ, hδ_pos, hδ⟩ := hev_lt
    let δ' : ℝ := min (δ / 2) ((a - s) / 2)
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hs.2))
    have hH_const_right : ∀ t ∈ Ico s (s + δ'), H t = H s := by
      intro t ht
      have hta : t ≤ a := ht.2.le.trans (by linarith [min_le_right (δ / 2) ((a - s) / 2)])
      refine le_antisymm ?_
        (hH_mono (Ioo_subset_Icc_self hs) ⟨hs.1.le.trans ht.1, hta⟩ ht.1)
      obtain ⟨s₀, hs₀_mem, hHs_eq⟩ := hH_attains s (Ioo_subset_Icc_self hs)
      have ht_le_s₀ : t ≤ s₀ := by
        by_contra hs₀_lt
        push Not at hs₀_lt
        have hs₀_dist : dist s₀ s < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs₀_mem.1)]
          linarith [hs₀_lt, ht.2, min_le_left (δ / 2) ((a - s) / 2)]
        have hs₀_strict := hδ hs₀_dist
        have hHs_le_Hs₀ : H s ≤ H s₀ :=
          hH_mono (Ioo_subset_Icc_self hs) ⟨hs.1.le.trans hs₀_mem.1, hs₀_mem.2⟩ hs₀_mem.1
        linarith
      exact hHs_eq ▸ csInf_le (hh_bdd.mono (image_subset_range _ _))
        ⟨s₀, ⟨ht_le_s₀, hs₀_mem.2⟩, rfl⟩
    have hdH_zero : deriv H s = 0 := by
      have hsl : Tendsto (slope H s) (𝓝[>] s) (𝓝 (deriv H s)) :=
        (hasDerivAt_iff_tendsto_slope.mp hH_d.hasDerivAt).mono_left
          (nhdsWithin_mono s fun _ hx ↦ (mem_Ioi.mp hx).ne')
      have hev_zero : slope H s =ᶠ[𝓝[>] s] 0 := by
        filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right s hδ'_pos)] with t ht
        rw [slope_def_field, Pi.zero_apply, hH_const_right t ⟨ht.1.le, ht.2⟩, sub_self, zero_div]
      exact tendsto_nhds_unique hsl (tendsto_const_nhds.congr' hev_zero.symm)
    rw [hdH_zero, mul_zero, add_zero, sub_self]
    exact le_max_right _ 0
  · rcases eq_or_lt_of_le (hH_nonneg s) with hH0_s | hHpos_s
    · have hmin : IsLocalMin H s := by
        filter_upwards with t
        rw [← hH0_s]
        exact hH_nonneg t
      have hdH_zero : deriv H s = 0 := hmin.hasDerivAt_eq_zero hH_d.hasDerivAt
      rw [hdH_zero, mul_zero, add_zero, sub_self]
      exact le_max_right _ 0
    · have hf_ne : f s ≠ 0 := by
        intro hfs0
        have : h s = 0 := by simp [h, hfs0]
        linarith
      rcases lt_or_gt_of_ne hf_ne with hf_neg | hf_pos
      · have hmin : IsLocalMin (fun r ↦ -f r - H r) s := by
          filter_upwards [isOpen_Ioo.mem_nhds hs,
            Filter.Tendsto.eventually_lt hf_cont.continuousAt tendsto_const_nhds hf_neg]
            with r hr hfr_neg
          have hHr_le : H r ≤ h r := hH_le_h r (Ioo_subset_Icc_self hr)
          have hhr_eq : h r = -f r := abs_of_neg hfr_neg
          have hs_eq : -f s - H s = 0 := by
            have : h s = -f s := abs_of_neg hf_neg
            linarith
          rw [hs_eq]; linarith
        have hd_sub : -deriv f s - deriv H s = 0 :=
          hmin.hasDerivAt_eq_zero ((hf_d.neg.sub hH_d.hasDerivAt).congr_deriv
            (by rw [← hf_d.deriv]))
        have hdH_eq : deriv H s = -deriv f s := by linarith
        have hv₀_eq : v₀ s = -w1pRep ha u s := by
          have hhs : h s = -f s := abs_of_neg hf_neg
          calc v₀ s = Real.exp s * h s := by dsimp only [v₀]; rw [heq]
            _ = -(Real.exp s * f s) := by rw [hhs]; ring
            _ = -w1pRep ha u s := by
                simp only [f, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        have hdv₀_eq : v₀ s + Real.exp s * deriv H s = -w1pDeriv u s := by
          rw [hv₀_eq, hdH_eq, hf_d.deriv]
          calc -w1pRep ha u s + Real.exp s * -(Real.exp (-s) * (w1pDeriv u s - w1pRep ha u s))
              = -w1pRep ha u s - (Real.exp s * Real.exp (-s)) *
                  (w1pDeriv u s - w1pRep ha u s) := by ring
            _ = -w1pDeriv u s := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
        rw [hdv₀_eq, hv₀_eq, abs_neg, abs_neg]
        exact le_max_left _ 0
      · have hmin : IsLocalMin (fun r ↦ f r - H r) s := by
          filter_upwards [isOpen_Ioo.mem_nhds hs,
            Filter.Tendsto.eventually_lt tendsto_const_nhds hf_cont.continuousAt hf_pos]
            with r hr hfr_pos
          have hHr_le : H r ≤ h r := hH_le_h r (Ioo_subset_Icc_self hr)
          have hhr_eq : h r = f r := abs_of_pos hfr_pos
          have hs_eq : f s - H s = 0 := by
            have : h s = f s := abs_of_pos hf_pos
            linarith
          rw [hs_eq]; linarith
        have hd_sub : deriv f s - deriv H s = 0 :=
          hmin.hasDerivAt_eq_zero ((hf_d.sub hH_d.hasDerivAt).congr_deriv
            (by rw [← hf_d.deriv]))
        have hdH_eq : deriv H s = deriv f s := by linarith
        have hv₀_eq : v₀ s = w1pRep ha u s := by
          have hhs : h s = f s := abs_of_pos hf_pos
          calc v₀ s = Real.exp s * h s := by dsimp only [v₀]; rw [heq]
            _ = Real.exp s * f s := by rw [hhs]
            _ = w1pRep ha u s := by
                simp only [f, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        have hdv₀_eq : v₀ s + Real.exp s * deriv H s = w1pDeriv u s := by
          rw [hv₀_eq, hdH_eq, hf_d.deriv]
          calc w1pRep ha u s + Real.exp s * (Real.exp (-s) * (w1pDeriv u s - w1pRep ha u s))
              = w1pRep ha u s + (Real.exp s * Real.exp (-s)) *
                  (w1pDeriv u s - w1pRep ha u s) := by ring
            _ = w1pDeriv u s := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
        rw [hdv₀_eq, hv₀_eq]
        exact le_max_left _ 0

/-- Monotonicity equivalence for `variationalInf` (`\eqref{red.2}`, `\eqref{red.3}`): minimizing
over $W^{1,p}_{0,1}(]0, a[)$ gives the exact same value as minimizing over the monotone subspace
$\mathcal{H}^{a,p}$, where $|u'|^p - |u|^p \ge 0$ a.e. so the positive part is redundant. -/
theorem variationalInf_eq_iInf_sobolevH {a p : ℝ} (ha : 0 < a) (hp : 1 ≤ p) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 a)) (hm_nn : ∀ s ∈ Icc 0 a, 0 ≤ m s) :
    variationalInf ha p m = ⨅ u : sobolevH (p := p) ha,
      ∫ s in Ioo 0 a, m s ^ p * (|w1pDeriv u.1 s| ^ p - |w1pRep ha u.1 s| ^ p) := by
  have hp0 : 0 < p := by linarith
  have hH_nonempty : Nonempty (sobolevH (p := p) ha) := (sobolevH_nonempty ha hp).coe_sort
  have hW_nonempty : Nonempty (sobolevWST (p := p) ha 0 1) :=
    (sobolevWST_nonempty ha hp).coe_sort
  have hH_eq : ∀ u : sobolevH (p := p) ha,
      ∫ s in Ioo 0 a, m s ^ p * (|w1pDeriv u.1 s| ^ p - |w1pRep ha u.1 s| ^ p) =
        ∫ s in Ioo 0 a, m s ^ p * max (|w1pDeriv u.1 s| ^ p - |w1pRep ha u.1 s| ^ p) 0 := by
    intro u
    refine integral_congr_ae ?_
    filter_upwards [(mem_sobolevH_iff.mp u.2).2] with s ⟨h0, hle⟩
    have hpow : |w1pRep ha u.1 s| ^ p ≤ |w1pDeriv u.1 s| ^ p := by
      rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hle)]
      exact Real.rpow_le_rpow h0 hle hp0.le
    rw [max_eq_left (sub_nonneg.mpr hpow)]
  have hH_bdd : BddBelow (range fun u : sobolevH (p := p) ha ↦
      ∫ s in Ioo 0 a, m s ^ p * (|w1pDeriv u.1 s| ^ p - |w1pRep ha u.1 s| ^ p)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [hH_eq u]
    exact setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (hm_nn s (Ioo_subset_Icc_self hs)) p) (le_max_right _ 0)
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun u ↦ ?_
    rw [hH_eq u]
    exact variationalInf_le_of_mem_sobolevWST ha
      (fun s hs ↦ hm_nn s (Ioo_subset_Icc_self hs)) (mem_sobolevH_iff.mp u.2).1
  · rw [variationalInf_def]
    refine le_ciInf fun u ↦ ?_
    obtain ⟨v, hv_mem, hv_ae⟩ := exists_sobolevH_dominating_sobolevWST ha hp u.2
    refine (ciInf_le hH_bdd ⟨v, hv_mem⟩).trans ?_
    rw [hH_eq ⟨v, hv_mem⟩]
    refine integral_mono_ae (integrableOn_weighted_max_diff ha hp hm_cont hm_nn v)
      (integrableOn_weighted_max_diff ha hp hm_cont hm_nn u.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hv_ae, (mem_sobolevH_iff.mp hv_mem).2]
      with s hs hle ⟨h0, hv_deriv⟩
    have hpow : |w1pRep ha v s| ^ p ≤ |w1pDeriv v s| ^ p := by
      rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hv_deriv)]
      exact Real.rpow_le_rpow h0 hv_deriv hp0.le
    rw [max_eq_left (sub_nonneg.mpr hpow)]
    exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (hm_nn s (Ioo_subset_Icc_self hs)) p)

/-! ### Section 2: Lower and upper variational bounds (`\eqref{eq:gp2}` and Lemma `\ref{prop3.6}`)
-/

/-- Lower bound `\eqref{eq:gp2}`: testing $\theta \equiv 1 \in \mathcal{G}^{b, p}$ gives
$\int_0^b m(s)^{-p}\,ds \le J_{\sup, p}$. -/
theorem integral_one_div_le_variationalSup {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 b)) (hm_pos : ∀ s ∈ Icc 0 b, 0 < m s) :
    ∫ s in Ioo 0 b, 1 / m s ^ p ≤ variationalSup hb p m := by
  have h1 := le_variationalSup_of_mem_sobolevG hb hp hm_cont hm_pos
    (sobolev_const_one_mem_sobolevG (p := p) hb)
  have h0 : w1pDeriv (TauCeti.W1p.const 1 : IntervalW1p 0 b p) =ᵐ[volume.restrict (Ioo 0 b)] 0 := by
    rw [w1pDeriv_def, TauCeti.W1p.gradient_const]; exact Lp.coeFn_zero _ _ _
  have heq : ∫ s in Ioo 0 b, (1 / m s ^ p) *
      (|w1pRep hb (TauCeti.W1p.const 1 : IntervalW1p 0 b p) s| ^ p -
        |w1pDeriv (TauCeti.W1p.const 1 : IntervalW1p 0 b p) s| ^ p) =
      ∫ s in Ioo 0 b, 1 / m s ^ p := by
    refine integral_congr_ae ?_
    filter_upwards [h0] with s hs0
    rw [w1pRep_const, abs_one, Real.one_rpow, hs0, Pi.zero_apply, abs_zero, Real.zero_rpow hp.ne',
      sub_zero, mul_one]
  exact heq ▸ h1

/-- For $b > 0$, $p > 0$, and continuous positive $m$ on $[0, b]$, `0 < variationalSup hb p m`. -/
theorem variationalSup_pos {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 b)) (hm_pos : ∀ s ∈ Icc 0 b, 0 < m s) :
    0 < variationalSup hb p m := by
  have hpos : 0 < ∫ s in Ioo 0 b, 1 / m s ^ p := by
    have hpow := expWeightedLpNorm_one_div_rpow_eq_integral (ω := 0) hp hm_cont hm_pos
    simp only [mul_zero, zero_mul, Real.exp_zero] at hpow
    rw [← hpow]
    exact Real.rpow_pos_of_pos (expWeightedLpNorm_one_div_pos (ω := 0) hb hp hm_cont hm_pos) p
  exact hpos.trans_le (integral_one_div_le_variationalSup hb hp hm_cont hm_pos)

/-- **Lemma `\ref{prop3.6}`** (`\eqref{eq:gp3}`): for any $a > 0$, $p > 1$, $1/p + 1/q = 1$, and
continuous positive $m$ on $[0, a]$, testing the Hölder-optimal function
$u(s) = \left(\int_0^s m(\tau)^{-q}\,d\tau\right) / \left(\int_0^a m(\tau)^{-q}\,d\tau\right)$
yields $I_{\inf, p} \le \left(\int_0^a m(s)^{-q}\,ds\right)^{-p/q}$. -/
theorem variationalInf_le_inv_integral {a p : ℝ} (ha : 0 < a) (hp : 1 < p) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 a)) (hm_pos : ∀ s ∈ Icc 0 a, 0 < m s) :
    variationalInf ha p m ≤
      (∫ s in Ioo 0 a, 1 / m s ^ p.conjExponent) ^ (-(p / p.conjExponent)) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  let q : ℝ := p.conjExponent
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  let w : ℝ → ℝ := fun τ ↦ 1 / m (projIcc 0 a ha.le τ) ^ q
  have hw_cont : Continuous w :=
    continuous_const.div
      ((hm_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun τ ↦ (projIcc 0 a ha.le τ).2).rpow_const fun τ ↦
        Or.inl (hm_pos _ (projIcc 0 a ha.le τ).2).ne')
      fun τ ↦ (Real.rpow_pos_of_pos (hm_pos _ (projIcc 0 a ha.le τ).2) q).ne'
  let C : ℝ := ∫ s in Ioo 0 a, 1 / m s ^ q
  have hC_pos : 0 < C := by
    have hpow := expWeightedLpNorm_one_div_rpow_eq_integral (ω := 0) hq0 hm_cont hm_pos
    simp only [mul_zero, zero_mul, Real.exp_zero] at hpow
    dsimp only [C]; rw [← hpow]
    exact Real.rpow_pos_of_pos (expWeightedLpNorm_one_div_pos (ω := 0) ha hq0 hm_cont hm_pos) q
  have hC_eq : ∫ τ in (0 : ℝ)..a, w τ = C := by
    rw [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    dsimp only [w]
    rw [projIcc_of_mem ha.le (Ioo_subset_Icc_self hτ)]
  let f : ℝ → ℝ := fun s ↦ C⁻¹ * ∫ τ in (0 : ℝ)..s, w τ
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (C⁻¹ * w s) s := fun s ↦
    (intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 s)
      (hw_cont.stronglyMeasurableAtFilter _ _) hw_cont.continuousAt).const_mul C⁻¹
  have hf_memLp : MemLp (deriv f) (ENNReal.ofReal p) (volume.restrict (Ioo 0 a)) := by
    have hc : ContinuousOn (fun s ↦ C⁻¹ * w s) (Icc 0 a) :=
      (continuous_const.mul hw_cont).continuousOn
    refine (hc.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self (ENNReal.ofReal p)).ae_eq (ae_of_all _ fun s ↦ ?_)
    exact (hf_deriv s).deriv.symm
  have hf_ac : AbsolutelyContinuousOnInterval f 0 a :=
    ac_of_continuousOn_hasDerivAt ha hp.le (fun s _ ↦ (hf_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hf_deriv s).deriv ▸ hf_deriv s) hf_memLp
  obtain ⟨u, ⟨hu_rep, hu_deriv⟩, _⟩ := existsUnique_intervalW1p_of_ac ha hp.le hf_ac hf_memLp
  have hu_mem : u ∈ sobolevWST (p := p) ha 0 1 := by
    rw [mem_sobolevWST_iff]
    refine ⟨?_, ?_⟩
    · rw [hu_rep 0 (left_mem_Icc.mpr ha.le)]; simp [f]
    · rw [hu_rep a (right_mem_Icc.mpr ha.le)]; simp [f, hC_eq, inv_mul_cancel₀ hC_pos.ne']
  have hle_u := variationalInf_le_of_mem_sobolevWST ha
    (fun s hs ↦ (hm_pos s (Ioo_subset_Icc_self hs)).le) hu_mem
  have hm_inv_q_int : IntegrableOn (fun s ↦ 1 / m s ^ q) (Ioo 0 a) volume := by
    have hc : ContinuousOn (fun s ↦ 1 / m s ^ q) (Icc 0 a) :=
      continuousOn_const.div (hm_cont.rpow_const fun s hs ↦ Or.inl (hm_pos s hs).ne')
        fun s hs ↦ (Real.rpow_pos_of_pos (hm_pos s hs) q).ne'
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hint_le : ∫ s in Ioo 0 a, m s ^ p * max (|w1pDeriv u s| ^ p - |w1pRep ha u s| ^ p) 0 ≤
      ∫ s in Ioo 0 a, C ^ (-p) * (1 / m s ^ q) := by
    refine integral_mono_ae
      (integrableOn_weighted_max_diff ha hp.le hm_cont (fun s hs ↦ (hm_pos s hs).le) u)
      (hm_inv_q_int.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_deriv] with s hs hds
    have hs_icc := Ioo_subset_Icc_self hs
    have hms := hm_pos s hs_icc
    have hds_eq : w1pDeriv u s = C⁻¹ / m s ^ q := by
      rw [hds, (hf_deriv s).deriv]
      dsimp only [w]
      rw [projIcc_of_mem ha.le hs_icc, mul_one_div]
    have hmax_le : max (|w1pDeriv u s| ^ p - |w1pRep ha u s| ^ p) 0 ≤ |w1pDeriv u s| ^ p := by
      rw [max_le_iff]
      exact ⟨sub_le_self _ (Real.rpow_nonneg (abs_nonneg _) p), Real.rpow_nonneg (abs_nonneg _) p⟩
    have hpow_eq : m s ^ p * |w1pDeriv u s| ^ p = C ^ (-p) * (1 / m s ^ q) := by
      have hds_nn : 0 ≤ C⁻¹ / m s ^ q := div_nonneg (inv_nonneg.mpr hC_pos.le)
        (Real.rpow_nonneg hms.le q)
      rw [hds_eq, abs_of_nonneg hds_nn, Real.div_rpow (inv_nonneg.mpr hC_pos.le)
          (Real.rpow_nonneg hms.le q), Real.rpow_neg hC_pos.le,
        Real.inv_rpow hC_pos.le, ← Real.rpow_mul hms.le]
      have hexp : p - q * p = -q := by
        have h1 : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
        field_simp [hp0.ne', hq0.ne'] at h1 ⊢; linarith
      rw [show m s ^ p * ((C ^ p)⁻¹ / m s ^ (q * p)) =
          (C ^ p)⁻¹ * (m s ^ p / m s ^ (q * p)) by ring,
        ← Real.rpow_sub hms, hexp, Real.rpow_neg hms.le, one_div]
    calc m s ^ p * max (|w1pDeriv u s| ^ p - |w1pRep ha u s| ^ p) 0
        ≤ m s ^ p * |w1pDeriv u s| ^ p :=
          mul_le_mul_of_nonneg_left hmax_le (Real.rpow_nonneg hms.le p)
      _ = C ^ (-p) * (1 / m s ^ q) := hpow_eq
  have heq_rhs : ∫ s in Ioo 0 a, C ^ (-p) * (1 / m s ^ q) = C ^ (-(p / q)) := by
    rw [integral_const_mul]
    change C ^ (-p) * C = C ^ (-(p / q))
    conv_lhs => rhs; rw [← Real.rpow_one C]
    rw [← Real.rpow_add hC_pos]
    congr 1
    have h1 : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
    field_simp [hp0.ne', hq0.ne'] at h1 ⊢; linarith
  exact hle_u.trans (hint_le.trans_eq heq_rhs)

end Papers.arxiv_2303_09320

end
