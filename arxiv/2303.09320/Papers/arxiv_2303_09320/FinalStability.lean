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

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.arxiv_2303_09320.Defs
public import Papers.arxiv_2303_09320.RiccatiCounterexample
public import Papers.arxiv_2303_09320.RiccatiExtremals
public import Papers.arxiv_2303_09320.RiccatiODE
public import Papers.arxiv_2303_09320.SobolevDefs

import Papers.arxiv_2303_09320.ReflexiveLp
import Papers.arxiv_2303_09320.VariationalExtremals
import Papers.arxiv_2303_09320.VariationalInf
import Papers.arxiv_2303_09320.VariationalKernel
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Section 6: Final Semigroup Stability Estimates

Exact dual $p$-Euler–Lagrange integration-by-parts bound, critical-time limit, and the Section 6
stability theorems (Proposition `\ref{prop4.9}` and Theorem `\ref{prop4.9bis}`) for B. Helffer,
*Stability estimates for semigroups in the Banach case* (`main.tex`,
Section 6, lines 835–873).

## Main declarations

* `Papers.arxiv_2303_09320.elDualEta`,
  `Papers.arxiv_2303_09320.elDualExtremalExactFn`,
  `Papers.arxiv_2303_09320.le_variationalSup_elRiccati_conj`: exact dual $p$-Euler–Lagrange
  integration-by-parts lower bound using $q = p / (p - 1)$.
* `Papers.arxiv_2303_09320.realOperator_norm_le_variational`,
  `Papers.arxiv_2303_09320.prop4_9_elRiccati_pq`,
  `Papers.arxiv_2303_09320.prop4_9_two`,
  `Papers.arxiv_2303_09320.prop4_9_two_critical`,
  `Papers.arxiv_2303_09320.prop4_9_nonvacuous_witness`: Proposition `\ref{prop4.9}`
  (`\eqref{eq:thintro}`) in the exact $p = 2$ case (interior and critical boundary $a = b = a^*$),
  its repaired sharp $(p, q)$ dual-Riccati form for general $p > 1$, and non-vacuity on the
  rescaled 2D complex Hilbert Jordan-shift contraction semigroup.
* `Papers.arxiv_2303_09320.rescaledWeight`,
  `Papers.arxiv_2303_09320.rescaledRiccatiCriticalTime`,
  `Papers.arxiv_2303_09320.rescaledRiccatiSolution`,
  `Papers.arxiv_2303_09320.rescaledElRiccatiCriticalTime`,
  `Papers.arxiv_2303_09320.rescaledElRiccatiSolution`,
  `Papers.arxiv_2303_09320.prop4_9bis_elRiccati_pq`,
  `Papers.arxiv_2303_09320.prop4_9bis_two`,
  `Papers.arxiv_2303_09320.prop4_9bis_two_critical`,
  `Papers.arxiv_2303_09320.prop4_9bis_counterexample_p20`: Theorem `\ref{prop4.9bis}`
  (`\eqref{eq:thintrobis}`) obtained by exponential shift and time-rescaling, together with the
  $p = 20$ refutation of Helffer's unmodified $p \ne 2$ formula.

## Source correspondence

* `main.tex`, Section 6 (lines 835–873), Proposition `\ref{prop4.9}`
  (`\eqref{eq:thintro}`), Theorem `\ref{prop4.9bis}` (`\eqref{eq:thintrobis}`), and scaling
  relations (`\eqref{eq:870}`).

## Formalization Notes

* In Proposition `\ref{prop4.9}` and Theorem `\ref{prop4.9bis}`, Helffer writes
  $\psi_p(a)^{(p-1)/p} \psi_p(b)^{(p-1)/p}$ using the non-Euler–Lagrange Riccati solution $\psi_p$
  for both endpoints; as shown in `RiccatiCounterexample.lean`, that formula fails for $p \ne 2$
  (`prop4_9_counterexample_p20`, `prop4_9bis_counterexample_p20`), whereas the exact $p = 2$
  statement holds (`prop4_9_two`, `prop4_9_two_critical`, `prop4_9bis_two`,
  `prop4_9bis_two_critical`) and the general $p > 1$ bound holds with the $(p, q)$
  Euler–Lagrange Riccati pair
  $\psi_{\mathrm{EL}}(m, p; a)^{(p-1)/p} \psi_{\mathrm{EL}}(m, q; b)^{1/p}$
  (`prop4_9_elRiccati_pq`, `prop4_9bis_elRiccati_pq`).
* In the scaling display (line 870), Helffer writes
  $\hat{a}^*(\hat{m}, \hat{\omega}) = \hat{r} \, a^*(e^{-\hat{\omega}\cdot}\hat{m})$ and
  $\hat{\psi}_p(\hat{s}; \hat{m}, \hat{\omega}, \hat{r}) =
    \psi_p(\hat{r}\hat{s}; e^{-\hat{\omega}\cdot}\hat{m})$.
  Under the time-rescaling $S(s) = e^{-\hat{\omega}(s/\hat{r})} \hat{S}(s/\hat{r})$ reducing
  $\hat{r}_p(\hat{\omega}; \hat{S}) = \hat{r}$ to $\hat{r}_p(0; S) = 1$, the weight for $S$ is
  $m(s) = e^{-\hat{\omega}(s/\hat{r})} \hat{m}(s/\hat{r})$ and the rescaled critical radius is
  $\hat{a}^* = \hat{r}^{-1} a^*(m, p)$ (`rescaledWeight`, `rescaledRiccatiCriticalTime`,
  `rescaledRiccatiSolution`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti.Semigroups TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_09320

/-! ### Section 1: Exact dual $p$-Euler–Lagrange IBP bound and critical-time limit -/

/-- Conjugate Euler–Lagrange Riccati slope
$\tilde{\eta}(s) = \eta_{\mathrm{EL}}(m, q; s)^{1 / (p - 1)}$ where $q = p / (p - 1)$. -/
def elDualEta (m : ℝ → ℝ) (p s : ℝ) : ℝ :=
  elRiccatiInvSolution m p.conjExponent s ^ (1 / (p - 1))

/-- Equational unfolding of `elDualEta`. -/
theorem elDualEta_def (m : ℝ → ℝ) (p s : ℝ) :
    elDualEta m p s = elRiccatiInvSolution m p.conjExponent s ^ (1 / (p - 1)) := by
  rw [elDualEta]

/-- Pointwise evaluation of `elDualEta`. -/
@[simp, grind =] theorem elDualEta_apply (m : ℝ → ℝ) (p s : ℝ) :
    elDualEta m p s = elRiccatiInvSolution m p.conjExponent s ^ (1 / (p - 1)) := by
  rw [elDualEta]

/-- Exact dual $p$-Euler–Lagrange test function
$\theta_p(s) = \exp(\int_s^b \tilde{\eta}(r)\,dr)$ on $[0, b]$. -/
def elDualExtremalExactFn (m : ℝ → ℝ) (p b s : ℝ) : ℝ :=
  Real.exp (∫ r in s..b, elDualEta m p r)

/-- Equational unfolding of `elDualExtremalExactFn`. -/
theorem elDualExtremalExactFn_def (m : ℝ → ℝ) (p b s : ℝ) :
    elDualExtremalExactFn m p b s = Real.exp (∫ r in s..b, elDualEta m p r) := by
  rw [elDualExtremalExactFn]

private lemma continuousOn_integral_right_Icc {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ContinuousOn f (Icc 0 b)) : ContinuousOn (fun x ↦ ∫ r in x..b, f r) (Icc 0 b) := by
  have hint : IntervalIntegrable f volume 0 b := (uIcc_of_le hb ▸ hf).intervalIntegrable
  refine ((continuousOn_const (c := ∫ r in (0 : ℝ)..b, f r)).sub
    (intervalIntegral.continuousOn_primitive (hf.integrableOn_Icc (μ := volume)))).congr
    fun x hx ↦ ?_
  simp only [Pi.sub_apply]
  rw [← intervalIntegral.integral_of_le hx.1, eq_sub_iff_add_eq, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (by rw [uIcc_of_le hb, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2))
    (hint.mono_set (by rw [uIcc_of_le hb, uIcc_of_le hx.2]; exact Icc_subset_Icc_left hx.1))

private lemma w1pRep_le_exp_of_mem_sobolevG' {b p : ℝ} {hb : 0 < b} {θ : IntervalW1p 0 b p}
    (hθ : θ ∈ sobolevG hb) {s : ℝ} (hs : s ∈ Icc 0 b) : w1pRep hb θ s ≤ Real.exp b := by
  let g : ℝ → ℝ := fun r ↦ Real.exp r * w1pRep hb θ r
  have hg_ac : AbsolutelyContinuousOnInterval g 0 b :=
    ((Real.contDiff_exp.contDiffOn).absolutelyContinuousOnInterval).mul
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
    rw [← hg_ac'.integral_eq_sub_of_ae_hasDerivAt hg_deriv, intervalIntegral.integral_of_le hs.2]
    refine setIntegral_nonneg_of_ae_restrict ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hs.1)
      (mem_sobolevG_iff.mp hθ).2] with r hr
    exact mul_nonneg (Real.exp_pos r).le (by linarith [(abs_le.mp hr).1])
  have hgb : g b = Real.exp b := by simp [g, (mem_sobolevG_iff.mp hθ).1]
  have hgs_le : Real.exp s * w1pRep hb θ s ≤ Real.exp b := by linarith
  nlinarith [Real.one_le_exp hs.1, w1pRep_nonneg_of_mem_sobolevG hθ hs]

/-- Exact dual Euler–Lagrange integration-by-parts lower bound on `variationalSup hb p m`:
for all $p > 1$ with conjugate $q = p / (p - 1)$ and $0 < b < a^*_{\mathrm{EL}}(m, q)$,
$m(b)^{-p} \psi_{\mathrm{EL}}(m, q; b)^{-1} \le J_{\sup, p}(b, m)$. -/
theorem le_variationalSup_elRiccati_conj {p : ℝ} (hp : 1 < p) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) {b : ℝ} (hb : 0 < b)
    (hb_lt : ENNReal.ofReal b < elRiccatiCriticalTime m p.conjExponent) :
    m b ^ (-p) * elRiccatiSolution m p.conjExponent b ^ (-1 : ℝ) ≤ variationalSup hb p m := by
  have hp_pos : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hconj : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  set q : ℝ := p.conjExponent
  have hq_eq : q = p / (p - 1) := hconj.conjugate_eq
  have hq_gt : 1 < q := hconj.symm.lt
  have hq_sub1 : q - 1 = 1 / (p - 1) := by rw [hq_eq]; field_simp [hp1.ne']; ring
  have hq_div : q / (q - 1) = p := by
    rw [hq_sub1, div_div_eq_mul_div, div_one, hq_eq, div_mul_cancel₀ _ hp1.ne']
  have hq_inv : 1 / (q - 1) = p - 1 := by rw [hq_sub1, one_div_one_div]
  let ζ : ℝ → ℝ := elRiccatiInvSolution m q
  let ηt : ℝ → ℝ := elDualEta m p
  let θ : ℝ → ℝ := elDualExtremalExactFn m p b
  have hζ_cont : ContinuousOn ζ (Icc 0 b) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact (hasDerivWithinAt_elRiccatiInvSolution_zero hq_gt hm hm_pos).continuousWithinAt.mono
        Icc_subset_Ici_self
    · exact (hasDerivAt_elRiccatiInvSolution hq_gt hm hm_pos hs_pos
        (((ENNReal.ofReal_le_ofReal hs.2).trans_lt hb_lt))).1.continuousAt.continuousWithinAt
  have hζ_01 : ∀ s ∈ Ioc 0 b, 0 < ζ s ∧ ζ s < 1 := fun s hs ↦ by
    have hlt := ((ENNReal.ofReal_le_ofReal hs.2).trans_lt hb_lt)
    exact ⟨(hasDerivAt_elRiccatiInvSolution hq_gt hm hm_pos hs.1 hlt).2.1,
      (hasDerivAt_elRiccatiInvSolution hq_gt hm hm_pos hs.1 hlt).2.2⟩
  have hηt_cont : ContinuousOn ηt (Icc 0 b) :=
    hζ_cont.rpow_const fun _ _ ↦ Or.inr (by positivity)
  have hηt_01 : ∀ s ∈ Ioc 0 b, 0 < ηt s ∧ ηt s < 1 := fun s hs ↦ by
    obtain ⟨h0, h1⟩ := hζ_01 s hs
    exact ⟨Real.rpow_pos_of_pos h0 _, Real.rpow_lt_one h0.le h1 (by positivity)⟩
  have hθ_deriv : ∀ s ∈ Ioo 0 b, HasDerivAt θ (-ηt s * θ s) s := fun s hs ↦ by
    have hη_int : IntervalIntegrable ηt volume s b :=
      (hηt_cont.mono (uIcc_of_le hs.2.le ▸ Icc_subset_Icc_left hs.1.le)).intervalIntegrable
    have hd_int : HasDerivAt (fun x ↦ ∫ r in x..b, ηt r) (-ηt s) s := by
      simpa using intervalIntegral.integral_hasDerivAt_left hη_int
        ((hηt_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hηt_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    dsimp only [θ, elDualExtremalExactFn]; convert hd_int.exp using 1 <;> [rfl; ring]
  have hθ_cont : ContinuousOn θ (Icc 0 b) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_integral_right_Icc hb.le hηt_cont)
  have hdθ_mem : MemLp (deriv θ) (ENNReal.ofReal p) (volume.restrict (Ioo 0 b)) := by
    rw [memLp_congr_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ (hθ_deriv s hs).deriv)]
    exact ((hηt_cont.neg).mul hθ_cont).memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self (ENNReal.ofReal p)
  have hθ_ac : AbsolutelyContinuousOnInterval θ 0 b :=
    (uIcc_of_le hb.le ▸ hθ_cont).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun s hs ↦ by
        rw [min_eq_left hb.le, max_eq_right hb.le, sdiff_empty] at hs
        have hd := hθ_deriv s hs; rwa [← hd.deriv] at hd)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr
        (hdθ_mem.integrable (ENNReal.one_le_ofReal.mpr hp.le)))
  obtain ⟨Θ, ⟨hΘ_rep, hΘ_deriv⟩, _⟩ := existsUnique_intervalW1p_of_ac hb hp.le hθ_ac hdθ_mem
  have hΘ_mem : Θ ∈ sobolevG (p := p) hb := by
    rw [mem_sobolevG_iff, hΘ_rep b (right_mem_Icc.mpr hb.le)]
    refine ⟨by simp [θ, elDualExtremalExactFn], ?_⟩
    have hΘ_deriv' := (ae_restrict_iff' measurableSet_Ioo).mp hΘ_deriv
    rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards [hΘ_deriv'] with s hds hs
    rw [hds hs, (hθ_deriv s hs).deriv, hΘ_rep s (Ioo_subset_Icc_self hs)]
    dsimp only [θ, elDualExtremalExactFn]
    rw [abs_mul, abs_neg, abs_of_pos (hηt_01 s ⟨hs.1, hs.2.le⟩).1,
      abs_of_nonneg (Real.exp_nonneg _)]
    nlinarith [(hηt_01 s ⟨hs.1, hs.2.le⟩).2, Real.exp_nonneg (∫ r in s..b, ηt r)]
  let G : ℝ → ℝ := fun s ↦ m s ^ (-p) * ζ s * θ s ^ p
  have hG_cont : ContinuousOn G (Icc 0 b) :=
    (((hm.continuousOn.rpow_const fun s hs ↦
      Or.inl (hm_pos s hs).ne').mono Icc_subset_Ici_self).mul hζ_cont).mul
      (hθ_cont.rpow_const fun _ _ ↦ Or.inr hp_pos.le)
  have hG_deriv : ∀ s ∈ Ioo 0 b,
      HasDerivAt G ((1 / m s ^ p) * (θ s ^ p - (ηt s * θ s) ^ p)) s := by
    intro s hs
    have hms : 0 < m s := hm_pos s hs.1.le
    have hζs : 0 < ζ s := (hζ_01 s ⟨hs.1, hs.2.le⟩).1
    have hθs : 0 < θ s := Real.exp_pos _
    obtain ⟨hζ_d, _, _⟩ := hasDerivAt_elRiccatiInvSolution hq_gt hm hm_pos hs.1
      ((ENNReal.ofReal_lt_ofReal_iff hb).mpr hs.2 |>.trans hb_lt)
    have hmp_d : HasDerivAt (fun r ↦ m r ^ (-p)) (-p * logDeriv m s * m s ^ (-p)) s := by
      convert ((hm.differentiableOn one_ne_zero s hs.1.le).differentiableAt
        (Ici_mem_nhds hs.1)).hasDerivAt.rpow_const (Or.inl hms.ne') using 1
      rw [logDeriv_apply, show -p - 1 = -p + -1 by ring, Real.rpow_add hms, Real.rpow_neg_one]
      field_simp [hms.ne']
    have hθp_d : HasDerivAt (fun r ↦ θ r ^ p) (-p * ηt s * θ s ^ p) s := by
      convert (hθ_deriv s hs).rpow_const (Or.inl hθs.ne') using 1
      rw [Real.rpow_sub_one hθs.ne']; field_simp [hθs.ne']
    have hprod := (hmp_d.mul hζ_d).mul hθp_d
    dsimp only [Pi.mul_apply] at hprod; convert hprod using 1
    have hηt_pow : ηt s ^ p = elRiccatiInvSolution m q s ^ q := by
      change (elRiccatiInvSolution m q s ^ (1 / (p - 1))) ^ p = elRiccatiInvSolution m q s ^ q
      rw [← Real.rpow_mul hζs.le, one_div_mul_eq_div, ← hq_eq]
    have hηt_mul : ηt s * elRiccatiInvSolution m q s = elRiccatiInvSolution m q s ^ q := by
      change elRiccatiInvSolution m q s ^ (1 / (p - 1)) * elRiccatiInvSolution m q s =
        elRiccatiInvSolution m q s ^ q
      nth_rw 2 [← Real.rpow_one (elRiccatiInvSolution m q s)]
      rw [← Real.rpow_add hζs]; congr 1; rw [hq_eq]; field_simp [hp1.ne']; ring
    simp only [ζ, elRiccatiInvField_apply, logDeriv_apply,
      derivWithin_of_mem_nhds (Ici_mem_nhds hs.1), max_eq_left hζs.le, hq_div, hq_inv,
      Real.rpow_neg hms.le, Real.mul_rpow (hηt_01 s ⟨hs.1, hs.2.le⟩).1.le hθs.le, hηt_pow,
      one_div]
    calc (m s ^ p)⁻¹ * (θ s ^ p - elRiccatiInvSolution m q s ^ q * θ s ^ p)
        = (m s ^ p)⁻¹ * θ s ^ p * (1 - elRiccatiInvSolution m q s ^ q) := by ring
      _ = (m s ^ p)⁻¹ * θ s ^ p *
            (-p * (deriv m s / m s) * elRiccatiInvSolution m q s +
              (1 + p * (deriv m s / m s) * elRiccatiInvSolution m q s +
                (p - 1) * elRiccatiInvSolution m q s ^ q) -
              p * (ηt s * elRiccatiInvSolution m q s)) := by rw [hηt_mul]; ring
      _ = (-p * (deriv m s / m s) * (m s ^ p)⁻¹ * elRiccatiInvSolution m q s +
            (m s ^ p)⁻¹ * (1 + p * (deriv m s / m s) * elRiccatiInvSolution m q s +
              (p - 1) * elRiccatiInvSolution m q s ^ q)) * θ s ^ p +
            (m s ^ p)⁻¹ * elRiccatiInvSolution m q s * (-p * ηt s * θ s ^ p) := by ring
  have hint_G : IntervalIntegrable
      (fun s ↦ (1 / m s ^ p) * (θ s ^ p - (ηt s * θ s) ^ p)) volume 0 b := by
    have hcont_g : ContinuousOn
        (fun s ↦ (1 / m s ^ p) * (θ s ^ p - (ηt s * θ s) ^ p)) (Icc 0 b) :=
      ((continuousOn_const.div (hm.continuousOn.rpow_const fun s hs ↦ Or.inl (hm_pos s hs).ne')
        fun s hs ↦ (Real.rpow_pos_of_pos (hm_pos s hs) p).ne').mono Icc_subset_Ici_self).mul
        ((hθ_cont.rpow_const fun _ _ ↦ Or.inr hp_pos.le).sub
          ((hηt_cont.mul hθ_cont).rpow_const fun _ _ ↦ Or.inr hp_pos.le))
    exact (hcont_g.mono (uIcc_of_le hb.le ▸ le_rfl)).intervalIntegrable
  have hibp : ∫ s in Ioo 0 b, (1 / m s ^ p) * (θ s ^ p - (ηt s * θ s) ^ p) =
      m b ^ (-p) * elRiccatiSolution m q b ^ (-1 : ℝ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hG_cont hG_deriv hint_G]
    simp [G, ζ, θ, elDualExtremalExactFn, elRiccatiInvSolution_zero, elRiccatiSolution_apply,
      Real.rpow_neg_one]
  have hbdd : BddAbove (range fun φ : sobolevG (p := p) hb ↦
      ∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb φ.1 s| ^ p - |w1pDeriv φ.1 s| ^ p)) := by
    have hm_inv_cont : ContinuousOn (fun s ↦ 1 / m s ^ p) (Icc 0 b) :=
      (continuousOn_const.div (hm.continuousOn.rpow_const fun s hs ↦ Or.inl (hm_pos s hs).ne')
        fun s hs ↦ (Real.rpow_pos_of_pos (hm_pos s hs) p).ne').mono Icc_subset_Ici_self
    obtain ⟨M_inv, hMinv⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_inv_cont
    let M₁ := max M_inv 1
    have hminv_le : ∀ s ∈ Icc 0 b, 1 / m s ^ p ≤ M₁ := fun s hs ↦
      (Real.norm_of_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg (hm_pos s hs.1).le p)) ▸
        hMinv s hs).trans (le_max_left _ 1)
    refine ⟨b * (M₁ * Real.exp b ^ p), ?_⟩; rintro _ ⟨φ, rfl⟩
    have hrep_p : IntegrableOn (fun s ↦ |w1pRep hb φ.1 s| ^ p) (Ioo 0 b) volume :=
      integrableOn_abs_rpow_w1pRep_Ioo hb hp_pos φ.1
    have hder_p : IntegrableOn (fun s ↦ |w1pDeriv φ.1 s| ^ p) (Ioo 0 b) volume :=
      integrableOn_abs_rpow_w1pDeriv_Ioo hp.le φ.1
    have hint_φ : IntegrableOn (fun s ↦ (1 / m s ^ p) *
        (|w1pRep hb φ.1 s| ^ p - |w1pDeriv φ.1 s| ^ p)) (Ioo 0 b) volume := by
      refine ((hrep_p.add hder_p).const_mul M₁).mono'
        (hm_inv_cont.mono Ioo_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioo |>.mul
          (hrep_p.aestronglyMeasurable.sub hder_p.aestronglyMeasurable)) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg (hm_pos s hs.1.le).le p)),
        Pi.add_apply]
      have habs_sub : abs (|w1pRep hb φ.1 s| ^ p - |w1pDeriv φ.1 s| ^ p) ≤
          |w1pRep hb φ.1 s| ^ p + |w1pDeriv φ.1 s| ^ p :=
        (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)])
      exact mul_le_mul (hminv_le s (Ioo_subset_Icc_self hs)) habs_sub (abs_nonneg _) (by positivity)
    calc ∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb φ.1 s| ^ p - |w1pDeriv φ.1 s| ^ p)
        ≤ ∫ _ in Ioo 0 b, (M₁ * Real.exp b ^ p) := by
          refine integral_mono_ae hint_φ
            ((continuousOn_const.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self) ?_
          filter_upwards [(mem_sobolevG_iff.mp φ.2).2, ae_restrict_mem measurableSet_Ioo]
            with s hder_le hs
          have hrep_nn := w1pRep_nonneg_of_mem_sobolevG φ.2 (Ioo_subset_Icc_self hs)
          have hpow_le : |w1pRep hb φ.1 s| ^ p - |w1pDeriv φ.1 s| ^ p ≤ Real.exp b ^ p := by
            rw [abs_of_nonneg hrep_nn]
            linarith [Real.rpow_le_rpow hrep_nn
              (w1pRep_le_exp_of_mem_sobolevG' φ.2 (Ioo_subset_Icc_self hs)) hp_pos.le,
              Real.rpow_nonneg (abs_nonneg (w1pDeriv φ.1 s)) p]
          exact mul_le_mul (hminv_le s (Ioo_subset_Icc_self hs)) hpow_le
            (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg _)
              (hder_le.trans (le_abs_self _)) hp_pos.le)) (by positivity)
      _ = b * (M₁ * Real.exp b ^ p) := by
          simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hb.le]
  have hΘ_eq : ∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb Θ s| ^ p - |w1pDeriv Θ s| ^ p) =
      ∫ s in Ioo 0 b, (1 / m s ^ p) * (θ s ^ p - (ηt s * θ s) ^ p) := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hΘ_deriv] with s hds hs
    rw [hΘ_rep s (Ioo_subset_Icc_self hs), hds hs, (hθ_deriv s hs).deriv]
    dsimp only [θ, elDualExtremalExactFn]
    rw [abs_of_nonneg (Real.exp_nonneg _), abs_mul, abs_neg,
      abs_of_nonneg (hηt_01 s ⟨hs.1, hs.2.le⟩).1.le, abs_of_nonneg (Real.exp_nonneg _)]
  rw [variationalSup_def, ← hibp, ← hΘ_eq]
  exact le_ciSup hbdd ⟨Θ, hΘ_mem⟩

/-! ### Section 2: Proposition `\ref{prop4.9}` (`\eqref{eq:thintro}`) -/

private lemma conjExponent_two : (2 : ℝ).conjExponent = 2 := by
  rw [Real.conjExponent]; norm_num

/-- Variational semigroup norm bound combining Theorem `\ref{Th1.2p}` (`ReflexiveLp.lean`), the
piecewise cutoffs `Φ` and `Ψ` (`VariationalExtremals.lean`), and the Carathéodory dual optimizer
(`VariationalKernel.lean`): for $\omega = 0$, $\hat{r}_p(0) = 1$, $a, b > 0$, and $t > a + b$,
$$e^t \|S(t)\| \le e^{a + b} \frac{I_{\inf, p}(a, m)^{1/p}}{J_{\sup, p}(b, m)^{1/p}}.$$ -/
theorem realOperator_norm_le_variational {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    (S : StronglyContinuousSemigroup B) {p : ℝ} (hp : 1 < p) (hK : duhamelENorm S 0 p ≠ ⊤)
    (hr : duhamelRadius S 0 p = 1) {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Ici 0))
    (hm_pos : ∀ s ≥ 0, 0 < m s) (hm_bound : ∀ s : ℝ, 0 ≤ s → ‖S.realOperator s‖ ≤ m s)
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (htab : a + b < t) :
    Real.exp t * ‖S.realOperator t‖ ≤
      Real.exp (a + b) *
        ((variationalInf ha p m) ^ (1 / p) / (variationalSup hb p m) ^ (1 / p)) := by
  have ht : 0 < t := by linarith
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq : 1 < p.conjExponent := hpq.symm.lt
  have hq0 : 0 < p.conjExponent := hpq.symm.pos
  let q := p.conjExponent
  have hm_nn_t : ∀ s ∈ Icc 0 t, 0 ≤ m s := fun s hs ↦ (hm_pos s hs.1).le
  have hm_cont_b : ContinuousOn m (Icc 0 b) := hm_cont.mono Icc_subset_Ici_self
  have hm_pos_b : ∀ s ∈ Icc 0 b, 0 < m s := fun s hs ↦ hm_pos s hs.1
  have hJ_pos : 0 < variationalSup hb p m := variationalSup_pos hb hp0 hm_cont_b hm_pos_b
  have hIu_nonneg : ∀ u : sobolevH (p := p) ha,
      0 ≤ ∫ s in Ioo 0 a, m s ^ p * (|w1pDeriv u.1 s| ^ p - |w1pRep ha u.1 s| ^ p) := by
    intro u
    refine integral_nonneg_of_ae ?_
    filter_upwards [(mem_sobolevH_iff.mp u.2).2, ae_restrict_mem measurableSet_Ioo]
      with s ⟨hu0, huder⟩ hs
    have hpow : |w1pRep ha u.1 s| ^ p ≤ |w1pDeriv u.1 s| ^ p := by
      rw [abs_of_nonneg hu0, abs_of_nonneg (hu0.trans huder)]
      exact Real.rpow_le_rpow hu0 huder hp0.le
    exact mul_nonneg (Real.rpow_nonneg (hm_pos s hs.1.le).le p) (sub_nonneg.mpr hpow)
  have hI_nn : 0 ≤ variationalInf ha p m := by
    rw [variationalInf_eq_iInf_sobolevH ha hp.le (hm_cont.mono Icc_subset_Ici_self)
      fun s hs ↦ (hm_pos s hs.1).le]
    exact Real.iInf_nonneg hIu_nonneg
  have hmain_pow :
      (Real.exp (t - (a + b)) * ‖S.realOperator t‖) ^ p * variationalSup hb p m ≤
        variationalInf ha p m := by
    rw [variationalInf_eq_iInf_sobolevH ha hp.le (hm_cont.mono Icc_subset_Ici_self)
      fun s hs ↦ (hm_pos s hs.1).le]
    have : Nonempty (sobolevH (p := p) ha) := (sobolevH_nonempty ha hp.le).coe_sort
    refine le_ciInf fun u ↦ ?_
    set Iu := ∫ s in Ioo 0 a, m s ^ p * (|w1pDeriv u.1 s| ^ p - |w1pRep ha u.1 s| ^ p)
    have hIu_nn : 0 ≤ Iu := hIu_nonneg u
    rw [variationalSup_def, Real.mul_iSup_of_nonneg (by positivity)]
    refine Real.iSup_le (fun θ ↦ ?_) hIu_nn
    set Jθ := ∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb θ.1 s| ^ p - |w1pDeriv θ.1 s| ^ p)
    have hJθ_eq : Jθ = ∫ s in Ioo 0 b, (w1pRep hb θ.1 s ^ p - |w1pDeriv θ.1 s| ^ p) / m s ^ p := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [abs_of_nonneg (w1pRep_nonneg_of_mem_sobolevG θ.2 (Ioo_subset_Icc_self hs)),
        one_div_mul_eq_div]
    rcases le_or_gt Jθ 0 with hJθ_le | hJθ_pos
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hJθ_le).trans hIu_nn
    · obtain ⟨v, hv_mem, hdenom_v, hK_eq⟩ :=
        exists_sobolevH_kernelRatio_eq hb hp hm_cont_b hm_pos_b θ.2 (hJθ_eq ▸ hJθ_pos)
      obtain ⟨Φ, hΦ0, hΦ_rep, hΦ_d1, hΦ_d2, hΦ_d3⟩ :=
        exists_intervalW1p_piecewisePhi ha hb htab hp.le u.2 θ.2
      obtain ⟨Ψ, hΨ0, hΨ_rep, hΨ_d1, hΨ_d2, hΨ_d3⟩ :=
        exists_intervalW1p_piecewisePsi ha hb htab hq.le hv_mem
      have hdenom_eq := piecewisePhi_piecewisePsi_denom_eq ha hb htab hp u.2 θ.2 hv_mem
        hΦ_rep hΦ_d1 hΦ_d2 hΦ_d3 hΨ_rep hΨ_d1
      have hdenom_pos : 0 < ∫ s in Ioo 0 t,
          (CutoffSign.pos.part (duhamelRadius S 0 p ^ p * |w1pRep ht Φ s| ^ p -
            |w1pDeriv Φ s| ^ p) ^ (1 / p)) *
          (CutoffSign.neg.part (duhamelRadius S 0 p ^ p.conjExponent *
            |timeReflect t (w1pRep ht Ψ) s| ^ p.conjExponent -
            |timeReflect t (w1pDeriv Ψ) s| ^ p.conjExponent) ^ (1 / p.conjExponent)) := by
        rw [hr, hdenom_eq]; exact mul_pos (Real.exp_pos t) hdenom_v
      have hsem := reflexive_semigroup_norm_le_w1p_cutoff hrefl S hp hK hm_cont hm_bound ht
        Φ hΦ0 Ψ hΨ0 .pos .neg hdenom_pos
      rw [hr, zero_mul, Real.exp_zero, one_mul,
        piecewisePhi_neg_cutoff_eLpNorm_eq ha hb htab hp (hm_cont.mono Icc_subset_Ici_self)
          hm_nn_t u.2 θ.2 hΦ_rep hΦ_d1 hΦ_d2 hΦ_d3,
        piecewisePsi_neg_cutoff_eLpNorm_eq ha hb htab hq (hm_cont.mono Icc_subset_Ici_self)
          hm_nn_t hv_mem hΨ_rep hΨ_d1 hΨ_d2 hΨ_d3,
        hdenom_eq] at hsem
      have hratio_eq :
          ((Real.exp a * Iu ^ (1 / p)) *
            (Real.exp b *
              (∫ s in Ioo 0 b, max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 * m s ^ q) ^
                (1 / q))) /
            (Real.exp t * kernelRatioDenom hb θ.1 v) =
          Real.exp (a + b - t) * (Iu ^ (1 / p) / Jθ ^ (1 / p)) := by
        have hK_rw := kernelRatio_eq_div_kernelRatioDenom hb m θ.1 v
        rw [hK_eq, ← hJθ_eq] at hK_rw
        calc ((Real.exp a * Iu ^ (1 / p)) *
              (Real.exp b *
                (∫ s in Ioo 0 b, max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 * m s ^ q) ^
                  (1 / q))) /
              (Real.exp t * kernelRatioDenom hb θ.1 v)
            = ((Real.exp a * Real.exp b) / Real.exp t) * Iu ^ (1 / p) *
                ((∫ s in Ioo 0 b, max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 * m s ^ q) ^
                  (1 / q) / kernelRatioDenom hb θ.1 v) := by ring
          _ = Real.exp (a + b - t) * Iu ^ (1 / p) * (1 / Jθ ^ (1 / p)) := by
              rw [← Real.exp_add, ← Real.exp_sub, hK_rw]
          _ = Real.exp (a + b - t) * (Iu ^ (1 / p) / Jθ ^ (1 / p)) := by ring
      change ‖S.realOperator t‖ ≤
        ((Real.exp a * Iu ^ (1 / p)) *
          (Real.exp b *
            (∫ s in Ioo 0 b, max (|w1pDeriv v s| ^ q - |w1pRep hb v s| ^ q) 0 * m s ^ q) ^
              (1 / q))) /
          (Real.exp t * kernelRatioDenom hb θ.1 v) at hsem
      rw [hratio_eq] at hsem
      have hmul_exp :
          Real.exp (t - (a + b)) * ‖S.realOperator t‖ ≤ Iu ^ (1 / p) / Jθ ^ (1 / p) := by
        calc Real.exp (t - (a + b)) * ‖S.realOperator t‖
            ≤ Real.exp (t - (a + b)) * (Real.exp (a + b - t) * (Iu ^ (1 / p) / Jθ ^ (1 / p))) :=
              mul_le_mul_of_nonneg_left hsem (Real.exp_pos _).le
          _ = (Real.exp (t - (a + b)) * Real.exp (a + b - t)) * (Iu ^ (1 / p) / Jθ ^ (1 / p)) := by
              ring
          _ = Iu ^ (1 / p) / Jθ ^ (1 / p) := by
              rw [← Real.exp_add, show t - (a + b) + (a + b - t) = 0 by ring, Real.exp_zero,
                one_mul]
      have hJ_rpow_pos : 0 < Jθ ^ (1 / p) := Real.rpow_pos_of_pos hJθ_pos _
      have hmul_J : (Real.exp (t - (a + b)) * ‖S.realOperator t‖) * Jθ ^ (1 / p) ≤ Iu ^ (1 / p) :=
        (le_div_iff₀ hJ_rpow_pos).mp hmul_exp
      have hpow := Real.rpow_le_rpow (by positivity) hmul_J hp0.le
      rw [Real.mul_rpow (by positivity) hJ_rpow_pos.le,
        ← Real.rpow_mul hJθ_pos.le, ← Real.rpow_mul hIu_nn,
        one_div_mul_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at hpow
      exact hpow
  have h1p_nn : 0 ≤ 1 / p := one_div_nonneg.mpr hp0.le
  have hpow_inv := Real.rpow_le_rpow (by positivity) hmain_pow h1p_nn
  rw [Real.mul_rpow (by positivity) hJ_pos.le, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow_inv
  have hdiv := (le_div_iff₀ (Real.rpow_pos_of_pos hJ_pos _)).mpr hpow_inv
  calc Real.exp t * ‖S.realOperator t‖
      = Real.exp (a + b) * (Real.exp (t - (a + b)) * ‖S.realOperator t‖) := by
        rw [← mul_assoc, ← Real.exp_add, add_sub_cancel]
    _ ≤ Real.exp (a + b) *
          ((variationalInf ha p m) ^ (1 / p) / (variationalSup hb p m) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le

/-- Sharp repaired $(p, q)$ dual-Riccati form of Proposition `\ref{prop4.9}` for general $p > 1$
with conjugate exponent $q = p / (p - 1)$, valid for all $a \in (0, a^*_{\mathrm{EL}}(m, p))$,
$b \in (0, a^*_{\mathrm{EL}}(m, q))$, and $t > a + b$:
$$e^t \|S(t)\| \le e^{a + b} m(a) m(b) \, \psi_{\mathrm{EL}}(m, p; a)^{(p - 1) / p}
  \psi_{\mathrm{EL}}(m, q; b)^{1 / p}.$$ -/
theorem prop4_9_elRiccati_pq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    (S : StronglyContinuousSemigroup B) {p : ℝ} (hp : 1 < p) (hK : duhamelENorm S 0 p ≠ ⊤)
    (hr : duhamelRadius S 0 p = 1) {m : ℝ → ℝ} (hm_cont : ContDiffOn ℝ 1 m (Ici 0))
    (hm_pos : ∀ s ≥ 0, 0 < m s) (hm_bound : ∀ s : ℝ, 0 ≤ s → ‖S.realOperator s‖ ≤ m s)
    {a b t : ℝ} (ha : 0 < a) (ha_lt : ENNReal.ofReal a < elRiccatiCriticalTime m p)
    (hb : 0 < b) (hb_lt : ENNReal.ofReal b < elRiccatiCriticalTime m p.conjExponent)
    (htab : a + b < t) :
    Real.exp t * ‖S.realOperator t‖ ≤
      Real.exp (a + b) * m a * m b *
        elRiccatiSolution m p a ^ ((p - 1) / p) *
        elRiccatiSolution m p.conjExponent b ^ (1 / p) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq : 1 < p.conjExponent := hpq.symm.lt
  let q := p.conjExponent
  have hvar := realOperator_norm_le_variational hrefl S hp hK hr hm_cont.continuousOn hm_pos
    hm_bound ha hb htab
  have hI_le := variationalInf_le_elRiccati hp hm_cont hm_pos ha ha_lt
  have hJ_ge := le_variationalSup_elRiccati_conj hp hm_cont hm_pos hb hb_lt
  have hI_nn : 0 ≤ variationalInf ha p m := by
    rw [variationalInf_eq_iInf_sobolevH ha hp.le (hm_cont.continuousOn.mono Icc_subset_Ici_self)
      fun s hs ↦ (hm_pos s hs.1).le]
    refine Real.iInf_nonneg fun u ↦ integral_nonneg_of_ae ?_
    filter_upwards [(mem_sobolevH_iff.mp u.2).2, ae_restrict_mem measurableSet_Ioo]
      with s ⟨hu0, huder⟩ hs
    have hpow : |w1pRep ha u.1 s| ^ p ≤ |w1pDeriv u.1 s| ^ p := by
      rw [abs_of_nonneg hu0, abs_of_nonneg (hu0.trans huder)]
      exact Real.rpow_le_rpow hu0 huder hp0.le
    exact mul_nonneg (Real.rpow_nonneg (hm_pos s hs.1.le).le p) (sub_nonneg.mpr hpow)
  have hma_pos : 0 < m a := hm_pos a ha.le
  have hmb_pos : 0 < m b := hm_pos b hb.le
  have hψa_pos : 0 < elRiccatiSolution m p a :=
    zero_lt_one.trans (elRiccatiSolution_gt_one hp hm_cont hm_pos ha ha_lt)
  have hψb_pos : 0 < elRiccatiSolution m q b :=
    zero_lt_one.trans (elRiccatiSolution_gt_one hq hm_cont hm_pos hb hb_lt)
  have h1p_nn : 0 ≤ 1 / p := one_div_nonneg.mpr hp0.le
  have hI_rpow :
      variationalInf ha p m ^ (1 / p) ≤ m a * elRiccatiSolution m p a ^ ((p - 1) / p) := by
    have h1 := Real.rpow_le_rpow hI_nn hI_le h1p_nn
    rw [Real.mul_rpow (Real.rpow_nonneg hma_pos.le p) (Real.rpow_nonneg hψa_pos.le _),
      ← Real.rpow_mul hma_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul hψa_pos.le, mul_one_div] at h1
    exact h1
  have hJ_rpow : (m b * elRiccatiSolution m q b ^ (1 / p))⁻¹ ≤ variationalSup hb p m ^ (1 / p) := by
    have hlow_pos : 0 < m b ^ (-p) * elRiccatiSolution m q b ^ (-1 : ℝ) := by positivity
    have h1 := Real.rpow_le_rpow hlow_pos.le hJ_ge h1p_nn
    rw [Real.mul_rpow (Real.rpow_nonneg hmb_pos.le _) (Real.rpow_nonneg hψb_pos.le _),
      ← Real.rpow_mul hmb_pos.le, ← Real.rpow_mul hψb_pos.le,
      show (-p) * (1 / p) = -1 by field_simp [hp0.ne'],
      show (-1 : ℝ) * (1 / p) = -(1 / p) by ring,
      Real.rpow_neg_one, Real.rpow_neg hψb_pos.le, ← mul_inv] at h1
    exact h1
  have hinv_le : 1 / variationalSup hb p m ^ (1 / p) ≤ m b * elRiccatiSolution m q b ^ (1 / p) := by
    rw [one_div]; exact inv_le_of_inv_le₀ (by positivity) hJ_rpow
  have hinv_nn : 0 ≤ 1 / variationalSup hb p m ^ (1 / p) :=
    one_div_nonneg.mpr (Real.rpow_nonneg
      (variationalSup_pos hb hp0 (hm_cont.continuousOn.mono Icc_subset_Ici_self)
        fun s hs ↦ hm_pos s hs.1).le _)
  rw [div_eq_mul_one_div] at hvar
  calc Real.exp t * ‖S.realOperator t‖
      ≤ Real.exp (a + b) * ((variationalInf ha p m) ^ (1 / p) *
          (1 / (variationalSup hb p m) ^ (1 / p))) := hvar
    _ ≤ Real.exp (a + b) * ((m a * elRiccatiSolution m p a ^ ((p - 1) / p)) *
          (m b * elRiccatiSolution m q b ^ (1 / p))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hI_rpow hinv_le hinv_nn (by positivity)) (Real.exp_pos _).le
    _ = Real.exp (a + b) * m a * m b * elRiccatiSolution m p a ^ ((p - 1) / p) *
          elRiccatiSolution m q b ^ (1 / p) := by ring

/-- Exact Proposition `\ref{prop4.9}` in the $p = 2$ case (`\eqref{eq:thintro}`, interior): for
$\omega = 0$, $\hat{r}_2(0) = 1$, $a, b \in (0, a^*(m, 2))$, and $t > a + b$,
$$e^t \|S(t)\| \le e^{a + b} m(a) m(b) \psi_2(a)^{1 / 2} \psi_2(b)^{1 / 2}.$$ -/
theorem prop4_9_two {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    (S : StronglyContinuousSemigroup B) (hK : duhamelENorm S 0 2 ≠ ⊤)
    (hr : duhamelRadius S 0 2 = 1) {m : ℝ → ℝ} (hm_cont : ContDiffOn ℝ 1 m (Ici 0))
    (hm_pos : ∀ s ≥ 0, 0 < m s) (hm_bound : ∀ s : ℝ, 0 ≤ s → ‖S.realOperator s‖ ≤ m s)
    {a b t : ℝ} (ha : 0 < a) (ha_lt : ENNReal.ofReal a < riccatiCriticalTime m 2)
    (hb : 0 < b) (hb_lt : ENNReal.ofReal b < riccatiCriticalTime m 2) (htab : a + b < t) :
    Real.exp t * ‖S.realOperator t‖ ≤
      Real.exp (a + b) * m a * m b *
        riccatiSolution m 2 a ^ (1 / 2 : ℝ) * riccatiSolution m 2 b ^ (1 / 2 : ℝ) := by
  have h := prop4_9_elRiccati_pq hrefl S (by norm_num : (1 : ℝ) < 2) hK hr hm_cont hm_pos hm_bound
    ha (by rwa [elRiccatiCriticalTime_two]) hb
    (by rwa [conjExponent_two, elRiccatiCriticalTime_two]) htab
  rw [conjExponent_two, elRiccatiSolution_two, elRiccatiSolution_two,
    show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num] at h
  exact h

/-- Boundary case `\eqref{eq:thintro}` of Proposition `\ref{prop4.9}` at
$a = b = a^*(m, 2) < \infty$:
$$e^t \|S(t)\| \le e^{2 a^*} m(a^*)^2, \qquad t > 2 a^*.$$ -/
theorem prop4_9_two_critical {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    (S : StronglyContinuousSemigroup B) (hK : duhamelENorm S 0 2 ≠ ⊤)
    (hr : duhamelRadius S 0 2 = 1) {m : ℝ → ℝ} (hm_cont : ContDiffOn ℝ 1 m (Ici 0))
    (hm_pos : ∀ s ≥ 0, 0 < m s) (hm_bound : ∀ s : ℝ, 0 ≤ s → ‖S.realOperator s‖ ≤ m s)
    (hcrit : riccatiCriticalTime m 2 < ⊤)
    {t : ℝ} (ht : 2 * (riccatiCriticalTime m 2).toReal < t) :
    Real.exp t * ‖S.realOperator t‖ ≤
      Real.exp (2 * (riccatiCriticalTime m 2).toReal) *
        m (riccatiCriticalTime m 2).toReal ^ 2 := by
  set aStar := (riccatiCriticalTime m 2).toReal
  have haStar_pos : 0 < aStar := ENNReal.toReal_pos
    (riccatiCriticalTime_pos (by norm_num : (1 : ℝ) < 2) hm_cont hm_pos).ne' hcrit.ne
  have hm_ca : ContinuousAt m aStar :=
    (hm_cont.continuousOn.continuousWithinAt (mem_Ici.mpr haStar_pos.le)).continuousAt
      (Ici_mem_nhds haStar_pos)
  have hlim_ψ :=
    tendsto_riccatiSolution_criticalTime (by norm_num : (1 : ℝ) < 2) hm_cont hm_pos hcrit
  have hlim_factor : Tendsto (fun s ↦ Real.exp s * m s * riccatiSolution m 2 s ^ (1 / 2 : ℝ))
      (𝓝[<] aStar) (𝓝 (Real.exp aStar * m aStar * (1 : ℝ) ^ (1 / 2 : ℝ))) :=
    ((Real.continuous_exp.tendsto aStar).mono_left nhdsWithin_le_nhds |>.mul
      (hm_ca.tendsto.mono_left nhdsWithin_le_nhds)).mul
      (hlim_ψ.rpow_const (Or.inl one_ne_zero))
  simp only [Real.one_rpow, mul_one] at hlim_factor
  have hstep1 : ∀ {b : ℝ}, 0 < b → ENNReal.ofReal b < riccatiCriticalTime m 2 → b + aStar < t →
      Real.exp t * ‖S.realOperator t‖ ≤
        Real.exp aStar * m aStar * (Real.exp b * m b * riccatiSolution m 2 b ^ (1 / 2 : ℝ)) := by
    intro b hb hb_lt hbat
    have hev : ∀ᶠ a in 𝓝[<] aStar, Real.exp t * ‖S.realOperator t‖ ≤
        (Real.exp a * m a * riccatiSolution m 2 a ^ (1 / 2 : ℝ)) *
          (Real.exp b * m b * riccatiSolution m 2 b ^ (1 / 2 : ℝ)) := by
      filter_upwards [Ioo_mem_nhdsLT (half_lt_self haStar_pos)] with a ha1
      have ha_pos : 0 < a := by linarith [ha1.1]
      have ha_lt : ENNReal.ofReal a < riccatiCriticalTime m 2 := by
        rw [← ENNReal.ofReal_toReal hcrit.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff haStar_pos).mpr ha1.2
      have h := prop4_9_two hrefl S hK hr hm_cont hm_pos hm_bound ha_pos ha_lt hb hb_lt
        (by linarith [ha1.2, hbat] : a + b < t)
      calc Real.exp t * ‖S.realOperator t‖
          ≤ Real.exp (a + b) * m a * m b *
              riccatiSolution m 2 a ^ (1 / 2 : ℝ) * riccatiSolution m 2 b ^ (1 / 2 : ℝ) := h
        _ = (Real.exp a * m a * riccatiSolution m 2 a ^ (1 / 2 : ℝ)) *
              (Real.exp b * m b * riccatiSolution m 2 b ^ (1 / 2 : ℝ)) := by
            rw [Real.exp_add]; ring
    exact ge_of_tendsto (hlim_factor.mul_const _) hev
  have hev2 : ∀ᶠ b in 𝓝[<] aStar, Real.exp t * ‖S.realOperator t‖ ≤
      Real.exp aStar * m aStar * (Real.exp b * m b * riccatiSolution m 2 b ^ (1 / 2 : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsLT (half_lt_self haStar_pos)] with b hb1
    have hb_pos : 0 < b := by linarith [hb1.1]
    have hb_lt : ENNReal.ofReal b < riccatiCriticalTime m 2 := by
      rw [← ENNReal.ofReal_toReal hcrit.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff haStar_pos).mpr hb1.2
    exact hstep1 hb_pos hb_lt (by linarith [hb1.2, ht])
  calc Real.exp t * ‖S.realOperator t‖
      ≤ Real.exp aStar * m aStar * (Real.exp aStar * m aStar) :=
        ge_of_tendsto (hlim_factor.const_mul _) hev2
    _ = Real.exp (2 * aStar) * m aStar ^ 2 := by
        rw [show 2 * aStar = aStar + aStar by ring, Real.exp_add]; ring

/-- Non-vacuity of the standing hypotheses of Proposition `\ref{prop4.9}` for every $p > 1$: on
the 2-dimensional complex Hilbert space $\mathbb{C}^2$, the rescaled Jordan-shift semigroup
$S(t) = J(\hat{r}_p(0)^{-1} t)$ with constant weight $m(s) \equiv 1$ satisfies reflexivity,
complex linearity, $\hat{r}_p(0) = 1$, $m \in C^1([0, \infty))$, $m > 0$,
and $\|S(t)\| \le m(t)$. -/
theorem prop4_9_nonvacuous_witness {p : ℝ} (hp : 1 < p) :
    let S := timeScale jordanShiftSemigroup (duhamelNorm jordanShiftSemigroup 0 p)
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ (EuclideanSpace ℂ (Fin 2))) ∧
      S.IsComplexLinear ∧
      duhamelENorm S 0 p ≠ ⊤ ∧
      duhamelRadius S 0 p = 1 ∧
      ContDiffOn ℝ 1 (fun _ : ℝ ↦ (1 : ℝ)) (Ici 0) ∧
      (∀ s ≥ 0, (0 : ℝ) < 1) ∧
      (∀ s ≥ 0, ‖S.realOperator s‖ ≤ 1) := by
  intro S
  have hp0 : 0 < p := zero_lt_one.trans hp
  set c := duhamelNorm jordanShiftSemigroup 0 p
  have hc_pos : 0 < c := duhamelNorm_jordanShiftSemigroup_pos hp
  have hK_lt : duhamelENorm jordanShiftSemigroup 0 p < ⊤ :=
    (duhamelENorm_jordanShiftSemigroup_le hp).trans_lt ENNReal.ofReal_lt_top
  refine ⟨TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional, ?_, ?_, ?_,
    contDiffOn_const, fun _ _ ↦ zero_lt_one, ?_⟩
  · rw [show S = timeScale jordanShiftSemigroup c from rfl,
      (timeScale jordanShiftSemigroup c).isComplexLinear_iff]
    intro t z x
    have h_op : ∀ y,
        (timeScale jordanShiftSemigroup c) t y =
          (timeScale jordanShiftSemigroup c).realOperator t y := fun _ ↦ by
      rw [StronglyContinuousSemigroup.realOperator_def, Real.toNNReal_coe]
    rw [h_op, h_op, timeScale_realOperator_apply jordanShiftSemigroup hc_pos.le (t : ℝ),
      timeScale_realOperator_apply jordanShiftSemigroup hc_pos.le (t : ℝ),
      StronglyContinuousSemigroup.realOperator_def]
    exact jordanShiftSemigroup.isComplexLinear_iff.mp jordanShiftSemigroup_isComplexLinear
      (c * (t : ℝ)).toNNReal z x
  · have h1 := duhamelENorm_timeScale jordanShiftSemigroup hc_pos 0 hp0
    rw [mul_zero] at h1
    rw [show S = timeScale jordanShiftSemigroup c from rfl, h1]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_lt.ne
  · have h1 := duhamelRadius_timeScale jordanShiftSemigroup hc_pos 0 hp0
    rw [mul_zero] at h1
    rw [show S = timeScale jordanShiftSemigroup c from rfl, h1,
      duhamelRadius_eq_one_div_duhamelNorm, mul_one_div_cancel hc_pos.ne']
  · intro s hs
    rw [show S = timeScale jordanShiftSemigroup c from rfl,
      timeScale_realOperator jordanShiftSemigroup hc_pos.le s]
    exact norm_jordanShiftSemigroup_le_one _ (mul_nonneg hc_pos.le hs)

/-! ### Section 3: Theorem `\ref{prop4.9bis}` (`\eqref{eq:thintrobis}`) -/

/-- Shifted and time-rescaled weight $m(s) = e^{-\hat{\omega}(s / \hat{r})} \hat{m}(s / \hat{r})$
reducing general $(\hat{\omega}, \hat{r})$ to $(\omega, r) = (0, 1)$. -/
def rescaledWeight (mHat : ℝ → ℝ) (ω r s : ℝ) : ℝ :=
  Real.exp (-(ω * (s / r))) * mHat (s / r)

/-- Equational unfolding of `rescaledWeight`. -/
theorem rescaledWeight_def (mHat : ℝ → ℝ) (ω r : ℝ) :
    rescaledWeight mHat ω r = fun s ↦ Real.exp (-(ω * (s / r))) * mHat (s / r) := by
  ext s; rw [rescaledWeight]

/-- Pointwise evaluation of `rescaledWeight`. -/
@[simp, grind =]
theorem rescaledWeight_apply (mHat : ℝ → ℝ) (ω r s : ℝ) :
    rescaledWeight mHat ω r s = Real.exp (-(ω * (s / r))) * mHat (s / r) := by
  rw [rescaledWeight]

/-- Rescaled Riccati critical radius $\hat{a}^*(\hat{m}, \hat{\omega}, \hat{r}, p) =
\hat{r}^{-1} a^*(e^{-\hat{\omega}(\cdot / \hat{r})} \hat{m}(\cdot / \hat{r}), p)$ for
$\hat{r} > 0$. -/
def rescaledRiccatiCriticalTime (mHat : ℝ → ℝ) (ω r p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal r⁻¹ * riccatiCriticalTime (rescaledWeight mHat ω r) p

/-- Equational unfolding of `rescaledRiccatiCriticalTime`. -/
theorem rescaledRiccatiCriticalTime_def (mHat : ℝ → ℝ) (ω r p : ℝ) :
    rescaledRiccatiCriticalTime mHat ω r p =
      ENNReal.ofReal r⁻¹ * riccatiCriticalTime (rescaledWeight mHat ω r) p := by
  rw [rescaledRiccatiCriticalTime]

/-- Rescaled Riccati solution $\hat{\psi}_p(\hat{s}; \hat{m}, \hat{\omega}, \hat{r}) =
\psi_p(\hat{r} \hat{s}; e^{-\hat{\omega}(\cdot / \hat{r})} \hat{m}(\cdot / \hat{r}))$. -/
def rescaledRiccatiSolution (mHat : ℝ → ℝ) (ω r p s : ℝ) : ℝ :=
  riccatiSolution (rescaledWeight mHat ω r) p (r * s)

/-- Equational unfolding of `rescaledRiccatiSolution`. -/
theorem rescaledRiccatiSolution_def (mHat : ℝ → ℝ) (ω r p : ℝ) :
    rescaledRiccatiSolution mHat ω r p =
      fun s ↦ riccatiSolution (rescaledWeight mHat ω r) p (r * s) := by
  ext s; rw [rescaledRiccatiSolution]

/-- Pointwise evaluation of `rescaledRiccatiSolution`. -/
@[simp, grind =]
theorem rescaledRiccatiSolution_apply (mHat : ℝ → ℝ) (ω r p s : ℝ) :
    rescaledRiccatiSolution mHat ω r p s =
      riccatiSolution (rescaledWeight mHat ω r) p (r * s) := by
  rw [rescaledRiccatiSolution]

/-- Rescaled dual-Riccati critical radius $\hat{a}^*_{\mathrm{EL}}(\hat{m}, \hat{\omega},
\hat{r}, p) = \hat{r}^{-1} a^*_{\mathrm{EL}}(e^{-\hat{\omega}(\cdot / \hat{r})}
\hat{m}(\cdot / \hat{r}), p)$. -/
def rescaledElRiccatiCriticalTime (mHat : ℝ → ℝ) (ω r p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal r⁻¹ * elRiccatiCriticalTime (rescaledWeight mHat ω r) p

/-- Equational unfolding of `rescaledElRiccatiCriticalTime`. -/
theorem rescaledElRiccatiCriticalTime_def (mHat : ℝ → ℝ) (ω r p : ℝ) :
    rescaledElRiccatiCriticalTime mHat ω r p =
      ENNReal.ofReal r⁻¹ * elRiccatiCriticalTime (rescaledWeight mHat ω r) p := by
  rw [rescaledElRiccatiCriticalTime]

/-- Rescaled dual-Riccati solution $\hat{\psi}_{\mathrm{EL}}(\hat{s}; \hat{m}, \hat{\omega},
\hat{r}, p) = \psi_{\mathrm{EL}}(\hat{r} \hat{s}; e^{-\hat{\omega}(\cdot / \hat{r})}
\hat{m}(\cdot / \hat{r}), p)$. -/
def rescaledElRiccatiSolution (mHat : ℝ → ℝ) (ω r p s : ℝ) : ℝ :=
  elRiccatiSolution (rescaledWeight mHat ω r) p (r * s)

/-- Equational unfolding of `rescaledElRiccatiSolution`. -/
theorem rescaledElRiccatiSolution_def (mHat : ℝ → ℝ) (ω r p : ℝ) :
    rescaledElRiccatiSolution mHat ω r p =
      fun s ↦ elRiccatiSolution (rescaledWeight mHat ω r) p (r * s) := by
  ext s; rw [rescaledElRiccatiSolution]

/-- Pointwise evaluation of `rescaledElRiccatiSolution`. -/
@[simp, grind =]
theorem rescaledElRiccatiSolution_apply (mHat : ℝ → ℝ) (ω r p s : ℝ) :
    rescaledElRiccatiSolution mHat ω r p s =
      elRiccatiSolution (rescaledWeight mHat ω r) p (r * s) := by
  rw [rescaledElRiccatiSolution]

/-- At $p = 2$, `rescaledElRiccatiCriticalTime` coincides with `rescaledRiccatiCriticalTime`. -/
theorem rescaledElRiccatiCriticalTime_two (mHat : ℝ → ℝ) (ω r : ℝ) :
    rescaledElRiccatiCriticalTime mHat ω r 2 = rescaledRiccatiCriticalTime mHat ω r 2 := by
  rw [rescaledElRiccatiCriticalTime_def, rescaledRiccatiCriticalTime_def,
    elRiccatiCriticalTime_two]

/-- At $p = 2$, `rescaledElRiccatiSolution` coincides with `rescaledRiccatiSolution`. -/
theorem rescaledElRiccatiSolution_two (mHat : ℝ → ℝ) (ω r s : ℝ) :
    rescaledElRiccatiSolution mHat ω r 2 s = rescaledRiccatiSolution mHat ω r 2 s := by
  rw [rescaledElRiccatiSolution_apply, rescaledRiccatiSolution_apply, elRiccatiSolution_two]

private lemma contDiffOn_rescaledWeight {mHat : ℝ → ℝ} (hm : ContDiffOn ℝ 1 mHat (Ici 0))
    (ω : ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiffOn ℝ 1 (rescaledWeight mHat ω r) (Ici 0) := by
  have hexp : ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (-(ω * (s / r)))) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.div_const r)).neg
  have hdiv : ContDiffOn ℝ 1 (fun s : ℝ ↦ s / r) (Ici 0) := (contDiff_id.div_const r).contDiffOn
  exact hexp.contDiffOn.mul (hm.comp hdiv fun s hs ↦ div_nonneg hs hr.le)

private lemma rescaledWeight_pos {mHat : ℝ → ℝ} (hm_pos : ∀ s ≥ 0, 0 < mHat s)
    (ω : ℝ) {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) :
    0 < rescaledWeight mHat ω r s :=
  mul_pos (Real.exp_pos _) (hm_pos (s / r) (div_nonneg hs hr.le))

/-- Sharp repaired $(p, q)$ dual-Riccati form of Theorem `\ref{prop4.9bis}` for general $p > 1$,
$\hat{\omega} \in \mathbb{R}$, and $\hat{r} := \hat{r}_p(\hat{\omega}) \in (0, \infty)$:
for $\hat{a} \in (0, \hat{a}^*_{\mathrm{EL}}(\hat{m}, \hat{\omega}, \hat{r}, p))$,
$\hat{b} \in (0, \hat{a}^*_{\mathrm{EL}}(\hat{m}, \hat{\omega}, \hat{r}, q))$, and
$\hat{t} > \hat{a} + \hat{b}$,
$$\|\hat{S}(\hat{t})\| \le e^{(\hat{\omega} - \hat{r})(\hat{t} - (\hat{a} + \hat{b}))}
  \hat{m}(\hat{a}) \hat{m}(\hat{b}) \,
  \hat{\psi}_{\mathrm{EL}}(\hat{a}; \hat{m}, \hat{\omega}, \hat{r}, p)^{(p - 1) / p}
  \hat{\psi}_{\mathrm{EL}}(\hat{b}; \hat{m}, \hat{\omega}, \hat{r}, q)^{1 / p}.$$ -/
theorem prop4_9bis_elRiccati_pq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    (S : StronglyContinuousSemigroup B) {ω p : ℝ} (hp : 1 < p)
    (hK_pos : 0 < duhamelENorm S ω p) (hK_lt : duhamelENorm S ω p < ⊤)
    {mHat : ℝ → ℝ} (hm_cont : ContDiffOn ℝ 1 mHat (Ici 0))
    (hm_pos : ∀ s ≥ 0, 0 < mHat s) (hm_bound : ∀ s : ℝ, 0 ≤ s → ‖S.realOperator s‖ ≤ mHat s)
    {aHat bHat tHat : ℝ} (ha : 0 < aHat)
    (ha_lt : ENNReal.ofReal aHat <
      rescaledElRiccatiCriticalTime mHat ω (duhamelRadius S ω p) p)
    (hb : 0 < bHat)
    (hb_lt : ENNReal.ofReal bHat <
      rescaledElRiccatiCriticalTime mHat ω (duhamelRadius S ω p) p.conjExponent)
    (htab : aHat + bHat < tHat) :
    ‖S.realOperator tHat‖ ≤
      Real.exp ((ω - duhamelRadius S ω p) * (tHat - (aHat + bHat))) *
        mHat aHat * mHat bHat *
        rescaledElRiccatiSolution mHat ω (duhamelRadius S ω p) p aHat ^ ((p - 1) / p) *
        rescaledElRiccatiSolution mHat ω (duhamelRadius S ω p) p.conjExponent bHat ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set r := duhamelRadius S ω p
  have hr_pos : 0 < r := by
    dsimp only [r]; rw [duhamelRadius_def]
    exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hK_lt.ne) (ENNReal.inv_ne_top.mpr hK_pos.ne')
  let S_sc := timeScale (S.expShift ω) r⁻¹
  have hK_sc : duhamelENorm S_sc 0 p ≠ ⊤ := by
    have h1 := duhamelENorm_timeScale (S.expShift ω) (inv_pos.mpr hr_pos) 0 hp0
    rw [mul_zero] at h1
    dsimp only [S_sc]
    rw [h1, duhamelENorm_expShift S ω hp0, inv_inv]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_lt.ne
  have hr_sc : duhamelRadius S_sc 0 p = 1 := by
    have h1 := duhamelRadius_timeScale (S.expShift ω) (inv_pos.mpr hr_pos) 0 hp0
    rw [mul_zero] at h1
    dsimp only [S_sc]
    rw [h1, duhamelRadius_expShift S ω hp0, inv_mul_cancel₀ hr_pos.ne']
  have hm_sc_bound : ∀ s : ℝ, 0 ≤ s → ‖S_sc.realOperator s‖ ≤ rescaledWeight mHat ω r s := by
    intro s hs
    dsimp only [S_sc]
    rw [timeScale_realOperator _ (inv_nonneg.mpr hr_pos.le),
      S.expShift_realOperator_of_nonneg ω (r⁻¹ * s) (mul_nonneg (inv_nonneg.mpr hr_pos.le) hs),
      norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), rescaledWeight_apply, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_left (hm_bound (s / r) (div_nonneg hs hr_pos.le)) (Real.exp_nonneg _)
  have ha_sc_lt : ENNReal.ofReal (r * aHat) <
      elRiccatiCriticalTime (rescaledWeight mHat ω r) p := by
    have h1 :=
      ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top ha_lt
    rwa [← ENNReal.ofReal_mul hr_pos.le, rescaledElRiccatiCriticalTime_def, ← mul_assoc,
      ← ENNReal.ofReal_mul hr_pos.le, mul_inv_cancel₀ hr_pos.ne', ENNReal.ofReal_one,
      one_mul] at h1
  have hb_sc_lt : ENNReal.ofReal (r * bHat) <
      elRiccatiCriticalTime (rescaledWeight mHat ω r) p.conjExponent := by
    have h1 :=
      ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top hb_lt
    rwa [← ENNReal.ofReal_mul hr_pos.le, rescaledElRiccatiCriticalTime_def, ← mul_assoc,
      ← ENNReal.ofReal_mul hr_pos.le, mul_inv_cancel₀ hr_pos.ne', ENNReal.ofReal_one,
      one_mul] at h1
  have hmain := prop4_9_elRiccati_pq hrefl S_sc hp hK_sc hr_sc
    (contDiffOn_rescaledWeight hm_cont ω hr_pos) (fun s hs ↦ rescaledWeight_pos hm_pos ω hr_pos hs)
    hm_sc_bound (mul_pos hr_pos ha) ha_sc_lt (mul_pos hr_pos hb) hb_sc_lt
    (by nlinarith : r * aHat + r * bHat < r * tHat)
  have hS_eval : ‖S_sc.realOperator (r * tHat)‖ =
      Real.exp (-(ω * tHat)) * ‖S.realOperator tHat‖ := by
    have ht_nn : 0 ≤ tHat := by linarith
    dsimp only [S_sc]
    rw [timeScale_realOperator _ (inv_nonneg.mpr hr_pos.le), inv_mul_cancel_left₀ hr_pos.ne',
      S.expShift_realOperator_of_nonneg ω tHat ht_nn, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [hS_eval, rescaledWeight_apply, rescaledWeight_apply,
    mul_div_cancel_left₀ aHat hr_pos.ne', mul_div_cancel_left₀ bHat hr_pos.ne',
    ← rescaledElRiccatiSolution_apply, ← rescaledElRiccatiSolution_apply] at hmain
  have hexp_pos : 0 < Real.exp ((r - ω) * tHat) := Real.exp_pos _
  refine (mul_le_mul_iff_of_pos_left hexp_pos).mp ?_
  calc Real.exp ((r - ω) * tHat) * ‖S.realOperator tHat‖
      = Real.exp (r * tHat) * (Real.exp (-(ω * tHat)) * ‖S.realOperator tHat‖) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (r * aHat + r * bHat) *
          (Real.exp (-(ω * aHat)) * mHat aHat) *
          (Real.exp (-(ω * bHat)) * mHat bHat) *
          rescaledElRiccatiSolution mHat ω r p aHat ^ ((p - 1) / p) *
          rescaledElRiccatiSolution mHat ω r p.conjExponent bHat ^ (1 / p) := hmain
    _ = Real.exp ((r - ω) * tHat) *
          (Real.exp ((ω - r) * (tHat - (aHat + bHat))) *
            mHat aHat * mHat bHat *
            rescaledElRiccatiSolution mHat ω r p aHat ^ ((p - 1) / p) *
            rescaledElRiccatiSolution mHat ω r p.conjExponent bHat ^ (1 / p)) := by
        have hexp_eq : Real.exp (r * aHat + r * bHat) * Real.exp (-(ω * aHat)) *
            Real.exp (-(ω * bHat)) =
            Real.exp ((r - ω) * tHat) * Real.exp ((ω - r) * (tHat - (aHat + bHat))) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Real.exp (r * aHat + r * bHat) *
              (Real.exp (-(ω * aHat)) * mHat aHat) *
              (Real.exp (-(ω * bHat)) * mHat bHat) *
              rescaledElRiccatiSolution mHat ω r p aHat ^ ((p - 1) / p) *
              rescaledElRiccatiSolution mHat ω r p.conjExponent bHat ^ (1 / p)
            = (Real.exp (r * aHat + r * bHat) * Real.exp (-(ω * aHat)) * Real.exp (-(ω * bHat))) *
                mHat aHat * mHat bHat *
                rescaledElRiccatiSolution mHat ω r p aHat ^ ((p - 1) / p) *
                rescaledElRiccatiSolution mHat ω r p.conjExponent bHat ^ (1 / p) := by ring
          _ = (Real.exp ((r - ω) * tHat) * Real.exp ((ω - r) * (tHat - (aHat + bHat)))) *
                mHat aHat * mHat bHat *
                rescaledElRiccatiSolution mHat ω r p aHat ^ ((p - 1) / p) *
                rescaledElRiccatiSolution mHat ω r p.conjExponent bHat ^ (1 / p) := by
              rw [hexp_eq]
          _ = Real.exp ((r - ω) * tHat) *
                (Real.exp ((ω - r) * (tHat - (aHat + bHat))) *
                  mHat aHat * mHat bHat *
                  rescaledElRiccatiSolution mHat ω r p aHat ^ ((p - 1) / p) *
                  rescaledElRiccatiSolution mHat ω r p.conjExponent bHat ^ (1 / p)) := by ring

/-- Exact Theorem `\ref{prop4.9bis}` in the $p = 2$ case (interior): for $\hat{a}, \hat{b} \in
(0, \hat{a}^*(\hat{m}, \hat{\omega}, \hat{r}, 2))$ and $\hat{t} > \hat{a} + \hat{b}$,
$$\|\hat{S}(\hat{t})\| \le e^{(\hat{\omega} - \hat{r})(\hat{t} - (\hat{a} + \hat{b}))}
  \hat{m}(\hat{a}) \hat{m}(\hat{b}) \,
  \hat{\psi}_2(\hat{a}; \hat{m}, \hat{\omega}, \hat{r})^{1 / 2}
  \hat{\psi}_2(\hat{b}; \hat{m}, \hat{\omega}, \hat{r})^{1 / 2}.$$ -/
theorem prop4_9bis_two {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    (S : StronglyContinuousSemigroup B) {ω : ℝ}
    (hK_pos : 0 < duhamelENorm S ω 2) (hK_lt : duhamelENorm S ω 2 < ⊤)
    {mHat : ℝ → ℝ} (hm_cont : ContDiffOn ℝ 1 mHat (Ici 0))
    (hm_pos : ∀ s ≥ 0, 0 < mHat s) (hm_bound : ∀ s : ℝ, 0 ≤ s → ‖S.realOperator s‖ ≤ mHat s)
    {aHat bHat tHat : ℝ} (ha : 0 < aHat)
    (ha_lt : ENNReal.ofReal aHat <
      rescaledRiccatiCriticalTime mHat ω (duhamelRadius S ω 2) 2)
    (hb : 0 < bHat)
    (hb_lt : ENNReal.ofReal bHat <
      rescaledRiccatiCriticalTime mHat ω (duhamelRadius S ω 2) 2)
    (htab : aHat + bHat < tHat) :
    ‖S.realOperator tHat‖ ≤
      Real.exp ((ω - duhamelRadius S ω 2) * (tHat - (aHat + bHat))) *
        mHat aHat * mHat bHat *
        rescaledRiccatiSolution mHat ω (duhamelRadius S ω 2) 2 aHat ^ (1 / 2 : ℝ) *
        rescaledRiccatiSolution mHat ω (duhamelRadius S ω 2) 2 bHat ^ (1 / 2 : ℝ) := by
  have h := prop4_9bis_elRiccati_pq hrefl S (by norm_num : (1 : ℝ) < 2) hK_pos hK_lt hm_cont
    hm_pos hm_bound ha (by rwa [rescaledElRiccatiCriticalTime_two]) hb
    (by rwa [conjExponent_two, rescaledElRiccatiCriticalTime_two]) htab
  rw [conjExponent_two, rescaledElRiccatiSolution_two, rescaledElRiccatiSolution_two,
    show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num] at h
  exact h

/-- Boundary case `\eqref{eq:thintrobis}` of Theorem `\ref{prop4.9bis}` at $p = 2$ and
$\hat{a} = \hat{b} = \hat{a}^*(\hat{m}, \hat{\omega}, \hat{r}, 2) < \infty$:
$$\|\hat{S}(\hat{t})\| \le e^{(\hat{\omega} - \hat{r})(\hat{t} - 2 \hat{a}^*)}
  \hat{m}(\hat{a}^*)^2, \qquad \hat{t} > 2 \hat{a}^*.$$ -/
theorem prop4_9bis_two_critical {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    (S : StronglyContinuousSemigroup B) {ω : ℝ}
    (hK_pos : 0 < duhamelENorm S ω 2) (hK_lt : duhamelENorm S ω 2 < ⊤)
    {mHat : ℝ → ℝ} (hm_cont : ContDiffOn ℝ 1 mHat (Ici 0))
    (hm_pos : ∀ s ≥ 0, 0 < mHat s) (hm_bound : ∀ s : ℝ, 0 ≤ s → ‖S.realOperator s‖ ≤ mHat s)
    (hcrit : rescaledRiccatiCriticalTime mHat ω (duhamelRadius S ω 2) 2 < ⊤)
    {tHat : ℝ}
    (ht : 2 * (rescaledRiccatiCriticalTime mHat ω (duhamelRadius S ω 2) 2).toReal < tHat) :
    ‖S.realOperator tHat‖ ≤
      Real.exp ((ω - duhamelRadius S ω 2) *
        (tHat - 2 * (rescaledRiccatiCriticalTime mHat ω (duhamelRadius S ω 2) 2).toReal)) *
        mHat (rescaledRiccatiCriticalTime mHat ω (duhamelRadius S ω 2) 2).toReal ^ 2 := by
  set r := duhamelRadius S ω 2
  have hr_pos : 0 < r := by
    dsimp only [r]; rw [duhamelRadius_def]
    exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hK_lt.ne) (ENNReal.inv_ne_top.mpr hK_pos.ne')
  let S_sc := timeScale (S.expShift ω) r⁻¹
  have hK_sc : duhamelENorm S_sc 0 2 ≠ ⊤ := by
    have h1 := duhamelENorm_timeScale (S.expShift ω) (inv_pos.mpr hr_pos) 0 two_pos
    rw [mul_zero] at h1
    dsimp only [S_sc]
    rw [h1, duhamelENorm_expShift S ω two_pos, inv_inv]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_lt.ne
  have hr_sc : duhamelRadius S_sc 0 2 = 1 := by
    have h1 := duhamelRadius_timeScale (S.expShift ω) (inv_pos.mpr hr_pos) 0 two_pos
    rw [mul_zero] at h1
    dsimp only [S_sc]
    rw [h1, duhamelRadius_expShift S ω two_pos, inv_mul_cancel₀ hr_pos.ne']
  have hm_sc_bound : ∀ s : ℝ, 0 ≤ s → ‖S_sc.realOperator s‖ ≤ rescaledWeight mHat ω r s := by
    intro s hs
    dsimp only [S_sc]
    rw [timeScale_realOperator _ (inv_nonneg.mpr hr_pos.le),
      S.expShift_realOperator_of_nonneg ω (r⁻¹ * s) (mul_nonneg (inv_nonneg.mpr hr_pos.le) hs),
      norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), rescaledWeight_apply, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_left (hm_bound (s / r) (div_nonneg hs hr_pos.le)) (Real.exp_nonneg _)
  have hcrit_sc : riccatiCriticalTime (rescaledWeight mHat ω r) 2 < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [rescaledRiccatiCriticalTime_def, htop,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hr_pos)).ne'] at hcrit
    exact lt_irrefl ⊤ hcrit
  set aHatStar := (rescaledRiccatiCriticalTime mHat ω r 2).toReal
  set aStar := (riccatiCriticalTime (rescaledWeight mHat ω r) 2).toReal
  have haStar_eq : aStar = r * aHatStar := by
    dsimp only [aHatStar, aStar]
    rw [rescaledRiccatiCriticalTime_def, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hr_pos.le), mul_inv_cancel_left₀ hr_pos.ne']
  have hmain := prop4_9_two_critical hrefl S_sc hK_sc hr_sc
    (contDiffOn_rescaledWeight hm_cont ω hr_pos) (fun s hs ↦ rescaledWeight_pos hm_pos ω hr_pos hs)
    hm_sc_bound hcrit_sc (by rw [haStar_eq]; nlinarith : 2 * aStar < r * tHat)
  change Real.exp (r * tHat) * ‖S_sc.realOperator (r * tHat)‖ ≤
    Real.exp (2 * aStar) * rescaledWeight mHat ω r aStar ^ 2 at hmain
  have hS_eval : ‖S_sc.realOperator (r * tHat)‖ =
      Real.exp (-(ω * tHat)) * ‖S.realOperator tHat‖ := by
    have ht_nn : 0 ≤ tHat := by
      have ha_nn : 0 ≤ aHatStar := ENNReal.toReal_nonneg
      linarith
    dsimp only [S_sc]
    rw [timeScale_realOperator _ (inv_nonneg.mpr hr_pos.le), inv_mul_cancel_left₀ hr_pos.ne',
      S.expShift_realOperator_of_nonneg ω tHat ht_nn, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [hS_eval, haStar_eq, rescaledWeight_apply, mul_div_cancel_left₀ aHatStar hr_pos.ne'] at hmain
  refine (mul_le_mul_iff_of_pos_left (Real.exp_pos ((r - ω) * tHat))).mp ?_
  calc Real.exp ((r - ω) * tHat) * ‖S.realOperator tHat‖
      = Real.exp (r * tHat) * (Real.exp (-(ω * tHat)) * ‖S.realOperator tHat‖) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (2 * (r * aHatStar)) * (Real.exp (-(ω * aHatStar)) * mHat aHatStar) ^ 2 := hmain
    _ = Real.exp ((r - ω) * tHat) *
          (Real.exp ((ω - r) * (tHat - 2 * aHatStar)) * mHat aHatStar ^ 2) := by
        rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
        symm
        rw [← mul_assoc, ← Real.exp_add]
        symm
        congr 2; ring

/-- Direct refutation of Helffer's unmodified $p \ne 2$ formula in Theorem `\ref{prop4.9bis}`
(`\eqref{eq:thintrobis}`) at $p = 20$, $\hat{\omega} = 0$, and $\hat{m} \equiv 1$ on the rescaled
2-dimensional Jordan-shift contraction semigroup. -/
theorem prop4_9bis_counterexample_p20 :
    let S := timeScale jordanShiftSemigroup (duhamelNorm jordanShiftSemigroup 0 20)
    let r := duhamelRadius S 0 20
    S.IsComplexLinear ∧
      r = 1 ∧
      (∀ t ≥ 0, ‖S.realOperator t‖ ≤ (1 : ℝ)) ∧
      2 * (rescaledRiccatiCriticalTime (fun _ ↦ (1 : ℝ)) 0 r 20).toReal < 7 / 20 ∧
      Real.exp ((0 - r) *
          (7 / 20 - 2 * (rescaledRiccatiCriticalTime (fun _ ↦ (1 : ℝ)) 0 r 20).toReal)) *
          (1 : ℝ) ^ 2 <
        ‖S.realOperator (7 / 20)‖ := by
  intro S r
  obtain ⟨hlin, hr1, hbound, hcrit_lt, hlt⟩ := prop4_9_counterexample_p20
  have hr1' : r = 1 := hr1
  have hw : rescaledWeight (fun _ : ℝ ↦ (1 : ℝ)) 0 1 = fun _ ↦ 1 := by
    ext s; simp
  refine ⟨hlin, hr1', hbound, ?_, ?_⟩
  · rw [hr1', rescaledRiccatiCriticalTime_def, inv_one, ENNReal.ofReal_one, one_mul, hw]
    exact hcrit_lt
  · rw [hr1', rescaledRiccatiCriticalTime_def, inv_one, ENNReal.ofReal_one, one_mul, hw]
    have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos (-(7 / 20 : ℝ)))
    have hexp_l : Real.exp (-(7 / 20 : ℝ)) *
        (Real.exp (2 * (riccatiCriticalTime (fun _ ↦ 1) 20).toReal) * 1 ^ 2) =
        Real.exp ((0 - 1 : ℝ) * (7 / 20 - 2 * (riccatiCriticalTime (fun _ ↦ 1) 20).toReal)) *
          (1 : ℝ) ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hexp_r : Real.exp (-(7 / 20 : ℝ)) *
        (Real.exp (7 / 20) * ‖S.realOperator (7 / 20)‖) =
        ‖S.realOperator (7 / 20)‖ := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rwa [hexp_l, hexp_r] at hmul

end Papers.arxiv_2303_09320

end
