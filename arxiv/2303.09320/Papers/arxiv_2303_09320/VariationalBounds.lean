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
public import PaperLib.Analysis.OperatorSemigroup.SunDual
public import PaperLib.Analysis.Semigroups.Duhamel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Papers.arxiv_2303_09320.ReflexiveLp
import Papers.arxiv_2303_09320.VariationalExtremals
import Papers.arxiv_2303_09320.VariationalInf
import Papers.arxiv_2303_09320.VariationalKernel

/-!
# Variational Semigroup Bounds and Wei's Theorem in Reflexive Banach Spaces

Formalization of Section 4 of B. Helffer, *Stability estimates for semigroups in the Banach case*
(`main.tex`, lines 506–763):

* `Papers.arxiv_2303_09320.reflexive_semigroup_norm_le_variational_ratio`:
  **Proposition `\ref{propminmaxp}`** (`\eqref{eq:optprob}`), bounding $\|S(t)\|$ for $t \ge a + b$
  in a complex reflexive Banach space (at $\omega = 0$, $\hat{r}_p(0) = 1$) by
  $e^{-(t - a - b)} I_{\inf, p}^{1/p} / J_{\sup, p}^{1/p}$.
* `Papers.arxiv_2303_09320.reflexive_semigroup_norm_le_of_propminmaxp`:
  Section 4.2 deduction of Theorem `\ref{thBanach}` in reflexive Banach spaces from Proposition
  `\ref{propminmaxp}`, `\eqref{eq:gp2}`, and Lemma `\ref{prop3.6}`.
* `Papers.arxiv_2303_09320.wei_semigroup_norm_le_unit_radius` and
  `Papers.arxiv_2303_09320.wei_semigroup_norm_le`:
  Section 4.4 test-function bound `\eqref{eq:optprobapp}` and **Theorem `\ref{th3.2p}`** (Wei's
  theorem in reflexive Banach spaces: $\|S(t)\| \le e^{-\hat{r}_p(0) t + \pi/2}$ for all
  $t \ge 0$ when $\|S(t)\| \le 1$ and $\hat{r}_p(0) > 0$).
-/

open MeasureTheory Set Filter TauCeti.Semigroups
open scoped Topology ENNReal

public section

noncomputable section

namespace Papers.arxiv_2303_09320

/-! ### Section 1: Strict-inequality approximation on $\mathcal{G}^{b,p}$ and kernel positivity -/

private lemma exists_sobolevG_ae_lt_approx {b p : ℝ} (hb : 0 < b) (hp : 1 ≤ p) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 b)) (hm_pos : ∀ s ∈ Icc 0 b, 0 < m s)
    {θ : IntervalW1p 0 b p} (hθ : θ ∈ sobolevG (p := p) hb) :
    ∃ θn : ℕ → IntervalW1p 0 b p,
      (∀ n : ℕ, θn n ∈ sobolevG (p := p) hb) ∧
      (∀ n : ℕ, ∀ᵐ s ∂volume.restrict (Ioo 0 b), |w1pDeriv (θn n) s| < w1pRep hb (θn n) s) ∧
      Tendsto
        (fun n ↦ ∫ s in Ioo 0 b, (w1pRep hb (θn n) s ^ p - |w1pDeriv (θn n) s| ^ p) / m s ^ p)
        atTop
        (𝓝 (∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p)) := by
  have hp0 : 0 < p := by linarith
  rw [mem_sobolevG_iff] at hθ
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  have hε_lt_one : ∀ n : ℕ, ε n < 1 := fun n ↦ by
    dsimp only [ε]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let θn : ℕ → IntervalW1p 0 b p := fun n ↦
    (1 - ε n) • θ + ε n • (TauCeti.W1p.const 1 : IntervalW1p 0 b p)
  have hθn_rep : ∀ n s, w1pRep hb (θn n) s = (1 - ε n) * w1pRep hb θ s + ε n := fun n s ↦ by
    simp only [θn, w1pRep_add, w1pRep_smul, w1pRep_const, mul_one]
  have hθn_deriv : ∀ n : ℕ,
      w1pDeriv (θn n) =ᵐ[volume.restrict (Ioo 0 b)] fun s ↦ (1 - ε n) * w1pDeriv θ s := by
    intro n
    filter_upwards [ae_hasDerivAt_w1pRep hb (θn n), ae_hasDerivAt_w1pRep hb θ] with s hd1 hd2
    have heq : w1pRep hb (θn n) = fun r ↦ (1 - ε n) * w1pRep hb θ r + ε n :=
      funext (hθn_rep n)
    have hd3 : HasDerivAt (w1pRep hb (θn n)) ((1 - ε n) * w1pDeriv θ s) s := by
      rw [heq]
      simpa using (hd2.const_mul (1 - ε n)).add_const (ε n)
    exact hd1.unique hd3
  have hθn_strict : ∀ n : ℕ,
      ∀ᵐ s ∂volume.restrict (Ioo 0 b), |w1pDeriv (θn n) s| < w1pRep hb (θn n) s := by
    intro n
    have h1ε : 0 < 1 - ε n := sub_pos.mpr (hε_lt_one n)
    filter_upwards [hθn_deriv n, hθ.2] with s hds hder
    rw [hds, hθn_rep n s, abs_mul, abs_of_pos h1ε]
    linarith [mul_le_mul_of_nonneg_left hder h1ε.le, hε_pos n]
  have hθn_mem : ∀ n : ℕ, θn n ∈ sobolevG (p := p) hb := by
    intro n
    rw [mem_sobolevG_iff]
    refine ⟨?_, (hθn_strict n).mono fun _ h ↦ h.le⟩
    rw [hθn_rep n b, hθ.1]
    ring
  refine ⟨θn, hθn_mem, hθn_strict, ?_⟩
  let F : ℕ → ℝ → ℝ := fun n s ↦
    (w1pRep hb (θn n) s ^ p - |w1pDeriv (θn n) s| ^ p) / m s ^ p
  let f : ℝ → ℝ := fun s ↦ (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p
  have hm_inv_cont : ContinuousOn (fun s ↦ 1 / m s ^ p) (Icc 0 b) :=
    (continuousOn_const (c := (1 : ℝ))).div
      (hm_cont.rpow_const fun s hs ↦ Or.inl (hm_pos s hs).ne')
      fun s hs ↦ (Real.rpow_pos_of_pos (hm_pos s hs) p).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_inv_cont
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr hb.le))
  let bound : ℝ → ℝ := fun s ↦ M * ((w1pRep hb θ s + 1) ^ p + |w1pDeriv θ s| ^ p)
  have hbound_int : Integrable bound (volume.restrict (Ioo 0 b)) := by
    have hcont1 : ContinuousOn (fun s ↦ (w1pRep hb θ s + 1) ^ p) (Icc 0 b) :=
      ((continuous_w1pRep hb θ).continuousOn.add continuousOn_const).rpow_const fun s hs ↦ by
        left
        simp only [Pi.add_apply]
        linarith [w1pRep_nonneg_of_mem_sobolevG (mem_sobolevG_iff.mpr hθ) hs]
    have hint1 : IntegrableOn (fun s ↦ (w1pRep hb θ s + 1) ^ p) (Ioo 0 b) volume :=
      (hcont1.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    exact (hint1.add (integrableOn_abs_rpow_w1pDeriv_Ioo hp θ)).const_mul M
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioo 0 b)) := by
    intro n
    have hrep_c : ContinuousOn (fun s ↦ w1pRep hb (θn n) s ^ p) (Icc 0 b) :=
      (continuous_w1pRep hb (θn n)).continuousOn.rpow_const fun s hs ↦
        Or.inl (by
          rw [hθn_rep n s]
          linarith [mul_nonneg (sub_nonneg.mpr (hε_lt_one n).le)
            (w1pRep_nonneg_of_mem_sobolevG (mem_sobolevG_iff.mpr hθ) hs), hε_pos n])
    have hder_int := integrableOn_abs_rpow_w1pDeriv_Ioo hp (θn n)
    exact (((hrep_c.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).sub
      hder_int.aestronglyMeasurable).mul
      ((hm_inv_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) |>.congr
      (ae_of_all _ fun s ↦ by
        dsimp only [F, Pi.mul_apply, Pi.sub_apply]
        rw [one_div, ← div_eq_mul_inv])
  have hF_bound : ∀ n : ℕ, ∀ᵐ s ∂volume.restrict (Ioo 0 b), ‖F n s‖ ≤ bound s := by
    intro n
    have h1ε : 0 < 1 - ε n := sub_pos.mpr (hε_lt_one n)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hθn_deriv n, hθn_strict n]
      with s hs hds hlt
    have hs_icc := Ioo_subset_Icc_self hs
    have hms := Real.rpow_pos_of_pos (hm_pos s hs_icc) p
    have hnum_nn : 0 ≤ w1pRep hb (θn n) s ^ p - |w1pDeriv (θn n) s| ^ p :=
      sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg _) hlt.le hp0.le)
    dsimp only [F, bound]
    rw [Real.norm_of_nonneg (div_nonneg hnum_nn hms.le), div_eq_mul_inv, mul_comm, ← one_div]
    have h1m : 1 / m s ^ p ≤ M := by
      simpa only [Real.norm_of_nonneg (one_div_pos.mpr hms).le] using hM s hs_icc
    have hrep_le : w1pRep hb (θn n) s ^ p ≤ (w1pRep hb θ s + 1) ^ p := by
      have hrep_nn := w1pRep_nonneg_of_mem_sobolevG (mem_sobolevG_iff.mpr hθ) hs_icc
      have h1 : w1pRep hb (θn n) s ≤ w1pRep hb θ s + 1 := by
        rw [hθn_rep n s]
        nlinarith [hε_pos n, hε_lt_one n, hrep_nn]
      exact Real.rpow_le_rpow
        (w1pRep_nonneg_of_mem_sobolevG (hθn_mem n) hs_icc) h1 hp0.le
    have hder_le : |w1pDeriv (θn n) s| ^ p ≤ |w1pDeriv θ s| ^ p := by
      rw [hds, abs_mul, abs_of_pos h1ε]
      exact Real.rpow_le_rpow (mul_nonneg h1ε.le (abs_nonneg _))
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hε_pos n])) hp0.le
    have hdiff_le : w1pRep hb (θn n) s ^ p - |w1pDeriv (θn n) s| ^ p ≤
        (w1pRep hb θ s + 1) ^ p + |w1pDeriv θ s| ^ p := by
      linarith [Real.rpow_nonneg (abs_nonneg (w1pDeriv (θn n) s)) p,
        Real.rpow_nonneg (abs_nonneg (w1pDeriv θ s)) p]
    exact mul_le_mul h1m hdiff_le hnum_nn hM_nn
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [ε, Nat.cast_add, add_assoc, one_add_one_eq_two] using h1
  have hF_lim : ∀ᵐ s ∂volume.restrict (Ioo 0 b), Tendsto (fun n ↦ F n s) atTop (𝓝 (f s)) := by
    have h_ae_all : ∀ᵐ s ∂volume.restrict (Ioo 0 b),
        ∀ n : ℕ, w1pDeriv (θn n) s = (1 - ε n) * w1pDeriv θ s :=
      ae_all_iff.mpr hθn_deriv
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h_ae_all] with s _ hds_all
    have hrep_lim : Tendsto (fun n ↦ w1pRep hb (θn n) s) atTop (𝓝 (w1pRep hb θ s)) := by
      have h1 : Tendsto (fun n ↦ (1 - ε n) * w1pRep hb θ s + ε n) atTop
          (𝓝 ((1 - 0) * w1pRep hb θ s + 0)) :=
        ((tendsto_const_nhds.sub hε_tendsto).mul tendsto_const_nhds).add hε_tendsto
      simpa [hθn_rep] using h1
    have hder_lim : Tendsto (fun n ↦ |w1pDeriv (θn n) s|) atTop (𝓝 |w1pDeriv θ s|) := by
      have h1 : Tendsto (fun n ↦ (1 - ε n) * |w1pDeriv θ s|) atTop
          (𝓝 ((1 - 0) * |w1pDeriv θ s|)) :=
        (tendsto_const_nhds.sub hε_tendsto).mul tendsto_const_nhds
      simp only [sub_zero, one_mul] at h1
      refine h1.congr fun n ↦ ?_
      rw [hds_all n, abs_mul, abs_of_pos (sub_pos.mpr (hε_lt_one n))]
    have hrep_p : Tendsto (fun n ↦ w1pRep hb (θn n) s ^ p) atTop (𝓝 (w1pRep hb θ s ^ p)) :=
      hrep_lim.rpow_const (Or.inr hp0.le)
    have hder_p : Tendsto (fun n ↦ |w1pDeriv (θn n) s| ^ p) atTop (𝓝 (|w1pDeriv θ s| ^ p)) :=
      hder_lim.rpow_const (Or.inr hp0.le)
    exact (hrep_p.sub hder_p).div_const (m s ^ p)
  exact tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hF_meas) (Eventually.of_forall hF_bound) hbound_int hF_lim

private lemma integral_div_rpow_pos_of_ae_lt {b p : ℝ} (hb : 0 < b) (hp : 1 < p) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 b)) (hm_pos : ∀ s ∈ Icc 0 b, 0 < m s)
    {θ : IntervalW1p 0 b p} (hθ : θ ∈ sobolevG (p := p) hb)
    (hstrict : ∀ᵐ s ∂volume.restrict (Ioo 0 b), |w1pDeriv θ s| < w1pRep hb θ s) :
    0 < ∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p := by
  have hp0 : 0 < p := by linarith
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

private lemma kernelRatioDenom_pos_of_ae_lt {b p : ℝ} (hb : 0 < b) (hp : 1 < p)
    {θ : IntervalW1p 0 b p}
    (hstrict : ∀ᵐ s ∂volume.restrict (Ioo 0 b), |w1pDeriv θ s| < w1pRep hb θ s)
    {v : IntervalW1p 0 b p.conjExponent} (hv : v ∈ sobolevH (p := p.conjExponent) hb) :
    0 < kernelRatioDenom hb θ v := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < p.conjExponent := hpq.symm.pos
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
    have h1q_le : 1 / p.conjExponent ≤ 1 := div_le_one_of_le₀ hpq.symm.lt.le hq0.le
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
  rw [mem_sobolevH_iff, mem_sobolevWST_iff] at hv
  have hv_ae_eq : w1pDeriv v =ᵐ[volume.restrict (Ioo 0 b)] w1pRep hb v := by
    filter_upwards [hae0, hstrict, hv.2] with s hs hlt ⟨hv0, hvder⟩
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
    have hpow_le : |w1pDeriv v s| ^ p.conjExponent ≤ |w1pRep hb v s| ^ p.conjExponent :=
      sub_nonpos.mp (max_eq_right_iff.mp hv_max0)
    have hder_le_rep : w1pDeriv v s ≤ w1pRep hb v s := by
      by_contra hgt
      push Not at hgt
      have hlt_pow : |w1pRep hb v s| ^ p.conjExponent < |w1pDeriv v s| ^ p.conjExponent := by
        rw [abs_of_nonneg hv0, abs_of_nonneg (hv0.trans hgt.le)]
        exact Real.rpow_lt_rpow hv0 hgt hq0
      linarith
    exact le_antisymm hder_le_rep hvder
  let g : ℝ → ℝ := fun r ↦ Real.exp (-r) * w1pRep hb v r
  have hg_ac : AbsolutelyContinuousOnInterval g 0 b :=
    (Real.contDiff_exp.comp contDiff_neg).contDiffOn.absolutelyContinuousOnInterval.mul
      (absolutelyContinuousOnInterval_w1pRep hb v)
  have hg_deriv : ∀ᵐ r, r ∈ uIoc 0 b → HasDerivAt g 0 r := by
    rw [uIoc_of_le hb.le, ← ae_restrict_iff' measurableSet_Ioc,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_hasDerivAt_w1pRep hb v, hv_ae_eq] with r hr hder
    have h1 := ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)).mul hr
    convert h1 using 1
    · rfl
    · rw [hder]
      simp only [Function.comp_apply]
      ring
  have hgb : g b - g 0 = 0 := by
    rw [← hg_ac.integral_eq_sub_of_ae_hasDerivAt hg_deriv, intervalIntegral.integral_of_le hb.le]
    exact integral_zero _ _
  dsimp only [g] at hgb
  rw [hv.1.1, hv.1.2, mul_zero, mul_one, sub_zero] at hgb
  exact (Real.exp_pos (-b)).ne' hgb

private lemma variationalInf_nonneg {a p : ℝ} (ha : 0 < a) (hp : 1 ≤ p) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 a)) (hm_nn : ∀ s ∈ Icc 0 a, 0 ≤ m s) :
    0 ≤ variationalInf ha p m := by
  rw [variationalInf_eq_iInf_sobolevH ha hp hm_cont hm_nn]
  have : Nonempty (sobolevH (p := p) ha) := (sobolevH_nonempty ha hp).coe_sort
  refine Real.iInf_nonneg fun u ↦ ?_
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, (mem_sobolevH_iff.mp u.2).2]
    with s hs ⟨hu0, huder⟩
  have hpow : |w1pRep ha u.1 s| ^ p ≤ |w1pDeriv u.1 s| ^ p := by
    rw [abs_of_nonneg hu0, abs_of_nonneg (hu0.trans huder)]
    exact Real.rpow_le_rpow hu0 huder (by linarith)
  exact mul_nonneg (Real.rpow_nonneg (hm_nn s (Ioo_subset_Icc_self hs)) p) (sub_nonneg.mpr hpow)

private lemma semigroup_norm_le_of_pointwise_variational {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℂ B] (S : StronglyContinuousSemigroup B) {p : ℝ} (hp : 1 < p)
    {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Ici 0)) (hm_pos : ∀ s ∈ Ici 0, 0 < m s)
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h_pair : ∀ (u : IntervalW1p 0 a p) (_ : u ∈ sobolevH (p := p) ha)
      (θ : IntervalW1p 0 b p) (_ : θ ∈ sobolevG (p := p) hb),
      ‖S.realOperator t‖ *
          (∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p)) ^ (1 / p) ≤
        Real.exp (-(t - a - b)) *
          (∫ s in Ioo 0 a, m s ^ p * (|w1pDeriv u s| ^ p - |w1pRep ha u s| ^ p)) ^ (1 / p)) :
    ‖S.realOperator t‖ ≤
      Real.exp (-(t - a - b)) *
        (variationalInf ha p m ^ (1 / p) / variationalSup hb p m ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  have hm_icc_a : ContinuousOn m (Icc 0 a) := hm_cont.mono Icc_subset_Ici_self
  have hm_nn_a : ∀ s ∈ Icc 0 a, 0 ≤ m s := fun s hs ↦ (hm_pos s hs.1).le
  have hm_icc_b : ContinuousOn m (Icc 0 b) := hm_cont.mono Icc_subset_Ici_self
  have hm_pos_b : ∀ s ∈ Icc 0 b, 0 < m s := fun s hs ↦ hm_pos s hs.1
  have hI_nonneg : 0 ≤ variationalInf ha p m := variationalInf_nonneg ha hp.le hm_icc_a hm_nn_a
  have hJ_pos : 0 < variationalSup hb p m := variationalSup_pos hb hp0 hm_icc_b hm_pos_b
  by_cases hSt0 : ‖S.realOperator t‖ = 0
  · rw [hSt0]
    exact mul_nonneg (Real.exp_pos _).le
      (div_nonneg (Real.rpow_nonneg hI_nonneg _) (Real.rpow_nonneg hJ_pos.le _))
  have hSt_pos : 0 < ‖S.realOperator t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hSt0)
  have h_inf : ∀ (θ : IntervalW1p 0 b p) (_ : θ ∈ sobolevG (p := p) hb),
      ‖S.realOperator t‖ *
          (∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p)) ^ (1 / p) ≤
        Real.exp (-(t - a - b)) * variationalInf ha p m ^ (1 / p) := by
    intro θ hθ
    have hθ_int_nn : 0 ≤
        ∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, (mem_sobolevG_iff.mp hθ).2]
        with s hs hder
      have hrep_nn := w1pRep_nonneg_of_mem_sobolevG hθ (Ioo_subset_Icc_self hs)
      have hpow : |w1pDeriv θ s| ^ p ≤ |w1pRep hb θ s| ^ p := by
        rw [abs_of_nonneg hrep_nn]
        exact Real.rpow_le_rpow (abs_nonneg _) hder hp0.le
      exact mul_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg (hm_pos_b s
        (Ioo_subset_Icc_self hs)).le p)) (sub_nonneg.mpr hpow)
    by_cases hθ0 :
        (∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p)) ^ (1 / p) = 0
    · rw [hθ0, mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hI_nonneg _)
    have hθ_rpow_pos : 0 <
        (∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p)) ^ (1 / p) :=
      lt_of_le_of_ne (Real.rpow_nonneg hθ_int_nn _) (Ne.symm hθ0)
    have h_le_u : ∀ u : sobolevH (p := p) ha,
        ((‖S.realOperator t‖ *
            (∫ s in Ioo 0 b,
              (1 / m s ^ p) * (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p)) ^ (1 / p)) /
          Real.exp (-(t - a - b))) ^ p ≤
          ∫ s in Ioo 0 a, m s ^ p * (|w1pDeriv u.1 s| ^ p - |w1pRep ha u.1 s| ^ p) := by
      intro u
      have h1 := (div_le_iff₀' (Real.exp_pos (-(t - a - b)))).mpr (h_pair u.1 u.2 θ hθ)
      have h2 := Real.rpow_le_rpow
        (div_nonneg (mul_nonneg hSt_pos.le hθ_rpow_pos.le) (Real.exp_pos _).le) h1 hp0.le
      have hIu_nn : 0 ≤
          ∫ s in Ioo 0 a, m s ^ p * (|w1pDeriv u.1 s| ^ p - |w1pRep ha u.1 s| ^ p) := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo, (mem_sobolevH_iff.mp u.2).2]
          with s hs ⟨hu0, huder⟩
        have hpow : |w1pRep ha u.1 s| ^ p ≤ |w1pDeriv u.1 s| ^ p := by
          rw [abs_of_nonneg hu0, abs_of_nonneg (hu0.trans huder)]
          exact Real.rpow_le_rpow hu0 huder hp0.le
        exact mul_nonneg (Real.rpow_nonneg (hm_nn_a s (Ioo_subset_Icc_self hs)) p)
          (sub_nonneg.mpr hpow)
      rwa [← Real.rpow_mul hIu_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at h2
    have : Nonempty (sobolevH (p := p) ha) := (sobolevH_nonempty ha hp.le).coe_sort
    have h_ciInf : ((‖S.realOperator t‖ *
          (∫ s in Ioo 0 b,
            (1 / m s ^ p) * (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p)) ^ (1 / p)) /
        Real.exp (-(t - a - b))) ^ p ≤ variationalInf ha p m := by
      rw [variationalInf_eq_iInf_sobolevH ha hp.le hm_icc_a hm_nn_a]
      exact le_ciInf h_le_u
    have h_rpow := Real.rpow_le_rpow (Real.rpow_nonneg
      (div_nonneg (mul_nonneg hSt_pos.le hθ_rpow_pos.le) (Real.exp_pos _).le) p)
      h_ciInf (one_div_nonneg.mpr hp0.le)
    rw [← Real.rpow_mul (div_nonneg (mul_nonneg hSt_pos.le hθ_rpow_pos.le) (Real.exp_pos _).le),
      mul_one_div_cancel hp0.ne', Real.rpow_one] at h_rpow
    exact (div_le_iff₀' (Real.exp_pos (-(t - a - b)))).mp h_rpow
  have h_sup : variationalSup hb p m ≤
      ((Real.exp (-(t - a - b)) * variationalInf ha p m ^ (1 / p)) / ‖S.realOperator t‖) ^ p := by
    have : Nonempty (sobolevG (p := p) hb) := (sobolevG_nonempty hb).coe_sort
    rw [variationalSup_def]
    refine ciSup_le fun θ ↦ ?_
    have h1 : (∫ s in Ioo 0 b,
        (1 / m s ^ p) * (|w1pRep hb θ.1 s| ^ p - |w1pDeriv θ.1 s| ^ p)) ^ (1 / p) ≤
        (Real.exp (-(t - a - b)) * variationalInf ha p m ^ (1 / p)) / ‖S.realOperator t‖ :=
      (le_div_iff₀' hSt_pos).mpr (h_inf θ.1 θ.2)
    have hθ_int_nn : 0 ≤
        ∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb θ.1 s| ^ p - |w1pDeriv θ.1 s| ^ p) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, (mem_sobolevG_iff.mp θ.2).2]
        with s hs hder
      have hrep_nn := w1pRep_nonneg_of_mem_sobolevG θ.2 (Ioo_subset_Icc_self hs)
      have hpow : |w1pDeriv θ.1 s| ^ p ≤ |w1pRep hb θ.1 s| ^ p := by
        rw [abs_of_nonneg hrep_nn]
        exact Real.rpow_le_rpow (abs_nonneg _) hder hp0.le
      exact mul_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg (hm_pos_b s
        (Ioo_subset_Icc_self hs)).le p)) (sub_nonneg.mpr hpow)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hθ_int_nn _) h1 hp0.le
    rwa [← Real.rpow_mul hθ_int_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at h2
  have h_sup_rpow := Real.rpow_le_rpow hJ_pos.le h_sup (one_div_nonneg.mpr hp0.le)
  rw [← Real.rpow_mul (div_nonneg
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hI_nonneg _)) hSt_pos.le),
    mul_one_div_cancel hp0.ne', Real.rpow_one] at h_sup_rpow
  rw [le_div_iff₀' hSt_pos] at h_sup_rpow
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hJ_pos _)).mpr h_sup_rpow

/-! ### Section 2: Proposition `\ref{propminmaxp}` (`\eqref{eq:optprob}`) -/

private lemma reflexive_semigroup_norm_le_variational_ratio_strict {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    (S : StronglyContinuousSemigroup B) {p : ℝ} (hp : 1 < p) (hK : duhamelENorm S 0 p ≠ ⊤)
    (hr : duhamelRadius S 0 p = 1) {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Ici 0))
    (hm_pos : ∀ s ∈ Ici 0, 0 < m s) (hm_bound : ∀ s : ℝ, 0 ≤ s → ‖S.realOperator s‖ ≤ m s)
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (htab : a + b < t) :
    ‖S.realOperator t‖ ≤
      Real.exp (-(t - a - b)) *
        (variationalInf ha p m ^ (1 / p) / variationalSup hb p m ^ (1 / p)) := by
  have ht : 0 < t := by linarith
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq : 1 < p.conjExponent := hpq.symm.lt
  have hq0 : 0 < p.conjExponent := hpq.symm.pos
  have hm_icc_t : ContinuousOn m (Icc 0 t) := hm_cont.mono Icc_subset_Ici_self
  have hm_nn_t : ∀ s ∈ Icc 0 t, 0 ≤ m s := fun s hs ↦ (hm_pos s hs.1).le
  have hm_icc_a : ContinuousOn m (Icc 0 a) := hm_cont.mono Icc_subset_Ici_self
  have hm_nn_a : ∀ s ∈ Icc 0 a, 0 ≤ m s := fun s hs ↦ (hm_pos s hs.1).le
  have hm_icc_b : ContinuousOn m (Icc 0 b) := hm_cont.mono Icc_subset_Ici_self
  have hm_pos_b : ∀ s ∈ Icc 0 b, 0 < m s := fun s hs ↦ hm_pos s hs.1
  refine semigroup_norm_le_of_pointwise_variational S hp hm_cont hm_pos ha hb fun u hu θ hθ ↦ ?_
  obtain ⟨θn, hθn_mem, hθn_strict, hθn_lim⟩ :=
    exists_sobolevG_ae_lt_approx hb hp.le hm_icc_b hm_pos_b hθ
  let Iu : ℝ := ∫ s in Ioo 0 a, m s ^ p * (|w1pDeriv u s| ^ p - |w1pRep ha u s| ^ p)
  have hIu_nn : 0 ≤ Iu := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, (mem_sobolevH_iff.mp hu).2]
      with s hs ⟨hu0, huder⟩
    have hpow : |w1pRep ha u s| ^ p ≤ |w1pDeriv u s| ^ p := by
      rw [abs_of_nonneg hu0, abs_of_nonneg (hu0.trans huder)]
      exact Real.rpow_le_rpow hu0 huder hp0.le
    exact mul_nonneg (Real.rpow_nonneg (hm_nn_a s (Ioo_subset_Icc_self hs)) p) (sub_nonneg.mpr hpow)
  have h_step : ∀ n : ℕ,
      ‖S.realOperator t‖ *
          (∫ s in Ioo 0 b,
            (w1pRep hb (θn n) s ^ p - |w1pDeriv (θn n) s| ^ p) / m s ^ p) ^ (1 / p) ≤
        Real.exp (-(t - a - b)) * Iu ^ (1 / p) := by
    intro n
    let In : ℝ := ∫ s in Ioo 0 b,
      (w1pRep hb (θn n) s ^ p - |w1pDeriv (θn n) s| ^ p) / m s ^ p
    have hIn_pos : 0 < In :=
      integral_div_rpow_pos_of_ae_lt hb hp hm_icc_b hm_pos_b (hθn_mem n) (hθn_strict n)
    obtain ⟨Φ, hΦ0, hΦ_rep, hΦ_d1, hΦ_d2, hΦ_d3⟩ :=
      exists_intervalW1p_piecewisePhi ha hb htab hp.le hu (hθn_mem n)
    have hΦ_norm := piecewisePhi_neg_cutoff_eLpNorm_eq ha hb htab hp hm_icc_t hm_nn_t hu
      (hθn_mem n) hΦ_rep hΦ_d1 hΦ_d2 hΦ_d3
    have h_for_v : ∀ v : sobolevH (p := p.conjExponent) hb,
        ‖S.realOperator t‖ ≤
          Real.exp (-(t - a - b)) * (Iu ^ (1 / p) * kernelRatio hb m (θn n) v.1) := by
      intro v
      obtain ⟨Ψ, hΨ0, hΨ_rep, hΨ_d1, hΨ_d2, hΨ_d3⟩ :=
        exists_intervalW1p_piecewisePsi ha hb htab hq.le v.2
      have hΨ_norm := piecewisePsi_neg_cutoff_eLpNorm_eq ha hb htab hq hm_icc_t hm_nn_t v.2
        hΨ_rep hΨ_d1 hΨ_d2 hΨ_d3
      have hden_eq := piecewisePhi_piecewisePsi_denom_eq ha hb htab hp hu (hθn_mem n) v.2
        hΦ_rep hΦ_d1 hΦ_d2 hΦ_d3 hΨ_rep hΨ_d1
      have hden_pos : 0 < Real.exp t * kernelRatioDenom hb (θn n) v.1 :=
        mul_pos (Real.exp_pos t) (kernelRatioDenom_pos_of_ae_lt hb hp (hθn_strict n) v.2)
      have hcutoff := reflexive_semigroup_norm_le_w1p_cutoff hrefl S hp hK hm_cont hm_bound ht
        Φ hΦ0 Ψ hΨ0 .pos .neg (by simpa only [hr, hden_eq] using hden_pos)
      simp only [hr, zero_mul, Real.exp_zero, one_mul, hΦ_norm, hΨ_norm, hden_eq] at hcutoff
      refine hcutoff.trans_eq ?_
      rw [kernelRatio_eq_div_kernelRatioDenom]
      have hexp_eq : Real.exp (-(t - a - b)) = Real.exp a * Real.exp b / Real.exp t := by
        rw [show -(t - a - b) = a + b - t by ring, Real.exp_sub, Real.exp_add]
      rw [hexp_eq]
      dsimp only [Iu]
      ring
    by_cases hIu0 : Iu = 0
    · obtain ⟨v₀, hv₀⟩ := sobolevH_nonempty hb hq.le
      have hSt0 : ‖S.realOperator t‖ ≤ 0 := by
        have h1 := h_for_v ⟨v₀, hv₀⟩
        rwa [hIu0, Real.zero_rpow (one_div_pos.mpr hp0).ne', zero_mul, mul_zero] at h1
      have hSt_eq : ‖S.realOperator t‖ = 0 := le_antisymm hSt0 (norm_nonneg _)
      rw [hSt_eq, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hIu_nn _)
    have hIu_pos : 0 < Iu := lt_of_le_of_ne hIu_nn (Ne.symm hIu0)
    have hC_pos : 0 < Real.exp (-(t - a - b)) * Iu ^ (1 / p) :=
      mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hIu_pos _)
    have : Nonempty (sobolevH (p := p.conjExponent) hb) :=
      (sobolevH_nonempty hb hq.le).coe_sort
    have h_kr_inf : ‖S.realOperator t‖ / (Real.exp (-(t - a - b)) * Iu ^ (1 / p)) ≤
        kernelRatioInf hb m (θn n) := by
      rw [kernelRatioInf_def]
      refine le_ciInf fun v ↦ ?_
      exact (div_le_iff₀' hC_pos).mpr ((h_for_v v).trans_eq (mul_assoc _ _ _).symm)
    rw [kernelRatioInf_eq_of_ae_lt hb hp hm_icc_b hm_pos_b (hθn_mem n) (hθn_strict n)]
      at h_kr_inf
    exact ((div_le_div_iff₀ hC_pos (Real.rpow_pos_of_pos hIn_pos _)).mp h_kr_inf).trans_eq
      (one_mul _)
  have h_lim_lhs : Tendsto
      (fun n ↦ ‖S.realOperator t‖ *
        (∫ s in Ioo 0 b,
          (w1pRep hb (θn n) s ^ p - |w1pDeriv (θn n) s| ^ p) / m s ^ p) ^ (1 / p))
      atTop
      (𝓝 (‖S.realOperator t‖ *
        (∫ s in Ioo 0 b,
          (1 / m s ^ p) * (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p)) ^ (1 / p))) := by
    have heq_int : ∫ s in Ioo 0 b, (w1pRep hb θ s ^ p - |w1pDeriv θ s| ^ p) / m s ^ p =
        ∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [abs_of_nonneg (w1pRep_nonneg_of_mem_sobolevG hθ (Ioo_subset_Icc_self hs)),
        div_eq_mul_inv, mul_comm, ← one_div]
    rw [← heq_int]
    exact tendsto_const_nhds.mul (hθn_lim.rpow_const (Or.inr (one_div_nonneg.mpr hp0.le)))
  exact le_of_tendsto' h_lim_lhs h_step

/-- **Proposition `\ref{propminmaxp}`** (`\eqref{eq:optprob}`, Section 4.1): for a $C_0$-semigroup
$S$ on a complex reflexive Banach space $B$ with $\omega = 0$, $\hat{r}_p(0) = 1$, $p > 1$,
continuous positive $m$ on $[0, \infty)$ satisfying $\|S(s)\| \le m(s)$, and $a, b > 0$,
$$\|S(t)\| \le e^{-(t - a - b)} \frac{I_{\inf, p}^{1/p}}{J_{\sup, p}^{1/p}}
\qquad \text{for all } t \ge a + b.$$ -/
theorem reflexive_semigroup_norm_le_variational_ratio {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℂ B]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    (S : StronglyContinuousSemigroup B) {p : ℝ} (hp : 1 < p) (hK : duhamelENorm S 0 p ≠ ⊤)
    (hr : duhamelRadius S 0 p = 1) {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Ici 0))
    (hm_pos : ∀ s ∈ Ici 0, 0 < m s) (hm_bound : ∀ s : ℝ, 0 ≤ s → ‖S.realOperator s‖ ≤ m s)
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (htab : a + b ≤ t) :
    ‖S.realOperator t‖ ≤
      Real.exp (-(t - a - b)) *
        (variationalInf ha p m ^ (1 / p) / variationalSup hb p m ^ (1 / p)) := by
  rcases lt_or_eq_of_le htab with hlt | rfl
  · exact reflexive_semigroup_norm_le_variational_ratio_strict hrefl S hp hK hr hm_cont hm_pos
      hm_bound ha hb hlt
  have hp0 : 0 < p := by linarith
  have hm_icc_a : ContinuousOn m (Icc 0 a) := hm_cont.mono Icc_subset_Ici_self
  have hm_nn_a : ∀ s ∈ Icc 0 a, 0 ≤ m s := fun s hs ↦ (hm_pos s hs.1).le
  have hm_icc_b : ContinuousOn m (Icc 0 b) := hm_cont.mono Icc_subset_Ici_self
  have hm_pos_b : ∀ s ∈ Icc 0 b, 0 < m s := fun s hs ↦ hm_pos s hs.1
  refine semigroup_norm_le_of_pointwise_variational S hp hm_cont hm_pos ha hb fun u hu θ hθ ↦ ?_
  let Vθ : ℝ := ∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb θ s| ^ p - |w1pDeriv θ s| ^ p)
  have hVθ_nn : 0 ≤ Vθ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, (mem_sobolevG_iff.mp hθ).2]
      with s hs hder
    have hrep_nn := w1pRep_nonneg_of_mem_sobolevG hθ (Ioo_subset_Icc_self hs)
    have hpow : |w1pDeriv θ s| ^ p ≤ |w1pRep hb θ s| ^ p := by
      rw [abs_of_nonneg hrep_nn]
      exact Real.rpow_le_rpow (abs_nonneg _) hder hp0.le
    exact mul_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg (hm_pos_b s
      (Ioo_subset_Icc_self hs)).le p)) (sub_nonneg.mpr hpow)
  let Uu : ℝ := ∫ s in Ioo 0 a, m s ^ p * (|w1pDeriv u s| ^ p - |w1pRep ha u s| ^ p)
  have hUu_nn : 0 ≤ Uu := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, (mem_sobolevH_iff.mp hu).2]
      with s hs ⟨hu0, huder⟩
    have hpow : |w1pRep ha u s| ^ p ≤ |w1pDeriv u s| ^ p := by
      rw [abs_of_nonneg hu0, abs_of_nonneg (hu0.trans huder)]
      exact Real.rpow_le_rpow hu0 huder hp0.le
    exact mul_nonneg (Real.rpow_nonneg (hm_nn_a s (Ioo_subset_Icc_self hs)) p) (sub_nonneg.mpr hpow)
  by_cases hVθ0 : Vθ = 0
  · dsimp only [Vθ] at hVθ0
    rw [hVθ0, Real.zero_rpow (one_div_pos.mpr hp0).ne', mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hUu_nn _)
  have hVθ_pos : 0 < Vθ := lt_of_le_of_ne hVθ_nn (Ne.symm hVθ0)
  let cn : ℕ → ℝ := fun n ↦ 1 - (1 / 2) * (1 / ((n : ℝ) + 1))
  have hcn_half : ∀ n : ℕ, 1 / 2 ≤ cn n := fun n ↦ by
    dsimp only [cn]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    linarith
  have hcn_pos : ∀ n : ℕ, 0 < cn n := fun n ↦ by linarith [hcn_half n]
  have hcn_lt : ∀ n : ℕ, cn n < 1 := fun n ↦ by
    dsimp only [cn]
    have h1 : 0 < (1 / 2) * (1 / ((n : ℝ) + 1)) := by positivity
    linarith
  have hcn_tendsto : Tendsto cn atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 / 2) * (1 / ((n : ℝ) + 1))) atTop
        (𝓝 ((1 : ℝ) - (1 / 2) * 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2))
    simpa [cn] using h1
  let Un : ℕ → ℝ := fun n ↦
    cn n * ∫ r in Ioo 0 a,
      m (cn n * r) ^ p * (cn n ^ (-p) * |w1pDeriv u r| ^ p - |w1pRep ha u r| ^ p)
  let Vn : ℕ → ℝ := fun n ↦
    ∫ r in Ioo 0 b,
      ((Ioo (b - cn n * b) b).indicator (fun r ↦ 1 / m (r - (b - cn n * b)) ^ p)) r *
        (|w1pRep hb θ r| ^ p - |w1pDeriv θ r| ^ p)
  have hUn_bound : ∀ n : ℕ, variationalInf (mul_pos (hcn_pos n) ha) p m ≤ Un n := by
    intro n
    have han : 0 < cn n * a := mul_pos (hcn_pos n) ha
    obtain ⟨uc, huc_mem, huc_rep, huc_deriv⟩ :=
      exists_sobolevH_rescale ha hp.le (hcn_pos n) (hcn_lt n) hu
    have hle := variationalInf_le_of_mem_sobolevWST han
      (fun s hs ↦ (hm_pos s hs.1.le).le) (mem_sobolevH_iff.mp huc_mem).1
    refine hle.trans_eq ?_
    have hae_u : (fun s ↦ m s ^ p * max (|w1pDeriv uc s| ^ p - |w1pRep han uc s| ^ p) 0) =ᵐ[
        volume.restrict (Ioo 0 (cn n * a))]
        fun s ↦
          m s ^ p * (cn n ^ (-p) * |w1pDeriv u (s / cn n)| ^ p - |w1pRep ha u (s / cn n)| ^ p) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, huc_deriv, (mem_sobolevH_iff.mp huc_mem).2]
        with s hs hds ⟨huc0, hucder⟩
      have hpow : |w1pRep han uc s| ^ p ≤ |w1pDeriv uc s| ^ p := by
        rw [abs_of_nonneg huc0, abs_of_nonneg (huc0.trans hucder)]
        exact Real.rpow_le_rpow huc0 hucder hp0.le
      rw [max_eq_left (sub_nonneg.mpr hpow), huc_rep s (Ioo_subset_Icc_self hs), hds, abs_mul,
        abs_of_pos (inv_pos.mpr (hcn_pos n)), Real.mul_rpow (inv_nonneg.mpr (hcn_pos n).le)
          (abs_nonneg _), Real.inv_rpow (hcn_pos n).le, ← Real.rpow_neg (hcn_pos n).le]
    rw [integral_congr_ae hae_u, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le han.le]
    have hcomp := intervalIntegral.integral_comp_mul_right
      (fun r ↦ m (cn n * r) ^ p * (cn n ^ (-p) * |w1pDeriv u r| ^ p - |w1pRep ha u r| ^ p))
      (inv_ne_zero (hcn_pos n).ne') (a := 0) (b := cn n * a)
    simp only [zero_div, inv_inv, ← div_eq_mul_inv, mul_div_cancel₀ _ (hcn_pos n).ne',
      mul_div_cancel_left₀ _ (hcn_pos n).ne', smul_eq_mul] at hcomp
    rw [hcomp, intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo]
  have hVn_bound : ∀ n : ℕ, Vn n ≤ variationalSup (mul_pos (hcn_pos n) hb) p m := by
    intro n
    have hbn : 0 < cn n * b := mul_pos (hcn_pos n) hb
    have hbn_le : cn n * b ≤ b := mul_le_of_le_one_left hb.le (hcn_lt n).le
    obtain ⟨θc, hθc_mem, hθc_rep, hθc_deriv⟩ := exists_sobolevG_shift hbn hbn_le hp.le hθ
    have hle := le_variationalSup_of_mem_sobolevG hbn hp0 (hm_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ hm_pos s hs.1) hθc_mem
    refine Eq.trans_le ?_ hle
    let δ := b - cn n * b
    have hae_θ : (fun s ↦ (1 / m s ^ p) * (|w1pRep hbn θc s| ^ p - |w1pDeriv θc s| ^ p)) =ᵐ[
        volume.restrict (Ioo 0 (cn n * b))]
        fun s ↦ (1 / m s ^ p) * (|w1pRep hb θ (s + δ)| ^ p - |w1pDeriv θ (s + δ)| ^ p) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hθc_deriv] with s hs hds
      rw [hθc_rep s (Ioo_subset_Icc_self hs), hds]
    symm
    rw [integral_congr_ae hae_θ, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hbn.le]
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun r ↦ (1 / m (r - δ) ^ p) * (|w1pRep hb θ r| ^ p - |w1pDeriv θ r| ^ p)) δ
      (a := 0) (b := cn n * b)
    simp only [zero_add, add_sub_cancel_right] at hcomp
    have hδb : cn n * b + δ = b := by dsimp only [δ]; ring
    rw [hδb] at hcomp
    rw [hcomp, intervalIntegral.integral_of_le (by dsimp only [δ]; linarith : δ ≤ b),
      integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
    dsimp only [Vn, δ]
    rw [← integral_indicator measurableSet_Ioo]
    congr 1
    ext r
    simp only [indicator_apply]
    split_ifs with h1 h2
    · rfl
    · exact False.elim (h2 ⟨(sub_nonneg.mpr hbn_le).trans_lt h1.1, h1.2⟩)
    · ring
    · ring
  have hUn_tendsto : Tendsto Un atTop (𝓝 Uu) := by
    obtain ⟨Mm, hMm⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_icc_a
    have hMm_nn : 0 ≤ Mm := (norm_nonneg _).trans (hMm 0 (left_mem_Icc.mpr ha.le))
    let bound : ℝ → ℝ := fun r ↦ Mm ^ p * (2 ^ p * |w1pDeriv u r| ^ p + |w1pRep ha u r| ^ p)
    have hbound_int : Integrable bound (volume.restrict (Ioo 0 a)) :=
      (((integrableOn_abs_rpow_w1pDeriv_Ioo hp.le u).const_mul (2 ^ p)).add
        (integrableOn_abs_rpow_w1pRep_Ioo ha hp0 u)).const_mul (Mm ^ p)
    have hint_tendsto : Tendsto
        (fun n ↦ ∫ r in Ioo 0 a,
          m (cn n * r) ^ p * (cn n ^ (-p) * |w1pDeriv u r| ^ p - |w1pRep ha u r| ^ p))
        atTop (𝓝 Uu) := by
      refine tendsto_integral_filter_of_dominated_convergence bound
        (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_) hbound_int ?_
      · have hmul_c : ContinuousOn (fun r : ℝ ↦ cn n * r) (Icc 0 a) :=
          (continuous_const.mul continuous_id).continuousOn
        have hmap : MapsTo (fun r : ℝ ↦ cn n * r) (Icc 0 a) (Icc 0 a) := fun r hr ↦
          ⟨mul_nonneg (hcn_pos n).le hr.1,
            (mul_le_of_le_one_left hr.1 (hcn_lt n).le).trans hr.2⟩
        have hm_c : ContinuousOn (fun r ↦ m (cn n * r) ^ p) (Icc 0 a) :=
          (hm_icc_a.comp hmul_c hmap).rpow_const fun r hr ↦
            Or.inl (hm_pos _ (mul_nonneg (hcn_pos n).le hr.1)).ne'
        exact ((hm_c.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
          (((integrableOn_abs_rpow_w1pDeriv_Ioo hp.le u).aestronglyMeasurable.const_mul _).sub
            (integrableOn_abs_rpow_w1pRep_Ioo ha hp0 u).aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hcr_icc : cn n * r ∈ Icc 0 a :=
          ⟨mul_nonneg (hcn_pos n).le hr.1.le,
            (mul_le_of_le_one_left hr.1.le (hcn_lt n).le).trans hr.2.le⟩
        have hm_le : m (cn n * r) ^ p ≤ Mm ^ p := by
          have h1 : m (cn n * r) ≤ Mm := by
            simpa only [Real.norm_of_nonneg (hm_nn_a _ hcr_icc)] using hMm _ hcr_icc
          exact Real.rpow_le_rpow (hm_nn_a _ hcr_icc) h1 hp0.le
        have hcn_neg_le : cn n ^ (-p) ≤ 2 ^ p := by
          rw [Real.rpow_neg (hcn_pos n).le, ← Real.inv_rpow (hcn_pos n).le]
          exact Real.rpow_le_rpow (inv_nonneg.mpr (hcn_pos n).le)
            ((inv_le_comm₀ (hcn_pos n) zero_lt_two).mpr (by linarith [hcn_half n])) hp0.le
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (hm_nn_a _ hcr_icc) p)]
        have habs_le : |cn n ^ (-p) * |w1pDeriv u r| ^ p - |w1pRep ha u r| ^ p| ≤
            2 ^ p * |w1pDeriv u r| ^ p + |w1pRep ha u r| ^ p := by
          calc |cn n ^ (-p) * |w1pDeriv u r| ^ p - |w1pRep ha u r| ^ p|
              ≤ |cn n ^ (-p) * |w1pDeriv u r| ^ p| + |(|w1pRep ha u r| ^ p)| := abs_sub _ _
            _ = cn n ^ (-p) * |w1pDeriv u r| ^ p + |w1pRep ha u r| ^ p := by
                rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hcn_pos n).le _)
                    (Real.rpow_nonneg (abs_nonneg _) p)),
                  abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
            _ ≤ 2 ^ p * |w1pDeriv u r| ^ p + |w1pRep ha u r| ^ p :=
                add_le_add_left (mul_le_mul_of_nonneg_right hcn_neg_le
                  (Real.rpow_nonneg (abs_nonneg _) p)) _
        exact mul_le_mul hm_le habs_le (abs_nonneg _) (Real.rpow_nonneg hMm_nn p)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hm_lim : Tendsto (fun n ↦ m (cn n * r) ^ p) atTop (𝓝 (m r ^ p)) := by
          have h1 : Tendsto (fun n ↦ cn n * r) atTop (𝓝 r) := by
            simpa using hcn_tendsto.mul tendsto_const_nhds
          have h2 : ContinuousWithinAt (fun x ↦ m x ^ p) (Icc 0 a) r :=
            (hm_icc_a.rpow_const fun x hx ↦ Or.inl (hm_pos x hx.1).ne') r
              (Ioo_subset_Icc_self hr)
          exact h2.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
            (Eventually.of_forall fun n ↦ ⟨mul_nonneg (hcn_pos n).le hr.1.le,
              (mul_le_of_le_one_left hr.1.le (hcn_lt n).le).trans hr.2.le⟩))
        have hcn_p_lim : Tendsto (fun n ↦ cn n ^ (-p)) atTop (𝓝 1) := by
          simpa using hcn_tendsto.rpow_const (Or.inl zero_ne_one.symm)
        have h_rhs_lim : Tendsto
            (fun n ↦ cn n ^ (-p) * |w1pDeriv u r| ^ p - |w1pRep ha u r| ^ p)
            atTop (𝓝 (|w1pDeriv u r| ^ p - |w1pRep ha u r| ^ p)) := by
          simpa using (hcn_p_lim.mul tendsto_const_nhds).sub tendsto_const_nhds
        exact hm_lim.mul h_rhs_lim
    simpa using hcn_tendsto.mul hint_tendsto
  have hVn_tendsto : Tendsto Vn atTop (𝓝 Vθ) := by
    have hm_inv_cont : ContinuousOn (fun s ↦ 1 / m s ^ p) (Icc 0 b) :=
      (continuousOn_const (c := (1 : ℝ))).div
        (hm_icc_b.rpow_const fun s hs ↦ Or.inl (hm_pos_b s hs).ne')
        fun s hs ↦ (Real.rpow_pos_of_pos (hm_pos_b s hs) p).ne'
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_inv_cont
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr hb.le))
    let bound : ℝ → ℝ := fun r ↦ M * (|w1pRep hb θ r| ^ p + |w1pDeriv θ r| ^ p)
    have hbound_int : Integrable bound (volume.restrict (Ioo 0 b)) :=
      ((integrableOn_abs_rpow_w1pRep_Ioo hb hp0 θ).add
        (integrableOn_abs_rpow_w1pDeriv_Ioo hp.le θ)).const_mul M
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_) hbound_int ?_
    · have hcb_le : cn n * b ≤ b := mul_le_of_le_one_left hb.le (hcn_lt n).le
      have hm_shift_c : ContinuousOn (fun r ↦ 1 / m (r - (b - cn n * b)) ^ p)
          (Icc (b - cn n * b) b) :=
        hm_inv_cont.comp (continuous_id.sub continuous_const).continuousOn fun r hr ↦
          ⟨sub_nonneg.mpr hr.1, by linarith [hr.2, hcb_le]⟩
      have hind_meas : AEStronglyMeasurable
          ((Ioo (b - cn n * b) b).indicator (fun r ↦ 1 / m (r - (b - cn n * b)) ^ p))
          (volume.restrict (Ioo 0 b)) := by
        rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr (Ioo_subset_Ioo (sub_nonneg.mpr hcb_le) le_rfl)]
        exact (hm_shift_c.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
      have hsub_meas : AEStronglyMeasurable
          (fun r ↦ |w1pRep hb θ r| ^ p - |w1pDeriv θ r| ^ p) (volume.restrict (Ioo 0 b)) :=
        (integrableOn_abs_rpow_w1pRep_Ioo hb hp0 θ).aestronglyMeasurable.sub
          (integrableOn_abs_rpow_w1pDeriv_Ioo hp.le θ).aestronglyMeasurable
      exact hind_meas.mul hsub_meas
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      dsimp only [bound]
      rw [Real.norm_eq_abs, abs_mul]
      have hsub_le : |(|w1pRep hb θ r| ^ p) - |w1pDeriv θ r| ^ p| ≤
          |w1pRep hb θ r| ^ p + |w1pDeriv θ r| ^ p := by
        calc |(|w1pRep hb θ r| ^ p) - |w1pDeriv θ r| ^ p|
            ≤ |(|w1pRep hb θ r| ^ p)| + |(|w1pDeriv θ r| ^ p)| := abs_sub _ _
          _ = |w1pRep hb θ r| ^ p + |w1pDeriv θ r| ^ p := by
              rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
                abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      have hind_le : |(Ioo (b - cn n * b) b).indicator
          (fun r ↦ 1 / m (r - (b - cn n * b)) ^ p) r| ≤ M := by
        by_cases hr_mem : r ∈ Ioo (b - cn n * b) b
        · rw [indicator_of_mem hr_mem]
          have hcb_le : cn n * b ≤ b := mul_le_of_le_one_left hb.le (hcn_lt n).le
          have hrs_icc : r - (b - cn n * b) ∈ Icc 0 b :=
            ⟨sub_nonneg.mpr hr_mem.1.le, by linarith [hr_mem.2, hcb_le]⟩
          have hms := Real.rpow_pos_of_pos (hm_pos_b _ hrs_icc) p
          rw [abs_of_pos (one_div_pos.mpr hms)]
          simpa only [Real.norm_of_nonneg (one_div_pos.mpr hms).le] using hM _ hrs_icc
        · rw [indicator_of_notMem hr_mem, abs_zero]
          exact hM_nn
      exact mul_le_mul hind_le hsub_le (abs_nonneg _) hM_nn
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hδ_lim : Tendsto (fun n ↦ b - cn n * b) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ b - cn n * b) atTop (𝓝 (b - 1 * b)) :=
          tendsto_const_nhds.sub (hcn_tendsto.mul tendsto_const_nhds)
        simpa using h1
      have hev_mem : ∀ᶠ n in atTop, r ∈ Ioo (b - cn n * b) b := by
        filter_upwards [hδ_lim.eventually (Iio_mem_nhds hr.1)] with n hlt
        exact ⟨hlt, hr.2⟩
      have hm_lim : Tendsto (fun n ↦ 1 / m (r - (b - cn n * b)) ^ p) atTop (𝓝 (1 / m r ^ p)) := by
        have h1 : Tendsto (fun n ↦ r - (b - cn n * b)) atTop (𝓝 r) := by
          simpa using tendsto_const_nhds.sub hδ_lim
        have h2 : ContinuousWithinAt (fun x ↦ 1 / m x ^ p) (Icc 0 b) r :=
          hm_inv_cont r (Ioo_subset_Icc_self hr)
        refine h2.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 ?_)
        filter_upwards [hev_mem] with n hn
        have hcb_le : cn n * b ≤ b := mul_le_of_le_one_left hb.le (hcn_lt n).le
        exact ⟨sub_nonneg.mpr hn.1.le, by linarith [hn.2, hcb_le]⟩
      refine (hm_lim.mul tendsto_const_nhds).congr' ?_
      filter_upwards [hev_mem] with n hn
      rw [indicator_of_mem hn]
  have hev_step : ∀ᶠ n in atTop,
      ‖S.realOperator (a + b)‖ * Vn n ^ (1 / p) ≤
        Real.exp (-(a + b - cn n * a - cn n * b)) * Un n ^ (1 / p) := by
    filter_upwards [hVn_tendsto.eventually (Ioi_mem_nhds hVθ_pos)] with n hVn_pos
    have han : 0 < cn n * a := mul_pos (hcn_pos n) ha
    have hbn : 0 < cn n * b := mul_pos (hcn_pos n) hb
    have htab_n : cn n * a + cn n * b < a + b := by
      have h1 : cn n * (a + b) < 1 * (a + b) :=
        mul_lt_mul_of_pos_right (hcn_lt n) (by linarith)
      linarith
    have h_strict := reflexive_semigroup_norm_le_variational_ratio_strict hrefl S hp hK hr hm_cont
      hm_pos hm_bound han hbn htab_n
    rw [← mul_div_assoc] at h_strict
    have hIn_nn : 0 ≤ variationalInf han p m :=
      variationalInf_nonneg han hp.le (hm_cont.mono Icc_subset_Ici_self)
        (fun s hs ↦ (hm_pos s hs.1).le)
    have hJn_pos : 0 < variationalSup hbn p m :=
      variationalSup_pos hbn hp0 (hm_cont.mono Icc_subset_Ici_self)
        (fun s hs ↦ hm_pos s hs.1)
    have hI_rpow : variationalInf han p m ^ (1 / p) ≤ Un n ^ (1 / p) :=
      Real.rpow_le_rpow hIn_nn (hUn_bound n) (one_div_nonneg.mpr hp0.le)
    have hJ_rpow : Vn n ^ (1 / p) ≤ variationalSup hbn p m ^ (1 / p) :=
      Real.rpow_le_rpow hVn_pos.le (hVn_bound n) (one_div_nonneg.mpr hp0.le)
    have h1 := (le_div_iff₀ (Real.rpow_pos_of_pos hJn_pos _)).mp h_strict
    calc ‖S.realOperator (a + b)‖ * Vn n ^ (1 / p)
        ≤ ‖S.realOperator (a + b)‖ * variationalSup hbn p m ^ (1 / p) :=
          mul_le_mul_of_nonneg_left hJ_rpow (norm_nonneg _)
      _ ≤ Real.exp (-(a + b - cn n * a - cn n * b)) * variationalInf han p m ^ (1 / p) := h1
      _ ≤ Real.exp (-(a + b - cn n * a - cn n * b)) * Un n ^ (1 / p) :=
          mul_le_mul_of_nonneg_left hI_rpow (Real.exp_pos _).le
  have h_lim_l : Tendsto (fun n ↦ ‖S.realOperator (a + b)‖ * Vn n ^ (1 / p)) atTop
      (𝓝 (‖S.realOperator (a + b)‖ * Vθ ^ (1 / p))) :=
    tendsto_const_nhds.mul (hVn_tendsto.rpow_const (Or.inr (one_div_nonneg.mpr hp0.le)))
  have h_lim_r :
      Tendsto (fun n ↦ Real.exp (-(a + b - cn n * a - cn n * b)) * Un n ^ (1 / p)) atTop
        (𝓝 (Real.exp (-(a + b - a - b)) * Uu ^ (1 / p))) := by
    have hexp_arg : Tendsto (fun n ↦ -(a + b - cn n * a - cn n * b)) atTop
        (𝓝 (-(a + b - 1 * a - 1 * b))) :=
      ((tendsto_const_nhds.sub (hcn_tendsto.mul tendsto_const_nhds)).sub
        (hcn_tendsto.mul tendsto_const_nhds)).neg
    have hexp_lim : Tendsto (fun n ↦ Real.exp (-(a + b - cn n * a - cn n * b))) atTop
        (𝓝 (Real.exp (-(a + b - a - b)))) :=
      (Real.continuous_exp.continuousAt.tendsto.comp hexp_arg).trans_eq (by ring_nf)
    simpa using hexp_lim.mul (hUn_tendsto.rpow_const (Or.inr (one_div_nonneg.mpr hp0.le)))
  exact le_of_tendsto_of_tendsto h_lim_l h_lim_r hev_step

/-! ### Section 3: Reflexive deduction of Theorem `\ref{thBanach}` (Section 4.2) -/

/-- **Section 4.2 reflexive deduction of Theorem `\ref{thBanach}`**: combining Proposition
`\ref{propminmaxp}` (`reflexive_semigroup_norm_le_variational_ratio`) with the lower bound
`\eqref{eq:gp2}` (`integral_one_div_le_variationalSup`) and Lemma `\ref{prop3.6}`
(`variationalInf_le_inv_integral`) yields the two-interval $L^q$–$L^p$ semigroup norm estimate
at $\omega = 0$, $\hat{r}_p(0) = 1$, and $t \ge a + b$ in any complex reflexive Banach space. -/
theorem reflexive_semigroup_norm_le_of_propminmaxp {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℂ B]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    (S : StronglyContinuousSemigroup B) {p : ℝ} (hp : 1 < p) (hK : duhamelENorm S 0 p ≠ ⊤)
    (hr : duhamelRadius S 0 p = 1) {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Ici 0))
    (hm_pos : ∀ s ∈ Ici 0, 0 < m s) (hm_bound : ∀ s : ℝ, 0 ≤ s → ‖S.realOperator s‖ ≤ m s)
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (htab : a + b ≤ t) :
    ‖S.realOperator t‖ ≤
      Real.exp (-(t - a - b)) /
        ((∫ s in Ioo 0 a, 1 / m s ^ p.conjExponent) ^ (1 / p.conjExponent) *
          (∫ s in Ioo 0 b, 1 / m s ^ p) ^ (1 / p)) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < p.conjExponent := hpq.symm.pos
  have hm_icc_a : ContinuousOn m (Icc 0 a) := hm_cont.mono Icc_subset_Ici_self
  have hm_pos_a : ∀ s ∈ Icc 0 a, 0 < m s := fun s hs ↦ hm_pos s hs.1
  have hm_icc_b : ContinuousOn m (Icc 0 b) := hm_cont.mono Icc_subset_Ici_self
  have hm_pos_b : ∀ s ∈ Icc 0 b, 0 < m s := fun s hs ↦ hm_pos s hs.1
  let A : ℝ := ∫ s in Ioo 0 a, 1 / m s ^ p.conjExponent
  let B_int : ℝ := ∫ s in Ioo 0 b, 1 / m s ^ p
  have hA_pos : 0 < A := by
    have hpow := expWeightedLpNorm_one_div_rpow_eq_integral (ω := 0) hq0 hm_icc_a hm_pos_a
    simp only [mul_zero, zero_mul, Real.exp_zero] at hpow
    dsimp only [A]; rw [← hpow]
    exact Real.rpow_pos_of_pos (expWeightedLpNorm_one_div_pos (ω := 0) ha hq0 hm_icc_a hm_pos_a) _
  have hB_pos : 0 < B_int := by
    have hpow := expWeightedLpNorm_one_div_rpow_eq_integral (ω := 0) hp0 hm_icc_b hm_pos_b
    simp only [mul_zero, zero_mul, Real.exp_zero] at hpow
    dsimp only [B_int]; rw [← hpow]
    exact Real.rpow_pos_of_pos (expWeightedLpNorm_one_div_pos (ω := 0) hb hp0 hm_icc_b hm_pos_b) _
  have hI_le : variationalInf ha p m ^ (1 / p) ≤ (A ^ (1 / p.conjExponent))⁻¹ := by
    have hIn_nn : 0 ≤ variationalInf ha p m :=
      variationalInf_nonneg ha hp.le hm_icc_a (fun s hs ↦ (hm_pos_a s hs).le)
    have h1 := Real.rpow_le_rpow hIn_nn (variationalInf_le_inv_integral ha hp hm_icc_a hm_pos_a)
      (one_div_nonneg.mpr hp0.le)
    refine h1.trans_eq ?_
    dsimp only [A]
    rw [← Real.rpow_mul hA_pos.le, ← Real.rpow_neg hA_pos.le]
    congr 1
    field_simp [hp0.ne', hq0.ne']
  have hJ_ge : B_int ^ (1 / p) ≤ variationalSup hb p m ^ (1 / p) :=
    Real.rpow_le_rpow hB_pos.le (integral_one_div_le_variationalSup hb hp0 hm_icc_b hm_pos_b)
      (one_div_nonneg.mpr hp0.le)
  have hratio_le :
      variationalInf ha p m ^ (1 / p) / variationalSup hb p m ^ (1 / p) ≤
        1 / (A ^ (1 / p.conjExponent) * B_int ^ (1 / p)) := by
    calc variationalInf ha p m ^ (1 / p) / variationalSup hb p m ^ (1 / p)
        ≤ (A ^ (1 / p.conjExponent))⁻¹ / variationalSup hb p m ^ (1 / p) :=
          div_le_div_of_nonneg_right hI_le
            (Real.rpow_nonneg (variationalSup_pos hb hp0 hm_icc_b hm_pos_b).le _)
      _ ≤ (A ^ (1 / p.conjExponent))⁻¹ / B_int ^ (1 / p) :=
          div_le_div_of_nonneg_left (inv_nonneg.mpr (Real.rpow_nonneg hA_pos.le _))
            (Real.rpow_pos_of_pos hB_pos _) hJ_ge
      _ = 1 / (A ^ (1 / p.conjExponent) * B_int ^ (1 / p)) := by
          rw [div_eq_mul_inv, ← mul_inv, one_div (A ^ _ * B_int ^ _)]
  calc ‖S.realOperator t‖
      ≤ Real.exp (-(t - a - b)) *
          (variationalInf ha p m ^ (1 / p) / variationalSup hb p m ^ (1 / p)) :=
        reflexive_semigroup_norm_le_variational_ratio hrefl S hp hK hr hm_cont hm_pos hm_bound
          ha hb htab
    _ ≤ Real.exp (-(t - a - b)) * (1 / (A ^ (1 / p.conjExponent) * B_int ^ (1 / p))) :=
        mul_le_mul_of_nonneg_left hratio_le (Real.exp_pos _).le
    _ = Real.exp (-(t - a - b)) / (A ^ (1 / p.conjExponent) * B_int ^ (1 / p)) := by
        rw [mul_one_div]

/-! ### Section 4: Wei's theorem in reflexive Banach space (Section 4.4, Theorem `\ref{th3.2p}`)
-/

/-- **Trigonometric test-function bound (`\eqref{eq:optprobapp}`, Section 4.4)**: for a
contraction $C_0$-semigroup $S$ on a complex reflexive Banach space with $\omega = 0$,
$\hat{r}_p(0) = 1$, $p > 1$, and $0 < a \le \pi / 4$, testing $u(s) = \sin s / \sin a$ and
$\theta(s) = \cos s / \cos a$ in Proposition `\ref{propminmaxp}` yields
$\|S(t)\| \le \cot a \, e^{-(t - 2a)}$ for all $t \ge 2a$. -/
theorem wei_semigroup_norm_le_unit_radius {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    (S : StronglyContinuousSemigroup B) {p : ℝ} (hp : 1 < p) (hK : duhamelENorm S 0 p ≠ ⊤)
    (hr : duhamelRadius S 0 p = 1) (hm_bound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ 1)
    {a t : ℝ} (ha0 : 0 < a) (ha_pi : a ≤ Real.pi / 4) (ht : 2 * a ≤ t) :
    ‖S.realOperator t‖ ≤ (Real.cos a / Real.sin a) * Real.exp (-(t - 2 * a)) := by
  have hp0 : 0 < p := by linarith
  have ha_lt_pi : a < Real.pi := by linarith [Real.pi_pos]
  have hsin_a : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 ha_lt_pi
  have hcos_a : 0 < Real.cos a :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_le_cos : ∀ s ∈ Icc 0 a, Real.sin s ≤ Real.cos s := by
    intro s hs
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hs.1, Real.pi_pos])
      (by linarith [hs.1]) (by linarith [hs.2])
  have hsin_lt_cos : ∀ s ∈ Ioo 0 a, Real.sin s < Real.cos s := by
    intro s hs
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hs.1, Real.pi_pos])
      (by linarith [hs.1]) (by linarith [hs.2])
  let fu : ℝ → ℝ := fun s ↦ Real.sin s / Real.sin a
  have hfu_deriv : ∀ s : ℝ, HasDerivAt fu (Real.cos s / Real.sin a) s := fun s ↦
    (Real.hasDerivAt_sin s).div_const _
  have hfu_memLp : MemLp (deriv fu) (ENNReal.ofReal p) (volume.restrict (Ioo 0 a)) := by
    have hc : ContinuousOn (fun s ↦ Real.cos s / Real.sin a) (Icc 0 a) :=
      (Real.continuous_cos.div_const _).continuousOn
    refine (ContinuousOn.memLp_restrict_of_subset_isCompact hc isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self (ENNReal.ofReal p)).ae_eq (ae_of_all _ fun s ↦ ?_)
    exact (hfu_deriv s).deriv.symm
  have hfu_ac : AbsolutelyContinuousOnInterval fu 0 a :=
    (Real.contDiff_sin.div_const _).contDiffOn.absolutelyContinuousOnInterval
  obtain ⟨u, ⟨hu_rep, hu_deriv⟩, _⟩ := existsUnique_intervalW1p_of_ac ha0 hp.le hfu_ac hfu_memLp
  have hu_mem : u ∈ sobolevH (p := p) ha0 := by
    rw [mem_sobolevH_iff, mem_sobolevWST_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hu_rep 0 (left_mem_Icc.mpr ha0.le)]; simp [fu]
    · rw [hu_rep a (right_mem_Icc.mpr ha0.le)]; simp [fu, div_self hsin_a.ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_deriv] with s hs hds
      have hs_icc := Ioo_subset_Icc_self hs
      rw [hu_rep s hs_icc, hds, (hfu_deriv s).deriv]
      dsimp only [fu]
      have hsin_s : 0 ≤ Real.sin s :=
        Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (hs.2.le.trans ha_lt_pi.le)
      exact ⟨div_nonneg hsin_s hsin_a.le,
        div_le_div_of_nonneg_right (hsin_le_cos s hs_icc) hsin_a.le⟩
  let fθ : ℝ → ℝ := fun s ↦ Real.cos s / Real.cos a
  have hfθ_deriv : ∀ s : ℝ, HasDerivAt fθ (-Real.sin s / Real.cos a) s := fun s ↦
    (Real.hasDerivAt_cos s).div_const _
  have hfθ_memLp : MemLp (deriv fθ) (ENNReal.ofReal p) (volume.restrict (Ioo 0 a)) := by
    have hc : ContinuousOn (fun s ↦ -Real.sin s / Real.cos a) (Icc 0 a) :=
      (Real.continuous_sin.neg.div_const _).continuousOn
    refine (ContinuousOn.memLp_restrict_of_subset_isCompact hc isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self (ENNReal.ofReal p)).ae_eq (ae_of_all _ fun s ↦ ?_)
    exact (hfθ_deriv s).deriv.symm
  have hfθ_ac : AbsolutelyContinuousOnInterval fθ 0 a :=
    (Real.contDiff_cos.div_const _).contDiffOn.absolutelyContinuousOnInterval
  obtain ⟨θ, ⟨hθ_rep, hθ_deriv⟩, _⟩ := existsUnique_intervalW1p_of_ac ha0 hp.le hfθ_ac hfθ_memLp
  have hθ_mem : θ ∈ sobolevG (p := p) ha0 := by
    rw [mem_sobolevG_iff]
    refine ⟨?_, ?_⟩
    · rw [hθ_rep a (right_mem_Icc.mpr ha0.le)]; simp [fθ, div_self hcos_a.ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, hθ_deriv] with s hs hds
      have hs_icc := Ioo_subset_Icc_self hs
      rw [hθ_rep s hs_icc, hds, (hfθ_deriv s).deriv]
      dsimp only [fθ]
      have hsin_s : 0 ≤ Real.sin s :=
        Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (hs.2.le.trans ha_lt_pi.le)
      rw [abs_div, abs_neg, abs_of_nonneg hsin_s, abs_of_pos hcos_a]
      exact div_le_div_of_nonneg_right (hsin_le_cos s hs_icc) hcos_a.le
  let I : ℝ := ∫ s in Ioo 0 a, (Real.cos s ^ p - Real.sin s ^ p)
  have hI_cont : ContinuousOn (fun s ↦ Real.cos s ^ p - Real.sin s ^ p) (Icc 0 a) := by
    refine (Real.continuous_cos.continuousOn.rpow_const fun s hs ↦ ?_).sub
      (Real.continuous_sin.continuousOn.rpow_const fun s hs ↦ ?_)
    · left
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos],
        by linarith [hs.2, Real.pi_pos]⟩).ne'
    · right; exact hp0.le
  have hI_int : IntegrableOn (fun s ↦ Real.cos s ^ p - Real.sin s ^ p) (Ioo 0 a) volume :=
    (hI_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hI_pos : 0 < I := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hI_int]
    · have hsub :
          Ioo 0 a ⊆ Function.support (fun s ↦ Real.cos s ^ p - Real.sin s ^ p) ∩ Ioo 0 a := by
        intro s hs
        refine ⟨?_, hs⟩
        rw [Function.mem_support]
        have hsin_s : 0 ≤ Real.sin s :=
          Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (hs.2.le.trans ha_lt_pi.le)
        exact (sub_pos.mpr (Real.rpow_lt_rpow hsin_s (hsin_lt_cos s hs) hp0)).ne'
      exact lt_of_lt_of_le (by simpa [Real.volume_Ioo] using ha0) (measure_mono hsub)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsin_s : 0 ≤ Real.sin s :=
        Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (hs.2.le.trans ha_lt_pi.le)
      exact sub_nonneg.mpr
        (Real.rpow_le_rpow hsin_s (hsin_le_cos s (Ioo_subset_Icc_self hs)) hp0.le)
  have hInf_le : variationalInf ha0 p (fun _ ↦ 1) ≤ I / Real.sin a ^ p := by
    have h1 := variationalInf_le_of_mem_sobolevWST (m := fun _ ↦ 1) ha0 (fun _ _ ↦ zero_le_one)
      (mem_sobolevH_iff.mp hu_mem).1
    refine h1.trans_eq ?_
    have hae : (fun s ↦ (1 : ℝ) ^ p * max (|w1pDeriv u s| ^ p - |w1pRep ha0 u s| ^ p) 0) =ᵐ[
        volume.restrict (Ioo 0 a)]
        fun s ↦ (Real.cos s ^ p - Real.sin s ^ p) / Real.sin a ^ p := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_deriv] with s hs hds
      have hs_icc := Ioo_subset_Icc_self hs
      have hsin_s : 0 ≤ Real.sin s :=
        Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (hs.2.le.trans ha_lt_pi.le)
      have hcos_s : 0 ≤ Real.cos s := hsin_s.trans (hsin_le_cos s hs_icc)
      rw [hds, (hfu_deriv s).deriv, hu_rep s hs_icc]
      dsimp only [fu]
      rw [Real.one_rpow, one_mul, abs_of_nonneg (div_nonneg hcos_s hsin_a.le),
        abs_of_nonneg (div_nonneg hsin_s hsin_a.le), Real.div_rpow hcos_s hsin_a.le,
        Real.div_rpow hsin_s hsin_a.le, ← sub_div, max_eq_left]
      exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hsin_s (hsin_le_cos s hs_icc) hp0.le))
        (Real.rpow_nonneg hsin_a.le p)
    rw [integral_congr_ae hae, integral_div]
  have hSup_ge : I / Real.cos a ^ p ≤ variationalSup ha0 p (fun _ ↦ 1) := by
    have h1 := le_variationalSup_of_mem_sobolevG (m := fun _ ↦ 1) ha0 hp0 continuousOn_const
      (fun _ _ ↦ zero_lt_one) hθ_mem
    refine Eq.trans_le ?_ h1
    have hae : (fun s ↦ (1 / (1 : ℝ) ^ p) * (|w1pRep ha0 θ s| ^ p - |w1pDeriv θ s| ^ p)) =ᵐ[
        volume.restrict (Ioo 0 a)]
        fun s ↦ (Real.cos s ^ p - Real.sin s ^ p) / Real.cos a ^ p := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hθ_deriv] with s hs hds
      have hs_icc := Ioo_subset_Icc_self hs
      have hsin_s : 0 ≤ Real.sin s :=
        Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (hs.2.le.trans ha_lt_pi.le)
      have hcos_s : 0 ≤ Real.cos s := hsin_s.trans (hsin_le_cos s hs_icc)
      rw [hds, (hfθ_deriv s).deriv, hθ_rep s hs_icc]
      dsimp only [fθ]
      rw [Real.one_rpow, div_one, one_mul, abs_of_nonneg (div_nonneg hcos_s hcos_a.le),
        abs_div, abs_neg, abs_of_nonneg hsin_s, abs_of_pos hcos_a,
        Real.div_rpow hcos_s hcos_a.le, Real.div_rpow hsin_s hcos_a.le, ← sub_div]
    rw [integral_congr_ae hae, integral_div]
  have hI_rpow_pos : 0 < I ^ (1 / p) := Real.rpow_pos_of_pos hI_pos _
  have hInf_rpow : variationalInf ha0 p (fun _ ↦ 1) ^ (1 / p) ≤ I ^ (1 / p) / Real.sin a := by
    have hIn_nn : 0 ≤ variationalInf ha0 p (fun _ ↦ 1) :=
      variationalInf_nonneg ha0 hp.le continuousOn_const (fun _ _ ↦ zero_le_one)
    have h1 := Real.rpow_le_rpow hIn_nn hInf_le (one_div_nonneg.mpr hp0.le)
    refine h1.trans_eq ?_
    rw [Real.div_rpow hI_pos.le (Real.rpow_nonneg hsin_a.le p), ← Real.rpow_mul hsin_a.le,
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hSup_rpow : I ^ (1 / p) / Real.cos a ≤ variationalSup ha0 p (fun _ ↦ 1) ^ (1 / p) := by
    have h1 := Real.rpow_le_rpow (div_nonneg hI_pos.le (Real.rpow_nonneg hcos_a.le p)) hSup_ge
      (one_div_nonneg.mpr hp0.le)
    refine Eq.trans_le ?_ h1
    rw [Real.div_rpow hI_pos.le (Real.rpow_nonneg hcos_a.le p), ← Real.rpow_mul hcos_a.le,
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hratio_le :
      variationalInf ha0 p (fun _ ↦ 1) ^ (1 / p) / variationalSup ha0 p (fun _ ↦ 1) ^ (1 / p) ≤
        Real.cos a / Real.sin a := by
    have hSup_pos : 0 < variationalSup ha0 p (fun _ ↦ 1) :=
      variationalSup_pos ha0 hp0 continuousOn_const (fun _ _ ↦ zero_lt_one)
    calc variationalInf ha0 p (fun _ ↦ 1) ^ (1 / p) / variationalSup ha0 p (fun _ ↦ 1) ^ (1 / p)
        ≤ (I ^ (1 / p) / Real.sin a) / variationalSup ha0 p (fun _ ↦ 1) ^ (1 / p) :=
          div_le_div_of_nonneg_right hInf_rpow (Real.rpow_nonneg hSup_pos.le _)
      _ ≤ (I ^ (1 / p) / Real.sin a) / (I ^ (1 / p) / Real.cos a) :=
          div_le_div_of_nonneg_left (div_nonneg hI_rpow_pos.le hsin_a.le)
            (div_pos hI_rpow_pos hcos_a) hSup_rpow
      _ = Real.cos a / Real.sin a := by
          field_simp [hI_rpow_pos.ne', hsin_a.ne', hcos_a.ne']
  have hprop := reflexive_semigroup_norm_le_variational_ratio hrefl S hp hK hr continuousOn_const
    (fun _ _ ↦ zero_lt_one) hm_bound ha0 ha0 (by linarith : a + a ≤ t)
  calc ‖S.realOperator t‖
      ≤ Real.exp (-(t - a - a)) *
          (variationalInf ha0 p (fun _ ↦ 1) ^ (1 / p) /
            variationalSup ha0 p (fun _ ↦ 1) ^ (1 / p)) := hprop
    _ ≤ Real.exp (-(t - a - a)) * (Real.cos a / Real.sin a) :=
        mul_le_mul_of_nonneg_left hratio_le (Real.exp_pos _).le
    _ = (Real.cos a / Real.sin a) * Real.exp (-(t - 2 * a)) := by
        rw [show t - a - a = t - 2 * a by ring, mul_comm]

/-- **Theorem `\ref{th3.2p}`** (`\eqref{eq:w}`, Section 4.4 — Wei's theorem in reflexive Banach
space): for a contraction $C_0$-semigroup $S$ ($\|S(t)\| \le 1$ for all $t \ge 0$) on a complex
reflexive Banach space $B$ with $p > 1$, $K_{0, p} < \infty$, and $\hat{r}_p(0) > 0$,
$$\|S(t)\| \le e^{-\hat{r}_p(0) t + \frac{\pi}{2}} \qquad \text{for all } t \ge 0.$$ -/
theorem wei_semigroup_norm_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    (S : StronglyContinuousSemigroup B) {p : ℝ} (hp : 1 < p) (hK : duhamelENorm S 0 p ≠ ⊤)
    (hr_pos : 0 < duhamelRadius S 0 p) (hm_bound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t‖ ≤ Real.exp (-(duhamelRadius S 0 p * t) + Real.pi / 2) := by
  have hp0 : 0 < p := by linarith
  let c : ℝ := duhamelNorm S 0 p
  have hK_ne_zero : duhamelENorm S 0 p ≠ 0 := by
    intro h0
    simp [duhamelRadius_def, h0] at hr_pos
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [duhamelNorm_def]
    exact ENNReal.toReal_pos hK_ne_zero hK
  have hr_eq_inv : duhamelRadius S 0 p = c⁻¹ := by
    dsimp only [c]
    rw [duhamelRadius_def, duhamelNorm_def, ENNReal.toReal_inv]
  let Sc : StronglyContinuousSemigroup B := timeScale S c
  have hKc : duhamelENorm Sc 0 p ≠ ⊤ := by
    dsimp only [Sc]
    have hts := duhamelENorm_timeScale S hc_pos 0 hp0
    rw [mul_zero] at hts
    rw [hts]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK
  have hrc : duhamelRadius Sc 0 p = 1 := by
    dsimp only [Sc]
    have hts := duhamelRadius_timeScale S hc_pos 0 hp0
    rw [mul_zero] at hts
    rw [hts, hr_eq_inv, mul_inv_cancel₀ hc_pos.ne']
  have hSc_bound : ∀ s : ℝ, 0 ≤ s → ‖Sc.realOperator s‖ ≤ 1 := by
    intro s hs
    dsimp only [Sc]
    rw [timeScale_realOperator S hc_pos.le s]
    exact hm_bound (c * s) (mul_nonneg hc_pos.le hs)
  let τ : ℝ := duhamelRadius S 0 p * t
  have hτ_nn : 0 ≤ τ := mul_nonneg hr_pos.le ht
  have hSt_eq : S.realOperator t = Sc.realOperator τ := by
    dsimp only [Sc, τ]
    rw [timeScale_realOperator S hc_pos.le, hr_eq_inv, ← mul_assoc,
      mul_inv_cancel₀ hc_pos.ne', one_mul]
  rw [hSt_eq]
  rcases lt_or_ge τ (Real.pi / 2) with hτ_lt | hτ_ge
  · calc ‖Sc.realOperator τ‖
        ≤ 1 := hSc_bound τ hτ_nn
      _ ≤ Real.exp (-τ + Real.pi / 2) := Real.one_le_exp (by linarith)
  · have ha0 : 0 < Real.pi / 4 := by linarith [Real.pi_pos]
    have hwei := wei_semigroup_norm_le_unit_radius hrefl Sc hp hKc hrc hSc_bound ha0 le_rfl
      (by linarith : 2 * (Real.pi / 4) ≤ τ)
    refine hwei.trans_eq ?_
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity), one_mul]
    congr 1
    ring

end Papers.arxiv_2303_09320

end
