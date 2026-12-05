module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexander Domoshnitsky,
   John Ioannis Stavroulakis, "Semicycles and correlated asymptotics of oscillatory solutions to
   second-order delay differential equations", arXiv:2306.13228 (v1),
   https://arxiv.org/abs/2306.13228, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127875. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13228.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Forward and Backward Delay Sturm Comparison and Descent from a Maximum to Zero

Forward and backward second-order delay Sturm comparison principles, descent estimates from an
extremum to a zero, and monotonicity of the autonomous first-zero map
$\Delta \mapsto \vartheta_\Delta$ under standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2306.13228v1`)
- `\label{Lemma3.39}` (`main.tex:450–470`): `eqOn_zero_of_delaySubharmonic_bvp`.
- `\label{Lemma7.42}`, `\label{4.29}`, `\label{4.30}` (`main.tex:371–398`):
  `div_le_div_of_delaySturmComparison`.
- `\label{Remark1}` (`main.tex:433–443`): `delayCos_le_of_max_history_onIcc`,
  `delayCos_le_of_max_history`.
- `\label{Theorem3.37}`, `\label{5.05}`, `\label{5.38}` (`main.tex:472–568`):
  `abs_le_of_delayBackwardComparison`.
- `\label{Corollary5.40}` (`main.tex:573–583`): `abs_le_max_mul_delayCos_onIcc`,
  `abs_le_max_mul_delayCos`.
- `main.tex:585–603`: `antitoneOn_delayFirstZero`, `strictAntiOn_delayFirstZero` (complementing
  `delayFirstZero_zero` and `delayFirstZero_eq_sqrt_two_of_le` in `DelayCosine`).
-/

public section

namespace Papers.arxiv_2306_13228

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### Concavity and subharmonic boundary value uniqueness on `[a, b]` -/

private lemma antitoneOn_of_ac_deriv_nonpos {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_ac : AbsolutelyContinuousOnInterval f a b)
    (hf_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), deriv f t ≤ 0) :
    AntitoneOn f (Icc a b) := fun s hs t ht hst ↦ by
  rcases hst.eq_or_lt with rfl | _; · exact le_rfl
  have h_eq := (hf_ac.mono (by
    rw [uIcc_of_le hst, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 ht.2)).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hst] at h_eq
  linarith [setIntegral_nonpos_of_ae_restrict <| ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)) hf_deriv]
private lemma monotoneOn_of_ac_deriv_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_ac : AbsolutelyContinuousOnInterval f a b)
    (hf_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ deriv f t) :
    MonotoneOn f (Icc a b) := fun s hs t ht hst ↦
  neg_le_neg_iff.mp <| antitoneOn_of_ac_deriv_nonpos (f := fun r ↦ -f r) hab hf_ac.neg
    (hf_deriv.mono fun r _ ↦ by change deriv (-f) r ≤ 0; rw [deriv.neg]; linarith) hs ht hst
private lemma sub_eq_integral_derivWithin_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg_ac : AbsolutelyContinuousOnInterval g a b)
    (hg'_ac : AbsolutelyContinuousOnInterval (derivWithin g (Icc a b)) a b) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, g t - g s = ∫ r in s..t, derivWithin g (Icc a b) r := by
  let g' := derivWithin g (Icc a b)
  have hg'_cont : ContinuousOn g' (Icc a b) := by
    simpa [uIcc_of_le hab.le] using hg'_ac.continuousOn
  have h_from_a : ∀ u ∈ Icc a b, g u - g a = ∫ r in a..u, g' r := fun u hu ↦ by
    rcases hu.1.eq_or_lt with rfl | hau; · simp
    have h_eq := (hg_ac.mono (by
      rw [uIcc_of_le hau.le, uIcc_of_le hab.le]
      exact Icc_subset_Icc_right hu.2)).integral_deriv_eq_sub
    have hcongr : ∀ᵐ r, r ∈ uIoc a u → deriv g r = g' r := by
      filter_upwards [(by simp [ae_iff, measure_singleton] : ∀ᵐ r : ℝ, r ≠ u)] with r hru hrm
      rw [uIoc_of_le hau.le] at hrm
      exact (derivWithin_of_mem_nhds (Icc_mem_nhds hrm.1 ((hrm.2.lt_of_ne hru).trans_le hu.2))).symm
    rw [intervalIntegral.integral_congr_ae hcongr] at h_eq; exact h_eq.symm
  intro s hs t ht
  have hint {c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) : IntervalIntegrable g' volume c d :=
    (hg'_cont.mono (by rw [uIcc]; exact Icc_subset_Icc (le_min hc.1 hd.1) (max_le hc.2 hd.2)))
      |>.intervalIntegrable
  linarith [intervalIntegral.integral_add_adjacent_intervals (hint ⟨le_rfl, hab.le⟩ hs)
    (hint hs ht), h_from_a s hs, h_from_a t ht]
private lemma concave_secant_of_antitone_deriv {g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg'_cont : ContinuousOn g' (Icc a b))
    (h_int : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, g t - g s = ∫ r in s..t, g' r)
    (hg'_anti : AntitoneOn g' (Icc a b)) :
    ∀ t ∈ Icc a b, (b - t) * g a + (t - a) * g b ≤ (b - a) * g t := fun t ht ↦ by
  have hint_at : IntervalIntegrable g' volume a t :=
    (hg'_cont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hint_tb : IntervalIntegrable g' volume t b :=
    (hg'_cont.mono (uIcc_of_le ht.2 ▸ Icc_subset_Icc_left ht.1)).intervalIntegrable
  have h1 : (t - a) * g' t ≤ g t - g a := by
    rw [h_int a ⟨le_rfl, hab.le⟩ t ht, show (t - a) * g' t = ∫ _ in a..t, g' t by simp]
    exact intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const hint_at fun r hr ↦
      hg'_anti ⟨hr.1, hr.2.trans ht.2⟩ ht hr.2
  have h2 : g b - g t ≤ (b - t) * g' t := by
    rw [h_int t ht b ⟨hab.le, le_rfl⟩, show (b - t) * g' t = ∫ _ in t..b, g' t by simp]
    exact intervalIntegral.integral_mono_on ht.2 hint_tb intervalIntegrable_const fun r hr ↦
      hg'_anti ht ⟨ht.1.trans hr.1, hr.2⟩ hr.1
  linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht.1)]
private lemma sub_right_le_mul_of_cont {g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg'_cont : ContinuousOn g' (Icc a b))
    (h_int : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, g t - g s = ∫ r in s..t, g' r) :
    ∃ M > 0, ∀ t ∈ Icc a b, g t - g b ≤ M * (b - t) := by
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hg'_cont.abs
  refine ⟨|g' t₀| + 1, by positivity, fun t ht ↦ ?_⟩
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := g') (C := |g' t₀| + 1)
    fun r hr ↦ by
      rw [uIoc_of_le ht.2] at hr; rw [Real.norm_eq_abs]
      linarith [show |g' r| ≤ |g' t₀| from hmax ⟨ht.1.trans hr.1.le, hr.2⟩]
  rw [← h_int t ht b ⟨hab.le, le_rfl⟩, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr ht.2)] at hle
  exact (le_abs_self _).trans hle

private lemma eqOn_zero_of_delaySubharmonic_le {p τ v u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp_nn : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ p t)
    (hv_ac : AbsolutelyContinuousOnInterval v a b)
    (hv'_ac : AbsolutelyContinuousOnInterval (derivWithin v (Icc a b)) a b)
    (hv_nn : ∀ t ∈ Icc a b, 0 ≤ v t) (hva_pos : 0 < v a)
    (hv_ineq : ∀ᵐ t ∂volume.restrict (Icc a b), deriv (derivWithin v (Icc a b)) t +
      (Icc a b).indicator 1 (t - τ t) * p t * v (t - τ t) ≤ 0)
    (hu_ac : AbsolutelyContinuousOnInterval u a b)
    (hu'_ac : AbsolutelyContinuousOnInterval (derivWithin u (Icc a b)) a b)
    (hua : u a = 0) (hub : u b ≤ 0) (hu'a : 0 ≤ derivWithin u (Icc a b) a)
    (hu_ineq : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ deriv (derivWithin u (Icc a b)) t +
      (Icc a b).indicator 1 (t - τ t) * p t * u (t - τ t)) : EqOn u 0 (Icc a b) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · intro t ht; rw [Icc_self, mem_singleton_iff] at ht; simpa [ht] using hua
  let v' := derivWithin v (Icc a b); let u' := derivWithin u (Icc a b)
  have hv'_cont : ContinuousOn v' (Icc a b) := by
    simpa [uIcc_of_le hab_lt.le] using hv'_ac.continuousOn
  have hu'_cont : ContinuousOn u' (Icc a b) := by
    simpa [uIcc_of_le hab_lt.le] using hu'_ac.continuousOn
  have hv_int := sub_eq_integral_derivWithin_Icc hab_lt hv_ac hv'_ac
  have hu_int := sub_eq_integral_derivWithin_Icc hab_lt hu_ac hu'_ac
  have hba_pos : 0 < b - a := sub_pos.mpr hab_lt; have hvb_nn := hv_nn b ⟨hab_lt.le, le_rfl⟩
  have hae_diff {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
      ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ f t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hf.ae_differentiableAt] with t ht hm using ht (by rwa [uIcc_of_le hab_lt.le])
  have hv_sec := concave_secant_of_antitone_deriv hab_lt hv'_cont hv_int <|
    antitoneOn_of_ac_deriv_nonpos hab_lt.le hv'_ac <| (hp_nn.and hv_ineq).mono fun t ⟨hpt, hvt⟩ ↦ by
      rcases em (t - τ t ∈ Icc a b) with hm | hm
      · rw [indicator_of_mem hm, Pi.one_apply, one_mul] at hvt
        linarith [mul_nonneg hpt (hv_nn _ hm)]
      · rwa [indicator_of_notMem hm, zero_mul, zero_mul, add_zero] at hvt
  obtain ⟨Mu, hMu_pos, hMu⟩ := sub_right_le_mul_of_cont hab_lt hu'_cont hu_int
  obtain ⟨Mv, hMv_pos, hMv⟩ := sub_right_le_mul_of_cont hab_lt hv'_cont hv_int
  let S : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∀ t ∈ Icc a b, u t ≤ c * v t}
  have hΛ_mem : Mu * (b - a) / v a ∈ S := ⟨by positivity, fun t ht ↦ by
    have hvt : (b - t) * v a ≤ (b - a) * v t := by
      linarith [hv_sec t ht, mul_nonneg (sub_nonneg.mpr ht.1) hvb_nn]
    have hmul := mul_le_mul_of_nonneg_left hvt (div_nonneg hMu_pos.le hva_pos.le)
    have hid : (Mu / v a) * ((b - t) * v a) = Mu * (b - t) := by field_simp [hva_pos.ne']
    linarith [hMu t ht, show (Mu / v a) * ((b - a) * v t) = (Mu * (b - a) / v a) * v t by ring]⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hc ↦ hc.1⟩
  let cStar := sInf S
  have hcStar_nn : 0 ≤ cStar := le_csInf ⟨_, hΛ_mem⟩ fun _ hc ↦ hc.1
  have hcStar_mem : cStar ∈ S := ⟨hcStar_nn, fun t ht ↦ by
    rcases (hv_nn t ht).eq_or_lt with hvt0 | hvt_pos
    · simpa [← hvt0] using hΛ_mem.2 t ht
    · rw [← div_le_iff₀ hvt_pos]
      exact le_csInf ⟨_, hΛ_mem⟩ fun c hc ↦ (div_le_iff₀ hvt_pos).mpr (hc.2 t ht)⟩
  have hcStar_zero : cStar = 0 := by
    by_contra hc_ne; have hc_pos : 0 < cStar := hcStar_nn.lt_of_ne' hc_ne
    let w : ℝ → ℝ := fun t ↦ cStar * v t - u t; let w' : ℝ → ℝ := fun t ↦ cStar * v' t - u' t
    have hw_int : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w t - w s = ∫ r in s..t, w' r := fun s hs t ht ↦ by
      have hsub : uIcc s t ⊆ Icc a b := by
        rw [uIcc]; exact Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2)
      dsimp [w, w']
      rw [intervalIntegral.integral_sub ((hv'_cont.mono hsub).intervalIntegrable.const_mul cStar)
        (hu'_cont.mono hsub).intervalIntegrable, intervalIntegral.integral_const_mul,
        ← hv_int s hs t ht, ← hu_int s hs t ht]; ring
    have hw_deriv_np : ∀ᵐ t ∂volume.restrict (Icc a b), deriv w' t ≤ 0 := by
      filter_upwards [hp_nn, hv_ineq, hu_ineq, hae_diff hv'_ac, hae_diff hu'_ac]
        with t hpt hvt hut hdv hdu
      rw [((hdv.hasDerivAt.const_mul cStar).fun_sub hdu.hasDerivAt).deriv]
      have hmul_v := mul_nonpos_of_nonneg_of_nonpos hcStar_nn hvt
      by_cases hm : t - τ t ∈ Icc a b <;> simp [hm] at hmul_v hut
      · linarith [mul_nonneg hpt (sub_nonneg.mpr (hcStar_mem.2 _ hm))]
      · linarith
    have hw_sec := concave_secant_of_antitone_deriv hab_lt ((hv'_cont.const_mul cStar).sub hu'_cont)
      hw_int (antitoneOn_of_ac_deriv_nonpos hab_lt.le ((hv'_ac.const_mul cStar).sub hu'_ac)
        hw_deriv_np)
    let K : ℝ := (v b + (b - a) * Mv) / v a + 1
    have hK_gt_one : 1 < K := by
      dsimp [K]; linarith [div_pos (add_pos_of_nonneg_of_pos hvb_nn (mul_pos hba_pos hMv_pos))
        hva_pos]
    have hK_pos : 0 < K := zero_lt_one.trans hK_gt_one
    have hK_va : v b + (b - a) * Mv < K * v a := by
      have hm := mul_lt_mul_of_pos_right
        (show (v b + (b - a) * Mv) / v a < K by dsimp [K]; linarith) hva_pos
      rwa [div_mul_cancel₀ _ hva_pos.ne'] at hm
    have hsub_mem : cStar - cStar / K ∈ S := ⟨sub_nonneg.mpr (div_le_self hcStar_nn hK_gt_one.le),
      fun t ht ↦ by
        have hvt_ba : (b - a) * v t ≤ (K * v a) * (b - t) + (K * v b) * (t - a) := by
          nlinarith [mul_le_mul_of_nonneg_left (hMv t ht) hba_pos.le,
            mul_le_mul_of_nonneg_right hK_va.le (sub_nonneg.mpr ht.2),
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hvb_nn hK_gt_one.le)
              (sub_nonneg.mpr ht.1)]
        have hw_lb : cStar * (v a * (b - t) + v b * (t - a)) ≤ (b - a) * w t := by
          have hwb : cStar * v b ≤ w b := by dsimp [w]; linarith
          have hwa : w a = cStar * v a := by dsimp [w]; linarith
          nlinarith [hw_sec t ht, sub_nonneg.mpr ht.1, sub_nonneg.mpr ht.2]
        have hKw : cStar * ((b - a) * v t) ≤ (b - a) * (K * w t) := by
          linarith [mul_le_mul_of_nonneg_left hw_lb hK_pos.le,
            mul_le_mul_of_nonneg_left hvt_ba hcStar_nn]
        have hKw' : cStar * v t ≤ K * (cStar * v t - u t) :=
          le_of_mul_le_mul_left (by simpa [w, mul_assoc, mul_left_comm] using hKw) hba_pos
        have hd : cStar * v t / K ≤ cStar * v t - u t := (div_le_iff₀' hK_pos).mpr hKw'
        rw [sub_mul, div_mul_eq_mul_div]; linarith⟩
    linarith [csInf_le hS_bdd hsub_mem, div_pos hc_pos hK_pos]
  have hu_nonpos : ∀ t ∈ Icc a b, u t ≤ 0 := fun t ht ↦ by
    simpa [cStar, hcStar_zero] using hcStar_mem.2 t ht
  have hu'_mono := monotoneOn_of_ac_deriv_nonneg hab_lt.le hu'_ac <|
    (hp_nn.and hu_ineq).mono fun t ⟨hpt, hut⟩ ↦ by
      rcases em (t - τ t ∈ Icc a b) with hm | hm
      · rw [indicator_of_mem hm, Pi.one_apply, one_mul] at hut
        linarith [mul_nonpos_of_nonneg_of_nonpos hpt (hu_nonpos _ hm)]
      · rwa [indicator_of_notMem hm, zero_mul, zero_mul, add_zero] at hut
  intro t ht; refine le_antisymm (hu_nonpos t ht) ?_
  have h_eq := hu_int a ⟨le_rfl, hab_lt.le⟩ t ht; rw [hua, sub_zero] at h_eq; rw [h_eq]
  exact intervalIntegral.integral_nonneg ht.1 fun r hr ↦
    hu'a.trans (hu'_mono ⟨le_rfl, hab_lt.le⟩ ⟨hr.1, hr.2.trans ht.2⟩ hr.1)

/-- **Subharmonic delay boundary value uniqueness principle**: if $[a, b]$ admits a nonnegative
supersolution $v$ of $v''(t) + \chi_{[a, b]}(t - \tau(t)) p(t) v(t - \tau(t)) \le 0$ with
$v(a) > 0$ and $p \ge 0$ almost everywhere on $[a, b]$, then every subsolution $u$ of
$u''(t) + \chi_{[a, b]}(t - \tau(t)) p(t) u(t - \tau(t)) \ge 0$ on $[a, b]$ satisfying
$u(a) = u(b) = 0$ and $u'(a) \ge 0$ vanishes identically on $[a, b]$. -/
theorem eqOn_zero_of_delaySubharmonic_bvp {p τ v u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp_nn : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ p t)
    (hv_ac : AbsolutelyContinuousOnInterval v a b)
    (hv'_ac : AbsolutelyContinuousOnInterval (derivWithin v (Icc a b)) a b)
    (hv_nn : ∀ t ∈ Icc a b, 0 ≤ v t) (hva_pos : 0 < v a)
    (hv_ineq : ∀ᵐ t ∂volume.restrict (Icc a b), deriv (derivWithin v (Icc a b)) t +
      (Icc a b).indicator 1 (t - τ t) * p t * v (t - τ t) ≤ 0)
    (hu_ac : AbsolutelyContinuousOnInterval u a b)
    (hu'_ac : AbsolutelyContinuousOnInterval (derivWithin u (Icc a b)) a b)
    (hua : u a = 0) (hub : u b = 0) (hu'a : 0 ≤ derivWithin u (Icc a b) a)
    (hu_ineq : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ deriv (derivWithin u (Icc a b)) t +
      (Icc a b).indicator 1 (t - τ t) * p t * u (t - τ t)) : EqOn u 0 (Icc a b) :=
  eqOn_zero_of_delaySubharmonic_le hab hp_nn hv_ac hv'_ac hv_nn hva_pos hv_ineq hu_ac hu'_ac
    hua hub.le hu'a hu_ineq

/-! ### Shared comparison infrastructure for `IsDelayEqSolFrom` -/

private lemma sol0_cont {p τ x : ℝ → ℝ} (hx : IsDelayEqSolFrom p τ x 0) :
    ContinuousOn x (Ici (-maxDelay τ 0)) := by
  have hc := hx.continuousOn; rwa [zero_sub] at hc
private lemma sol0_cont_Icc {p τ x : ℝ → ℝ} {a b : ℝ} (hx : IsDelayEqSolFrom p τ x 0)
    (ha : -maxDelay τ 0 ≤ a) : ContinuousOn x (Icc a b) :=
  (sol0_cont hx).mono fun _ hr ↦ mem_Ici.mpr (ha.trans hr.1)
private lemma sol0_hdw {p τ x : ℝ → ℝ} {t : ℝ} (hx : IsDelayEqSolFrom p τ x 0)
    (ht : -maxDelay τ 0 ≤ t) :
    HasDerivWithinAt x (derivWithin x (Ici (-maxDelay τ 0)) t) (Ici (-maxDelay τ 0)) t := by
  have hd := hx.hasDerivWithinAt (t := t) (by rwa [zero_sub]); rwa [zero_sub] at hd
private lemma sol0_deriv_div {p τ x : ℝ → ℝ} {c t : ℝ} (hx : IsDelayEqSolFrom p τ x 0)
    (ht : -maxDelay τ 0 ≤ t) :
    derivWithin (fun r ↦ (1 / c) * x r) (Ici (-maxDelay τ 0)) t =
      derivWithin x (Ici (-maxDelay τ 0)) t / c := by
  simpa [div_eq_inv_mul] using ((sol0_hdw hx ht).const_mul (1 / c)).derivWithin
    (uniqueDiffOn_Ici _ t ht)
private lemma le_right_of_continuousOn_Ico {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hle : ∀ r ∈ Ico a b, f r ≤ g r) : f b ≤ g b :=
  sub_nonneg.mp <| ge_of_tendsto (((hg.sub hf) b ⟨hab.le, le_rfl⟩).tendsto.mono_left
    (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hab) fun _ hr ↦
      ⟨hr.1.le, hr.2.le⟩))) (Filter.mem_of_superset (Ioo_mem_nhdsLT hab) fun r hr ↦
      sub_nonneg.mpr (hle r ⟨hr.1.le, hr.2⟩))
private lemma not_eventually_nhdsGT_compl {A : Set ℝ} (hne : A.Nonempty) (hbdd : BddBelow A)
    (ha : sInf A ∉ A) (h : ∀ᶠ t in 𝓝[>] sInf A, t ∉ A) : False := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp h
  have hle : sInf A + δ ≤ sInf A := le_csInf hne fun t ht ↦ by
    have hat : sInf A < t := (csInf_le hbdd ht).lt_of_ne fun heq ↦ ha (heq ▸ ht)
    by_contra! hlt
    exact hδ (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hat)]; linarith) hat ht
  linarith
private lemma ae_restrict_Ici_shift_nonneg {Q : ℝ → Prop} {a : ℝ} (ha : 0 ≤ a)
    (hQ : ∀ᵐ t ∂volume.restrict (Ici 0), Q t) : ∀ᵐ t ∂volume.restrict (Ici 0), Q (t + a) := by
  rw [ae_restrict_iff' measurableSet_Ici] at hQ ⊢
  have hqmp : QuasiMeasurePreserving (fun t : ℝ ↦ t + a) volume volume := by
    simpa [add_comm a, smul_eq_mul] using
      Measure.quasiMeasurePreserving_add_smul volume a one_ne_zero
  exact (hqmp.ae hQ).mono fun t ht ht0 ↦ ht (mem_Ici.mpr (by linarith [mem_Ici.mp ht0]))
private lemma derivWithin_add_right_Ici {f : ℝ → ℝ} {s₀ s a : ℝ} (hs : s₀ ≤ s + a)
    (hf : ∀ u ∈ Ici s₀, HasDerivWithinAt f (derivWithin f (Ici s₀) u) (Ici s₀) u) :
    ∀ t ∈ Ici s, derivWithin (fun r ↦ f (r + a)) (Ici s) t = derivWithin f (Ici s₀) (t + a) :=
  fun t ht ↦ (((hf (t + a) (mem_Ici.mpr (by linarith [mem_Ici.mp ht]))).scomp t
    ((hasDerivAt_id' t).add_const a).hasDerivWithinAt
    (fun r hr ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hr]))).congr_deriv (by ring)).derivWithin
    (uniqueDiffOn_Ici s t ht)
private lemma derivWithin_delayCos_Ici {Δ c s t : ℝ} (hΔ : 0 ≤ Δ) (ht : t ∈ Ici s) :
    derivWithin (fun r ↦ c * delayCos Δ r) (Ici s) t = c * delayCosDeriv Δ t :=
  (((hasDerivAt_delayCos hΔ t).const_mul c).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici s t ht)
private lemma derivWithin_delayCos_Ici_one {Δ s t : ℝ} (hΔ : 0 ≤ Δ) (ht : t ∈ Ici s) :
    derivWithin (delayCos Δ) (Ici s) t = delayCosDeriv Δ t :=
  (hasDerivAt_delayCos hΔ t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici s t ht)
private lemma solFrom_ac_and_derivWithin_Icc {p τ x : ℝ → ℝ} {a c : ℝ}
    (hx : IsDelayEqSolFrom p τ x 0) (ha0 : 0 ≤ a) (hac : a < c) :
    AbsolutelyContinuousOnInterval x a c ∧
      AbsolutelyContinuousOnInterval (derivWithin x (Ici (-maxDelay τ 0))) a c ∧
      ∀ t ∈ Icc a c, derivWithin x (Icc a c) t = derivWithin x (Ici (-maxDelay τ 0)) t := by
  have hτm_nn := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg 0
  have hc0 : 0 - maxDelay τ 0 ≤ c := by linarith
  have hsub : uIcc a c ⊆ uIcc (-maxDelay τ 0) c := by
    rw [uIcc_of_le hac.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left (by linarith)
  have hx_ac := hx.ac hc0; rw [zero_sub] at hx_ac
  have hx'_ac := hx.ac_deriv hc0; rw [zero_sub] at hx'_ac
  refine ⟨hx_ac.mono hsub, hx'_ac.mono hsub, fun t ht ↦ ?_⟩
  exact ((sol0_hdw hx (by linarith [ht.1])).mono
    (fun r hr ↦ mem_Ici.mpr (by linarith [hr.1]))).derivWithin (uniqueDiffOn_Icc hac t ht)
private lemma majorant_deriv_nonpos_and_antitoneOn {P T y : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hy : IsDelayEqSolFrom P T y 0) (hP_nn : ∀ᵐ t ∂volume.restrict (Ici 0), 0 ≤ P t)
    (hy_pos : ∀ t ∈ Ico (-maxDelay T 0) b, 0 < y t)
    (hy'_nonpos : ∀ t ∈ Icc (-maxDelay T 0) 0, derivWithin y (Ici (-maxDelay T 0)) t ≤ 0) :
    (∀ t ∈ Icc (-maxDelay T 0) b, derivWithin y (Ici (-maxDelay T 0)) t ≤ 0) ∧
      AntitoneOn y (Icc (-maxDelay T 0) b) := by
  have hTm_nn := maxDelay_nonneg hy.memLp_delay hy.delay_nonneg 0
  let y' := derivWithin y (Ici (-maxDelay T 0))
  obtain ⟨_, hy'_ac_0b, _⟩ := solFrom_ac_and_derivWithin_Icc hy le_rfl hb
  have hae_eq := hy.ae_hasDerivAt; rw [zero_sub] at hae_eq
  have hr {Q : ℝ → Prop} (h : ∀ᵐ t ∂volume.restrict (Ici 0), Q t) :
      ∀ᵐ t ∂volume.restrict (Icc 0 b), Q t :=
    ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self h
  have hy'_anti_0b := antitoneOn_of_ac_deriv_nonpos hb.le hy'_ac_0b <| by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ b),
      hr hP_nn, hr (ae_le_maxDelay hy.memLp_delay 0), hr hae_eq] with t ht htb hPt hTt hd
    have hyd := hy_pos (t - T t) ⟨by linarith [ht.1],
      by linarith [ht.2.lt_of_ne htb, hy.delay_nonneg t]⟩
    rw [hd.deriv]; nlinarith
  have hy'_np_all : ∀ t ∈ Icc (-maxDelay T 0) b, y' t ≤ 0 := fun t ht ↦ by
    rcases le_or_gt t 0 with ht0 | ht0
    · exact hy'_nonpos t ⟨ht.1, ht0⟩
    · exact (hy'_anti_0b ⟨le_rfl, hb.le⟩ ⟨ht0.le, ht.2⟩ ht0.le).trans
        (hy'_nonpos 0 ⟨by linarith, le_rfl⟩)
  refine ⟨hy'_np_all, antitoneOn_of_hasDerivWithinAt_nonpos (f' := y') (convex_Icc _ _)
    (sol0_cont_Icc hy le_rfl)
    (fun t ht ↦ (sol0_hdw hy (interior_subset ht).1).mono
      (interior_subset.trans Icc_subset_Ici_self))
    (fun t ht ↦ hy'_np_all t (interior_subset ht))⟩

private lemma eqOn_of_delaySol_subharmonic {P T y p τ z : ℝ → ℝ} {a c b : ℝ}
    (hy : IsDelayEqSolFrom P T y 0) (hz : IsDelayEqSolFrom p τ z 0)
    (ha0 : 0 ≤ a) (hac : a < c) (hcb : c ≤ b)
    (hP : ∀ᵐ t ∂volume.restrict (Ici 0), |p t| ≤ P t)
    (hT : ∀ᵐ t ∂volume.restrict (Ici 0), τ t ≤ T t)
    (hy_pos : ∀ t ∈ Ico (-maxDelay T 0) b, 0 < y t) (hy_anti : AntitoneOn y (Icc (-maxDelay T 0) b))
    (h_hist_a : ∀ t ∈ Icc (-maxDelay τ 0) a, |z t| ≤ y t)
    (hz_nn : ∀ t ∈ Icc a c, 0 ≤ z t) (hza : z a = y a) (hzc : z c ≤ y c)
    (hd_a : derivWithin y (Ici (-maxDelay T 0)) a ≤ derivWithin z (Ici (-maxDelay τ 0)) a) :
    EqOn z y (Icc a c) := by
  let u : ℝ → ℝ := fun t ↦ z t - y t
  have hτm_nn := maxDelay_nonneg hz.memLp_delay hz.delay_nonneg 0
  have hTm_nn := maxDelay_nonneg hy.memLp_delay hy.delay_nonneg 0
  have hτ_le_T := maxDelay_mono_ae hz.delay_nonneg hy.memLp_delay hT
  obtain ⟨hy_ac, hy'_ac_raw, hdy_eq⟩ := solFrom_ac_and_derivWithin_Icc hy ha0 hac
  obtain ⟨hz_ac, hz'_ac_raw, _⟩ := solFrom_ac_and_derivWithin_Icc hz ha0 hac
  let z' := derivWithin z (Ici (-maxDelay τ 0)); let y' := derivWithin y (Ici (-maxDelay T 0))
  have hdu_eq : ∀ t ∈ Icc a c, derivWithin u (Icc a c) t = z' t - y' t := fun t ht ↦
    (((sol0_hdw hz (by linarith [ht.1])).mono (fun r hr ↦ mem_Ici.mpr (by linarith [hr.1]))).sub
      ((sol0_hdw hy (by linarith [ht.1])).mono (fun r hr ↦ mem_Ici.mpr
        (by linarith [hr.1])))).derivWithin (uniqueDiffOn_Icc hac t ht)
  have hy_nn_ac : ∀ t ∈ Icc a c, 0 ≤ y t := fun t ht ↦ by
    rcases (ht.2.trans hcb).eq_or_lt with htb | hlt_b
    · obtain rfl : t = c := le_antisymm ht.2 (htb ▸ hcb)
      exact le_right_of_continuousOn_Ico hac continuousOn_const (sol0_cont_Icc hy (by linarith))
        fun r hr ↦ (hy_pos r ⟨by linarith [hr.1], hr.2.trans_le hcb⟩).le
    · exact (hy_pos t ⟨by linarith [ht.1], hlt_b⟩).le
  have hae_z := hz.ae_hasDerivAt; rw [zero_sub] at hae_z
  have hae_y := hy.ae_hasDerivAt; rw [zero_sub] at hae_y
  have hr {Q : ℝ → Prop} (h : ∀ᵐ t ∂volume.restrict (Ici 0), Q t) :
      ∀ᵐ t ∂volume.restrict (Icc a c), Q t :=
    ae_restrict_of_ae_restrict_of_subset (fun _ hm ↦ mem_Ici.mpr (ha0.trans hm.1)) h
  have hae_joint : ∀ᵐ t ∂volume.restrict (Icc a c),
      t ∈ Ioo a c ∧ τ t ≤ maxDelay τ 0 ∧ 0 ≤ P t * y (t - T t) ∧
      |p t| * y (t - τ t) ≤ P t * y (t - T t) ∧
      HasDerivAt z' (-p t * z (t - τ t)) t ∧ HasDerivAt y' (-P t * y (t - T t)) t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae ((by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ a).and
        (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ c)),
      hr hP, hr hT, hr (ae_le_maxDelay hz.memLp_delay 0), hr (ae_le_maxDelay hy.memLp_delay 0),
      hr hae_z, hr hae_y] with t ht ⟨hta, htc⟩ hPt hTt hτm hTm hdz hdy
    have ht_oo : t ∈ Ioo a c := ⟨ht.1.lt_of_ne' hta, ht.2.lt_of_ne htc⟩
    have hy_τ_pos := hy_pos (t - τ t) ⟨by linarith [ht_oo.1, hz.delay_nonneg t],
      by linarith [ht_oo.2.trans_le hcb, hz.delay_nonneg t]⟩
    have hy_le : y (t - τ t) ≤ y (t - T t) := hy_anti
      ⟨by linarith [ht_oo.1], by linarith [ht_oo.2.trans_le hcb, hy.delay_nonneg t]⟩
      ⟨by linarith [ht_oo.1, hz.delay_nonneg t],
        by linarith [ht_oo.2.trans_le hcb, hz.delay_nonneg t]⟩ (by linarith)
    have hPy := mul_le_mul hPt hy_le hy_τ_pos.le ((abs_nonneg _).trans hPt)
    exact ⟨ht_oo, hτm, (mul_nonneg (abs_nonneg _) hy_τ_pos.le).trans hPy, hPy, hdz, hdy⟩
  have heq0 := eqOn_zero_of_delaySubharmonic_le (p := fun t ↦ |p t|) (τ := τ) (v := y) (u := u)
    hac.le (.of_forall fun _ ↦ abs_nonneg _) hy_ac
    (hy'_ac_raw.congr fun t ht ↦ (hdy_eq t (uIcc_of_le hac.le ▸ ht)).symm) hy_nn_ac
    (hy_pos a ⟨by linarith, hac.trans_le hcb⟩) ?_ (hz_ac.sub hy_ac)
    ((hz'_ac_raw.sub hy'_ac_raw).congr fun t ht ↦ (hdu_eq t (uIcc_of_le hac.le ▸ ht)).symm)
    (sub_eq_zero.mpr hza) (sub_nonpos.mpr hzc)
    (by rw [hdu_eq a ⟨le_rfl, hac.le⟩]; linarith) ?_
  · exact fun _ ht ↦ sub_eq_zero.mp (heq0 ht)
  · filter_upwards [hae_joint] with t ⟨ht_oo, _, hPy_nn, hPy, _, hdy⟩
    have hdy_ev : derivWithin y (Icc a c) =ᶠ[𝓝 t] y' := Filter.mem_of_superset
      (Ioo_mem_nhds ht_oo.1 ht_oo.2) fun r hr ↦ hdy_eq r (Ioo_subset_Icc_self hr)
    rw [(hdy.congr_of_eventuallyEq hdy_ev).deriv]
    by_cases hm : t - τ t ∈ Icc a c <;> simp [hm] <;> linarith
  · filter_upwards [hae_joint] with t ⟨ht_oo, hτm, _, hPy, hdz, hdy⟩
    have hdu_ev : derivWithin u (Icc a c) =ᶠ[𝓝 t] fun r ↦ z' r - y' r := Filter.mem_of_superset
      (Ioo_mem_nhds ht_oo.1 ht_oo.2) fun r hr ↦ hdu_eq r (Ioo_subset_Icc_self hr)
    rw [((hdz.sub hdy).congr_of_eventuallyEq hdu_ev).deriv]
    rcases lt_or_ge (t - τ t) a with hlt_a | hge_a
    · have hnot_mem : t - τ t ∉ Icc a c := fun hm ↦ not_lt_of_ge hm.1 hlt_a
      have hpz : p t * z (t - τ t) ≤ |p t| * y (t - τ t) := (le_abs_self _).trans <| by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h_hist_a _ ⟨by linarith [ht_oo.1], hlt_a.le⟩)
          (abs_nonneg _)
      simp [hnot_mem]; linarith
    · have hm_ac : t - τ t ∈ Icc a c := ⟨hge_a, by linarith [hz.delay_nonneg t, ht_oo.2]⟩
      have hpz := mul_le_mul_of_nonneg_right (le_abs_self (p t)) (hz_nn _ hm_ac)
      simp [hm_ac, u]; linarith

/-! ### Forward delay Sturm comparison and descent from a maximum -/

/-- **Forward delay Sturm comparison principle**: if $z$ solves $z''(t) + p(t) z(t - \tau(t)) = 0$
and $y$ solves $y''(t) + P(t) y(t - T(t)) = 0$ for $t \ge 0$ with $|p| \le P$ and $\tau \le T$
almost everywhere on $[0, +\infty)$, $y > 0$ on $[-T_m, a)$ ($a > 0$), $y' \le 0$ on $[-T_m, 0]$,
$z(0) \ne 0$, $|z(t) / z(0)| \le y(t) / y(0)$ on $[-\tau_m, 0]$ when $\tau_m > 0$, and
$y'(0) / y(0) \le z'(0) / z(0)$ when $\tau_m = 0$, then $0 < y(t) / y(0) \le z(t) / z(0)$ for all
$t \in [0, a)$. -/
theorem div_le_div_of_delaySturmComparison {p τ z P T y : ℝ → ℝ} {a : ℝ}
    (hz : IsDelayEqSolFrom p τ z 0) (hy : IsDelayEqSolFrom P T y 0) (ha : 0 < a)
    (hP : ∀ᵐ t ∂volume.restrict (Ici 0), |p t| ≤ P t)
    (hT : ∀ᵐ t ∂volume.restrict (Ici 0), τ t ≤ T t)
    (hy_pos : ∀ t ∈ Ico (-maxDelay T 0) a, 0 < y t)
    (hy'_nonpos : ∀ t ∈ Icc (-maxDelay T 0) 0, derivWithin y (Ici (-maxDelay T 0)) t ≤ 0)
    (hz0 : z 0 ≠ 0)
    (h_hist : 0 < maxDelay τ 0 → ∀ t ∈ Icc (-maxDelay τ 0) 0, |z t / z 0| ≤ y t / y 0)
    (h_deriv : maxDelay τ 0 = 0 → derivWithin y (Ici (-maxDelay T 0)) 0 / y 0 ≤
      derivWithin z (Ici (-maxDelay τ 0)) 0 / z 0) :
    ∀ t ∈ Ico 0 a, 0 < y t / y 0 ∧ y t / y 0 ≤ z t / z 0 := by
  have hτm_nn := maxDelay_nonneg hz.memLp_delay hz.delay_nonneg 0
  have hTm_nn := maxDelay_nonneg hy.memLp_delay hy.delay_nonneg 0
  have hτ_le_T := maxDelay_mono_ae hz.delay_nonneg hy.memLp_delay hT
  have hy0_pos : 0 < y 0 := hy_pos 0 ⟨by linarith, ha⟩
  let zn : ℝ → ℝ := fun t ↦ (1 / z 0) * z t; let yn : ℝ → ℝ := fun t ↦ (1 / y 0) * y t
  have hzn : IsDelayEqSolFrom p τ zn 0 := hz.const_mul (1 / z 0)
  have hyn : IsDelayEqSolFrom P T yn 0 := hy.const_mul (1 / y 0)
  have hzn0 : zn 0 = 1 := one_div_mul_cancel hz0
  have hyn0 : yn 0 = 1 := one_div_mul_cancel hy0_pos.ne'
  have hyn_pos : ∀ t ∈ Ico (-maxDelay T 0) a, 0 < yn t := fun t ht ↦
    mul_pos (one_div_pos.mpr hy0_pos) (hy_pos t ht)
  have hyn'_nonpos : ∀ t ∈ Icc (-maxDelay T 0) 0, derivWithin yn (Ici (-maxDelay T 0)) t ≤ 0 :=
    fun t ht ↦ sol0_deriv_div hy ht.1 ▸ div_nonpos_of_nonpos_of_nonneg (hy'_nonpos t ht) hy0_pos.le
  have h_hist_all : ∀ t ∈ Icc (-maxDelay τ 0) 0, |zn t| ≤ yn t := by
    rcases hτm_nn.eq_or_lt with h0 | hpos
    · intro t ht; obtain rfl : t = 0 := by linarith [ht.1, ht.2]
      simp [hzn0, hyn0]
    · intro t ht; simpa only [zn, yn, one_div_mul_eq_div] using h_hist hpos t ht
  have h_deriv_all :
      derivWithin yn (Ici (-maxDelay T 0)) 0 ≤ derivWithin zn (Ici (-maxDelay τ 0)) 0 := by
    rcases hτm_nn.eq_or_lt with h0 | hpos
    · rw [sol0_deriv_div hy (by linarith), sol0_deriv_div hz (by linarith)]; exact h_deriv h0.symm
    · have hdz := hzn.hasDerivAt_of_gt (t := 0) (by linarith)
      have hdy := hyn.hasDerivAt_of_gt (t := 0) (by linarith)
      rw [zero_sub] at hdz hdy
      have hdz_lt := hdz.hasDerivWithinAt (s := Iio 0)
      have hdy_lt := hdy.hasDerivWithinAt (s := Iio 0)
      rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Iio 0)] at hdz_lt hdy_lt
      refine le_of_tendsto_of_tendsto hdy_lt hdz_lt ?_
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hpos)] with t ht
      rw [slope_def_field, slope_def_field, hzn0, hyn0, sub_zero]
      exact div_le_div_of_nonpos_of_le ht.2.le
        (by linarith [(le_abs_self _).trans (h_hist_all t ⟨ht.1.le, ht.2.le⟩)])
  have hyn_anti := (majorant_deriv_nonpos_and_antitoneOn ha hyn
    (hP.mono fun _ ht ↦ (abs_nonneg _).trans ht) hyn_pos hyn'_nonpos).2
  intro t ht; refine ⟨div_pos (hy_pos t ⟨by linarith [ht.1], ht.2⟩) hy0_pos, ?_⟩
  suffices hle : yn t ≤ zn t by simpa only [zn, yn, one_div_mul_eq_div] using hle
  by_contra! hlt
  have ht_pos : 0 < t := ht.1.lt_of_ne' fun h0 ↦ by subst h0; linarith [hzn0, hyn0]
  have hzn_cont_0t : ContinuousOn zn (Icc 0 t) :=
    hzn.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith)))
  obtain ⟨b, hb_pos, hbt, hzn_nn, hzn_lt_yn⟩ :
      ∃ b, 0 < b ∧ b ≤ t ∧ (∀ r ∈ Icc 0 b, 0 ≤ zn r) ∧ zn b < yn b := by
    by_cases hall : ∀ r ∈ Icc 0 t, 0 ≤ zn r
    · exact ⟨t, ht_pos, le_rfl, hall, hlt⟩
    · push Not at hall; obtain ⟨r₁, hr₁, hneg⟩ := hall
      let N := Icc 0 t ∩ zn ⁻¹' Iic 0
      have hN_bdd : BddBelow N := bddBelow_Icc.mono inter_subset_left
      have hb_mem : sInf N ∈ N := (hzn_cont_0t.preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Iic).csInf_mem ⟨r₁, hr₁, hneg.le⟩ hN_bdd
      have hb_pos : 0 < sInf N := hb_mem.1.1.lt_of_ne' fun h0 ↦ by
        have hz0_le : zn 0 ≤ 0 := h0 ▸ (hb_mem.2 : zn (sInf N) ≤ 0); linarith [hzn0]
      have h_pos_ico : ∀ r ∈ Ico 0 (sInf N), 0 ≤ zn r := fun r hr ↦ le_of_not_gt fun hr_neg ↦
        not_lt_of_ge (csInf_le hN_bdd ⟨⟨hr.1, hr.2.le.trans hb_mem.1.2⟩, hr_neg.le⟩) hr.2
      refine ⟨sInf N, hb_pos, hb_mem.1.2, fun r hr ↦ ?_,
        (hb_mem.2 : zn (sInf N) ≤ 0).trans_lt
          (hyn_pos _ ⟨by linarith [hb_mem.1.1], hb_mem.1.2.trans_lt ht.2⟩)⟩
      rcases hr.2.eq_or_lt with rfl | hrb
      · exact le_right_of_continuousOn_Ico hb_pos continuousOn_const
          (hzn_cont_0t.mono (Icc_subset_Icc_right hb_mem.1.2)) h_pos_ico
      · exact h_pos_ico r ⟨hr.1, hrb⟩
  have heq := eqOn_of_delaySol_subharmonic hyn hzn le_rfl hb_pos (hbt.trans ht.2.le) hP hT hyn_pos
    hyn_anti h_hist_all hzn_nn (hzn0.trans hyn0.symm) hzn_lt_yn.le h_deriv_all
  linarith [heq ⟨hb_pos.le, le_rfl⟩]

private lemma delayCos_le_sol_from {p τ x : ℝ → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hx : IsDelayEqSolFrom p τ x 0) (hp : ∀ᵐ t ∂volume.restrict (Ici 0), |p t| ≤ 1)
    (hτ : ∀ᵐ t ∂volume.restrict (Ici 0), τ t ≤ Δ) (hx0 : x 0 = 1)
    (hx_hist : ∀ t ∈ Icc (-maxDelay τ 0) 0, |x t| ≤ 1)
    (hx'0 : 0 ≤ derivWithin x (Ici (-maxDelay τ 0)) 0) :
    ∀ t ∈ Ico 0 (delayFirstZero Δ), 0 < delayCos Δ t ∧ delayCos Δ t ≤ x t := by
  have hθ_pos : 0 < delayFirstZero Δ :=
    (Real.sqrt_pos.mpr (by norm_num)).trans_le (sqrt_two_le_delayFirstZero hΔ)
  have hcomp := div_le_div_of_delaySturmComparison hx (delayCos_isDelayEqSolFrom hΔ) hθ_pos hp hτ
    (fun _ ht ↦ delayCos_pos_of_lt_delayFirstZero hΔ ht.2)
    (fun t ht ↦ by rw [derivWithin_delayCos_Ici_one hΔ ht.1, delayCosDeriv_of_nonpos hΔ ht.2])
    (by linarith)
    (fun _ t ht ↦ by
      rw [hx0, delayCos_zero hΔ, div_one, div_one, delayCos_of_nonpos hΔ ht.2]; exact hx_hist t ht)
    (fun _ ↦ by
      rw [hx0, delayCos_zero hΔ, div_one, div_one,
        derivWithin_delayCos_Ici_one hΔ (mem_Ici.mpr (by rw [maxDelay_const hΔ 0]; linarith)),
        delayCosDeriv_zero hΔ]; exact hx'0)
  intro t ht; simpa [delayCos_zero hΔ, hx0] using hcomp t ht

/-- **Descent from a maximum on $[0, \vartheta_{\tau_m}]$**: if $x$ solves
$x''(t) + p(t) x(t - \tau(t)) = 0$ on $[0, \vartheta_{\tau_m}]$ with $\mathrm{ess\,sup} |p| \le 1$,
$|x(t)| \le x(0) = 1$ on $[-\tau_m, 0]$, and $x'(0) \ge 0$, then
$0 < r_{\tau_m}(t) \le x(t)$ on $[0, \vartheta_{\tau_m})$, and any zero
$z_0 \in [0, \vartheta_{\tau_m}]$ of $x$ satisfies $\sqrt{2} \le \vartheta_{\tau_m} \le z_0$. -/
theorem delayCos_le_of_max_history_onIcc {p τ x : ℝ → ℝ}
    (hx : IsDelayEqSolOnIcc p τ x 0 (delayFirstZero (maxDelay τ 0)))
    (hp : essSup (fun t ↦ |p t|) volume ≤ 1) (hx0 : x 0 = 1)
    (hx_hist : ∀ t ∈ Icc (-maxDelay τ 0) 0, |x t| ≤ 1)
    (hx'0 : 0 ≤ derivWithin x (Ici (-maxDelay τ 0)) 0) :
    (∀ t ∈ Ico 0 (delayFirstZero (maxDelay τ 0)),
      0 < delayCos (maxDelay τ 0) t ∧ delayCos (maxDelay τ 0) t ≤ x t) ∧
    ∀ z₀ ∈ Icc 0 (delayFirstZero (maxDelay τ 0)), x z₀ = 0 →
      Real.sqrt 2 ≤ delayFirstZero (maxDelay τ 0) ∧ delayFirstZero (maxDelay τ 0) ≤ z₀ := by
  set Δ := maxDelay τ 0
  have hΔ := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg 0
  have hθ_ge := sqrt_two_le_delayFirstZero hΔ; have hθ_nn := delayFirstZero_nonneg hΔ
  obtain ⟨x_ext, hx_ext, heq_on, hderiv_on⟩ := hx.exists_isDelayEqSolFrom_eqOn
  rw [zero_sub] at heq_on hderiv_on
  have hmain : ∀ t ∈ Ico 0 (delayFirstZero Δ), 0 < delayCos Δ t ∧ delayCos Δ t ≤ x t :=
    fun t ht ↦ by
      have hc := delayCos_le_sol_from hΔ hx_ext
        (ae_restrict_of_ae ((essSup_abs_le_iff hx.memLp_p zero_le_one).mp hp))
        (ae_le_maxDelay hx.memLp_delay 0) ((heq_on ⟨by linarith, hθ_nn⟩).trans hx0)
        (fun s hs ↦ by rw [heq_on ⟨hs.1, hs.2.trans hθ_nn⟩]; exact hx_hist s hs)
        (by rw [hderiv_on ⟨by linarith, hθ_nn⟩]; exact hx'0) t ht
      rwa [heq_on ⟨by linarith [ht.1], ht.2.le⟩] at hc
  refine ⟨hmain, fun z₀ hz₀ hxz₀ ↦ ⟨hθ_ge, ?_⟩⟩
  by_contra! hlt; linarith [(hmain z₀ ⟨hz₀.1, hlt⟩).1, (hmain z₀ ⟨hz₀.1, hlt⟩).2]

/-- **Global descent from a maximum**: if $x$ solves $x''(t) + p(t) x(t - \tau(t)) = 0$ on
$[0, +\infty)$ with $\mathrm{ess\,sup} |p| \le 1$, $|x(t)| \le x(0) = 1$ on $[-\tau_m, 0]$, and
$x'(0) \ge 0$, then $0 < r_{\tau_m}(t) \le x(t)$ on $[0, \vartheta_{\tau_m})$, and every zero
$z_0 \ge 0$ of $x$ satisfies $\sqrt{2} \le \vartheta_{\tau_m} \le z_0$. -/
theorem delayCos_le_of_max_history {p τ x : ℝ → ℝ}
    (hx : IsDelayEqSolFrom p τ x 0) (hp : essSup (fun t ↦ |p t|) volume ≤ 1) (hx0 : x 0 = 1)
    (hx_hist : ∀ t ∈ Icc (-maxDelay τ 0) 0, |x t| ≤ 1)
    (hx'0 : 0 ≤ derivWithin x (Ici (-maxDelay τ 0)) 0) :
    (∀ t ∈ Ico 0 (delayFirstZero (maxDelay τ 0)),
      0 < delayCos (maxDelay τ 0) t ∧ delayCos (maxDelay τ 0) t ≤ x t) ∧
    ∀ z₀ ≥ 0, x z₀ = 0 →
      Real.sqrt 2 ≤ delayFirstZero (maxDelay τ 0) ∧ delayFirstZero (maxDelay τ 0) ≤ z₀ := by
  have hΔ := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg 0
  have hon := delayCos_le_of_max_history_onIcc
    (hx.isDelayEqSolOnIcc (delayFirstZero_nonneg hΔ)) hp hx0 hx_hist hx'0
  refine ⟨hon.1, fun z₀ hz₀ hxz₀ ↦ ⟨sqrt_two_le_delayFirstZero hΔ, ?_⟩⟩
  by_contra! hlt; linarith [(hon.1 z₀ ⟨hz₀, hlt⟩).1, (hon.1 z₀ ⟨hz₀, hlt⟩).2]

/-! ### Backward delay Sturm comparison and autonomous upper bound -/

/-- **Backward delay Sturm comparison theorem**: if $y$ solves $y''(t) + P(t) y(t - T(t)) = 0$ and
$z$ solves $z''(t) + p(t) z(t - \tau(t)) = 0$ on $[0, +\infty)$ with $|p| \le P$ and $\tau \le T$
almost everywhere on $[0, +\infty)$, $y > 0$ on $[-T_m, b)$ ($b > 0$), $y' \le 0$ on $[-T_m, 0]$,
$|z(t)| \le y(t)$ on $[-\tau_m, 0]$, and $|z(b)| = y(b)$, then $|z(t)| \le y(t)$ for all
$t \in [0, b]$. -/
theorem abs_le_of_delayBackwardComparison {P T y p τ z : ℝ → ℝ} {b : ℝ}
    (hy : IsDelayEqSolFrom P T y 0) (hz : IsDelayEqSolFrom p τ z 0) (hb : 0 < b)
    (hP : ∀ᵐ t ∂volume.restrict (Ici 0), |p t| ≤ P t)
    (hT : ∀ᵐ t ∂volume.restrict (Ici 0), τ t ≤ T t)
    (hy_pos : ∀ t ∈ Ico (-maxDelay T 0) b, 0 < y t)
    (hy'_nonpos : ∀ t ∈ Icc (-maxDelay T 0) 0, derivWithin y (Ici (-maxDelay T 0)) t ≤ 0)
    (h_hist : ∀ t ∈ Icc (-maxDelay τ 0) 0, |z t| ≤ y t) (h_end : |z b| = y b) :
    ∀ t ∈ Icc 0 b, |z t| ≤ y t := by
  by_contra! hcontra; obtain ⟨ξ, hξ_mem, hξ_gt⟩ := hcontra
  have hτm_nn := maxDelay_nonneg hz.memLp_delay hz.delay_nonneg 0
  have hTm_nn := maxDelay_nonneg hy.memLp_delay hy.delay_nonneg 0
  have hτ_le_T := maxDelay_mono_ae hz.delay_nonneg hy.memLp_delay hT
  have hξ_lt_b : ξ < b := hξ_mem.2.lt_of_ne fun hb_eq ↦ by subst hb_eq; linarith [h_end]
  let A : Set ℝ := {t ∈ Ico (-maxDelay τ 0) b | y t < |z t|}
  have hξA : ξ ∈ A := ⟨⟨by linarith [hξ_mem.1], hξ_lt_b⟩, hξ_gt⟩
  have hA_pos : ∀ t ∈ A, 0 < t := fun t ht ↦ by
    by_contra! hle; linarith [h_hist t ⟨ht.1.1, hle⟩, ht.2]
  have hA_bdd : BddBelow A := ⟨0, fun t ht ↦ (hA_pos t ht).le⟩
  let a := sInf A
  have ha0 : 0 ≤ a := le_csInf ⟨ξ, hξA⟩ fun t ht ↦ (hA_pos t ht).le
  have ha_le_ξ : a ≤ ξ := csInf_le hA_bdd hξA; have ha_lt_b : a < b := ha_le_ξ.trans_lt hξ_lt_b
  have hya_pos : 0 < y a := hy_pos a ⟨by linarith, ha_lt_b⟩
  have hya_le_za : y a ≤ |z a| := by
    by_contra! hlt
    have hc_diff : ContinuousWithinAt (fun t ↦ y t - |z t|) (Ioi a) a :=
      ((((sol0_cont hy).mono fun _ hr ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hr])).sub
        ((sol0_cont hz).abs.mono fun _ hr ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hr]))) a
        self_mem_Ici).mono Ioi_subset_Ici_self
    exact not_eventually_nhdsGT_compl ⟨ξ, hξA⟩ hA_bdd (fun haA ↦ not_lt_of_ge hlt.le haA.2)
      ((hc_diff.tendsto.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))).mono
        fun _ ht htA ↦ by linarith [mem_Ioi.mp ht, htA.2])
  have h_le_up_to_a : ∀ t ∈ Icc (-maxDelay τ 0) a, |z t| ≤ y t := fun t ht ↦ by
    rcases ht.2.eq_or_lt with hta_eq | hta
    · rw [hta_eq]
      rcases ha0.eq_or_lt with h0a | ha_pos
      · rw [← h0a]; exact h_hist 0 ⟨by linarith, le_rfl⟩
      · exact le_right_of_continuousOn_Ico ha_pos (sol0_cont_Icc hz (by linarith)).abs
          (sol0_cont_Icc hy (by linarith)) fun r hr ↦ le_of_not_gt fun hgt ↦
            not_lt_of_ge (csInf_le hA_bdd ⟨⟨by linarith [hr.1], hr.2.trans ha_lt_b⟩, hgt⟩) hr.2
    · exact le_of_not_gt fun hgt ↦
        not_lt_of_ge (csInf_le hA_bdd ⟨⟨ht.1, hta.trans ha_lt_b⟩, hgt⟩) hta
  have hza_eq : |z a| = y a := le_antisymm (h_le_up_to_a a ⟨by linarith, le_rfl⟩) hya_le_za
  obtain ⟨z₁, hz₁, hz₁_abs, hz₁a_eq⟩ :
      ∃ z₁, IsDelayEqSolFrom p τ z₁ 0 ∧ (∀ t, |z₁ t| = |z t|) ∧ z₁ a = y a := by
    rcases le_or_gt 0 (z a) with h | h
    · exact ⟨z, hz, fun _ ↦ rfl, (abs_of_nonneg h).symm.trans hza_eq⟩
    · exact ⟨_, hz.neg, fun t ↦ abs_neg (z t), by rw [← hza_eq, abs_of_neg h]⟩
  have hderiv_a_le :
      derivWithin y (Ici (-maxDelay T 0)) a ≤ derivWithin z₁ (Ici (-maxDelay τ 0)) a := by
    by_contra! hlt_d
    have hdiff_d : HasDerivWithinAt (fun t ↦ y t - z₁ t)
        (derivWithin y (Ici (-maxDelay T 0)) a - derivWithin z₁ (Ici (-maxDelay τ 0)) a)
        (Ioi a) a :=
      ((sol0_hdw hy (by linarith)).mono fun _ hr ↦ mem_Ici.mpr (by linarith [mem_Ioi.mp hr])).sub
        ((sol0_hdw hz₁ (by linarith)).mono fun _ hr ↦ mem_Ici.mpr (by linarith [mem_Ioi.mp hr]))
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : a ∉ Ioi a)] at hdiff_d
    have hc_z₁a : ContinuousWithinAt z₁ (Ioi a) a :=
      (sol0_cont hz₁ a (mem_Ici.mpr (by linarith))).mono
        fun _ hr ↦ mem_Ici.mpr (by linarith [mem_Ioi.mp hr])
    refine not_eventually_nhdsGT_compl ⟨ξ, hξA⟩ hA_bdd (fun haA ↦ by linarith [haA.2, hza_eq]) ?_
    filter_upwards [self_mem_nhdsWithin, hdiff_d.eventually (Ioi_mem_nhds (sub_pos.mpr hlt_d)),
      hc_z₁a.tendsto.eventually (Ioi_mem_nhds (hz₁a_eq ▸ hya_pos))]
      with t hat hslope hz₁t_pos htA
    have hs : 0 < slope (fun r ↦ y r - z₁ r) a t := mem_Ioi.mp hslope
    rw [slope_def_field, hz₁a_eq, sub_self, sub_zero,
      div_pos_iff_of_pos_right (sub_pos.mpr (mem_Ioi.mp hat))] at hs
    have hz₁t_eq : |z t| = z₁ t := by rw [← hz₁_abs t, abs_of_pos (mem_Ioi.mp hz₁t_pos)]
    linarith [htA.2]
  obtain ⟨hy'_np_all, hy_anti⟩ := majorant_deriv_nonpos_and_antitoneOn hb hy
    (hP.mono fun _ ht ↦ (abs_nonneg _).trans ht) hy_pos hy'_nonpos
  have hz_a : IsDelayEqSolFrom (fun t ↦ p (t + a)) (fun t ↦ τ (t + a)) (fun t ↦ z₁ (t + a)) 0 := by
    simpa [sub_self] using (hz₁.mono ha0).shift a
  have hy_a : IsDelayEqSolFrom (fun t ↦ P (t + a)) (fun t ↦ T (t + a)) (fun t ↦ y (t + a)) 0 := by
    simpa [sub_self] using (hy.mono ha0).shift a
  have hmax_τa : maxDelay (fun t ↦ τ (t + a)) 0 = maxDelay τ a := by
    simpa [zero_add] using maxDelay_shift τ a 0
  have hmax_Ta : maxDelay (fun t ↦ T (t + a)) 0 = maxDelay T a := by
    simpa [zero_add] using maxDelay_shift T a 0
  have hτa_le := maxDelay_anti hz.memLp_delay hz.delay_nonneg ha0
  have hTa_le := maxDelay_anti hy.memLp_delay hy.delay_nonneg ha0
  have hdy_shift := derivWithin_add_right_Ici (f := y) (s₀ := -maxDelay T 0) (s := -maxDelay T a)
    (a := a) (by linarith) fun _ hu ↦ sol0_hdw hy hu
  have hdz_shift := derivWithin_add_right_Ici (f := z₁) (s₀ := -maxDelay τ 0) (s := -maxDelay τ a)
    (a := a) (by linarith) fun _ hu ↦ sol0_hdw hz₁ hu
  have hsturm := div_le_div_of_delaySturmComparison hz_a hy_a (sub_pos.mpr ha_lt_b)
    (ae_restrict_Ici_shift_nonneg ha0 hP) (ae_restrict_Ici_shift_nonneg ha0 hT)
    (fun t ht ↦ by
      rw [hmax_Ta] at ht; exact hy_pos (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht ↦ by
      rw [hmax_Ta] at ht ⊢; rw [hdy_shift t ht.1]
      exact hy'_np_all (t + a) ⟨by linarith [ht.1], by linarith [ht.2, ha_lt_b]⟩)
    (by rw [zero_add, hz₁a_eq]; exact hya_pos.ne')
    (fun _ t ht ↦ by
      rw [hmax_τa] at ht; rw [zero_add, hz₁a_eq, abs_div, abs_of_pos hya_pos, hz₁_abs]
      exact div_le_div_of_nonneg_right
        (h_le_up_to_a (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩) hya_pos.le)
    (fun _ ↦ by
      rw [hmax_Ta, hmax_τa, hdy_shift 0 (mem_Ici.mpr (neg_nonpos.mpr
          (maxDelay_nonneg hy.memLp_delay hy.delay_nonneg a))),
        hdz_shift 0 (mem_Ici.mpr (neg_nonpos.mpr
          (maxDelay_nonneg hz₁.memLp_delay hz₁.delay_nonneg a))), zero_add, hz₁a_eq]
      exact div_le_div_of_nonneg_right hderiv_a_le hya_pos.le)
  have hy_le_z₁ : ∀ s ∈ Ico a b, y s ≤ z₁ s := fun s hs ↦ by
    have hc := (hsturm (s - a) ⟨sub_nonneg.mpr hs.1, sub_lt_sub_right hs.2 a⟩).2
    rwa [sub_add_cancel, zero_add, hz₁a_eq, div_le_div_iff_of_pos_right hya_pos] at hc
  have hyb_le_z₁b := le_right_of_continuousOn_Ico ha_lt_b (sol0_cont_Icc hy (by linarith))
    (sol0_cont_Icc hz₁ (by linarith)) hy_le_z₁
  have hz₁b_nn : 0 ≤ z₁ b := (by rw [← h_end]; exact abs_nonneg _ : 0 ≤ y b).trans hyb_le_z₁b
  have hz₁b_eq : z₁ b = y b := by
    have habs : |z₁ b| = y b := (hz₁_abs b).trans h_end; rwa [abs_of_nonneg hz₁b_nn] at habs
  have hz₁_nn : ∀ s ∈ Icc a b, 0 ≤ z₁ s := fun s hs ↦ by
    rcases hs.2.eq_or_lt with rfl | hlt_b
    · exact hz₁b_nn
    · exact (hy_pos s ⟨by linarith [hs.1], hlt_b⟩).le.trans (hy_le_z₁ s ⟨hs.1, hlt_b⟩)
  have heq := eqOn_of_delaySol_subharmonic hy hz₁ ha0 ha_lt_b le_rfl hP hT hy_pos hy_anti
    (fun t ht ↦ by rw [hz₁_abs]; exact h_le_up_to_a t ht) hz₁_nn hz₁a_eq hz₁b_eq.le hderiv_a_le
  have habs_ξ : |z ξ| = y ξ := by
    rw [← hz₁_abs ξ, heq ⟨ha_le_ξ, hξ_lt_b.le⟩, abs_of_pos (hy_pos ξ ⟨by linarith, hξ_lt_b⟩)]
  linarith [hξ_gt]

/-- **Autonomous upper bound on $[0, \vartheta_\Delta]$**: for $\Delta \ge 0$, every solution $x$
of $x''(t) + p(t) x(t - \tau(t)) = 0$ on $[0, \vartheta_\Delta]$ satisfying
$\mathrm{ess\,sup} |p| \le 1$, $\tau_m \le \Delta$, and $x(\vartheta_\Delta) = 0$ obeys
$|x(t)| \le (\sup_{u \in [-\tau_m, 0]} |x(u)|) r_\Delta(t)$ on $[0, \vartheta_\Delta]$. -/
theorem abs_le_max_mul_delayCos_onIcc {p τ x : ℝ → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hx : IsDelayEqSolOnIcc p τ x 0 (delayFirstZero Δ))
    (hp : essSup (fun t ↦ |p t|) volume ≤ 1) (hτ : maxDelay τ 0 ≤ Δ)
    (hx_zero : x (delayFirstZero Δ) = 0) :
    ∀ t ∈ Icc 0 (delayFirstZero Δ),
      |x t| ≤ sSup ((fun u ↦ |x u|) '' Icc (-maxDelay τ 0) 0) * delayCos Δ t := by
  have hτm_nn := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg 0
  have hθ_pos : 0 < delayFirstZero Δ :=
    (Real.sqrt_pos.mpr (by norm_num)).trans_le (sqrt_two_le_delayFirstZero hΔ)
  obtain ⟨x_ext, hx_ext, heq_on, _⟩ := hx.exists_isDelayEqSolFrom_eqOn; rw [zero_sub] at heq_on
  set M := sSup ((fun u ↦ |x u|) '' Icc (-maxDelay τ 0) 0)
  have hx_cont_hist : ContinuousOn (fun u ↦ |x u|) (Icc (-maxDelay τ 0) 0) :=
    (sol0_cont_Icc hx_ext le_rfl).abs.congr fun u hu ↦
      congrArg abs (heq_on ⟨hu.1, hu.2.trans hθ_pos.le⟩).symm
  have hbdd := (isCompact_Icc.image_of_continuousOn hx_cont_hist).bddAbove
  have hle_M : ∀ u ∈ Icc (-maxDelay τ 0) 0, |x u| ≤ M := fun u hu ↦ le_csSup hbdd ⟨u, hu, rfl⟩
  have hM_nn : 0 ≤ M := (abs_nonneg (x 0)).trans (hle_M 0 ⟨by linarith, le_rfl⟩)
  have hP : ∀ᵐ t ∂volume.restrict (Ici 0), |p t| ≤ 1 :=
    ae_restrict_of_ae ((essSup_abs_le_iff hx.memLp_p zero_le_one).mp hp)
  have hT := (maxDelay_le_iff hx.memLp_delay hx.delay_nonneg hΔ).mp hτ
  have h_eps : ∀ ε > 0, ∀ t ∈ Icc 0 (delayFirstZero Δ), |x t| ≤ (M + ε) * delayCos Δ t :=
    fun ε hε t ht ↦ by
      have hcomp := abs_le_of_delayBackwardComparison
        ((delayCos_isDelayEqSolFrom hΔ).const_mul (M + ε)) hx_ext hθ_pos hP hT
        (fun _ hs ↦ mul_pos (by linarith) (delayCos_pos_of_lt_delayFirstZero hΔ hs.2))
        (fun s hs ↦ by
          rw [derivWithin_delayCos_Ici hΔ hs.1, delayCosDeriv_of_nonpos hΔ hs.2, mul_zero])
        (fun s hs ↦ by
          rw [heq_on ⟨hs.1, hs.2.trans hθ_pos.le⟩, delayCos_of_nonpos hΔ hs.2, mul_one]
          exact (hle_M s hs).trans (by linarith))
        (by rw [heq_on ⟨by linarith, le_rfl⟩, hx_zero, delayCos_delayFirstZero hΔ, abs_zero,
          mul_zero])
      simpa [heq_on ⟨by linarith [ht.1], ht.2⟩] using hcomp t ht
  intro t ht
  rcases (delayCos_nonneg_of_le_delayFirstZero hΔ ht.2).eq_or_lt with h0 | hpos
  · simpa [← h0] using h_eps 1 zero_lt_one t ht
  · by_contra! hgt
    let ε := (|x t| - M * delayCos Δ t) / (2 * delayCos Δ t)
    have hle := h_eps ε (div_pos (sub_pos.mpr hgt) (by positivity)) t ht
    have hcalc : (M + ε) * delayCos Δ t = (|x t| + M * delayCos Δ t) / 2 := by
      dsimp [ε]; field_simp [hpos.ne']; ring
    linarith

/-- **Global-solution autonomous upper bound on $[0, \vartheta_\Delta]$**: for $\Delta \ge 0$,
every global solution $x$ of $x''(t) + p(t) x(t - \tau(t)) = 0$ on $[0, +\infty)$ satisfying
$\mathrm{ess\,sup} |p| \le 1$, $\tau_m \le \Delta$, and $x(\vartheta_\Delta) = 0$ obeys
$|x(t)| \le (\sup_{u \in [-\tau_m, 0]} |x(u)|) r_\Delta(t)$ on $[0, \vartheta_\Delta]$. -/
theorem abs_le_max_mul_delayCos {p τ x : ℝ → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hx : IsDelayEqSolFrom p τ x 0)
    (hp : essSup (fun t ↦ |p t|) volume ≤ 1) (hτ : maxDelay τ 0 ≤ Δ)
    (hx_zero : x (delayFirstZero Δ) = 0) :
    ∀ t ∈ Icc 0 (delayFirstZero Δ),
      |x t| ≤ sSup ((fun u ↦ |x u|) '' Icc (-maxDelay τ 0) 0) * delayCos Δ t :=
  abs_le_max_mul_delayCos_onIcc hΔ (hx.isDelayEqSolOnIcc (delayFirstZero_nonneg hΔ)) hp hτ hx_zero

/-! ### Monotonicity and strict monotonicity of $\Delta \mapsto \vartheta_\Delta$ -/

private lemma delayCos_le_delayCos_of_le {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 ≤ Δ₁) (hΔ₂ : 0 ≤ Δ₂)
    (h12 : Δ₁ ≤ Δ₂) :
    ∀ t ∈ Ico 0 (delayFirstZero Δ₂), 0 < delayCos Δ₂ t ∧ delayCos Δ₂ t ≤ delayCos Δ₁ t :=
  delayCos_le_sol_from hΔ₂ (delayCos_isDelayEqSolFrom hΔ₁) (.of_forall fun _ ↦ by norm_num)
    (.of_forall fun _ ↦ h12) (delayCos_zero hΔ₁)
    (fun _ ht ↦ by rw [delayCos_of_nonpos hΔ₁ ht.2, abs_one])
    (by rw [derivWithin_delayCos_Ici_one hΔ₁ (mem_Ici.mpr (by rw [maxDelay_const hΔ₁ 0]; linarith)),
      delayCosDeriv_zero hΔ₁])

/-- The autonomous first zero $\Delta \mapsto \vartheta_\Delta$ is nonincreasing on
$[0, +\infty)$. -/
theorem antitoneOn_delayFirstZero : AntitoneOn delayFirstZero (Ici 0) := fun _ hΔ₁ _ hΔ₂ h12 ↦
  le_delayFirstZero_of_forall_ne_zero hΔ₁ fun t ht ↦
    ((delayCos_le_delayCos_of_le hΔ₁ hΔ₂ h12 t ht).1.trans_le
      (delayCos_le_delayCos_of_le hΔ₁ hΔ₂ h12 t ht).2).ne'

private lemma strictAnti_delayFirstZero_of_pos {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 < Δ₁) (h12 : Δ₁ < Δ₂)
    (hΔ₂_le : Δ₂ ≤ Real.sqrt 2) : delayFirstZero Δ₂ < delayFirstZero Δ₁ := by
  have hΔ₂_nn : 0 ≤ Δ₂ := (hΔ₁.trans h12).le
  refine (antitoneOn_delayFirstZero hΔ₁.le hΔ₂_nn h12.le).lt_of_ne fun heq ↦ ?_
  have hz₁_zero : delayCos Δ₁ (delayFirstZero Δ₂) = 0 := by
    rw [heq]; exact delayCos_delayFirstZero hΔ₁.le
  have hsup : sSup ((fun u ↦ |delayCos Δ₁ u|) '' Icc (-maxDelay (fun _ ↦ Δ₁) 0) 0) = 1 := by
    rw [maxDelay_const hΔ₁.le 0, Set.image_congr (g := fun _ ↦ (1 : ℝ))
      (fun u hu ↦ by rw [delayCos_of_nonpos hΔ₁.le hu.2, abs_one]),
      (nonempty_Icc.mpr (by linarith)).image_const, csSup_singleton]
  have hub := abs_le_max_mul_delayCos hΔ₂_nn (delayCos_isDelayEqSolFrom hΔ₁.le)
    (by rw [essSup_abs_const]; norm_num) (by rw [maxDelay_const hΔ₁.le 0]; exact h12.le) hz₁_zero
  let t₀ := min Δ₂ (2 * Δ₁); have ht₀_gt : Δ₁ < t₀ := lt_min h12 (by linarith)
  have ht₀_nn : 0 ≤ t₀ := (hΔ₁.trans ht₀_gt).le; have ht₀_le_Δ₂ : t₀ ≤ Δ₂ := min_le_left _ _
  have hge := (le_abs_self _).trans <| by
    simpa [hsup] using hub t₀ ⟨ht₀_nn, ht₀_le_Δ₂.trans (hΔ₂_le.trans
      (sqrt_two_le_delayFirstZero hΔ₂_nn))⟩
  rw [delayCos_of_Icc_delay_two_mul_delay ht₀_gt.le (min_le_right _ _),
    delayCos_of_le_delay ht₀_nn ht₀_le_Δ₂] at hge
  linarith [pow_pos (sub_pos.mpr ht₀_gt) 4]

/-- On $[0, \sqrt{2}]$, the autonomous first zero $\Delta \mapsto \vartheta_\Delta$ is strictly
decreasing from $\pi / 2$ to $\sqrt{2}$. -/
theorem strictAntiOn_delayFirstZero : StrictAntiOn delayFirstZero (Icc 0 (Real.sqrt 2)) :=
  fun Δ₁ hΔ₁ Δ₂ hΔ₂ h12 ↦ by
    rcases hΔ₁.1.eq_or_lt with rfl | hΔ₁_pos
    · exact (strictAnti_delayFirstZero_of_pos (Δ₁ := Δ₂ / 2) (by linarith) (by linarith)
        hΔ₂.2).trans_le (antitoneOn_delayFirstZero (mem_Ici.mpr le_rfl)
        (mem_Ici.mpr (by linarith)) (by linarith))
    · exact strictAnti_delayFirstZero_of_pos hΔ₁_pos h12 hΔ₂.2

end Papers.arxiv_2306_13228
