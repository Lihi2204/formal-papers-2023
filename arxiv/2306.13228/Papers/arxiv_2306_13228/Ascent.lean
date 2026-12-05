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

public import Papers.arxiv_2306_13228.AscentIterates
public import Papers.arxiv_2306_13228.Descent

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Reversed-Time Ascent Comparison, Regularity of $\Psi(\rho, \Delta)$, and Critical Delay $\gamma$

This module establishes the minimal ascent distance from a zero to an extremum for solutions of
$x''(t) + p(t) x(t - \tau(t)) = 0$ via reversed-time comparison against the limiting profile
$y_{\rho, \Delta}$, derives the semicycle extremum location lower bound, proves joint monotonicity,
strict monotonicity in $\rho$ (for $\Delta > 0$), joint continuity, and boundary evaluations of
$\Psi(\rho, \Delta)$, and constructs the unique critical fixed point $\gamma \in [\sqrt{2}, \pi/2]$
solving $\Psi(1, \gamma) = \gamma$.

All declarations are proved under standard Lean axioms.

## Main declarations

- `ascentPsi_le_and_le_ascentProfile_onIcc`, `ascentPsi_le_and_le_ascentProfile`: minimal ascent
  time $\Psi(\rho, \Delta) \le A$ and profile bound $x(t) \le y_{\rho, \Delta}(-t)$ on
  $[0, \Psi(\rho, \Delta)]$.
- `ascentPsi_le_sub_of_isSemicycleFrom_at`, `ascentPsi_le_sub_of_isSemicycleFrom`: semicycle
  extremum distance bound $w - a \ge \Psi(\rho / \sup_{[a, b]} |x|, \Delta)$.
- `ascentForcing_mono`, `ascentProfile_mono`, `ascentPsi_anti`, `antitoneOn_ascentPsi_delay`,
  `antitoneOn_ascentPsi_rho`, `strictAntiOn_ascentPsi_rho`, `continuousOn_ascentPsi_rho`,
  `continuousOn_ascentPsi_delay`, `ascentProfile_zero_delay`, `ascentPsi_zero_delay`,
  `ascentProfile_one_of_two_mul_sqrt_two_le`, `ascentPsi_one_of_two_mul_sqrt_two_le`,
  `sqrt_two_le_ascentPsi_one`: monotonicity, strict monotonicity, continuity, and closed-form
  boundary evaluations of $\Psi$ and $y_{\rho, \Delta}$.
- `existsUnique_ascentPsi_one_fixedPoint`, `criticalDelayGamma`, `criticalDelayGamma_nonneg`,
  `criticalDelayGamma_pos`, `criticalDelayGamma_mem_Icc`, `ascentPsi_one_criticalDelayGamma`,
  `eq_criticalDelayGamma_iff`, `lt_ascentPsi_one_of_lt_criticalDelayGamma`,
  `ascentPsi_one_lt_of_criticalDelayGamma_lt`: unique fixed point $\Psi(1, \gamma) = \gamma$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.13228v1`):

- `\label{Theorem10.28}`, `\label{2.30}` (`main.tex:843–889`):
  `ascentPsi_le_and_le_ascentProfile_onIcc`, `ascentPsi_le_and_le_ascentProfile`.
- `\label{Corollary5.41}` (`main.tex:891–902`): `ascentPsi_le_sub_of_isSemicycleFrom_at`,
  `ascentPsi_le_sub_of_isSemicycleFrom`.
- `\label{Lemma2.47}`, `\label{2.53}` (`main.tex:904–1060`): monotonicity, strict decrease in
  $\rho$, continuity in $\rho$ and $\Delta$, $\Psi(\rho, 0) = \pi / 2$, and
  $\Psi(1, \Delta) = \sqrt{2}$ for $\Delta \ge 2\sqrt{2}$.
- `\label{Remark5.53}`, `\label{12.53}`, `\label{5.56}` (`main.tex:1270–1281`):
  `existsUnique_ascentPsi_one_fixedPoint`, `criticalDelayGamma`, and fixed-point comparison.
-/

public section

namespace Papers.arxiv_2306_13228

open Filter Function MeasureTheory Set
open scoped NNReal Topology

/-! ### Private calculus, gluing, and delay-cosine helpers -/

private lemma nonpos_of_uIcc_zero {a b x : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) (hx : x ∈ uIcc a b) :
    x ≤ 0 := by
  rcases le_total a b with h | h <;> [rw [uIcc_of_le h] at hx; rw [uIcc_of_ge h] at hx] <;>
    linarith [hx.2]

private lemma doubleIntegral_eq_single_aux {g : ℝ → ℝ} (hg : ContinuousOn g (Iic 0)) {a w : ℝ}
    (ha : a ≤ 0) (hw : w ≤ 0) :
    (∫ s in a..w, ∫ v in a..s, g v) = ∫ v in a..w, (w - v) * g v := by
  let g0 : ℝ → ℝ := fun x ↦ g (min x 0)
  have hg0 : Continuous g0 :=
    hg.comp_continuous (continuous_id.min continuous_const) fun x ↦ min_le_right x 0
  let Ga : ℝ → ℝ := fun s ↦ ∫ v in a..s, g0 v
  have hGa_d : ∀ s : ℝ, HasDerivAt Ga (g0 s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hg0.intervalIntegrable a s)
      (hg0.stronglyMeasurableAtFilter volume (𝓝 s)) hg0.continuousAt
  have hGa_c : Continuous Ga := continuous_iff_continuousAt.mpr fun s ↦ (hGa_d s).continuousAt
  have hLin_c : Continuous (fun s ↦ (s - w) * g0 s) := (continuous_id.sub continuous_const).mul hg0
  have hphi_d : ∀ s ∈ uIcc a w,
      HasDerivAt (fun u ↦ (u - w) * Ga u) (Ga s + (s - w) * g0 s) s := fun s _ ↦ by
    simpa [one_mul] using ((hasDerivAt_id' s).sub_const w).fun_mul (hGa_d s)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hphi_d
    ((hGa_c.add hLin_c).intervalIntegrable a w)
  have hsplit := intervalIntegral.integral_add (μ := volume) (hGa_c.intervalIntegrable a w)
    (hLin_c.intervalIntegrable a w)
  have hz : (w - w) * Ga w - (a - w) * Ga a = 0 := by simp [Ga]
  have h1 : (∫ s in a..w, ∫ v in a..s, g v) = ∫ s in a..w, Ga s :=
    intervalIntegral.integral_congr fun s hs ↦ intervalIntegral.integral_congr fun v hv ↦ by
      simp [g0, min_eq_left (nonpos_of_uIcc_zero ha (nonpos_of_uIcc_zero ha hw hs) hv)]
  have h2 : (∫ v in a..w, (w - v) * g v) = -∫ s in a..w, (s - w) * g0 s := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun v hv ↦ by
      simp only [g0, min_eq_left (nonpos_of_uIcc_zero ha hw hv)]; ring
  change (∫ s in a..w, Ga s + (s - w) * g0 s) = _ at hftc hsplit
  linarith

private lemma compl_finite_ae_Icc {s : Set ℝ} (hs : s.Finite) (a b : ℝ) :
    sᶜ ∈ ae (volume.restrict (Icc a b)) := by
  rw [compl_mem_ae_iff, Measure.restrict_apply hs.measurableSet]
  exact (hs.inter_of_left _).measure_zero _

private lemma delayCos_le_one_of_le_firstZero {Δ t : ℝ} (hΔ : 0 ≤ Δ)
    (ht : t ≤ delayFirstZero Δ) : delayCos Δ t ≤ 1 := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [delayCos_of_nonpos hΔ ht0]
  · exact ((strictAntiOn_delayCos hΔ).antitoneOn ⟨le_rfl, delayFirstZero_nonneg hΔ⟩
      ⟨ht0.le, ht⟩ ht0.le).trans_eq (delayCos_zero hΔ)

private lemma antitoneOn_delayCos_Iic {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    AntitoneOn (delayCos Δ) (Iic (delayFirstZero Δ)) := by
  intro u hu v hv huv
  rcases le_or_gt v 0 with hv0 | hv0
  · rw [delayCos_of_nonpos hΔ (huv.trans hv0), delayCos_of_nonpos hΔ hv0]
  · rcases le_or_gt u 0 with hu0 | hu0
    · rw [delayCos_of_nonpos hΔ hu0]; exact delayCos_le_one_of_le_firstZero hΔ hv
    · exact (strictAntiOn_delayCos hΔ).antitoneOn ⟨hu0.le, hu⟩ ⟨hv0.le, hv⟩ huv

private lemma ac_glued_neg {h : ℝ → ℝ} {s₀ A a c : ℝ} (ha : a ≤ 0) (hA : 0 < A) (hs₀ : s₀ ≤ 0)
    (hh : AbsolutelyContinuousOnInterval h s₀ A) (hhA : h A = c) :
    AbsolutelyContinuousOnInterval (fun w ↦ if w ≤ -A then c else h (-w)) a 0 := by
  have hseg : ∀ p ∈ Icc (-A) 0,
      AbsolutelyContinuousOnInterval (fun w ↦ if w ≤ -A then c else h (-w)) p 0 := fun p hp ↦ by
    have hmaps : MapsTo (fun w : ℝ ↦ (-1 : ℝ) * w + 0) (uIcc p 0) (uIcc s₀ A) := by
      rw [uIcc_of_le hp.2, uIcc_of_le (hs₀.trans hA.le)]
      exact fun w hw ↦ ⟨by linarith [hw.2], by linarith [hp.1, hw.1]⟩
    refine (hh.comp_affine (-1) 0 hmaps).congr fun w hw ↦ ?_
    rw [uIcc_of_le hp.2] at hw
    dsimp only [Function.comp_apply]
    split_ifs with hwA
    · have hw_eq : w = -A := le_antisymm hwA (hp.1.trans hw.1)
      rw [hw_eq, show (-1 : ℝ) * -A + 0 = A by ring]; exact hhA
    · congr 1; ring
  rcases le_or_gt (-A) a with hle | hlt
  · exact hseg a ⟨hle, ha⟩
  · have hleft : AbsolutelyContinuousOnInterval
        (fun w ↦ if w ≤ -A then c else h (-w)) a (-A) :=
      ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).congr fun w hw ↦ by
        rw [uIcc_of_le hlt.le] at hw; simp [hw.2]
    exact hleft.trans (hseg (-A) ⟨le_rfl, by linarith⟩)

private lemma single_integral_max_ascentProfile {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) :
    (∫ v in (-ascentPsi ρ Δ)..0,
      (-v) * max (ascentProfile ρ Δ v) (ascentForcing ρ Δ v)) = 1 := by
  have hpsi := ascentPsi_pos hρ hΔ
  have hg_c := ContinuousOn.sup (continuousOn_ascentProfile hρ hΔ)
    (continuousOn_ascentForcing (ρ := ρ) hΔ)
  have h1 := integral_max_ascentProfile_eq_one hρ hΔ
  rw [doubleIntegral_eq_single_aux hg_c (by linarith) le_rfl] at h1
  simpa only [zero_sub] using h1

/-! ### Theorem 3: Reversed-time ascent comparison from a zero to a maximum -/

private lemma abs_le_rho_mul_delayCos_shift {p τ x : ℝ → ℝ} {ρ Δ A : ℝ}
    (hΔ : 0 ≤ Δ) (hA : 0 ≤ A)
    (hx : IsDelayEqSolOnIcc p τ x (-delayFirstZero Δ) A)
    (hp : essSup (fun t ↦ |p t|) volume ≤ 1)
    (hτ : maxDelay τ (-delayFirstZero Δ) ≤ Δ)
    (h_hist : ∀ t ∈ Icc (-Δ - delayFirstZero Δ) 0, |x t| ≤ ρ)
    (hx0 : x 0 = 0) :
    ∀ s ∈ Icc (-Δ - delayFirstZero Δ) 0,
      |x s| ≤ ρ * delayCos Δ (delayFirstZero Δ + s) := by
  set θ := delayFirstZero Δ
  have hθ_pos : 0 < θ := (Real.sqrt_pos.mpr (by norm_num)).trans_le (sqrt_two_le_delayFirstZero hΔ)
  have hτm_nn := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg (-θ)
  obtain ⟨x_ext, hx_ext, heq_on, _⟩ := hx.exists_isDelayEqSolFrom_eqOn
  intro s hs
  rcases le_or_gt s (-θ) with hsθ | hsθ
  · rw [delayCos_of_nonpos hΔ (by linarith), mul_one]; exact h_hist s hs
  · have hx_sh : IsDelayEqSolFrom (fun t ↦ p (t + -θ)) (fun t ↦ τ (t + -θ))
        (fun t ↦ x_ext (t + -θ)) 0 := by simpa using hx_ext.shift (-θ)
    have hmax_sh : maxDelay (fun t ↦ τ (t + -θ)) 0 = maxDelay τ (-θ) := by
      simpa using maxDelay_shift τ (-θ) 0
    have hub := abs_le_max_mul_delayCos hΔ hx_sh
      (by rwa [essSup_abs_shift]) (hmax_sh ▸ hτ)
      (by
        change x_ext (θ + -θ) = 0
        rw [add_neg_cancel, heq_on ⟨by linarith, hA⟩, hx0])
      (θ + s) ⟨by linarith, by linarith [hs.2]⟩
    have hsup_le : sSup ((fun u ↦ |x_ext (u + -θ)|) ''
        Icc (-maxDelay (fun t ↦ τ (t + -θ)) 0) 0) ≤ ρ := by
      rw [hmax_sh]
      refine csSup_le ((nonempty_Icc.mpr (by linarith)).image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      dsimp only
      have hu_mem : u + -θ ∈ Icc (-θ - maxDelay τ (-θ)) A :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [heq_on hu_mem]
      exact h_hist (u + -θ) ⟨by linarith [hu.1, hτ], by linarith [hu.2]⟩
    have hs_mem : s ∈ Icc (-θ - maxDelay τ (-θ)) A := ⟨by linarith, hs.2.trans hA⟩
    have hxt_eq : x_ext (θ + s + -θ) = x s := by
      rw [show θ + s + -θ = s by ring]; exact heq_on hs_mem
    rw [hxt_eq] at hub
    exact hub.trans (mul_le_mul_of_nonneg_right hsup_le
      (delayCos_nonneg_of_le_delayFirstZero hΔ (by linarith [hs.2])))

/-- **Minimal ascent time and profile upper bound on $[-\vartheta_\Delta, A]$**: if $x$ solves
$x''(t) + p(t) x(t - \tau(t)) = 0$ on $[-\vartheta_\Delta, A]$ with $\mathrm{ess\,sup}|p| \le 1$,
$\tau_m(-\vartheta_\Delta) \le \Delta$, $|x(t)| \le \rho$ on $[-\Delta - \vartheta_\Delta, 0]$,
$x(0) = 0$, $0 \le x(t) \le 1$ on $[0, A]$, $x(A) = 1$, and $x'(A) = 0$, then
$\Psi(\rho, \Delta) \le A$ and $x(t) \le y_{\rho, \Delta}(-t)$ on $[0, \Psi(\rho, \Delta)]$. -/
theorem ascentPsi_le_and_le_ascentProfile_onIcc {p τ x : ℝ → ℝ} {ρ Δ A : ℝ}
    (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (hA : 0 ≤ A)
    (hx : IsDelayEqSolOnIcc p τ x (-delayFirstZero Δ) A)
    (hp : essSup (fun t ↦ |p t|) volume ≤ 1)
    (hτ : maxDelay τ (-delayFirstZero Δ) ≤ Δ)
    (h_hist : ∀ t ∈ Icc (-Δ - delayFirstZero Δ) 0, |x t| ≤ ρ)
    (hx0 : x 0 = 0)
    (hx_bdd : ∀ t ∈ Icc 0 A, 0 ≤ x t ∧ x t ≤ 1)
    (hxA : x A = 1)
    (hx'A : derivWithin x
      (Ici (-delayFirstZero Δ - maxDelay τ (-delayFirstZero Δ))) A = 0) :
    ascentPsi ρ Δ ≤ A ∧
      ∀ t ∈ Icc 0 (ascentPsi ρ Δ), x t ≤ ascentProfile ρ Δ (-t) := by
  set θ := delayFirstZero Δ
  set s₀ := -θ - maxDelay τ (-θ)
  set dx := derivWithin x (Ici s₀)
  set Ψ := ascentPsi ρ Δ
  have hθ_pos : 0 < θ := (Real.sqrt_pos.mpr (by norm_num)).trans_le (sqrt_two_le_delayFirstZero hΔ)
  have hτm_nn := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg (-θ)
  have hs₀_neg : s₀ < 0 := by dsimp [s₀]; linarith
  have hA_pos : 0 < A := hA.lt_of_ne' fun h0 ↦ by subst h0; linarith
  have hΨ_pos : 0 < Ψ := ascentPsi_pos hρ hΔ
  have hhist_cos := abs_le_rho_mul_delayCos_shift hΔ hA hx hp hτ h_hist hx0
  let f : ℝ → ℝ := fun w ↦ if w ≤ -A then 1 else x (-w)
  let f' : ℝ → ℝ := fun w ↦ if w ≤ -A then 0 else -dx (-w)
  let f'' : ℝ → ℝ := fun w ↦ if w ≤ -A then 0 else -p (-w) * x (-w - τ (-w))
  have hf_ac : AbsolutelyContinuousOnInterval f (-Ψ) 0 :=
    ac_glued_neg (by linarith) hA_pos hs₀_neg.le hx.ac hxA
  have hf'_ac : AbsolutelyContinuousOnInterval f' (-Ψ) 0 :=
    ac_glued_neg (h := fun u ↦ -dx u) (by linarith) hA_pos hs₀_neg.le hx.ac_deriv.neg
      (by simp [dx, hx'A])
  have hf_bdd_all : ∀ w ≤ 0, 0 ≤ f w ∧ f w ≤ 1 := fun w hw ↦ by
    dsimp [f]; split_ifs with hwA
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hx_bdd (-w) ⟨by linarith, by linarith⟩
  have hnull := compl_finite_ae_Icc (by simp : ({-Ψ, -A, (0 : ℝ)} : Set ℝ).Finite) (-Ψ) 0
  have hfd_ae : ∀ᵐ w ∂volume.restrict (Icc (-Ψ) 0), HasDerivAt f (f' w) w := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hnull] with w hw hne
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hne
    rcases lt_or_gt_of_ne hne.2.1 with hlt | hgt
    · have hf'0 : f' w = 0 := by simp [f', hlt.le]
      rw [hf'0]
      exact (hasDerivAt_const w 1).congr_of_eventuallyEq
        (Filter.mem_of_superset (Iio_mem_nhds hlt) fun u hu ↦ by simp [f, hu.le])
    · have hw0 : w < 0 := hw.2.lt_of_ne hne.2.2
      have hdx_w : HasDerivAt x (dx (-w)) (-w) :=
        hx.hasDerivAt_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hd_neg : HasDerivAt (fun u ↦ x (-u)) (f' w) w :=
        (hdx_w.comp w (hasDerivAt_id' w).fun_neg).congr_deriv (by simp [f', not_le.2 hgt])
      exact hd_neg.congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioo_mem_nhds hgt hw0) fun u hu ↦ by simp [f, not_le.2 hu.1])
  have hae_fwd : ∀ᵐ t ∂volume, t ∈ Icc 0 A →
      HasDerivAt dx (-p t * x (t - τ t)) t ∧ |p t| ≤ 1 ∧ τ t ≤ Δ := by
    have h1 := (ae_restrict_iff' measurableSet_Icc).mp hx.ae_hasDerivAt
    have h2 := (essSup_abs_le_iff hx.memLp_p zero_le_one).mp hp
    have h3 := (ae_restrict_iff' measurableSet_Ici).mp
      ((maxDelay_le_iff hx.memLp_delay hx.delay_nonneg hΔ).mp hτ)
    filter_upwards [h1, h2, h3] with t ht1 ht2 ht3 ht_mem
    exact ⟨ht1 ⟨by linarith [ht_mem.1, hθ_pos], ht_mem.2⟩, ht2,
      ht3 (mem_Ici.mpr (by linarith [ht_mem.1, hθ_pos]))⟩
  have hqmp : QuasiMeasurePreserving (fun w : ℝ ↦ -w) volume volume := by
    simpa [smul_eq_mul] using
      Measure.quasiMeasurePreserving_add_smul volume (0 : ℝ) (by norm_num : (-1 : ℝ) ≠ 0)
  have hae_bwd : ∀ᵐ w ∂volume.restrict (Icc (-Ψ) 0), -w ∈ Icc 0 A →
      HasDerivAt dx (-p (-w) * x (-w - τ (-w))) (-w) ∧ |p (-w)| ≤ 1 ∧ τ (-w) ≤ Δ :=
    ae_restrict_of_ae (hqmp.ae hae_fwd)
  have hf'd_and_ineq : (∀ᵐ w ∂volume.restrict (Icc (-Ψ) 0), HasDerivAt f' (f'' w) w) ∧
      ∀ᵐ w ∂volume.restrict (Icc (-Ψ) 0),
        0 ≤ f'' w + max (sSup (f '' Icc w 0)) (ascentForcing ρ Δ w) := by
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Icc, hnull, hae_bwd] with w hw hne hbwd
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hne
      rcases lt_or_gt_of_ne hne.2.1 with hlt | hgt
      · have hf''0 : f'' w = 0 := by simp [f'', hlt.le]
        rw [hf''0]
        exact (hasDerivAt_const w 0).congr_of_eventuallyEq
          (Filter.mem_of_superset (Iio_mem_nhds hlt) fun u hu ↦ by simp [f', hu.le])
      · have hw0 : w < 0 := hw.2.lt_of_ne hne.2.2
        obtain ⟨hdx', _, _⟩ := hbwd ⟨by linarith, by linarith⟩
        have hd2 : HasDerivAt (fun u ↦ -dx (-u)) (f'' w) w :=
          ((hdx'.comp w (hasDerivAt_id' w).fun_neg).fun_neg).congr_deriv
            (by simp [f'', not_le.2 hgt])
        exact hd2.congr_of_eventuallyEq
          (Filter.mem_of_superset (Ioo_mem_nhds hgt hw0) fun u hu ↦ by simp [f', not_le.2 hu.1])
    · filter_upwards [ae_restrict_mem measurableSet_Icc, hnull, hae_bwd] with w hw hne hbwd
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hne
      rcases lt_or_gt_of_ne hne.2.1 with hlt | hgt
      · have hf''0 : f'' w = 0 := by simp [f'', hlt.le]
        rw [hf''0, zero_add]
        exact (ascentForcing_nonneg hρ.le hΔ).trans (le_max_right _ _)
      · have hw0 : w < 0 := hw.2.lt_of_ne hne.2.2
        obtain ⟨_, hp_w, hτ_w⟩ := hbwd ⟨by linarith, by linarith⟩
        have hf''_eq : f'' w = -p (-w) * x (-w - τ (-w)) := by simp [f'', not_le.2 hgt]
        rw [hf''_eq]
        have hpx_le : p (-w) * x (-w - τ (-w)) ≤ |x (-w - τ (-w))| := by
          calc
            p (-w) * x (-w - τ (-w)) ≤ |p (-w) * x (-w - τ (-w))| := le_abs_self _
            _ = |p (-w)| * |x (-w - τ (-w))| := abs_mul _ _
            _ ≤ 1 * |x (-w - τ (-w))| := mul_le_mul_of_nonneg_right hp_w (abs_nonneg _)
            _ = |x (-w - τ (-w))| := one_mul _
        set s := -w - τ (-w)
        have hτ_nn : 0 ≤ τ (-w) := hx.delay_nonneg (-w)
        rcases le_or_gt 0 s with hs0 | hs0
        · have hs_mem : s ∈ Icc 0 A := ⟨hs0, by linarith⟩
          rw [abs_of_nonneg (hx_bdd s hs_mem).1] at hpx_le
          have hfs : x s = f (-s) := by
            have hgt_s : -A < -s := by linarith
            simp [f, not_le.2 hgt_s]
          have hsup_bdd : BddAbove (f '' Icc w 0) :=
            ⟨1, by rintro _ ⟨u, hu, rfl⟩; exact (hf_bdd_all u hu.2).2⟩
          have hle_sup : x s ≤ sSup (f '' Icc w 0) := by
            rw [hfs]; exact le_csSup hsup_bdd ⟨-s, ⟨by linarith, by linarith⟩, rfl⟩
          linarith [hle_sup.trans (le_max_left _ (ascentForcing ρ Δ w))]
        · have hw_Icc : w ∈ Icc (-Δ) 0 := ⟨by linarith, hw0.le⟩
          have hs_hist : s ∈ Icc (-Δ - θ) 0 := ⟨by linarith, hs0.le⟩
          have h1 := hhist_cos s hs_hist
          have h2 : delayCos Δ (θ + s) ≤ delayCos Δ (θ - w - Δ) :=
            antitoneOn_delayCos_Iic hΔ (mem_Iic.mpr (by linarith)) (mem_Iic.mpr (by linarith))
              (by dsimp [s]; linarith)
          have h3 : ρ * delayCos Δ (θ - w - Δ) = ascentForcing ρ Δ w := by
            rw [ascentForcing_def, indicator_of_mem hw_Icc, Pi.one_apply, mul_one]
          have hle_f : |x s| ≤ ascentForcing ρ Δ w := by
            rw [← h3]; exact h1.trans (mul_le_mul_of_nonneg_left h2 hρ.le)
          linarith [hle_f.trans (le_max_right (sSup (f '' Icc w 0)) _)]
  have hcomp := le_ascentProfile_of_ae_hasDerivAt hρ hΔ hf_ac hf'_ac hfd_ae hf'd_and_ineq.1
    (fun w hw ↦ hf_bdd_all w hw.2) (by simp [f, not_le.2 (neg_lt_zero.mpr hA_pos), hx0])
    hf'd_and_ineq.2
  have hΨ_le_A : Ψ ≤ A := by
    by_contra! hlt
    have hmem : -A ∈ Icc (-Ψ) 0 := ⟨by linarith, by linarith⟩
    have hle1 : 1 ≤ ascentProfile ρ Δ (-A) := by simpa [f] using hcomp (-A) hmem
    have hlt1 : ascentProfile ρ Δ (-A) < 1 := by
      calc
        ascentProfile ρ Δ (-A) < ascentProfile ρ Δ (-Ψ) :=
          strictAntiOn_ascentProfile hρ hΔ ⟨le_rfl, by linarith⟩ hmem (by linarith)
        _ = 1 := ascentProfile_of_le_neg_ascentPsi hρ hΔ le_rfl
    linarith
  refine ⟨hΨ_le_A, fun t ht ↦ ?_⟩
  have hft : f (-t) = x t := by
    dsimp [f]; split_ifs with htA
    · have ht_eq : t = A := le_antisymm (ht.2.trans hΨ_le_A) (by linarith)
      rw [ht_eq, hxA]
    · simp
  rw [← hft]
  exact hcomp (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **Global-solution minimal ascent time and profile upper bound**: if $x$ solves
$x''(t) + p(t) x(t - \tau(t)) = 0$ on $[-\vartheta_\Delta, +\infty)$ with
$\mathrm{ess\,sup}|p| \le 1$, $\tau_m(-\vartheta_\Delta) \le \Delta$, $|x(t)| \le \rho$ on
$[-\Delta - \vartheta_\Delta, 0]$, $x(0) = 0$, $0 \le x(t) \le 1$ on $[0, A]$, $x(A) = 1$, and
$x'(A) = 0$, then $\Psi(\rho, \Delta) \le A$ and $x(t) \le y_{\rho, \Delta}(-t)$ on
$[0, \Psi(\rho, \Delta)]$. -/
theorem ascentPsi_le_and_le_ascentProfile {p τ x : ℝ → ℝ} {ρ Δ A : ℝ}
    (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (hA : 0 ≤ A)
    (hx : IsDelayEqSolFrom p τ x (-delayFirstZero Δ))
    (hp : essSup (fun t ↦ |p t|) volume ≤ 1)
    (hτ : maxDelay τ (-delayFirstZero Δ) ≤ Δ)
    (h_hist : ∀ t ∈ Icc (-Δ - delayFirstZero Δ) 0, |x t| ≤ ρ)
    (hx0 : x 0 = 0)
    (hx_bdd : ∀ t ∈ Icc 0 A, 0 ≤ x t ∧ x t ≤ 1)
    (hxA : x A = 1)
    (hx'A : deriv x A = 0) :
    ascentPsi ρ Δ ≤ A ∧
      ∀ t ∈ Icc 0 (ascentPsi ρ Δ), x t ≤ ascentProfile ρ Δ (-t) := by
  have hθ_pos : 0 < delayFirstZero Δ :=
    (Real.sqrt_pos.mpr (by norm_num)).trans_le (sqrt_two_le_delayFirstZero hΔ)
  have hτm_nn := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg (-delayFirstZero Δ)
  exact ascentPsi_le_and_le_ascentProfile_onIcc hρ hΔ hA
    (hx.isDelayEqSolOnIcc (by linarith)) hp hτ h_hist hx0 hx_bdd hxA
    ((hx.derivWithin_eq_deriv_of_gt (by linarith)).trans hx'A)

/-! ### Corollary 3: Semicycle extremum location lower bound -/

/-- **Semicycle extremum ascent bound from $a - \vartheta_\Delta$**: on any semicycle $[a, b]$ of
a solution $x$ on $[a - \vartheta_\Delta, +\infty)$ with $\mathrm{ess\,sup}|p| \le 1$,
$\tau_m(a - \vartheta_\Delta) \le \Delta$, and $|x(t)| \le \rho$ on
$[a - \Delta - \vartheta_\Delta, a]$, every point $w \in [a, b]$ attaining $\max_{[a, b]} |x|$
satisfies $\Psi(\rho / \max_{[a, b]} |x|, \Delta) \le w - a$. -/
theorem ascentPsi_le_sub_of_isSemicycleFrom_at {p τ x : ℝ → ℝ} {ρ Δ a b w : ℝ}
    (hΔ : 0 ≤ Δ) (hx : IsDelayEqSolFrom p τ x (a - delayFirstZero Δ))
    (hp : essSup (fun t ↦ |p t|) volume ≤ 1)
    (hτ : maxDelay τ (a - delayFirstZero Δ) ≤ Δ)
    (hsem : IsSemicycleFrom x (a - delayFirstZero Δ) a b)
    (hρ : ∀ t ∈ Icc (a - Δ - delayFirstZero Δ) a, |x t| ≤ ρ)
    (hw_mem : w ∈ Icc a b)
    (hw_max : |x w| = sSup ((fun t ↦ |x t|) '' Icc a b)) :
    ascentPsi (ρ / sSup ((fun t ↦ |x t|) '' Icc a b)) Δ ≤ w - a := by
  set θ := delayFirstZero Δ
  have hθ_pos : 0 < θ := (Real.sqrt_pos.mpr (by norm_num)).trans_le (sqrt_two_le_delayFirstZero hΔ)
  have hτm_nn := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg (a - θ)
  have hs₀_lt_a : a - θ - maxDelay τ (a - θ) < a := by linarith
  have hcont : ContinuousOn x (Icc a b) :=
    hx.continuousOn.mono fun u hu ↦ mem_Ici.mpr (hs₀_lt_a.le.trans hu.1)
  have hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ x t := fun t ht ↦
    (hx.hasDerivAt_of_gt (hs₀_lt_a.trans ht.1)).differentiableAt
  obtain ⟨w₀, hw₀_ioo, hw₀_sup, hw₀_le, hw₀_lt, hw₀_deriv⟩ :=
    hsem.exists_first_extremum hcont hdiff
  set M := sSup ((fun t ↦ |x t|) '' Icc a b)
  have hM_pos : 0 < M := (abs_pos.mpr (hsem.ne_zero hw₀_ioo)).trans_eq hw₀_sup
  have hw₀_le_w : w₀ ≤ w := by
    by_contra! hlt
    have := hw₀_lt w ⟨hw_mem.1, hlt.le⟩ hlt
    linarith [hw_max, hw₀_sup]
  have hρ_pos : 0 < ρ := by
    have hρ_nn : 0 ≤ ρ := (abs_nonneg (x a)).trans (hρ a ⟨by linarith, le_rfl⟩)
    refine hρ_nn.lt_of_ne' fun hρ0 ↦ ?_
    have hx_zero_hist : ∀ t ∈ Icc (a - Δ - θ) a, x t = 0 := fun t ht ↦
      abs_nonpos_iff.mp ((hρ t ht).trans hρ0.le)
    have hx_a : IsDelayEqSolFrom p τ x a := hx.mono (by linarith)
    have hτa_le : maxDelay τ a ≤ Δ :=
      (maxDelay_anti hx.memLp_delay hx.delay_nonneg (by linarith : a - θ ≤ a)).trans hτ
    have h_init : EqOn x (fun _ ↦ 0) (Icc (a - maxDelay τ a) a) := fun t ht ↦
      hx_zero_hist t ⟨by linarith [ht.1], ht.2⟩
    have hd_two : HasDerivAt x (deriv x a) a := (hx.hasDerivAt_of_gt hs₀_lt_a).deriv ▸
      hx.hasDerivAt_of_gt hs₀_lt_a
    have hd_lt1 : HasDerivWithinAt x (deriv x a) (Iio a) a := hd_two.hasDerivWithinAt
    have hd_lt0 : HasDerivWithinAt x 0 (Iio a) a :=
      ((hasDerivAt_const a (0 : ℝ)).hasDerivWithinAt (s := Iio a)).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith : a - θ < a)) fun u hu ↦
          hx_zero_hist u ⟨by linarith [hu.1], hu.2.le⟩)
        hsem.eq_zero_left
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : a ∉ Iio a)] at hd_lt1 hd_lt0
    have hda0 : deriv x a = 0 := tendsto_nhds_unique hd_lt1 hd_lt0
    have hτa_nn := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg a
    have hdw_a : derivWithin x (Ici (a - maxDelay τ a)) a =
        derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Ici (a - maxDelay τ a)) a := by
      have h1 := (hd_two.hasDerivWithinAt (s := Ici (a - maxDelay τ a))).derivWithin
        (uniqueDiffOn_Ici _ a (mem_Ici.mpr (sub_le_self a hτa_nn)))
      have h2 := (hasDerivWithinAt_const a (Ici (a - maxDelay τ a)) (0 : ℝ)).derivWithin
        (uniqueDiffOn_Ici _ a (mem_Ici.mpr (sub_le_self a hτa_nn)))
      rw [h1, h2, hda0]
    have heq_zero := hx_a.eqOn_of_eqOn_init
      (isDelayEqSolFrom_zero hx.memLp_p hx.memLp_delay hx.delay_nonneg a) h_init hdw_a
    exact hsem.ne_zero hw₀_ioo (heq_zero (mem_Ici.mpr (by linarith [hw₀_ioo.1])))
  let σ : ℝ := if 0 < x w₀ then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_sign : ∀ u ∈ Ioo a b, σ * x u = |x u| := by
    rcases hsem.pos_or_neg hcont with hpos | hneg
    · intro u hu; simp [σ, hpos w₀ hw₀_ioo, abs_of_pos (hpos u hu)]
    · intro u hu
      have hn : ¬ (0 < x w₀) := not_lt.mpr (hneg w₀ hw₀_ioo).le
      simp [σ, hn, abs_of_neg (hneg u hu)]
  let y : ℝ → ℝ := fun t ↦ (σ / M) * x (t + a)
  have hy_sol : IsDelayEqSolFrom (fun t ↦ p (t + a)) (fun t ↦ τ (t + a)) y (-θ) := by
    have hsh : IsDelayEqSolFrom (fun t ↦ p (t + a)) (fun t ↦ τ (t + a))
        (fun t ↦ x (t + a)) (-θ) := by
      simpa [show a - θ - a = -θ by ring] using hx.shift a
    exact hsh.const_mul (σ / M)
  have hmax_sh : maxDelay (fun t ↦ τ (t + a)) (-θ) = maxDelay τ (a - θ) := by
    simpa [show -θ + a = a - θ by ring] using maxDelay_shift τ a (-θ)
  have hy_hist : ∀ t ∈ Icc (-Δ - θ) 0, |y t| ≤ ρ / M := fun t ht ↦ by
    dsimp [y]
    rw [abs_mul, abs_div, hσ_abs, abs_of_pos hM_pos, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (hρ (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩) hM_pos.le
  have hy_bdd : ∀ t ∈ Icc 0 (w₀ - a), 0 ≤ y t ∧ y t ≤ 1 := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [y, hsem.eq_zero_left]
    · have hta : t + a ∈ Ioo a b := ⟨by linarith, by linarith [ht.2, hw₀_ioo.2]⟩
      have hy_eq : y t = |x (t + a)| / M := by
        dsimp [y]; rw [div_mul_eq_mul_div, hσ_sign (t + a) hta]
      rw [hy_eq]
      exact ⟨div_nonneg (abs_nonneg _) hM_pos.le,
        (div_le_one hM_pos).mpr ((hw₀_le (t + a) ⟨hta.1.le, hta.2.le⟩).trans_eq hw₀_sup)⟩
  have hyA : y (w₀ - a) = 1 := by
    dsimp [y]; rw [sub_add_cancel, div_mul_eq_mul_div, hσ_sign w₀ hw₀_ioo, hw₀_sup,
      div_self hM_pos.ne']
  have hy'A : deriv y (w₀ - a) = 0 := by
    have hd_x : HasDerivAt x (deriv x w₀) (w₀ - a + a) := by
      rw [sub_add_cancel]; exact (hdiff w₀ hw₀_ioo).hasDerivAt
    have hd_y : HasDerivAt y ((σ / M) * (deriv x w₀ * 1)) (w₀ - a) :=
      (hd_x.comp (w₀ - a) ((hasDerivAt_id' (w₀ - a)).add_const a)).const_mul (σ / M)
    rw [hd_y.deriv, hw₀_deriv, zero_mul, mul_zero]
  have hmain := (ascentPsi_le_and_le_ascentProfile (div_pos hρ_pos hM_pos) hΔ
    (sub_nonneg.mpr hw₀_ioo.1.le) hy_sol (by rwa [essSup_abs_shift]) (hmax_sh ▸ hτ) hy_hist
    (by simp [y, hsem.eq_zero_left]) hy_bdd hyA hy'A).1
  linarith

/-- **Semicycle extremum ascent bound from general initial time $s$**: if
$s + \vartheta_\Delta \le a$ and $[a, b]$ is a semicycle of a solution $x$ on $[s, +\infty)$ with
$\mathrm{ess\,sup}|p| \le 1$, $\tau_m(s) \le \Delta$, and $|x(t)| \le \rho$ on
$[a - \Delta - \vartheta_\Delta, a]$, then every point $w \in [a, b]$ attaining
$\max_{[a, b]} |x|$ satisfies $\Psi(\rho / \max_{[a, b]} |x|, \Delta) \le w - a$. -/
theorem ascentPsi_le_sub_of_isSemicycleFrom {p τ x : ℝ → ℝ} {s ρ Δ a b w : ℝ}
    (hΔ : 0 ≤ Δ) (hx : IsDelayEqSolFrom p τ x s) (hs : s + delayFirstZero Δ ≤ a)
    (hp : essSup (fun t ↦ |p t|) volume ≤ 1) (hτ : maxDelay τ s ≤ Δ)
    (hsem : IsSemicycleFrom x s a b)
    (hρ : ∀ t ∈ Icc (a - Δ - delayFirstZero Δ) a, |x t| ≤ ρ)
    (hw_mem : w ∈ Icc a b)
    (hw_max : |x w| = sSup ((fun t ↦ |x t|) '' Icc a b)) :
    ascentPsi (ρ / sSup ((fun t ↦ |x t|) '' Icc a b)) Δ ≤ w - a := by
  have hsa : s ≤ a - delayFirstZero Δ := by linarith
  exact ascentPsi_le_sub_of_isSemicycleFrom_at hΔ (hx.mono hsa) hp
    ((maxDelay_anti hx.memLp_delay hx.delay_nonneg hsa).trans hτ)
    (isSemicycleFrom_iff _ _ _ _ |>.mpr
      ⟨sub_le_self a (delayFirstZero_nonneg hΔ), hsem.lt, hsem.eq_zero_left, hsem.eq_zero_right,
        fun _ ht ↦ hsem.ne_zero ht⟩)
    hρ hw_mem hw_max

/-! ### Lemma 6: Monotonicity and strict monotonicity of $\Psi$ -/

/-- Joint monotonicity of `ascentForcing` in $(\rho, \Delta)$ on $(-\infty, 0]$. -/
theorem ascentForcing_mono {ρ₁ ρ₂ Δ₁ Δ₂ w : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (hΔ₁ : 0 ≤ Δ₁) (hΔ : Δ₁ ≤ Δ₂) (hw : w ≤ 0) :
    ascentForcing ρ₁ Δ₁ w ≤ ascentForcing ρ₂ Δ₂ w := by
  have hΔ₂ : 0 ≤ Δ₂ := hΔ₁.trans hΔ
  by_cases hw₁ : w ∈ Icc (-Δ₁) 0
  · have hw₂ : w ∈ Icc (-Δ₂) 0 := ⟨by linarith [hw₁.1], hw⟩
    rw [ascentForcing_def, indicator_of_mem hw₁, Pi.one_apply, mul_one,
      ascentForcing_def, indicator_of_mem hw₂, Pi.one_apply, mul_one]
    set θ₁ := delayFirstZero Δ₁
    set θ₂ := delayFirstZero Δ₂
    have hθ : θ₂ ≤ θ₁ := antitoneOn_delayFirstZero hΔ₁ hΔ₂ hΔ
    set ξ := w + Δ₁
    have hξ_nn : 0 ≤ ξ := by dsimp [ξ]; linarith [hw₁.1]
    have hcos_shift : delayCos Δ₁ (θ₁ - ξ) ≤ delayCos Δ₂ (θ₂ - ξ) := by
      rcases le_or_gt θ₂ ξ with hξ_ge | hξ_lt
      · rw [delayCos_of_nonpos hΔ₂ (by linarith)]
        exact delayCos_le_one_of_le_firstZero hΔ₁ (by linarith)
      · let z : ℝ → ℝ := fun t ↦ delayCos Δ₁ (t + (θ₁ - θ₂))
        have hz : IsDelayEqSolFrom (fun _ ↦ 1) (fun _ ↦ Δ₁) z 0 :=
          ((delayCos_isDelayEqSolFrom hΔ₁).shift (θ₁ - θ₂)).mono (by linarith)
        have hub := abs_le_max_mul_delayCos hΔ₂ hz (by rw [essSup_abs_const]; norm_num)
          (by rw [maxDelay_const hΔ₁ 0]; exact hΔ)
          (by dsimp [z]; rw [show θ₂ + (θ₁ - θ₂) = θ₁ by ring]; exact delayCos_delayFirstZero hΔ₁)
          (θ₂ - ξ) ⟨by linarith, by linarith⟩
        have hsup_le : sSup ((fun u ↦ |z u|) '' Icc (-maxDelay (fun _ ↦ Δ₁) 0) 0) ≤ 1 := by
          rw [maxDelay_const hΔ₁ 0]
          refine csSup_le ((nonempty_Icc.mpr (by linarith)).image _) ?_
          rintro _ ⟨u, hu, rfl⟩
          dsimp [z]
          rw [abs_of_nonneg (delayCos_nonneg_of_le_delayFirstZero hΔ₁ (by linarith [hu.2]))]
          exact delayCos_le_one_of_le_firstZero hΔ₁ (by linarith [hu.2])
        have hz_eq : z (θ₂ - ξ) = delayCos Δ₁ (θ₁ - ξ) := by
          dsimp [z]; congr 1; ring
        exact (le_abs_self _).trans ((hz_eq ▸ hub).trans (by
          have hnn := delayCos_nonneg_of_le_delayFirstZero hΔ₂ (by linarith : θ₂ - ξ ≤ θ₂)
          nlinarith))
    have hcos_anti : delayCos Δ₂ (θ₂ - ξ) ≤ delayCos Δ₂ (θ₂ - w - Δ₂) :=
      antitoneOn_delayCos_Iic hΔ₂ (mem_Iic.mpr (by linarith)) (mem_Iic.mpr (by linarith))
        (by dsimp [ξ]; linarith)
    have h1_nn : 0 ≤ delayCos Δ₁ (θ₁ - w - Δ₁) :=
      delayCos_nonneg_of_le_delayFirstZero hΔ₁ (by linarith [hw₁.1])
    have hcos_tot : delayCos Δ₁ (θ₁ - w - Δ₁) ≤ delayCos Δ₂ (θ₂ - w - Δ₂) := by
      simpa [ξ, sub_sub] using hcos_shift.trans hcos_anti
    exact mul_le_mul hρ hcos_tot h1_nn (hρ₁.trans hρ)
  · rw [ascentForcing_def, indicator_of_notMem hw₁, mul_zero]
    exact ascentForcing_nonneg (hρ₁.trans hρ) hΔ₂

private lemma ascentProfile_mono_on_Icc {ρ₁ ρ₂ Δ₁ Δ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) (hΔ₁ : 0 ≤ Δ₁) (hΔ : Δ₁ ≤ Δ₂) :
    ∀ w ∈ Icc (-ascentPsi ρ₂ Δ₂) 0, ascentProfile ρ₁ Δ₁ w ≤ ascentProfile ρ₂ Δ₂ w := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans_le hρ
  have hΔ₂ : 0 ≤ Δ₂ := hΔ₁.trans hΔ
  set Ψ₁ := ascentPsi ρ₁ Δ₁
  set Ψ₂ := ascentPsi ρ₂ Δ₂
  let y₁ := ascentProfile ρ₁ Δ₁
  let y₁' := ascentProfileDeriv ρ₁ Δ₁
  let y₁'' : ℝ → ℝ := fun w ↦ if w ≤ -Ψ₁ then 0 else -max (y₁ w) (ascentForcing ρ₁ Δ₁ w)
  have hnull := compl_finite_ae_Icc (by simp : ({-Ψ₂, -Ψ₁, (0 : ℝ)} : Set ℝ).Finite) (-Ψ₂) 0
  have hd1 : ∀ᵐ w ∂volume.restrict (Icc (-Ψ₂) 0), HasDerivAt y₁ (y₁' w) w := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hnull] with w hw hne
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hne
    exact hasDerivAt_ascentProfile hρ₁ hΔ₁ (hw.2.lt_of_ne hne.2.2)
  have hd2 : ∀ᵐ w ∂volume.restrict (Icc (-Ψ₂) 0), HasDerivAt y₁' (y₁'' w) w := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hnull] with w hw hne
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hne
    rcases lt_or_gt_of_ne hne.2.1 with hlt | hgt
    · have hz : y₁'' w = 0 := by simp [y₁'', hlt.le]
      rw [hz]
      exact (hasDerivAt_const w 0).congr_of_eventuallyEq
        (Filter.mem_of_superset (Iio_mem_nhds hlt) fun u hu ↦
          ascentProfileDeriv_of_le_neg_ascentPsi hu.le)
    · have hw0 : w < 0 := hw.2.lt_of_ne hne.2.2
      simpa [y₁'', not_le.2 hgt] using hasDerivAt_ascentProfileDeriv hρ₁ hΔ₁ ⟨hgt, hw0⟩
  refine le_ascentProfile_of_ae_hasDerivAt hρ₂ hΔ₂
    (absolutelyContinuousOnInterval_ascentProfile hρ₁ hΔ₁ (-Ψ₂) 0)
    (absolutelyContinuousOnInterval_ascentProfileDeriv hρ₁ hΔ₁ (-Ψ₂) 0)
    hd1 hd2 (fun w hw ↦ ⟨ascentProfile_nonneg hρ₁ hΔ₁, ascentProfile_le_one hρ₁ hΔ₁ hw.2⟩)
    (ascentProfile_zero ρ₁ Δ₁) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hnull] with w hw hne
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hne
  dsimp [y₁'']; split_ifs with hle
  · rw [zero_add]; exact (ascentForcing_nonneg hρ₂.le hΔ₂).trans (le_max_right _ _)
  · have hsup_bdd : BddAbove (y₁ '' Icc w 0) :=
      ⟨1, by rintro _ ⟨u, hu, rfl⟩; exact ascentProfile_le_one hρ₁ hΔ₁ hu.2⟩
    have hy_le : y₁ w ≤ sSup (y₁ '' Icc w 0) :=
      le_csSup hsup_bdd ⟨w, ⟨le_rfl, hw.2⟩, rfl⟩
    have hf_le := ascentForcing_mono hρ₁.le hρ hΔ₁ hΔ hw.2
    linarith [max_le_max hy_le hf_le]

/-- Joint monotonicity of `ascentProfile` in $(\rho, \Delta)$ across $\mathbb{R}$. -/
theorem ascentProfile_mono {ρ₁ ρ₂ Δ₁ Δ₂ w : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) (hΔ₁ : 0 ≤ Δ₁) (hΔ : Δ₁ ≤ Δ₂) :
    ascentProfile ρ₁ Δ₁ w ≤ ascentProfile ρ₂ Δ₂ w := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans_le hρ
  have hΔ₂ : 0 ≤ Δ₂ := hΔ₁.trans hΔ
  rcases lt_or_ge 0 w with hw_pos | hw0
  · simp [ascentProfile_def, hw_pos]
  · rcases le_or_gt w (-ascentPsi ρ₂ Δ₂) with hw_le | hw_gt
    · rw [ascentProfile_of_le_neg_ascentPsi hρ₂ hΔ₂ hw_le]
      exact ascentProfile_le_one hρ₁ hΔ₁ hw0
    · exact ascentProfile_mono_on_Icc hρ₁ hρ hΔ₁ hΔ w ⟨hw_gt.le, hw0⟩

/-- Joint antitonicity of `ascentPsi` in $(\rho, \Delta)$ for $\rho_1 > 0$ and $\Delta_1 \ge 0$. -/
theorem ascentPsi_anti {ρ₁ ρ₂ Δ₁ Δ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) (hΔ₁ : 0 ≤ Δ₁) (hΔ : Δ₁ ≤ Δ₂) :
    ascentPsi ρ₂ Δ₂ ≤ ascentPsi ρ₁ Δ₁ := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans_le hρ
  have hΔ₂ : 0 ≤ Δ₂ := hΔ₁.trans hΔ
  by_contra! hlt
  have hΨ₁_pos := ascentPsi_pos hρ₁ hΔ₁
  have hle1 : 1 ≤ ascentProfile ρ₂ Δ₂ (-ascentPsi ρ₁ Δ₁) := by
    simpa [ascentProfile_of_le_neg_ascentPsi hρ₁ hΔ₁ le_rfl] using
      ascentProfile_mono hρ₁ hρ hΔ₁ hΔ (w := -ascentPsi ρ₁ Δ₁)
  have hlt1 : ascentProfile ρ₂ Δ₂ (-ascentPsi ρ₁ Δ₁) < 1 := by
    calc
      ascentProfile ρ₂ Δ₂ (-ascentPsi ρ₁ Δ₁) < ascentProfile ρ₂ Δ₂ (-ascentPsi ρ₂ Δ₂) :=
        strictAntiOn_ascentProfile hρ₂ hΔ₂ ⟨le_rfl, by linarith⟩
          ⟨by linarith, by linarith⟩ (by linarith)
      _ = 1 := ascentProfile_of_le_neg_ascentPsi hρ₂ hΔ₂ le_rfl
  linarith

/-- For fixed $\rho > 0$, $\Delta \mapsto \Psi(\rho, \Delta)$ is nonincreasing on $[0, +\infty)$. -/
theorem antitoneOn_ascentPsi_delay {ρ : ℝ} (hρ : 0 < ρ) :
    AntitoneOn (ascentPsi ρ) (Ici 0) :=
  fun _ hΔ₁ _ _ hΔ ↦ ascentPsi_anti hρ le_rfl hΔ₁ hΔ

/-- For fixed $\Delta \ge 0$, $\rho \mapsto \Psi(\rho, \Delta)$ is nonincreasing on
$(0, +\infty)$. -/
theorem antitoneOn_ascentPsi_rho {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    AntitoneOn (fun ρ ↦ ascentPsi ρ Δ) (Ioi 0) :=
  fun _ hρ₁ _ _ hρ ↦ ascentPsi_anti hρ₁ hρ hΔ le_rfl

/-- For fixed $\Delta > 0$, $\rho \mapsto \Psi(\rho, \Delta)$ is strictly decreasing on
$(0, +\infty)$. -/
theorem strictAntiOn_ascentPsi_rho {Δ : ℝ} (hΔ : 0 < Δ) :
    StrictAntiOn (fun ρ ↦ ascentPsi ρ Δ) (Ioi 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hρ
  refine (antitoneOn_ascentPsi_rho hΔ.le hρ₁ hρ₂ hρ.le).lt_of_ne fun heq ↦ ?_
  set L := ascentPsi ρ₁ Δ
  have hL_pos : 0 < L := ascentPsi_pos hρ₁ hΔ.le
  have hL2 : ascentPsi ρ₂ Δ = L := heq
  let d : ℝ → ℝ := fun w ↦ ascentProfile ρ₂ Δ w - ascentProfile ρ₁ Δ w
  let d' : ℝ → ℝ := fun w ↦ ascentProfileDeriv ρ₂ Δ w - ascentProfileDeriv ρ₁ Δ w
  have hd_nn : ∀ w ∈ Icc (-L) 0, 0 ≤ d w := fun w _ ↦
    sub_nonneg.mpr (ascentProfile_mono hρ₁ hρ.le hΔ.le le_rfl)
  have hd_left : d (-L) = 0 := by
    dsimp [d]
    rw [← hL2, ascentProfile_of_le_neg_ascentPsi hρ₂ hΔ.le le_rfl,
      hL2, ascentProfile_of_le_neg_ascentPsi hρ₁ hΔ.le le_rfl, sub_self]
  have hd'_left : d' (-L) = 0 := by
    dsimp [d']
    rw [← hL2, ascentProfileDeriv_neg_ascentPsi, hL2, ascentProfileDeriv_neg_ascentPsi, sub_self]
  have hd'_anti : AntitoneOn d' (Icc (-L) 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun w ↦ -max (ascentProfile ρ₂ Δ w) (ascentForcing ρ₂ Δ w) -
        (-max (ascentProfile ρ₁ Δ w) (ascentForcing ρ₁ Δ w)))
      (convex_Icc (-L) 0)
      (((continuous_ascentProfileDeriv hρ₂ hΔ.le).sub
        (continuous_ascentProfileDeriv hρ₁ hΔ.le)).continuousOn)
      (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    · rw [interior_Icc] at hw
      exact ((hasDerivAt_ascentProfileDeriv hρ₂ hΔ.le ⟨by linarith [hw.1], hw.2⟩).fun_sub
        (hasDerivAt_ascentProfileDeriv hρ₁ hΔ.le hw)).hasDerivWithinAt
    · rw [interior_Icc] at hw
      have hm := max_le_max (ascentProfile_mono hρ₁ hρ.le hΔ.le le_rfl (w := w))
        (ascentForcing_mono hρ₁.le hρ.le hΔ.le le_rfl hw.2.le)
      linarith
  have hd'_np : ∀ w ∈ Icc (-L) 0, d' w ≤ 0 := fun w hw ↦
    (hd'_anti ⟨le_rfl, by linarith⟩ hw hw.1).trans_eq hd'_left
  have hd_anti : AntitoneOn d (Icc (-L) 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := d') (convex_Icc (-L) 0)
      (((continuous_ascentProfile hρ₂ hΔ.le).sub (continuous_ascentProfile hρ₁ hΔ.le)).continuousOn)
      (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    · rw [interior_Icc] at hw
      exact ((hasDerivAt_ascentProfile hρ₂ hΔ.le hw.2).fun_sub
        (hasDerivAt_ascentProfile hρ₁ hΔ.le hw.2)).hasDerivWithinAt
    · rw [interior_Icc] at hw; exact hd'_np w ⟨hw.1.le, hw.2.le⟩
  have hd_eq0 : ∀ w ∈ Icc (-L) 0, d w = 0 := fun w hw ↦
    le_antisymm ((hd_anti ⟨le_rfl, by linarith⟩ hw hw.1).trans_eq hd_left) (hd_nn w hw)
  have hd'_eq0 : ∀ w ∈ Ioo (-L) 0, d' w = 0 := fun w hw ↦ by
    have hd_w : HasDerivAt d (d' w) w :=
      (hasDerivAt_ascentProfile hρ₂ hΔ.le hw.2).fun_sub (hasDerivAt_ascentProfile hρ₁ hΔ.le hw.2)
    have hd_z : HasDerivAt d 0 w := (hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Icc_mem_nhds hw.1 hw.2) fun u hu ↦ hd_eq0 u hu)
    exact tendsto_nhds_unique hd_w.tendsto_slope_zero hd_z.tendsto_slope_zero
  have hd''_eq : ∀ w ∈ Ioo (-L) 0,
      max (ascentProfile ρ₂ Δ w) (ascentForcing ρ₂ Δ w) =
        max (ascentProfile ρ₁ Δ w) (ascentForcing ρ₁ Δ w) := fun w hw ↦ by
    have hd2_w : HasDerivAt d'
        (-max (ascentProfile ρ₂ Δ w) (ascentForcing ρ₂ Δ w) -
          (-max (ascentProfile ρ₁ Δ w) (ascentForcing ρ₁ Δ w))) w :=
      (hasDerivAt_ascentProfileDeriv hρ₂ hΔ.le ⟨by linarith [hw.1], hw.2⟩).fun_sub
        (hasDerivAt_ascentProfileDeriv hρ₁ hΔ.le hw)
    have hd2_z : HasDerivAt d' 0 w := (hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioo_mem_nhds hw.1 hw.2) fun u hu ↦ hd'_eq0 u hu)
    have hsub := tendsto_nhds_unique hd2_w.tendsto_slope_zero hd2_z.tendsto_slope_zero
    linarith
  let g₁ : ℝ → ℝ := fun w ↦ ρ₁ * delayCos Δ (delayFirstZero Δ - w - Δ) - ascentProfile ρ₁ Δ w
  have hg₁_cont : Continuous g₁ :=
    (continuous_const.mul ((continuous_delayCos hΔ.le).comp
      ((continuous_const.sub continuous_id).sub continuous_const))).sub
      (continuous_ascentProfile hρ₁ hΔ.le)
  have hg₁_zero_pos : 0 < g₁ 0 := by
    dsimp [g₁]
    rw [sub_zero, ascentProfile_zero, sub_zero]
    exact mul_pos hρ₁ (delayCos_pos_of_lt_delayFirstZero hΔ.le (by linarith))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg₁_cont.continuousAt (g₁ 0 / 2)
    (by positivity)
  let w₀ := max (-L / 2) (max (-Δ / 2) (-δ / 2))
  have hw₀_neg : w₀ < 0 := max_lt (by linarith) (max_lt (by linarith) (by linarith))
  have hw₀_L : -L < w₀ := (by linarith : -L < -L / 2).trans_le (le_max_left _ _)
  have hw₀_Δ : -Δ < w₀ :=
    (by linarith : -Δ < -Δ / 2).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hw₀_δ : dist w₀ 0 < δ := by
    have hge : -δ / 2 ≤ w₀ := (le_max_right _ _).trans (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_neg hw₀_neg]; linarith
  have hg₁_w₀ : 0 < g₁ w₀ := by
    have hn := hδ hw₀_δ; rw [Real.dist_eq] at hn; linarith [(abs_lt.mp hn).1]
  have hw₀_IccΔ : w₀ ∈ Icc (-Δ) 0 := ⟨hw₀_Δ.le, hw₀_neg.le⟩
  have hf₁_eq : ascentForcing ρ₁ Δ w₀ = ρ₁ * delayCos Δ (delayFirstZero Δ - w₀ - Δ) := by
    rw [ascentForcing_def, indicator_of_mem hw₀_IccΔ, Pi.one_apply, mul_one]
  have hf₂_eq : ascentForcing ρ₂ Δ w₀ = ρ₂ * delayCos Δ (delayFirstZero Δ - w₀ - Δ) := by
    rw [ascentForcing_def, indicator_of_mem hw₀_IccΔ, Pi.one_apply, mul_one]
  have hy₁_lt_f₁ : ascentProfile ρ₁ Δ w₀ < ascentForcing ρ₁ Δ w₀ := by
    rw [hf₁_eq]; dsimp [g₁] at hg₁_w₀; linarith
  have hy₂_eq_y₁ : ascentProfile ρ₂ Δ w₀ = ascentProfile ρ₁ Δ w₀ :=
    sub_eq_zero.mp (hd_eq0 w₀ ⟨hw₀_L.le, hw₀_neg.le⟩)
  have hf₁_lt_f₂ : ascentForcing ρ₁ Δ w₀ < ascentForcing ρ₂ Δ w₀ := by
    rw [hf₁_eq, hf₂_eq]
    exact mul_lt_mul_of_pos_right hρ (delayCos_pos_of_lt_delayFirstZero hΔ.le (by linarith))
  have heq_w₀ := hd''_eq w₀ ⟨hw₀_L, hw₀_neg⟩
  rw [max_eq_right (hy₂_eq_y₁.le.trans (hy₁_lt_f₁.le.trans hf₁_lt_f₂.le)),
    max_eq_right hy₁_lt_f₁.le] at heq_w₀
  linarith

/-! ### Continuity of $\Psi$ in $\rho$ and $\Delta$ -/

private lemma tendsto_ascentPsi_of_tendstoUniformlyOn {α : Type*} {l : Filter α}
    {fρ fΔ : α → ℝ} {ρ₀ Δ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hΔ₀ : 0 ≤ Δ₀)
    (hdom : ∀ᶠ i in l, 0 < fρ i ∧ 0 ≤ fΔ i)
    (hy : TendstoUniformlyOn (fun i w ↦ ascentProfile (fρ i) (fΔ i) w) (ascentProfile ρ₀ Δ₀) l
      (Icc (-Real.pi / 2) 0))
    (hF : TendstoUniformlyOn (fun i w ↦ ascentForcing (fρ i) (fΔ i) w) (ascentForcing ρ₀ Δ₀) l
      (Icc (-Real.pi / 2) 0)) :
    Tendsto (fun i ↦ ascentPsi (fρ i) (fΔ i)) l (𝓝 (ascentPsi ρ₀ Δ₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set Ψ₀ := ascentPsi ρ₀ Δ₀
  have hΨ₀_pos : 0 < Ψ₀ := ascentPsi_pos hρ₀ hΔ₀
  have hΨ₀_le : Ψ₀ ≤ Real.pi / 2 := ascentPsi_le_pi_div_two hρ₀ hΔ₀
  let δ₁ := min (ε / 2) (Ψ₀ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
  let w₁ := -(Ψ₀ - δ₁)
  have hw₁_Icc_Ψ₀ : w₁ ∈ Icc (-Ψ₀) 0 :=
    ⟨by dsimp [w₁]; linarith, by dsimp [w₁, δ₁]; linarith [min_le_right (ε / 2) (Ψ₀ / 2)]⟩
  have hw₁_Icc_pi : w₁ ∈ Icc (-Real.pi / 2) 0 := ⟨by linarith [hw₁_Icc_Ψ₀.1], hw₁_Icc_Ψ₀.2⟩
  have hy₀_lt1 : ascentProfile ρ₀ Δ₀ w₁ < 1 := by
    calc
      ascentProfile ρ₀ Δ₀ w₁ < ascentProfile ρ₀ Δ₀ (-Ψ₀) :=
        strictAntiOn_ascentProfile hρ₀ hΔ₀ ⟨le_rfl, by linarith⟩ hw₁_Icc_Ψ₀
          (by dsimp [w₁]; linarith)
      _ = 1 := ascentProfile_of_le_neg_ascentPsi hρ₀ hΔ₀ le_rfl
  have hlb_ev : ∀ᶠ i in l, Ψ₀ - ε < ascentPsi (fρ i) (fΔ i) := by
    filter_upwards [hdom, (Metric.tendstoUniformlyOn_iff.mp hy)
      ((1 - ascentProfile ρ₀ Δ₀ w₁) / 2) (by linarith)] with i ⟨hρi, hΔi⟩ hyi
    have hd := hyi w₁ hw₁_Icc_pi; rw [Real.dist_eq] at hd
    have hyi_lt1 : ascentProfile (fρ i) (fΔ i) w₁ < 1 := by linarith [(abs_lt.mp hd).1]
    have hgt : -w₁ < ascentPsi (fρ i) (fΔ i) := by
      by_contra! hle
      have eq1 := ascentProfile_of_le_neg_ascentPsi hρi hΔi (w := w₁) (by linarith)
      linarith
    have hδ₁_le : δ₁ ≤ ε / 2 := min_le_left _ _
    dsimp [w₁] at hgt; linarith
  have hub_ev : ∀ᶠ i in l, ascentPsi (fρ i) (fΔ i) < Ψ₀ + ε := by
    rcases hΨ₀_le.eq_or_lt with hΨ_eq | hΨ_lt
    · filter_upwards [hdom] with i ⟨hρi, hΔi⟩
      linarith [ascentPsi_le_pi_div_two hρi hΔi]
    · let δ₂ := min (ε / 2) ((Real.pi / 2 - Ψ₀) / 2)
      have hδ₂_pos : 0 < δ₂ := lt_min (by positivity) (by linarith)
      let L := Ψ₀ + δ₂
      have hL_gt : Ψ₀ < L := by dsimp [L]; linarith
      have hL_pos : 0 < L := hΨ₀_pos.trans hL_gt
      have hL_le_pi : L ≤ Real.pi / 2 := by
        have : δ₂ ≤ (Real.pi / 2 - Ψ₀) / 2 := min_le_right _ _
        dsimp [L]; linarith
      have hL_le2 : L ≤ 2 := hL_le_pi.trans (by linarith [Real.pi_lt_four])
      let g₀ : ℝ → ℝ := fun v ↦ max (ascentProfile ρ₀ Δ₀ v) (ascentForcing ρ₀ Δ₀ v)
      have hg₀_c : ContinuousOn g₀ (Iic 0) :=
        ContinuousOn.sup (continuousOn_ascentProfile hρ₀ hΔ₀)
          (continuousOn_ascentForcing (ρ := ρ₀) hΔ₀)
      have hint_sub : ∀ a b : ℝ, a ≤ b → b ≤ 0 →
          IntervalIntegrable (fun v ↦ (-v) * g₀ v) volume a b := fun a b hab hb0 ↦
        (continuousOn_id.neg.mul
          (hg₀_c.mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hb0))))
          |>.intervalIntegrable_of_Icc hab
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub (-L) (-Ψ₀) (by linarith) (by linarith))
        (hint_sub (-Ψ₀) 0 (by linarith) le_rfl)
      have htail_pos : δ₂ * Ψ₀ ≤ ∫ v in (-L)..(-Ψ₀), (-v) * g₀ v := by
        have hconst : (∫ _ in (-L)..(-Ψ₀), Ψ₀) = δ₂ * Ψ₀ := by simp [L]
        rw [← hconst]
        exact intervalIntegral.integral_mono_on (by linarith)
          intervalIntegrable_const (hint_sub (-L) (-Ψ₀) (by linarith) (by linarith))
          fun v hv ↦ by
            have hy1 : ascentProfile ρ₀ Δ₀ v = 1 :=
              ascentProfile_of_le_neg_ascentPsi hρ₀ hΔ₀ hv.2
            have hg1 : 1 ≤ g₀ v := hy1 ▸ le_max_left _ _
            nlinarith [hv.2]
      have hIL_gt1 : 1 + δ₂ * Ψ₀ ≤ ∫ v in (-L)..0, (-v) * g₀ v := by
        rw [← hsplit, single_integral_max_ascentProfile hρ₀ hΔ₀]; linarith
      let η := δ₂ * Ψ₀ / 8
      have hη_pos : 0 < η := by positivity
      filter_upwards [hdom, (Metric.tendstoUniformlyOn_iff.mp hy) η hη_pos,
        (Metric.tendstoUniformlyOn_iff.mp hF) η hη_pos] with i ⟨hρi, hΔi⟩ hyi hFi
      let gi : ℝ → ℝ := fun v ↦ max (ascentProfile (fρ i) (fΔ i) v) (ascentForcing (fρ i) (fΔ i) v)
      have hgi_c : ContinuousOn gi (Iic 0) :=
        ContinuousOn.sup (continuousOn_ascentProfile hρi hΔi)
          (continuousOn_ascentForcing (ρ := fρ i) hΔi)
      have hint_gi : ∀ a b : ℝ, a ≤ b → b ≤ 0 →
          IntervalIntegrable (fun v ↦ (-v) * gi v) volume a b := fun a b hab hb0 ↦
        (continuousOn_id.neg.mul
          (hgi_c.mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hb0))))
          |>.intervalIntegrable_of_Icc hab
      have hdiff_int : |(∫ v in (-L)..0, (-v) * gi v) - ∫ v in (-L)..0, (-v) * g₀ v| ≤
          δ₂ * Ψ₀ / 2 := by
        rw [← intervalIntegral.integral_sub (hint_gi (-L) 0 (by linarith) le_rfl)
          (hint_sub (-L) 0 (by linarith) le_rfl), ← Real.norm_eq_abs]
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const
          (C := 2 * η) (a := -L) (b := 0)
          (f := fun v ↦ (-v) * gi v - (-v) * g₀ v) fun v hv ↦ by
            rw [uIoc_of_le (by linarith)] at hv
            have hv_pi : v ∈ Icc (-Real.pi / 2) 0 := ⟨by linarith [hv.1], hv.2⟩
            have h1 := hyi v hv_pi; have h2 := hFi v hv_pi
            rw [Real.dist_eq] at h1 h2
            have hm : |gi v - g₀ v| ≤ η := by
              have hle := abs_max_sub_max_le_max (ascentProfile (fρ i) (fΔ i) v)
                (ascentForcing (fρ i) (fΔ i) v) (ascentProfile ρ₀ Δ₀ v) (ascentForcing ρ₀ Δ₀ v)
              rw [abs_sub_comm] at h1; rw [abs_sub_comm] at h2
              exact hle.trans (max_le h1.le h2.le)
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (by linarith [hv.2])]
            exact mul_le_mul (by linarith [hv.1]) hm (abs_nonneg _) (by positivity)
        have hlen : |0 - -L| = L := by rw [sub_neg_eq_add, zero_add, abs_of_pos hL_pos]
        rw [hlen] at hb
        exact hb.trans (by dsimp [η]; nlinarith [hL_le2, mul_pos hδ₂_pos hΨ₀_pos])
      have hgt1_gi : 1 < ∫ v in (-L)..0, (-v) * gi v := by
        linarith [(abs_le.mp hdiff_int).1, hIL_gt1, mul_pos hδ₂_pos hΨ₀_pos]
      have hlt_L : ascentPsi (fρ i) (fΔ i) < L := by
        by_contra! hle_L
        set Ψi := ascentPsi (fρ i) (fΔ i)
        have hsp_i := intervalIntegral.integral_add_adjacent_intervals
          (hint_gi (-Ψi) (-L) (by linarith) (by linarith))
          (hint_gi (-L) 0 (by linarith) le_rfl)
        have hnn_i : 0 ≤ ∫ v in (-Ψi)..(-L), (-v) * gi v :=
          intervalIntegral.integral_nonneg (by linarith) fun v hv ↦
            mul_nonneg (by linarith [hv.2])
              ((ascentForcing_nonneg hρi.le hΔi).trans (le_max_right _ _))
        have h1_i : (∫ v in (-Ψi)..0, (-v) * gi v) = 1 :=
          single_integral_max_ascentProfile hρi hΔi
        linarith
      have : δ₂ ≤ ε / 2 := min_le_left _ _
      dsimp [L] at hlt_L; linarith
  filter_upwards [hlb_ev, hub_ev] with i h1 h2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma div_mul_ascentProfile_le {ρ₁ ρ₂ Δ w : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) (hΔ : 0 ≤ Δ) :
    (ρ₁ / ρ₂) * ascentProfile ρ₂ Δ w ≤ ascentProfile ρ₁ Δ w := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans_le hρ
  have hratio_pos : 0 < ρ₁ / ρ₂ := div_pos hρ₁ hρ₂
  have hratio_le1 : ρ₁ / ρ₂ ≤ 1 := (div_le_one hρ₂).mpr hρ
  rcases lt_or_ge 0 w with hw_pos | hw0
  · simp [ascentProfile_def, hw_pos]
  · rcases le_or_gt w (-ascentPsi ρ₁ Δ) with hw_le | hw_gt
    · rw [ascentProfile_of_le_neg_ascentPsi hρ₁ hΔ hw_le]
      nlinarith [ascentProfile_le_one hρ₂ hΔ hw0]
    · set Ψ₁ := ascentPsi ρ₁ Δ
      set Ψ₂ := ascentPsi ρ₂ Δ
      let z : ℝ → ℝ := fun u ↦ (ρ₁ / ρ₂) * ascentProfile ρ₂ Δ u
      let z' : ℝ → ℝ := fun u ↦ (ρ₁ / ρ₂) * ascentProfileDeriv ρ₂ Δ u
      let z'' : ℝ → ℝ := fun u ↦ if u ≤ -Ψ₂ then 0
        else -(ρ₁ / ρ₂) * max (ascentProfile ρ₂ Δ u) (ascentForcing ρ₂ Δ u)
      have hnull := compl_finite_ae_Icc (by simp : ({-Ψ₁, -Ψ₂, (0 : ℝ)} : Set ℝ).Finite) (-Ψ₁) 0
      have hd1 : ∀ᵐ u ∂volume.restrict (Icc (-Ψ₁) 0), HasDerivAt z (z' u) u := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hnull] with u hu hne
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hne
        exact (hasDerivAt_ascentProfile hρ₂ hΔ (hu.2.lt_of_ne hne.2.2)).const_mul (ρ₁ / ρ₂)
      have hd2 : ∀ᵐ u ∂volume.restrict (Icc (-Ψ₁) 0), HasDerivAt z' (z'' u) u := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hnull] with u hu hne
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hne
        rcases lt_or_gt_of_ne hne.2.1 with hlt | hgt
        · have hz : z'' u = 0 := by simp [z'', hlt.le]
          rw [hz]
          exact (hasDerivAt_const u 0).congr_of_eventuallyEq
            (Filter.mem_of_superset (Iio_mem_nhds hlt) fun v hv ↦ by
              simp [z', ascentProfileDeriv_of_le_neg_ascentPsi hv.le])
        · have hu0 : u < 0 := hu.2.lt_of_ne hne.2.2
          exact ((hasDerivAt_ascentProfileDeriv hρ₂ hΔ ⟨hgt, hu0⟩).const_mul (ρ₁ / ρ₂)).congr_deriv
            (by simp [z'', not_le.2 hgt])
      refine le_ascentProfile_of_ae_hasDerivAt hρ₁ hΔ
        ((absolutelyContinuousOnInterval_ascentProfile hρ₂ hΔ (-Ψ₁) 0).const_mul (ρ₁ / ρ₂))
        ((absolutelyContinuousOnInterval_ascentProfileDeriv hρ₂ hΔ (-Ψ₁) 0).const_mul (ρ₁ / ρ₂))
        hd1 hd2
        (fun u hu ↦ ⟨mul_nonneg hratio_pos.le (ascentProfile_nonneg hρ₂ hΔ),
          by nlinarith [ascentProfile_le_one hρ₂ hΔ hu.2]⟩)
        (by simp) ?_ w ⟨hw_gt.le, hw0⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc, hnull] with u hu _
      dsimp [z'']; split_ifs with hle
      · rw [zero_add]; exact (ascentForcing_nonneg hρ₁.le hΔ).trans (le_max_right _ _)
      · have hmul_max : (ρ₁ / ρ₂) * max (ascentProfile ρ₂ Δ u) (ascentForcing ρ₂ Δ u) =
            max (z u) (ascentForcing ρ₁ Δ u) := by
          rw [mul_max_of_nonneg _ _ hratio_pos.le]
          congr 1
          rw [ascentForcing_def, ascentForcing_def]; field_simp [hρ₂.ne']
        have hsup_bdd : BddAbove (z '' Icc u 0) :=
          ⟨1, by rintro _ ⟨v, hv, rfl⟩; dsimp [z]; nlinarith [ascentProfile_le_one hρ₂ hΔ hv.2]⟩
        have hz_le : z u ≤ sSup (z '' Icc u 0) := le_csSup hsup_bdd ⟨u, ⟨le_rfl, hu.2⟩, rfl⟩
        linarith [hmul_max, max_le_max_right (ascentForcing ρ₁ Δ u) hz_le]

/-- For fixed $\Delta \ge 0$, $\rho \mapsto \Psi(\rho, \Delta)$ is continuous on $(0, +\infty)$. -/
theorem continuousOn_ascentPsi_rho {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ContinuousOn (fun ρ ↦ ascentPsi ρ Δ) (Ioi 0) := by
  intro ρ₀ hρ₀
  have hρ₀_pos : 0 < ρ₀ := hρ₀
  have hlip_pair : ∀ ρ₁ ρ₂ w : ℝ, 0 < ρ₁ → ρ₁ ≤ ρ₂ → w ≤ 0 →
      |ascentProfile ρ₂ Δ w - ascentProfile ρ₁ Δ w| ≤ (ρ₂ - ρ₁) / ρ₁ := by
    intro ρ₁ ρ₂ w hρ₁ h12 hw
    have hρ₂ : 0 < ρ₂ := hρ₁.trans_le h12
    have hnn : 0 ≤ ascentProfile ρ₂ Δ w - ascentProfile ρ₁ Δ w :=
      sub_nonneg.mpr (ascentProfile_mono hρ₁ h12 hΔ le_rfl)
    rw [abs_of_nonneg hnn]
    have hlb := div_mul_ascentProfile_le hρ₁ h12 hΔ (w := w)
    have hy2_le1 := ascentProfile_le_one hρ₂ hΔ hw
    have hstep1 : ascentProfile ρ₂ Δ w - ascentProfile ρ₁ Δ w ≤ (ρ₂ - ρ₁) / ρ₂ := by
      have : 1 - ρ₁ / ρ₂ = (ρ₂ - ρ₁) / ρ₂ := by field_simp [hρ₂.ne']
      nlinarith [ascentProfile_nonneg (w := w) hρ₂ hΔ, div_nonneg (sub_nonneg.mpr h12) hρ₂.le]
    exact hstep1.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr h12) hρ₁ h12)
  have hy_unif : TendstoUniformlyOn (fun ρ w ↦ ascentProfile ρ Δ w) (ascentProfile ρ₀ Δ)
      (𝓝[Ioi 0] ρ₀) (Icc (-Real.pi / 2) 0) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let δ := min (ρ₀ / 2) (ε * (ρ₀ / 2))
    have hδ_pos : 0 < δ := lt_min (half_pos hρ₀_pos) (mul_pos hε (half_pos hρ₀_pos))
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds ρ₀ hδ_pos)] with ρ hρ_ball w hw
    rw [Metric.mem_ball, Real.dist_eq] at hρ_ball
    have hρ_gt : ρ₀ / 2 < ρ := by
      have : δ ≤ ρ₀ / 2 := min_le_left _ _; linarith [(abs_lt.mp hρ_ball).1]
    have hρ_dist : |ρ - ρ₀| < ε * (ρ₀ / 2) :=
      hρ_ball.trans_le (min_le_right _ _)
    rw [Real.dist_eq]
    rcases le_total ρ ρ₀ with hle | hge
    · have hb := hlip_pair ρ ρ₀ w ((half_pos hρ₀_pos).trans hρ_gt) hle hw.2
      have h1 : (ρ₀ - ρ) / ρ ≤ |ρ - ρ₀| / (ρ₀ / 2) := by
        rw [show ρ₀ - ρ = |ρ - ρ₀| by rw [abs_sub_comm, abs_of_nonneg (by linarith)]]
        exact div_le_div_of_nonneg_left (abs_nonneg (ρ - ρ₀)) (half_pos hρ₀_pos) hρ_gt.le
      exact hb.trans_lt (h1.trans_lt ((div_lt_iff₀ (half_pos hρ₀_pos)).mpr hρ_dist))
    · rw [abs_sub_comm]
      have hb := hlip_pair ρ₀ ρ w hρ₀_pos hge hw.2
      have h1 : (ρ - ρ₀) / ρ₀ ≤ |ρ - ρ₀| / (ρ₀ / 2) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hge)]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hge) (half_pos hρ₀_pos)
          (half_le_self hρ₀_pos.le)
      exact hb.trans_lt (h1.trans_lt ((div_lt_iff₀ (half_pos hρ₀_pos)).mpr hρ_dist))
  have hF_unif : TendstoUniformlyOn (fun ρ w ↦ ascentForcing ρ Δ w) (ascentForcing ρ₀ Δ)
      (𝓝[Ioi 0] ρ₀) (Icc (-Real.pi / 2) 0) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds ρ₀ hε)] with ρ hρ_ball w hw
    rw [Metric.mem_ball, Real.dist_eq] at hρ_ball
    rw [Real.dist_eq, ascentForcing_eq_min hΔ hw.2, ascentForcing_eq_min hΔ hw.2, ← sub_mul,
      abs_mul, abs_sub_comm]
    have hc_nn := delayCos_nonneg_of_le_delayFirstZero hΔ
      (min_le_left (delayFirstZero Δ) (delayFirstZero Δ - w - Δ))
    have hc_le1 := delayCos_le_one_of_le_firstZero hΔ
      (min_le_left (delayFirstZero Δ) (delayFirstZero Δ - w - Δ))
    rw [abs_of_nonneg hc_nn]
    nlinarith [abs_nonneg (ρ - ρ₀)]
  exact tendsto_ascentPsi_of_tendstoUniformlyOn hρ₀_pos hΔ
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ h ↦ ⟨h, hΔ⟩) hy_unif hF_unif

/-! ### Delay-parameter continuity via exponential subharmonic barrier -/

private lemma tendstoUniformlyOn_ascentForcing_delay {ρ Δ₀ : ℝ} (hρ : 0 < ρ) (hΔ₀ : 0 ≤ Δ₀) :
    TendstoUniformlyOn (ascentForcing ρ) (ascentForcing ρ Δ₀)
      (𝓝[Ici 0] Δ₀) (Icc (-Real.pi / 2) 0) := by
  let v : ℝ → ℝ → ℝ := fun Δ w ↦ max 0 (min (delayFirstZero Δ) (delayFirstZero Δ - w - Δ))
  have hv_mem : ∀ {Δ w : ℝ}, 0 ≤ Δ → v Δ w ∈ Icc 0 2 := fun {Δ _} hΔ ↦
    ⟨le_max_left _ _, max_le (by norm_num) ((min_le_left _ _).trans
      ((delayFirstZero_le_pi_div_two hΔ).trans (by linarith [Real.pi_lt_four])))⟩
  have hf_eq : ∀ {Δ w : ℝ}, 0 ≤ Δ → w ≤ 0 → ascentForcing ρ Δ w = ρ * delayCos Δ (v Δ w) :=
    fun {Δ w} hΔ hw ↦ by
      rw [ascentForcing_eq_min hΔ hw]; congr 1
      dsimp only [v]
      rcases le_or_gt 0 (min (delayFirstZero Δ) (delayFirstZero Δ - w - Δ)) with hnn | hneg
      · rw [max_eq_right hnn]
      · rw [max_eq_left hneg.le, delayCos_of_nonpos hΔ hneg.le, delayCos_zero hΔ]
  have huc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous
      (continuous_delayCos hΔ₀).continuousOn)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := huc (ε / (2 * ρ)) (by positivity)
  have hθ_cont := Metric.tendsto_nhds.mp (continuousOn_delayFirstZero Δ₀ hΔ₀)
    (δ_uc / 2) (by positivity)
  have hΔ_near : ∀ᶠ Δ in 𝓝[Ici 0] Δ₀, |Δ - Δ₀| < δ_uc / 2 :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds Δ₀ (by positivity))
  filter_upwards [self_mem_nhdsWithin,
    (Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_delayCos hΔ₀))
      (ε / (2 * ρ)) (by positivity), hθ_cont, hΔ_near]
    with Δ hΔ hc_unif hθ_d hΔ_d w hw
  rw [Real.dist_eq, hf_eq hΔ₀ hw.2, hf_eq hΔ hw.2, ← mul_sub, abs_mul, abs_of_pos hρ]
  have hv_dist : dist (v Δ w) (v Δ₀ w) < δ_uc := by
    rw [Real.dist_eq] at hθ_d ⊢
    have h1 : |v Δ w - v Δ₀ w| ≤
        |min (delayFirstZero Δ) (delayFirstZero Δ - w - Δ) -
          min (delayFirstZero Δ₀) (delayFirstZero Δ₀ - w - Δ₀)| := by
      simpa only [v, max_comm (0 : ℝ)] using abs_max_sub_max_le_abs
        (min (delayFirstZero Δ) (delayFirstZero Δ - w - Δ))
        (min (delayFirstZero Δ₀) (delayFirstZero Δ₀ - w - Δ₀)) 0
    have h2 := abs_min_sub_min_le_max (delayFirstZero Δ) (delayFirstZero Δ - w - Δ)
      (delayFirstZero Δ₀) (delayFirstZero Δ₀ - w - Δ₀)
    have h3 : |(delayFirstZero Δ - w - Δ) - (delayFirstZero Δ₀ - w - Δ₀)| ≤
        |delayFirstZero Δ - delayFirstZero Δ₀| + |Δ - Δ₀| := by
      rw [show (delayFirstZero Δ - w - Δ) - (delayFirstZero Δ₀ - w - Δ₀) =
        (delayFirstZero Δ - delayFirstZero Δ₀) + -(Δ - Δ₀) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have hlt_sum : |delayFirstZero Δ - delayFirstZero Δ₀| + |Δ - Δ₀| < δ_uc := by linarith
    exact (h1.trans h2).trans_lt (max_lt (by linarith [abs_nonneg (Δ - Δ₀)])
      (h3.trans_lt hlt_sum))
  have ht1 := hc_unif (v Δ w) (hv_mem hΔ)
  have ht2 := hδ_uc (v Δ w) (hv_mem hΔ) (v Δ₀ w) (hv_mem hΔ₀) hv_dist
  rw [Real.dist_eq] at ht1 ht2
  have hsum_cos : |delayCos Δ₀ (v Δ₀ w) - delayCos Δ (v Δ w)| < ε / ρ := by
    rw [abs_sub_comm] at ht2
    calc
      |delayCos Δ₀ (v Δ₀ w) - delayCos Δ (v Δ w)|
          ≤ |delayCos Δ₀ (v Δ₀ w) - delayCos Δ₀ (v Δ w)| +
              |delayCos Δ₀ (v Δ w) - delayCos Δ (v Δ w)| := abs_sub_le _ _ _
      _ < ε / (2 * ρ) + ε / (2 * ρ) := add_lt_add ht2 ht1
      _ = ε / ρ := by field_simp; ring
  exact (mul_lt_mul_of_pos_left hsum_cos hρ).trans_eq (mul_div_cancel₀ ε hρ.ne')

private lemma ascentProfile_sub_le_of_forcing_diff {ρ Δ₁ Δ₂ δ : ℝ}
    (hρ : 0 < ρ) (hΔ₁ : 0 ≤ Δ₁) (hΔ₂ : 0 ≤ Δ₂) (hδ_nn : 0 ≤ δ)
    (hδ_small : Real.exp 4 * δ ≤ 1)
    (hF_diff : ∀ v ∈ Icc (-Real.pi / 2) 0,
      |ascentForcing ρ Δ₁ v - ascentForcing ρ Δ₂ v| ≤ δ) :
    ∀ w ∈ Icc (-Real.pi / 2) 0,
      ascentProfile ρ Δ₁ w - ascentProfile ρ Δ₂ w ≤ Real.exp 4 * δ := by
  set L := ascentPsi ρ Δ₁
  set Ψ₂ := ascentPsi ρ Δ₂
  have hΨ₂_pi : Ψ₂ ≤ Real.pi / 2 := ascentPsi_le_pi_div_two hρ hΔ₂
  let φ : ℝ → ℝ := fun u ↦ Real.exp (-2 * u) - 1 + 2 * u
  let φ' : ℝ → ℝ := fun u ↦ -2 * Real.exp (-2 * u) + 2
  let φ'' : ℝ → ℝ := fun u ↦ 4 * Real.exp (-2 * u)
  have hφ_nn : ∀ u : ℝ, 0 ≤ φ u := fun u ↦ by
    have := Real.add_one_le_exp (-2 * u); dsimp [φ]; linarith
  have hφ_ub : ∀ u ∈ Icc (-Real.pi / 2) 0, φ u ≤ Real.exp 4 := fun u hu ↦ by
    have hexp : Real.exp (-2 * u) ≤ Real.exp 4 :=
      Real.exp_le_exp.mpr (by linarith [hu.1, Real.pi_lt_four])
    dsimp [φ]; linarith [hu.2]
  have hφ_d1 : ∀ u : ℝ, HasDerivAt φ (φ' u) u := fun u ↦ by
    have hd := ((((hasDerivAt_id' u).const_mul (-2)).exp).sub_const 1).fun_add
      ((hasDerivAt_id' u).const_mul 2)
    exact hd.congr_deriv (by dsimp [φ']; ring)
  have hφ_d2 : ∀ u : ℝ, HasDerivAt φ' (φ'' u) u := fun u ↦ by
    have hd := ((((hasDerivAt_id' u).const_mul (-2)).exp).const_mul (-2)).add_const 2
    exact hd.congr_deriv (by dsimp [φ'']; ring)
  have hφ_ac : AbsolutelyContinuousOnInterval φ (-Ψ₂) 0 := by
    have hc : ContDiff ℝ 1 φ := by
      dsimp [φ]; fun_prop
    exact hc.contDiffOn.absolutelyContinuousOnInterval
  have hφ'_ac : AbsolutelyContinuousOnInterval φ' (-Ψ₂) 0 := by
    have hc : ContDiff ℝ 1 φ' := by
      dsimp [φ']; fun_prop
    exact hc.contDiffOn.absolutelyContinuousOnInterval
  let K := Real.exp 4
  have hK_pos : 0 < K := Real.exp_pos 4
  have hden_pos : 0 < 1 + K * δ := by positivity
  let κ := 1 / (1 + K * δ)
  have hκ_pos : 0 < κ := one_div_pos.mpr hden_pos
  have hκ_le1 : κ ≤ 1 := div_le_one_of_le₀ (by linarith [mul_nonneg hK_pos.le hδ_nn]) hden_pos.le
  have hhalf_le_κ : 1 / 2 ≤ κ := one_div_le_one_div_of_le hden_pos (by dsimp [K]; linarith)
  let z : ℝ → ℝ := fun u ↦ ascentProfile ρ Δ₁ u + δ * φ u
  let z' : ℝ → ℝ := fun u ↦ ascentProfileDeriv ρ Δ₁ u + δ * φ' u
  let q : ℝ → ℝ := fun u ↦ κ * z u
  let q' : ℝ → ℝ := fun u ↦ κ * z' u
  let q'' : ℝ → ℝ := fun u ↦ κ * ((if u ≤ -L then 0
    else -max (ascentProfile ρ Δ₁ u) (ascentForcing ρ Δ₁ u)) + δ * φ'' u)
  have hnull := compl_finite_ae_Icc (by simp : ({-Ψ₂, -L, (0 : ℝ)} : Set ℝ).Finite) (-Ψ₂) 0
  have hqd1 : ∀ᵐ u ∂volume.restrict (Icc (-Ψ₂) 0), HasDerivAt q (q' u) u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hnull] with u hu hne
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hne
    exact ((hasDerivAt_ascentProfile hρ hΔ₁ (hu.2.lt_of_ne hne.2.2)).fun_add
      ((hφ_d1 u).const_mul δ)).const_mul κ
  have hqd2 : ∀ᵐ u ∂volume.restrict (Icc (-Ψ₂) 0), HasDerivAt q' (q'' u) u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hnull] with u hu hne
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hne
    rcases lt_or_gt_of_ne hne.2.1 with hlt | hgt
    · have hyd2 : HasDerivAt (ascentProfileDeriv ρ Δ₁) 0 u :=
        (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
          (Filter.mem_of_superset (Iio_mem_nhds hlt) fun v hv ↦
            ascentProfileDeriv_of_le_neg_ascentPsi hv.le)
      exact ((hyd2.fun_add ((hφ_d2 u).const_mul δ)).const_mul κ).congr_deriv
        (by simp [q'', hlt.le])
    · have hu0 : u < 0 := hu.2.lt_of_ne hne.2.2
      exact (((hasDerivAt_ascentProfileDeriv hρ hΔ₁ ⟨hgt, hu0⟩).fun_add
        ((hφ_d2 u).const_mul δ)).const_mul κ).congr_deriv (by simp [q'', not_le.2 hgt])
  have hq_bdd_pi : ∀ u ∈ Icc (-Real.pi / 2) 0, 0 ≤ q u ∧ q u ≤ 1 := fun u hu ↦ by
    have hz_nn : 0 ≤ z u := add_nonneg (ascentProfile_nonneg hρ hΔ₁) (mul_nonneg hδ_nn (hφ_nn u))
    have hz_ub : z u ≤ 1 + K * δ := by
      have h1 := ascentProfile_le_one hρ hΔ₁ hu.2
      have h2 := mul_le_mul_of_nonneg_left (hφ_ub u hu) hδ_nn
      dsimp [z, K]; linarith
    refine ⟨mul_nonneg hκ_pos.le hz_nn, ?_⟩
    dsimp [q, κ]; rw [one_div_mul_eq_div, div_le_one hden_pos]; exact hz_ub
  have hq0 : q 0 = 0 := by
    dsimp [q, z, φ]; rw [ascentProfile_zero, mul_zero, Real.exp_zero]; ring
  have hcomp := le_ascentProfile_of_ae_hasDerivAt hρ hΔ₂
    (((absolutelyContinuousOnInterval_ascentProfile hρ hΔ₁ (-Ψ₂) 0).add
      (hφ_ac.const_mul δ)).const_mul κ)
    (((absolutelyContinuousOnInterval_ascentProfileDeriv hρ hΔ₁ (-Ψ₂) 0).add
      (hφ'_ac.const_mul δ)).const_mul κ)
    hqd1 hqd2 (fun u hu ↦ hq_bdd_pi u ⟨by linarith [hu.1], hu.2⟩) hq0 ?_
  · intro w hw
    have hq_le_y2 : q w ≤ ascentProfile ρ Δ₂ w := by
      rcases le_or_gt w (-Ψ₂) with hw_le | hw_gt
      · rw [ascentProfile_of_le_neg_ascentPsi hρ hΔ₂ hw_le]; exact (hq_bdd_pi w hw).2
      · exact hcomp w ⟨hw_gt.le, hw.2⟩
    have hy1_le_z : ascentProfile ρ Δ₁ w ≤ z w := by
      dsimp [z]; linarith [mul_nonneg hδ_nn (hφ_nn w)]
    have hz_le : z w ≤ (1 + K * δ) * ascentProfile ρ Δ₂ w := by
      dsimp [q, κ] at hq_le_y2
      rwa [one_div_mul_eq_div, div_le_iff₀' hden_pos] at hq_le_y2
    have hy2_le1 := ascentProfile_le_one hρ hΔ₂ hw.2
    nlinarith [mul_nonneg hK_pos.le hδ_nn]
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hnull] with u hu _
    have hu_pi : u ∈ Icc (-Real.pi / 2) 0 := ⟨by linarith [hu.1], hu.2⟩
    have hexp_ge1 : 1 ≤ Real.exp (-2 * u) := Real.one_le_exp (by linarith [hu.2])
    have hcurv : δ ≤ κ * (δ * φ'' u) := by
      have h4 : 4 * δ ≤ δ * φ'' u := by dsimp [φ'']; nlinarith
      have hκ4 : 2 * δ ≤ κ * (4 * δ) := by nlinarith [hhalf_le_κ]
      have := mul_le_mul_of_nonneg_left h4 hκ_pos.le
      linarith
    dsimp [q'']; split_ifs with hle
    · have hmax_nn := (ascentForcing_nonneg hρ.le hΔ₂ (w := u)).trans
        (le_max_right (sSup (q '' Icc u 0)) _)
      linarith
    · have hsup_bdd : BddAbove (q '' Icc u 0) :=
        ⟨1, by rintro _ ⟨v, hv, rfl⟩; exact (hq_bdd_pi v ⟨by linarith [hu.1, hv.1], hv.2⟩).2⟩
      have hq_le_sup : q u ≤ sSup (q '' Icc u 0) := le_csSup hsup_bdd ⟨u, ⟨le_rfl, hu.2⟩, rfl⟩
      have hκy_le : κ * ascentProfile ρ Δ₁ u ≤ sSup (q '' Icc u 0) := by
        have hy_z : ascentProfile ρ Δ₁ u ≤ z u := by
          dsimp [z]; linarith [mul_nonneg hδ_nn (hφ_nn u)]
        exact (mul_le_mul_of_nonneg_left hy_z hκ_pos.le).trans hq_le_sup
      have hκF_le : κ * ascentForcing ρ Δ₁ u ≤ ascentForcing ρ Δ₂ u + δ := by
        have h1 : κ * ascentForcing ρ Δ₁ u ≤ ascentForcing ρ Δ₁ u :=
          mul_le_of_le_one_left (ascentForcing_nonneg hρ.le hΔ₁) hκ_le1
        have h2 := (abs_le.mp (hF_diff u hu_pi)).2
        linarith
      have hmul_max : κ * max (ascentProfile ρ Δ₁ u) (ascentForcing ρ Δ₁ u) ≤
          max (sSup (q '' Icc u 0)) (ascentForcing ρ Δ₂ u) + δ := by
        rw [mul_max_of_nonneg _ _ hκ_pos.le]
        exact max_le
          (hκy_le.trans ((le_max_left _ _).trans (by linarith)))
          (hκF_le.trans (by linarith [le_max_right (sSup (q '' Icc u 0)) (ascentForcing ρ Δ₂ u)]))
      linarith

/-- For fixed $\rho > 0$, $\Delta \mapsto \Psi(\rho, \Delta)$ is continuous on $[0, +\infty)$. -/
theorem continuousOn_ascentPsi_delay {ρ : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (ascentPsi ρ) (Ici 0) := by
  intro Δ₀ hΔ₀
  have hF_unif := tendstoUniformlyOn_ascentForcing_delay hρ hΔ₀
  have hy_unif : TendstoUniformlyOn (ascentProfile ρ) (ascentProfile ρ Δ₀)
      (𝓝[Ici 0] Δ₀) (Icc (-Real.pi / 2) 0) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let K := Real.exp 4
    have hK_pos : 0 < K := Real.exp_pos 4
    let δ := min (1 / (2 * K)) (ε / (2 * K))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hKδ_le1 : K * δ ≤ 1 := by
      have h1 : δ ≤ 1 / (2 * K) := min_le_left _ _
      calc
        K * δ ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left h1 hK_pos.le
        _ = 1 / 2 := by field_simp
        _ ≤ 1 := by norm_num
    have hKδ_lt_ε : K * δ < ε := by
      have h1 : δ ≤ ε / (2 * K) := min_le_right _ _
      calc
        K * δ ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_left h1 hK_pos.le
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
    filter_upwards [self_mem_nhdsWithin,
      (Metric.tendstoUniformlyOn_iff.mp hF_unif) δ hδ_pos] with Δ hΔ hFi w hw
    have hF_le : ∀ v ∈ Icc (-Real.pi / 2) 0,
        |ascentForcing ρ Δ v - ascentForcing ρ Δ₀ v| ≤ δ := fun v hv ↦ by
      have h := hFi v hv; rw [Real.dist_eq, abs_sub_comm] at h; exact h.le
    have h1 := ascentProfile_sub_le_of_forcing_diff hρ hΔ hΔ₀ hδ_pos.le hKδ_le1 hF_le w hw
    have h2 := ascentProfile_sub_le_of_forcing_diff hρ hΔ₀ hΔ hδ_pos.le hKδ_le1
      (fun v hv ↦ by rw [abs_sub_comm]; exact hF_le v hv) w hw
    change ascentProfile ρ Δ w - ascentProfile ρ Δ₀ w ≤ K * δ at h1
    change ascentProfile ρ Δ₀ w - ascentProfile ρ Δ w ≤ K * δ at h2
    rw [Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith, h2⟩).trans_lt hKδ_lt_ε
  exact tendsto_ascentPsi_of_tendstoUniformlyOn hρ hΔ₀
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ h ↦ ⟨hρ, h⟩) hy_unif hF_unif

/-! ### Closed-form boundary evaluations at $\Delta = 0$ and $\Delta \ge 2\sqrt{2}$ -/

private lemma ascent_zero_delay_aux {ρ : ℝ} (hρ : 0 < ρ) :
    ascentPsi ρ 0 = Real.pi / 2 ∧
      ∀ w ∈ Icc (-Real.pi / 2) 0, ascentProfile ρ 0 w = Real.cos (Real.pi / 2 + w) := by
  set Ψ := ascentPsi ρ 0
  have hΨ_pos : 0 < Ψ := ascentPsi_pos hρ le_rfl
  have hΨ_le : Ψ ≤ Real.pi / 2 := ascentPsi_le_pi_div_two hρ le_rfl
  let y := ascentProfile ρ 0; let y' := ascentProfileDeriv ρ 0
  let E : ℝ → ℝ := fun w ↦ (y w - Real.cos (w + Ψ)) ^ 2 + (y' w + Real.sin (w + Ψ)) ^ 2
  have hE_cont : Continuous E :=
    (((continuous_ascentProfile hρ le_rfl).sub
      (Real.continuous_cos.comp (continuous_id.add continuous_const))).pow 2).add
      (((continuous_ascentProfileDeriv hρ le_rfl).add
        (Real.continuous_sin.comp (continuous_id.add continuous_const))).pow 2)
  have hE_deriv0 : ∀ w ∈ Ioo (-Ψ) 0, HasDerivAt E 0 w := fun w hw ↦ by
    have hdy := hasDerivAt_ascentProfile hρ le_rfl hw.2
    have hdy' : HasDerivAt y' (-y w) w := by
      simpa [y, y', ascentForcing_zero_delay, max_eq_left (ascentProfile_nonneg hρ le_rfl)]
        using hasDerivAt_ascentProfileDeriv hρ le_rfl hw
    have hd1 := ((hdy.fun_sub (((hasDerivAt_id' w).add_const Ψ).cos)).fun_pow 2)
    have hd2 := ((hdy'.fun_add (((hasDerivAt_id' w).add_const Ψ).sin)).fun_pow 2)
    exact (hd1.fun_add hd2).congr_deriv (by ring)
  have hE_anti := antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun _ ↦ (0 : ℝ)) (convex_Icc (-Ψ) 0)
    hE_cont.continuousOn
    (fun w hw ↦ by rw [interior_Icc] at hw; exact (hE_deriv0 w hw).hasDerivWithinAt)
    (fun _ _ ↦ le_rfl)
  have hE_left : E (-Ψ) = 0 := by
    dsimp [E, y, y']
    rw [ascentProfile_of_le_neg_ascentPsi hρ le_rfl le_rfl, ascentProfileDeriv_neg_ascentPsi,
      neg_add_cancel, Real.cos_zero, Real.sin_zero]
    norm_num
  have hy_eq : ∀ w ∈ Icc (-Ψ) 0, y w = Real.cos (w + Ψ) := fun w hw ↦ by
    have hle : E w ≤ 0 := (hE_anti ⟨le_rfl, by linarith⟩ hw hw.1).trans_eq hE_left
    have hsq : (y w - Real.cos (w + Ψ)) ^ 2 ≤ 0 := by
      dsimp [E] at hle; nlinarith [sq_nonneg (y' w + Real.sin (w + Ψ))]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  have hcos_Ψ : Real.cos Ψ = 0 := by
    have h0 := hy_eq 0 ⟨by linarith, le_rfl⟩
    simpa [y] using h0.symm
  have hΨ_eq : Ψ = Real.pi / 2 := hΨ_le.eq_of_not_lt fun hlt ↦
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne' hcos_Ψ
  exact ⟨hΨ_eq, fun w hw ↦ by
    have hw' : w ∈ Icc (-Ψ) 0 := ⟨by linarith [hw.1], hw.2⟩
    simpa [y, hΨ_eq, add_comm] using hy_eq w hw'⟩

/-- At delay $\Delta = 0$, the minimal ascent time equals $\Psi(\rho, 0) = \pi / 2$ for every
$\rho > 0$. -/
theorem ascentPsi_zero_delay {ρ : ℝ} (hρ : 0 < ρ) : ascentPsi ρ 0 = Real.pi / 2 :=
  (ascent_zero_delay_aux hρ).1

/-- At delay $\Delta = 0$, the limiting ascent profile equals $y_{\rho, 0}(w) = \cos(\pi / 2 + w)$
on $[-\pi / 2, 0]$ for every $\rho > 0$. -/
theorem ascentProfile_zero_delay {ρ w : ℝ} (hρ : 0 < ρ) (hw : w ∈ Icc (-Real.pi / 2) 0) :
    ascentProfile ρ 0 w = Real.cos (Real.pi / 2 + w) :=
  (ascent_zero_delay_aux hρ).2 w hw

private lemma ascentForcing_one_eq_one_of_two_mul_sqrt_two_le {Δ w : ℝ}
    (hΔ : 2 * Real.sqrt 2 ≤ Δ) (hw : w ∈ Icc (-Real.sqrt 2) 0) :
    ascentForcing 1 Δ w = 1 := by
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hΔ0 : 0 ≤ Δ := by linarith
  have hθ : delayFirstZero Δ = Real.sqrt 2 := delayFirstZero_eq_sqrt_two_of_le (by linarith)
  have hw_Icc : w ∈ Icc (-Δ) 0 := ⟨by linarith [hw.1], hw.2⟩
  rw [ascentForcing_def, indicator_of_mem hw_Icc, Pi.one_apply, mul_one, one_mul, hθ,
    delayCos_of_nonpos hΔ0 (by linarith [hw.1])]

/-- For $\rho = 1$ and $\Delta \ge 2\sqrt{2}$, the minimal ascent time equals
$\Psi(1, \Delta) = \sqrt{2}$. -/
theorem ascentPsi_one_of_two_mul_sqrt_two_le {Δ : ℝ} (hΔ : 2 * Real.sqrt 2 ≤ Δ) :
    ascentPsi 1 Δ = Real.sqrt 2 := by
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hΔ0 : 0 ≤ Δ := by linarith
  have hroot_all : ∀ n : ℕ, ascentRoot 1 Δ n = Real.sqrt 2 := fun n ↦ by
    symm; refine eq_ascentRoot_of_ascentH_eq_one zero_lt_one hΔ0 hrt2_pos ?_
    have hg_c := ContinuousOn.sup (continuousOn_ascentBeta zero_lt_one hΔ0 n)
      (continuousOn_ascentForcing (ρ := 1) hΔ0)
    rw [ascentH_def, doubleIntegral_eq_single_aux hg_c (by linarith) le_rfl]
    have hcongr : (∫ v in (-Real.sqrt 2)..0, (0 - v) *
        max (ascentBeta 1 Δ n v) (ascentForcing 1 Δ v)) = ∫ v in (-Real.sqrt 2)..0, -v :=
      intervalIntegral.integral_congr fun v hv ↦ by
        rw [uIcc_of_le (by linarith)] at hv
        rw [ascentForcing_one_eq_one_of_two_mul_sqrt_two_le hΔ hv,
          max_eq_right (ascentBeta_le_one zero_lt_one hΔ0 n hv.2), zero_sub, mul_one]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun v ↦ -(v ^ 2 / 2))
      (fun v _ ↦ (((hasDerivAt_id' v).fun_pow 2).div_const 2).fun_neg.congr_deriv (by ring))
      (continuous_neg.intervalIntegrable _ _)]
    rw [neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [ascentPsi_def]; simp [hroot_all]

/-- For $\rho = 1$ and $\Delta \ge 2\sqrt{2}$, the limiting ascent profile equals
$y_{1, \Delta}(w) = 1 - (w + \sqrt{2})^2 / 2$ on $[-\sqrt{2}, 0]$. -/
theorem ascentProfile_one_of_two_mul_sqrt_two_le {Δ w : ℝ} (hΔ : 2 * Real.sqrt 2 ≤ Δ)
    (hw : w ∈ Icc (-Real.sqrt 2) 0) :
    ascentProfile 1 Δ w = 1 - (w + Real.sqrt 2) ^ 2 / 2 := by
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hΔ0 : 0 ≤ Δ := by linarith
  have hΨ := ascentPsi_one_of_two_mul_sqrt_two_le hΔ
  have hw' : w ∈ Icc (-ascentPsi 1 Δ) 0 := by rwa [hΨ]
  have hy_eq := ascentProfile_eq_sub_integral zero_lt_one hΔ0 hw'
  have hg_c := ContinuousOn.sup (continuousOn_ascentProfile zero_lt_one hΔ0)
    (continuousOn_ascentForcing (ρ := 1) hΔ0)
  rw [doubleIntegral_eq_single_aux hg_c (hw'.1.trans hw'.2) hw'.2, hΨ] at hy_eq
  have hcongr : (∫ v in (-Real.sqrt 2)..w, (w - v) *
      max (ascentProfile 1 Δ v) (ascentForcing 1 Δ v)) = ∫ v in (-Real.sqrt 2)..w, (w - v) :=
    intervalIntegral.integral_congr fun v hv ↦ by
      rw [uIcc_of_le hw.1] at hv
      rw [ascentForcing_one_eq_one_of_two_mul_sqrt_two_le hΔ ⟨hv.1, hv.2.trans hw.2⟩,
        max_eq_right (ascentProfile_le_one zero_lt_one hΔ0 (hv.2.trans hw.2)), mul_one]
  rw [hy_eq, hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v ↦ -((w - v) ^ 2 / 2))
    (fun v _ ↦
      ((((hasDerivAt_const v w).fun_sub (hasDerivAt_id' v)).fun_pow 2).div_const 2).fun_neg
        |>.congr_deriv (by ring))
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- Universal lower bound $\sqrt{2} \le \Psi(1, \Delta)$ for every $\Delta \ge 0$. -/
theorem sqrt_two_le_ascentPsi_one {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Real.sqrt 2 ≤ ascentPsi 1 Δ := by
  rcases le_or_gt (2 * Real.sqrt 2) Δ with hge | hlt
  · exact (ascentPsi_one_of_two_mul_sqrt_two_le hge).ge
  · exact (ascentPsi_one_of_two_mul_sqrt_two_le le_rfl).symm.trans_le
      (antitoneOn_ascentPsi_delay zero_lt_one hΔ (mem_Ici.mpr (by positivity)) hlt.le)

/-! ### Remark 3: Unique critical fixed point $\Psi(1, \gamma) = \gamma \in [\sqrt{2}, \pi/2]$ -/

/-- Existence and uniqueness of the fixed point $\gamma \ge 0$ solving
$\Psi(1, \gamma) = \gamma$. -/
theorem existsUnique_ascentPsi_one_fixedPoint : ∃! γ : ℝ, 0 ≤ γ ∧ ascentPsi 1 γ = γ := by
  let φ : ℝ → ℝ := fun Δ ↦ ascentPsi 1 Δ - Δ
  have hφ_strict : StrictAntiOn φ (Ici 0) := fun u hu v hv huv ↦ by
    have hpsi := antitoneOn_ascentPsi_delay zero_lt_one hu hv huv.le
    dsimp [φ]; linarith
  have hφ_cont : ContinuousOn φ (Icc (Real.sqrt 2) (Real.pi / 2)) :=
    ((continuousOn_ascentPsi_delay zero_lt_one).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (Real.sqrt_nonneg 2)))).sub continuousOn_id
  have hle_ab : Real.sqrt 2 ≤ Real.pi / 2 := by
    simpa only [delayFirstZero_zero] using sqrt_two_le_delayFirstZero (le_rfl : (0 : ℝ) ≤ 0)
  have hφ_a : 0 ≤ φ (Real.sqrt 2) :=
    sub_nonneg.mpr (sqrt_two_le_ascentPsi_one (Real.sqrt_nonneg 2))
  have hφ_b : φ (Real.pi / 2) ≤ 0 :=
    sub_nonpos.mpr (ascentPsi_le_pi_div_two zero_lt_one (by positivity))
  obtain ⟨γ, hγ_mem, hφ_γ⟩ := intermediate_value_Icc' hle_ab hφ_cont ⟨hφ_b, hφ_a⟩
  refine ⟨γ, ⟨(Real.sqrt_nonneg 2).trans hγ_mem.1, sub_eq_zero.mp hφ_γ⟩, ?_⟩
  rintro γ' ⟨hγ'_nn, hγ'_eq⟩
  exact hφ_strict.injOn hγ'_nn ((Real.sqrt_nonneg 2).trans hγ_mem.1)
    ((sub_eq_zero.mpr hγ'_eq).trans hφ_γ.symm)

/-- Critical delay threshold $\gamma \in [\sqrt{2}, \pi / 2]$ defined as the unique nonnegative
solution of $\Psi(1, \gamma) = \gamma$. -/
noncomputable def criticalDelayGamma : ℝ :=
  Classical.choose existsUnique_ascentPsi_one_fixedPoint.exists

/-- Explicit unfolding definition of `criticalDelayGamma`. -/
theorem criticalDelayGamma_def :
    criticalDelayGamma = Classical.choose existsUnique_ascentPsi_one_fixedPoint.exists := by rfl

/-- The critical delay $\gamma$ is nonnegative. -/
theorem criticalDelayGamma_nonneg : 0 ≤ criticalDelayGamma :=
  (Classical.choose_spec existsUnique_ascentPsi_one_fixedPoint.exists).1

/-- Fixed-point identity $\Psi(1, \gamma) = \gamma$. -/
@[simp, grind =]
theorem ascentPsi_one_criticalDelayGamma : ascentPsi 1 criticalDelayGamma = criticalDelayGamma :=
  (Classical.choose_spec existsUnique_ascentPsi_one_fixedPoint.exists).2

/-- Enclosure $\gamma \in [\sqrt{2}, \pi / 2]$ of `criticalDelayGamma`. -/
theorem criticalDelayGamma_mem_Icc : criticalDelayGamma ∈ Icc (Real.sqrt 2) (Real.pi / 2) :=
  ⟨ascentPsi_one_criticalDelayGamma ▸ sqrt_two_le_ascentPsi_one criticalDelayGamma_nonneg,
    ascentPsi_one_criticalDelayGamma ▸
      ascentPsi_le_pi_div_two zero_lt_one criticalDelayGamma_nonneg⟩

/-- The critical delay $\gamma$ is strictly positive. -/
theorem criticalDelayGamma_pos : 0 < criticalDelayGamma :=
  (Real.sqrt_pos.mpr (by norm_num)).trans_le criticalDelayGamma_mem_Icc.1

/-- Uniqueness characterization of `criticalDelayGamma` among nonnegative delays. -/
theorem eq_criticalDelayGamma_iff {γ : ℝ} (hγ : 0 ≤ γ) :
    ascentPsi 1 γ = γ ↔ γ = criticalDelayGamma :=
  ⟨fun h ↦ existsUnique_ascentPsi_one_fixedPoint.unique ⟨hγ, h⟩
      ⟨criticalDelayGamma_nonneg, ascentPsi_one_criticalDelayGamma⟩,
    by rintro rfl; exact ascentPsi_one_criticalDelayGamma⟩

/-- For $0 \le \Delta < \gamma$, the minimal ascent time strictly exceeds the delay:
$\Delta < \Psi(1, \Delta)$. -/
theorem lt_ascentPsi_one_of_lt_criticalDelayGamma {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (h : Δ < criticalDelayGamma) : Δ < ascentPsi 1 Δ :=
  h.trans_le (ascentPsi_one_criticalDelayGamma.symm.trans_le
    (antitoneOn_ascentPsi_delay zero_lt_one hΔ criticalDelayGamma_nonneg h.le))

/-- For $\Delta > \gamma$, the minimal ascent time is strictly smaller than the delay:
$\Psi(1, \Delta) < \Delta$. -/
theorem ascentPsi_one_lt_of_criticalDelayGamma_lt {Δ : ℝ} (h : criticalDelayGamma < Δ) :
    ascentPsi 1 Δ < Δ :=
  (antitoneOn_ascentPsi_delay zero_lt_one criticalDelayGamma_nonneg
    (criticalDelayGamma_nonneg.trans h.le) h.le).trans_lt
    (ascentPsi_one_criticalDelayGamma.trans_lt h)

end Papers.arxiv_2306_13228
