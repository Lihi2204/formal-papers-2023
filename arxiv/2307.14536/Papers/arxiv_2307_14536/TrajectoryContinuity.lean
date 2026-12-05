module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Dashti, Duc-Lam Duong, "Stability
   of particle trajectories of scalar conservation laws and applications in Bayesian inverse
   problems", arXiv:2307.14536 (v1), https://arxiv.org/abs/2307.14536. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2307_14536.Trajectories
public import PaperLib.Analysis.PDE.ScalarLaxOleinik.FilippovOleinikLimits
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Section 2 (Part II): Oleĭnik Trajectory Continuity and Vanishing-Viscosity Limits

Formalizes Sections 2.3–2.4 (`\label{thm:trajectory_cont}` and `\label{thm:cont_vis}`) of Masoumeh
Dashti and Duc-Lam Duong, *Stability of particle trajectories of scalar conservation laws and
applications in Bayesian inverse problems* (`arXiv:2307.14536v1`, lines 509–587):
1. Uniform convergence on $[t_0, T]$ for Filippov trajectories along $L^1_{\mathrm{loc}}$-convergent
   Oleĭnik approximations and exact Kružkov solutions (`tendstoUniformlyOn_of_subseq_lipschitz`,
   `tendstoUniformlyOn_filippovTrajectory_of_oleinik`,
   `tendstoUniformlyOn_filippovTrajectory_of_upper_oleinik`,
   `tendstoUniformlyOn_filippovTrajectory_convex`,
   `tendstoUniformlyOn_filippovTrajectory_concave`, `\label{thm:trajectory_cont}`).
2. Existence of classical/Carathéodory ODE trajectories along smooth viscous solutions
   (`exists_viscous_ode_trajectory`) and uniform convergence on $[t_0, T]$ of vanishing-viscosity
   ODE trajectories (`tendstoUniformlyOn_vanishingViscosity_trajectory_convex`,
   `tendstoUniformlyOn_vanishingViscosity_trajectory_concave`, `\label{thm:cont_vis}`).

## Axioms and scope

* Section 1 (`TrajectoryContinuity`) and `exists_viscous_ode_trajectory` are proved strictly under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
* Section 2 (`tendstoUniformlyOn_vanishingViscosity_trajectory_convex` and
  `tendstoUniformlyOn_vanishingViscosity_trajectory_concave`) relies on the published vanishing-
  viscosity pillar `ConservationLaw.oleinik_kruzkov_vanishingViscosity`. No unused
  `SatisfiesShockSpeedStrict` binder is included because the uniform Oleĭnik bound yields uniform
  convergence directly; transversal shock avoidance under `SatisfiesShockSpeedStrict` is proved
  in `TrafficTracesMass.lean`.

## Formalization notes

* In `\label{thm:cont_vis}`, the source lists `SatisfiesShockSpeedStrict` (`\ref{Ass:shockspeed}`)
  as a hypothesis, whereas uniform Oleĭnik regularity yields uniform trajectory convergence
  unconditionally without shock-speed separation.
-/

public section
namespace Papers.arxiv_2307_14536

open Bornology ConservationLaw Filter Function MeasureTheory Metric Set TauCeti.PDE Topology
open scoped ENNReal NNReal

private lemma locallyLipschitz_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    LocallyLipschitz f :=
  (hf.of_le (by norm_num)).locallyLipschitz

private lemma deriv_deriv_neg_comp_neg {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (s : ℝ) :
    deriv (deriv (fun r ↦ -f (-r))) s = -deriv (deriv f) (-s) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'1_cd : ContDiff ℝ 1 (deriv f) := by
    have h := (contDiff_succ_iff_deriv (n := 1)).mp
      (by simpa [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num] using hf)
    simpa using h.2.2
  have hf'1 : Differentiable ℝ (deriv f) := hf'1_cd.differentiable one_ne_zero
  have hd1 : deriv (fun r ↦ -f (-r)) = fun r ↦ deriv f (-r) := funext fun r ↦ by
    simpa [Function.comp_def] using ((hf1 (-r)).hasDerivAt.comp r (hasDerivAt_id' r).neg).neg.deriv
  rw [hd1]
  simpa [Function.comp_def] using ((hf'1 (-s)).hasDerivAt.comp s (hasDerivAt_id' s).neg).deriv

private lemma deriv_deriv_neg_comp_neg_ge {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M c : ℝ}
    (hconc : ∀ s ∈ Icc (-M) M, deriv (deriv f) s ≤ -c) {s : ℝ} (hs : s ∈ Icc (-M) M) :
    c ≤ deriv (deriv (fun r ↦ -f (-r))) s := by
  rw [deriv_deriv_neg_comp_neg hf s]
  linarith [hconc (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]

private lemma ae_abs_neg_le {v₀ : ℝ → ℝ} {M : ℝ} (h : ∀ᵐ x ∂volume, |v₀ x| ≤ M) :
    ∀ᵐ x ∂volume, |(-v₀) x| ≤ M :=
  h.mono fun _ hy ↦ by simpa only [Pi.neg_apply, abs_neg] using hy

private lemma satisfiesVelocityConvexAssump_comp_neg {w : ℝ → ℝ}
    (hw : SatisfiesVelocityConcaveAssump w) :
    SatisfiesVelocityConvexAssump (fun s ↦ w (-s)) := by
  obtain ⟨hc, hb, ha⟩ := satisfiesVelocityConcaveAssump_iff.mp hw
  refine satisfiesVelocityConvexAssump_iff.mpr ⟨hc.comp continuous_neg, hb.subset ?_,
    fun a b hab ↦ ha (neg_le_neg hab)⟩
  rintro y ⟨s, rfl⟩; exact ⟨-s, rfl⟩

private lemma lipschitzOnWith_comp_neg {w : ℝ → ℝ} {M : ℝ} {Lw : ℝ≥0}
    (hw_lip : LipschitzOnWith Lw w (Icc (-M) M)) :
    LipschitzOnWith Lw (fun s ↦ w (-s)) (Icc (-M) M) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have h1 := hw_lip.dist_le_mul (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simpa only [dist_neg_neg] using h1

private lemma exists_abs_le_of_isBounded_range {w : ℝ → ℝ} (hw : IsBounded (range w)) :
    ∃ Mw : ℝ, 0 ≤ Mw ∧ ∀ s : ℝ, |w s| ≤ Mw := by
  obtain ⟨C, hC⟩ := hw.exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun s ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using (hC (w s) ⟨s, rfl⟩).trans (le_max_left C 0)

private lemma abs_mem_filippovVelSet_le {w : ℝ → ℝ} {Mw : ℝ} (hw_bd : ∀ s : ℝ, |w s| ≤ Mw)
    {v : ℝ → ℝ → ℝ} {t x ξ : ℝ} (hξ : ξ ∈ filippovVelSet w v t x) : |ξ| ≤ Mw := by
  rw [filippovVelSet_apply, ODE.mem_filippovInterval_iff] at hξ
  have h1 := abs_le.mp (hw_bd (essRightTrace (v t) x))
  have h2 := abs_le.mp (hw_bd (essLeftTrace (v t) x))
  exact abs_le.mpr ⟨(le_min h1.1 h2.1).trans hξ.1, hξ.2.trans (max_le h1.2 h2.2)⟩

/-! ### Section 1: Trajectory Continuity under Oleĭnik Approximations (`thm:trajectory_cont`) -/

section TrajectoryContinuity

/-- **Arzelà–Ascoli subsequence-uniqueness convergence criterion**: if a sequence `z_n` of
uniformly `Mw`-Lipschitz functions on `[t₀, T]` with `z_n n t₀ = x₀` has the property that every
uniformly convergent subsequence agrees with `z` on `[t₀, T]`, then the full sequence `z_n`
converges uniformly to `z` on `[t₀, T]`. -/
theorem tendstoUniformlyOn_of_subseq_lipschitz {t₀ T x₀ : ℝ} (ht₀T : t₀ ≤ T) {Mw : ℝ≥0}
    {z_n : ℕ → ℝ → ℝ} (hz_init : ∀ n, z_n n t₀ = x₀)
    (hz_lip : ∀ n, LipschitzOnWith Mw (z_n n) (Icc t₀ T)) {z : ℝ → ℝ}
    (hsub : ∀ (φ : ℕ → ℕ) (y : ℝ → ℝ), StrictMono φ →
      TendstoUniformlyOn (fun k ↦ z_n (φ k)) y atTop (Icc t₀ T) → EqOn y z (Icc t₀ T)) :
    TendstoUniformlyOn z_n z atTop (Icc t₀ T) := by
  classical
  by_contra hnot
  rw [Metric.tendstoUniformlyOn_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  rw [Filter.frequently_atTop] at hbad
  let step : ℕ → ℕ := fun N ↦ Classical.choose (hbad (N + 1))
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hbad 0)) fun _ prev ↦ step prev
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    have hs : φ k + 1 ≤ step (φ k) := (Classical.choose_spec (hbad (φ k + 1))).1
    exact Nat.lt_of_succ_le hs
  have hφ_bad : ∀ k : ℕ, ∃ t ∈ Icc t₀ T, ε ≤ dist (z t) (z_n (φ k) t) := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hbad 0)).2
    | succ k => exact (Classical.choose_spec (hbad (φ k + 1))).2
  let K : Set ℝ := closedBall x₀ ((Mw : ℝ) * (T - t₀))
  have hK_comp : IsCompact K := isCompact_closedBall _ _
  have hmem : ∀ k : ℕ, ∀ t ∈ Icc t₀ T, z_n (φ k) t ∈ K := fun k t ht ↦ by
    have hd := (lipschitzOnWith_iff_dist_le_mul.mp (hz_lip (φ k))) t ht t₀
      (left_mem_Icc.mpr ht₀T)
    rw [hz_init (φ k)] at hd
    refine mem_closedBall.mpr (hd.trans (mul_le_mul_of_nonneg_left ?_ Mw.coe_nonneg))
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  let f : ℕ → BoundedContinuousFunction (Icc t₀ T) ℝ := fun k ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun t ↦ z_n (φ k) t.1,
      (hz_lip (φ k)).continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have heq : Equicontinuous (fun (p : range f) (t : Icc t₀ T) ↦ p.1 t) := by
    intro t
    rw [Metric.equicontinuousAt_iff]
    intro η hη
    refine ⟨η / ((Mw : ℝ) + 1), by positivity, fun s hst ⟨_, k, rfl⟩ ↦ ?_⟩
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp (hz_lip (φ k))) t.1 t.2 s.1 s.2
    have hpos : 0 < (Mw : ℝ) + 1 := by positivity
    rw [dist_comm] at hst
    exact h1.trans_lt <| (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt <|
      (mul_lt_mul_of_pos_left hst hpos).trans_eq (by field_simp [hpos.ne'])
  have hcomp : IsCompact (closure (range f)) :=
    BoundedContinuousFunction.arzela_ascoli K hK_comp (range f)
      (by rintro _ t ⟨k, rfl⟩; exact hmem k t.1 t.2) heq
  obtain ⟨f_lim, _, ψ, hψ_mono, hlim⟩ := hcomp.tendsto_subseq fun k ↦ subset_closure ⟨k, rfl⟩
  let y : ℝ → ℝ := fun t ↦ if ht : t ∈ Icc t₀ T then f_lim ⟨t, ht⟩ else 0
  have hunif : TendstoUniformlyOn (fun j ↦ z_n (φ (ψ j))) y atTop (Icc t₀ T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim η hη
    refine eventually_atTop.mpr ⟨N, fun j hj t ht ↦ ?_⟩
    have hdist : dist (f (ψ j) ⟨t, ht⟩) (f_lim ⟨t, ht⟩) < η :=
      (BoundedContinuousFunction.dist_coe_le_dist ⟨t, ht⟩).trans_lt (hN j hj)
    rw [dist_comm] at hdist
    have hy_eq : y t = f_lim ⟨t, ht⟩ := by dsimp only [y]; split_ifs; rfl
    simpa only [hy_eq, f, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
      using hdist
  have heq_yz : EqOn y z (Icc t₀ T) := hsub (φ ∘ ψ) y (hφ_mono.comp hψ_mono) hunif
  have hunif_z : TendstoUniformlyOn (fun j ↦ z_n (φ (ψ j))) z atTop (Icc t₀ T) :=
    fun s hs ↦ Filter.Eventually.mono (hunif s hs) fun j hj t ht ↦ by
      dsimp only at hj ⊢; rw [← heq_yz ht]; exact hj t ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif_z) ε hε)
  obtain ⟨t, ht, hbad_t⟩ := hφ_bad (ψ N)
  exact (hN N le_rfl t ht).not_ge hbad_t

private lemma bdd_le_of_forall_traj {u : ℕ → ℝ} {b : ℝ} (h : ∀ n, u n ≤ b) :
    atTop.IsBoundedUnder (· ≤ ·) u := ⟨b, eventually_map.mpr (Eventually.of_forall h)⟩

private lemma bdd_ge_of_forall_traj {u : ℕ → ℝ} {a : ℝ} (h : ∀ n, a ≤ u n) :
    atTop.IsBoundedUnder (· ≥ ·) u := ⟨a, eventually_map.mpr (Eventually.of_forall h)⟩

private def clampVelTraj (Mw y : ℝ) : ℝ := max (-Mw) (min Mw y)

private lemma clampVelTraj_mem {Mw : ℝ} (hMw : 0 ≤ Mw) (y : ℝ) :
    clampVelTraj Mw y ∈ Icc (-Mw) Mw :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampVelTraj_eq_of_abs_le {Mw y : ℝ} (hy : |y| ≤ Mw) : clampVelTraj Mw y = y := by
  have h := abs_le.mp hy; dsimp only [clampVelTraj]; rw [min_eq_right h.2, max_eq_right h.1]

private lemma clampVelTraj_neg {Mw : ℝ} (hMw : 0 ≤ Mw) (y : ℝ) :
    clampVelTraj Mw (-y) = -clampVelTraj Mw y := by
  dsimp only [clampVelTraj]; simp only [min_def, max_def]; split_ifs <;> linarith

private lemma ae_nonneg_of_forall_integral_nonneg {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {h : ℝ → ℝ}
    (hh_int : IntervalIntegrable h volume t₀ T)
    (hh_pos : ∀ a b, t₀ ≤ a → a ≤ b → b ≤ T → 0 ≤ ∫ s in a..b, h s) :
    ∀ᵐ t ∂(volume.restrict (Icc t₀ T)), 0 ≤ h t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hT_ae : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  filter_upwards [hh_int.ae_hasDerivAt_integral, hT_ae] with t ht_diff htT ht_mem
  have hd : HasDerivAt (fun x ↦ ∫ s in t₀..x, h s) (h t) t :=
    ht_diff (by rwa [uIcc_of_le ht₀T]) t₀ left_mem_uIcc
  refine ge_of_tendsto (hd.tendsto_slope.mono_left
    (nhdsWithin_mono t (s := Ioi t) fun _ (h' : t < _) ↦ h'.ne')) ?_
  filter_upwards [Ioo_mem_nhdsGT (ht_mem.2.lt_of_ne htT)] with x ⟨htx, hxT⟩
  rw [slope_def_field]
  have h1 := hh_int.mono_set (by
    rw [uIcc_of_le ht_mem.1, uIcc_of_le ht₀T]; exact Icc_subset_Icc_right (htx.le.trans hxT.le))
  have h2 := hh_int.mono_set (by
    rw [uIcc_of_le htx.le, uIcc_of_le ht₀T]; exact Icc_subset_Icc ht_mem.1 hxT.le)
  rw [show (∫ s in t₀..x, h s) - ∫ s in t₀..t, h s = ∫ s in t..x, h s by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]]
  exact div_nonneg (hh_pos t x ht_mem.1 htx.le hxT.le) (sub_pos.mpr htx).le

private lemma intervalIntegral_sub_of_rep_traj {t₀ T a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) {z g : ℝ → ℝ} (hg : IntervalIntegrable g volume t₀ T)
    (hz : ∀ t ∈ Icc t₀ T, z t = z t₀ + ∫ s in t₀..t, g s) :
    z b - z a = ∫ s in a..b, g s := by
  have h1 : uIcc t₀ a ⊆ uIcc t₀ T := by
    rw [uIcc_of_le ha, uIcc_of_le (ha.trans (hab.trans hb))]
    exact Icc_subset_Icc_right (hab.trans hb)
  have h2 : uIcc a b ⊆ uIcc t₀ T := by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]; exact Icc_subset_Icc ha hb
  rw [hz b ⟨ha.trans hab, hb⟩, hz a ⟨ha, hab.trans hb⟩, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals (hg.mono_set h1) (hg.mono_set h2),
    add_sub_cancel_left]

private lemma lintegral_ofReal_const_sub_eq_traj {t₀ T a b Mw : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume t₀ T) (hle : ∀ s, g s ≤ Mw) :
    ∫⁻ s, ENNReal.ofReal (Mw - g s) ∂(volume.restrict (Ioc a b)) =
      ENNReal.ofReal (∫ s in a..b, (Mw - g s)) := by
  have hsub : uIcc a b ⊆ uIcc t₀ T := by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]; exact Icc_subset_Icc ha hb
  have hi : Integrable (fun s ↦ Mw - g s) (volume.restrict (Ioc a b)) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      ((intervalIntegrable_const.sub hg).mono_set hsub)).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun s ↦ sub_nonneg.mpr (hle s)),
    ← intervalIntegral.integral_of_le hab]

private lemma filippov_fatou_upper_bound_traj {t₀ T Mw : ℝ} (ht₀T : t₀ ≤ T) (hMw : 0 ≤ Mw)
    {z_n : ℕ → ℝ → ℝ} {z : ℝ → ℝ} {g_n : ℕ → ℝ → ℝ} {vel : ℝ → ℝ}
    (hz_lim : ∀ t ∈ Icc t₀ T, Tendsto (fun n ↦ z_n n t) atTop (𝓝 (z t)))
    (hg_int : ∀ n, IntervalIntegrable (g_n n) volume t₀ T)
    (hz_rep : ∀ n, ∀ t ∈ Icc t₀ T, z_n n t = z_n n t₀ + ∫ s in t₀..t, g_n n s)
    (hg_bd : ∀ n, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)), |g_n n t| ≤ Mw)
    (hvel_int : IntervalIntegrable vel volume t₀ T)
    (hz_rep_vel : ∀ t ∈ Icc t₀ T, z t = z t₀ + ∫ s in t₀..t, vel s)
    (hvel_bd : ∀ᵐ t ∂(volume.restrict (Icc t₀ T)), ‖vel t‖ ≤ Mw) :
    ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
      vel t ≤ limsup (fun n ↦ clampVelTraj Mw (g_n n t)) atTop := by
  let gClamp : ℕ → ℝ → ℝ := fun n s ↦ clampVelTraj Mw (g_n n s)
  let gSup : ℝ → ℝ := fun s ↦ limsup (fun n ↦ gClamp n s) atTop
  have hgC_mem : ∀ n s, gClamp n s ∈ Icc (-Mw) Mw := fun n s ↦ clampVelTraj_mem hMw _
  have hgC_eq : ∀ n, ∀ᵐ s ∂(volume.restrict (Icc t₀ T)), gClamp n s = g_n n s := fun n ↦
    (hg_bd n).mono fun _ hs ↦ clampVelTraj_eq_of_abs_le hs
  have hgC_aem : ∀ n, AEMeasurable (gClamp n) (volume.restrict (Icc t₀ T)) := fun n ↦
    aemeasurable_const.max (aemeasurable_const.min
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T).mp
        (hg_int n)).aestronglyMeasurable.aemeasurable)
  have hgSup_mem : ∀ s, gSup s ∈ Icc (-Mw) Mw := fun s ↦
    ⟨le_limsup_of_le (bdd_le_of_forall_traj fun n ↦ (hgC_mem n s).2)
        (fun _ hb ↦ by obtain ⟨n, hn⟩ := hb.exists; exact (hgC_mem n s).1.trans hn),
      limsup_le_of_le (bdd_ge_of_forall_traj fun n ↦ (hgC_mem n s).1).isCobounded_flip
        (Eventually.of_forall fun n ↦ (hgC_mem n s).2)⟩
  have hgSup_int : IntervalIntegrable gSup volume t₀ T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T]
    exact Integrable.mono' (integrableOn_const (C := Mw) isCompact_Icc.measure_lt_top.ne)
      (AEMeasurable.limsup hgC_aem).aestronglyMeasurable (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr (hgSup_mem s))
  have hgC_int : ∀ n, IntervalIntegrable (gClamp n) volume t₀ T := fun n ↦
    (hg_int n).congr_ae (by
      rw [EventuallyEq, uIoc_of_le ht₀T, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hgC_eq n)] with s hs hsmem
      exact (hs (Ioc_subset_Icc_self hsmem)).symm)
  have hofReal_sup : ∀ s,
      ENNReal.ofReal (Mw - gSup s) ≤ liminf (fun n ↦ ENNReal.ofReal (Mw - gClamp n s)) atTop := by
    intro s
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := Mw)).sub
        (by simpa only [add_zero] using (tendsto_const_nhds (x := gSup s)).add h0)))
      (Eventually.of_forall fun k : ℕ ↦ ?_)
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have hev := eventually_lt_of_limsup_lt (show gSup s < gSup s + ((k : ℝ) + 1)⁻¹ by linarith)
      (bdd_le_of_forall_traj fun n ↦ (hgC_mem n s).2)
    exact le_liminf_of_le (by isBoundedDefault)
      (hev.mono fun _ _ ↦ ENNReal.ofReal_le_ofReal (by linarith))
  have hint_sup : ∀ a b, t₀ ≤ a → a ≤ b → b ≤ T → 0 ≤ ∫ s in a..b, (gSup s - vel s) := by
    intro a b ha hab hb
    let μ := volume.restrict (Ioc a b)
    have hsub_ab : uIcc a b ⊆ uIcc t₀ T := by
      rw [uIcc_of_le hab, uIcc_of_le ht₀T]; exact Icc_subset_Icc ha hb
    have hzn_sub : ∀ n, z_n n b - z_n n a = ∫ s in a..b, gClamp n s := fun n ↦
      intervalIntegral_sub_of_rep_traj ha hab hb (hgC_int n) fun t ht ↦ by
        rw [hz_rep n t ht]; congr 1; refine intervalIntegral.integral_congr_ae ?_
        have hsub : uIoc t₀ t ⊆ Icc t₀ T := by
          rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hgC_eq n)] with s hs hsmem
        exact (hs (hsub hsmem)).symm
    have hz_sub : z b - z a = ∫ s in a..b, vel s :=
      intervalIntegral_sub_of_rep_traj ha hab hb hvel_int hz_rep_vel
    have hfatou : ∫⁻ s, ENNReal.ofReal (Mw - gSup s) ∂μ ≤
        liminf (fun n ↦ ∫⁻ s, ENNReal.ofReal (Mw - gClamp n s) ∂μ) atTop :=
      (lintegral_mono hofReal_sup).trans (lintegral_liminf_le' fun n ↦
        ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          (aemeasurable_const.sub ((hgC_aem n).mono_measure
            (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb)) le_rfl))))
    have hRHS_lim : Tendsto (fun n ↦ ENNReal.ofReal (Mw * (b - a) - (z_n n b - z_n n a)))
        atTop (𝓝 (ENNReal.ofReal (∫ s in a..b, (Mw - vel s)))) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hvel_int.mono_set hsub_ab),
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) Mw, ← hz_sub]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub ((hz_lim b ⟨ha.trans hab, hb⟩).sub (hz_lim a ⟨ha, hab.trans hb⟩)))
    have hfatou' : ENNReal.ofReal (∫ s in a..b, (Mw - gSup s)) ≤
        ENNReal.ofReal (∫ s in a..b, (Mw - vel s)) := by
      calc ENNReal.ofReal (∫ s in a..b, (Mw - gSup s))
          = ∫⁻ s, ENNReal.ofReal (Mw - gSup s) ∂μ :=
            (lintegral_ofReal_const_sub_eq_traj ha hab hb hgSup_int fun s ↦ (hgSup_mem s).2).symm
        _ ≤ liminf (fun n ↦ ∫⁻ s, ENNReal.ofReal (Mw - gClamp n s) ∂μ) atTop := hfatou
        _ = liminf (fun n ↦ ENNReal.ofReal (Mw * (b - a) - (z_n n b - z_n n a))) atTop := by
            congr 1; funext n
            rw [lintegral_ofReal_const_sub_eq_traj ha hab hb (hgC_int n) fun s ↦ (hgC_mem n s).2,
              intervalIntegral.integral_sub intervalIntegrable_const ((hgC_int n).mono_set hsub_ab),
              intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) Mw, hzn_sub n]
        _ = ENNReal.ofReal (∫ s in a..b, (Mw - vel s)) := hRHS_lim.liminf_eq
    have hvel_nn : 0 ≤ ∫ s in a..b, (Mw - vel s) := by
      rw [← intervalIntegral.integral_zero (a := a) (b := b)]
      exact intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const
        (intervalIntegrable_const.sub (hvel_int.mono_set hsub_ab))
        ((ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) hvel_bd).mono fun s hs ↦
          by linarith [(abs_le.mp (by simpa [Real.norm_eq_abs] using hs)).2])
    have hle := (ENNReal.ofReal_le_ofReal_iff hvel_nn).mp hfatou'
    have hsub_int : ∫ s in a..b, (gSup s - vel s) =
        (∫ s in a..b, (Mw - vel s)) - ∫ s in a..b, (Mw - gSup s) := by
      rw [← intervalIntegral.integral_sub (intervalIntegrable_const.sub (hvel_int.mono_set hsub_ab))
        (intervalIntegrable_const.sub (hgSup_int.mono_set hsub_ab))]
      congr 1; ext s; ring
    linarith
  exact (ae_nonneg_of_forall_integral_nonneg ht₀T (hgSup_int.sub hvel_int) hint_sup).mono
    fun _ ht ↦ sub_nonneg.mp ht

private lemma filippov_fatou_vel_sandwich_traj {t₀ T Mw : ℝ} (ht₀T : t₀ ≤ T) (hMw : 0 ≤ Mw)
    {z_n : ℕ → ℝ → ℝ} {z : ℝ → ℝ} {g_n : ℕ → ℝ → ℝ}
    (hz_lim : ∀ t ∈ Icc t₀ T, Tendsto (fun n ↦ z_n n t) atTop (𝓝 (z t)))
    (hg_int : ∀ n, IntervalIntegrable (g_n n) volume t₀ T)
    (hz_rep : ∀ n, ∀ t ∈ Icc t₀ T, z_n n t = z_n n t₀ + ∫ s in t₀..t, g_n n s)
    (hg_bd : ∀ n, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)), |g_n n t| ≤ Mw) :
    ∃ vel : ℝ → ℝ, IntervalIntegrable vel volume t₀ T ∧
      (∀ t ∈ Icc t₀ T, z t = z t₀ + ∫ s in t₀..t, vel s) ∧
      ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
        liminf (fun n ↦ g_n n t) atTop ≤ vel t ∧ vel t ≤ limsup (fun n ↦ g_n n t) atTop := by
  let Knn : ℝ≥0 := ⟨Mw, hMw⟩
  have hzn_lip : ∀ n, LipschitzOnWith Knn (z_n n) (Icc t₀ T) := fun n ↦
    ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le (hg_int n) (hz_rep n)
      ((hg_bd n).mono fun t hs ↦ by change ‖g_n n t‖ ≤ Mw; rwa [Real.norm_eq_abs])
  have hz_lip : LipschitzOnWith Knn z (Icc t₀ T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s hs t ht
    exact le_of_tendsto ((hz_lim s hs).dist (hz_lim t ht))
      (Eventually.of_forall fun n ↦ (lipschitzOnWith_iff_dist_le_mul.mp (hzn_lip n)) s hs t ht)
  obtain ⟨vel, hvel_int, hz_rep_vel, hvel_ae⟩ :=
    ODE.lipschitzOnWith_isAbsolutelyContinuousOn ht₀T hz_lip
  have hvel_bd : ∀ᵐ t ∂(volume.restrict (Icc t₀ T)), ‖vel t‖ ≤ Mw := hvel_ae.mono fun _ ht ↦ ht.2
  have hae_sup :=
    filippov_fatou_upper_bound_traj ht₀T hMw hz_lim hg_int hz_rep hg_bd hvel_int hz_rep_vel hvel_bd
  have hae_inf := filippov_fatou_upper_bound_traj ht₀T hMw (fun t ht ↦ (hz_lim t ht).neg)
    (fun n ↦ (hg_int n).neg)
    (fun n t ht ↦ by simp only [Pi.neg_apply, intervalIntegral.integral_neg, hz_rep n t ht]; ring)
    (fun n ↦ (hg_bd n).mono fun _ hs ↦ by simpa using hs) hvel_int.neg
    (fun t ht ↦ by simp only [Pi.neg_apply, intervalIntegral.integral_neg, hz_rep_vel t ht]; ring)
    (hvel_bd.mono fun _ ht ↦ by simpa using ht)
  refine ⟨vel, hvel_int, hz_rep_vel, ?_⟩
  filter_upwards [hae_inf, hae_sup, ae_all_iff.mpr hg_bd] with t ht_inf ht_sup ht_bd
  rw [show (fun n ↦ clampVelTraj Mw (g_n n t)) = fun n ↦ g_n n t from
    funext fun n ↦ clampVelTraj_eq_of_abs_le (ht_bd n)] at ht_sup
  rw [show (fun n ↦ clampVelTraj Mw ((-g_n n) t)) = fun n ↦ -g_n n t from funext fun n ↦ by
    rw [Pi.neg_apply, clampVelTraj_neg hMw, clampVelTraj_eq_of_abs_le (ht_bd n)]] at ht_inf
  have hneg_lim : limsup (fun n ↦ -g_n n t) atTop ≤ -liminf (fun n ↦ g_n n t) atTop := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev := eventually_lt_of_lt_liminf
      (show liminf (fun n ↦ g_n n t) atTop - ε < liminf (fun n ↦ g_n n t) atTop by linarith)
      (bdd_ge_of_forall_traj (a := -Mw) fun n ↦ (abs_le.mp (ht_bd n)).1)
    exact limsup_le_of_le (bdd_ge_of_forall_traj (a := -Mw) fun n ↦
      by linarith [(abs_le.mp (ht_bd n)).2]).isCobounded_flip (hev.mono fun _ _ ↦ by linarith)
  dsimp only [Pi.neg_apply] at ht_inf; exact ⟨by linarith, ht_sup⟩

private lemma filippovSol_of_tendsto_l1_oleinik_interval {t₀ T c Mw : ℝ} (ht₀ : 0 < t₀)
    (ht₀T : t₀ ≤ T) (hc : 0 < c) (hMw : 0 ≤ Mw) {v : ℝ → ℝ → ℝ} {v_n : ℕ → ℝ → ℝ → ℝ}
    {δ : ℕ → ℝ} {w : ℝ → ℝ} {z_n : ℕ → ℝ → ℝ} {z : ℝ → ℝ}
    (hv_jc : ∀ t ∈ Icc t₀ T, IsJumpContinuous (v t))
    (hvn_jc : ∀ n, ∀ t ∈ Icc t₀ T, IsJumpContinuous (v_n n t))
    (hvn_ol : ∀ n, ∀ t ∈ Icc t₀ T, HasLowerOleinikBoundAe (1 / (c * t)) (v_n n t) (δ n))
    (hδ : Tendsto δ atTop (𝓝 0)) (hl1 : ∀ t ∈ Icc t₀ T, ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ v_n n t x - v t x) 1 (volume.restrict K)) atTop (𝓝 0))
    (hw_cont : Continuous w) (hw_mono : Monotone w) (hw_bd : ∀ s : ℝ, |w s| ≤ Mw)
    (hzn_sol : ∀ n, ODE.IsNonautDiffInclusionSolOn (filippovVelSet w (v_n n)) t₀ T (z_n n))
    (hz_lim : ∀ t ∈ Icc t₀ T, Tendsto (fun n ↦ z_n n t) atTop (𝓝 (z t))) :
    ODE.IsNonautDiffInclusionSolOn
      (fun t x ↦ Icc (w (rightLimit (v t) x)) (w (leftLimit (v t) x))) t₀ T z := by
  choose g_n hg_int hz_rep hg_mem using hzn_sol
  have hg_bd : ∀ n, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)), |g_n n t| ≤ Mw := fun n ↦
    (hg_mem n).mono fun _ hmem ↦ abs_mem_filippovVelSet_le hw_bd hmem
  obtain ⟨vel, hvel_int, hz_rep_vel, hvel_ae⟩ :=
    filippov_fatou_vel_sandwich_traj ht₀T hMw hz_lim hg_int hz_rep hg_bd
  refine ⟨vel, hvel_int, hz_rep_vel, ?_⟩
  have hδ2 : Tendsto (fun n ↦ 2 * |δ n|) atTop (𝓝 0) := by
    simpa only [mul_zero, abs_zero] using hδ.abs.const_mul 2
  filter_upwards [ae_restrict_mem measurableSet_Icc, hvel_ae, ae_all_iff.mpr hg_mem] with
    t ht hvel hmem_n
  have hct : 0 ≤ 1 / (c * t) := by positivity [ht₀.trans_le ht.1]
  have hcomp := tendsto_bounds_of_l1_avg_sandwich
    (L_n := fun h n ↦ w (h⁻¹ * (∫ y in (z_n n t)..(z_n n t + h), v_n n t y) -
      (1 / (c * t)) * h - 2 * |δ n|))
    (U_n := fun h n ↦ w (h⁻¹ * (∫ y in (z_n n t - h)..(z_n n t), v_n n t y) +
      (1 / (c * t)) * h + 2 * |δ n|))
    (L := fun h ↦ w (h⁻¹ * (∫ y in (z t)..(z t + h), v t y) - (1 / (c * t)) * h))
    (U := fun h ↦ w (h⁻¹ * (∫ y in (z t - h)..(z t), v t y) + (1 / (c * t)) * h))
    (a_n := fun n ↦ g_n n t) (lL := w (rightLimit (v t) (z t)))
    (lU := w (leftLimit (v t) (z t)))
    (fun h hh ↦ Eventually.of_forall fun n ↦ by
      have hjc_n := hvn_jc n t ht
      have hol_n := hvn_ol n t ht
      have hr_n : essRightTrace (v_n n t) (z_n n t) = rightLimit (v_n n t) (z_n n t) :=
        essRightTrace_eq_rightLimit hjc_n (z_n n t)
      have hl_n : essLeftTrace (v_n n t) (z_n n t) = leftLimit (v_n n t) (z_n n t) :=
        essLeftTrace_eq_leftLimit hjc_n (z_n n t)
      have hg_intv := hmem_n n
      rw [filippovVelSet_apply, hr_n, hl_n, ODE.mem_filippovInterval_iff] at hg_intv
      have havgR := hol_n.avg_sub_le_rightLimit hct hh hjc_n.locallyIntegrable
        (hjc_n.tendsto_rightLimit (z_n n t))
      have havgL := hol_n.leftLimit_le_avg_add hct hh hjc_n.locallyIntegrable
        (hjc_n.tendsto_leftLimit (z_n n t))
      have hjump := hol_n.rightLimit_sub_leftLimit_le hjc_n (z_n n t)
      have hd1 : δ n ≤ 2 * |δ n| := by linarith [le_abs_self (δ n), abs_nonneg (δ n)]
      have hd2 : 2 * δ n ≤ 2 * |δ n| := mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
      exact ⟨(le_min (hw_mono (by linarith)) (hw_mono (by linarith))).trans hg_intv.1,
        hg_intv.2.trans (max_le (hw_mono (by linarith)) (hw_mono (by linarith)))⟩)
    (fun h hh ↦ (hw_cont.tendsto _).comp <| by
      have hadd := tendsto_inv_mul_intervalIntegral_add_of_tendsto_l1 hh
        (hv_jc t ht).locallyIntegrable (fun n ↦ (hvn_jc n t ht).locallyIntegrable) (hl1 t ht)
        (hz_lim t ht)
      simpa only [sub_zero] using (hadd.sub tendsto_const_nhds).sub hδ2)
    (fun h hh ↦ (hw_cont.tendsto _).comp <| by
      have hsub := tendsto_inv_mul_intervalIntegral_sub_of_tendsto_l1 hh
        (hv_jc t ht).locallyIntegrable (fun n ↦ (hvn_jc n t ht).locallyIntegrable) (hl1 t ht)
        (hz_lim t ht)
      simpa only [add_zero] using (hsub.add tendsto_const_nhds).add hδ2)
    ((hw_cont.tendsto _).comp (tendsto_avg_right_sub_nhdsGT (1 / (c * t)) (z t) (hv_jc t ht)))
    ((hw_cont.tendsto _).comp (tendsto_avg_left_add_nhdsGT (1 / (c * t)) (z t) (hv_jc t ht)))
  exact ⟨hcomp.1.trans hvel.1, hvel.2.trans hcomp.2⟩

/-- **General trajectory continuity under Oleĭnik approximation (`\label{thm:trajectory_cont}`)**:
for uniformly convex $C^2$ flux `f`, if approximations `v_n n` satisfy the jump-continuous
one-sided Oleĭnik bound with error `δ n → 0` and converge to `v` in $L^1_{\mathrm{loc}}(\mathbb{R})$
at every `t ∈ [t₀, T]`, then their Filippov trajectories `z_n n` converge uniformly on `[t₀, T]`
to the unique Filippov trajectory `z`. Covers both exact solutions (`δ n = 0`) and front-tracking
/ piecewise-linear approximations (`δ n → 0`). -/
theorem tendstoUniformlyOn_filippovTrajectory_of_oleinik {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hf'' : ∀ s ∈ Icc (-M) M, c ≤ deriv (deriv f) s)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    {w : ℝ → ℝ} (hw : SatisfiesVelocityConvexAssump w) {Lw : ℝ≥0}
    (hw_lip : LipschitzOnWith Lw w (Icc (-M) M)) {t₀ T x₀ : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T)
    {v_n : ℕ → ℝ → ℝ → ℝ} {δ : ℕ → ℝ}
    (hvn_jc : ∀ n, ∀ t ∈ Icc t₀ T, IsJumpContinuous (v_n n t))
    (hvn_ol : ∀ n, ∀ t ∈ Icc t₀ T, HasLowerOleinikBoundAe (1 / (c * t)) (v_n n t) (δ n))
    (hδ : Tendsto δ atTop (𝓝 0))
    (hl1 : ∀ t ∈ Icc t₀ T, ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ v_n n t x - v t x) 1 (volume.restrict K)) atTop (𝓝 0))
    {z_n : ℕ → ℝ → ℝ} (hzn : ∀ n, IsFilippovTrajectoryOn w (v_n n) t₀ T x₀ (z_n n))
    {z : ℝ → ℝ} (hz : IsFilippovTrajectoryOn w v t₀ T x₀ z) :
    TendstoUniformlyOn z_n z atTop (Icc t₀ T) := by
  obtain ⟨hw_cont, hw_bdd_rng, hw_mono⟩ := satisfiesVelocityConvexAssump_iff.mp hw
  obtain ⟨Mw, hMw, hw_bd⟩ := exists_abs_le_of_isBounded_range hw_bdd_rng
  let MwNN : ℝ≥0 := ⟨Mw, hMw⟩
  have hzn_lip : ∀ n, LipschitzOnWith MwNN (z_n n) (Icc t₀ T) := fun n ↦ by
    obtain ⟨g, hg_int, hg_rep, hg_mem⟩ := (isFilippovTrajectoryOn_iff.mp (hzn n)).2
    refine ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hg_int hg_rep ?_
    exact hg_mem.mono fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact abs_mem_filippovVelSet_le hw_bd ht
  refine tendstoUniformlyOn_of_subseq_lipschitz ht₀T
    (fun n ↦ (isFilippovTrajectoryOn_iff.mp (hzn n)).1) hzn_lip fun φ y hφ hunif ↦ ?_
  rcases ht₀T.eq_or_lt with hEq | hlt
  · intro t ht
    have hy0 : y t₀ = x₀ := tendsto_nhds_unique (hunif.tendsto_at (left_mem_Icc.mpr ht₀T))
      (by simp [fun k ↦ (isFilippovTrajectoryOn_iff.mp (hzn (φ k))).1])
    have hteq : t = t₀ := le_antisymm (ht.2.trans_eq hEq.symm) ht.1
    rw [hteq, hy0, (isFilippovTrajectoryOn_iff.mp hz).1]
  · let vtilde := laxOleinikCanonicalSol (convexFluxExtension f M) M v₀
    have hv₀_loc := hv₀.locallyIntegrable le_top
    have hvtilde_sol :=
      isKruzkovEntropySolution1D_laxOleinik_convexFluxExtension hf hM hc hf'' hv₀_loc hv₀_bd
    have hv_ae : ∀ t ∈ Icc t₀ T, v t =ᵐ[volume] vtilde t := fun t ht ↦
      kruzkov1D_uniqueness_ae_locLip (locallyLipschitz_of_contDiff2 hf) hv₀ hvtilde_sol hv
        (ht₀.trans_le ht.1).le
    have hv_jc : ∀ t ∈ Icc t₀ T, IsJumpContinuous (vtilde t) := fun t ht ↦
      (hasLowerOleinikBound_laxOleinikCanonicalSol_extension hf hM hc hf'' hv₀_loc hv₀_bd
        (ht₀.trans_le ht.1)).isJumpContinuous
    have hl1_sub : ∀ t ∈ Icc t₀ T, ∀ K : Set ℝ, IsCompact K →
        Tendsto (fun k ↦ eLpNorm (fun x ↦ v_n (φ k) t x - vtilde t x) 1 (volume.restrict K))
          atTop (𝓝 0) := fun t ht K hK ↦ by
      have htend := (hl1 t ht K hK).comp hφ.tendsto_atTop
      refine htend.congr fun k ↦ eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (hv_ae t ht)] with x hx; rw [hx]
    have hy_sol : ODE.IsNonautDiffInclusionSolOn
        (fun t x ↦ Icc (w (rightLimit (vtilde t) x)) (w (leftLimit (vtilde t) x))) t₀ T y :=
      filippovSol_of_tendsto_l1_oleinik_interval ht₀ hlt.le hc hMw hv_jc
        (fun k t ht ↦ hvn_jc (φ k) t ht) (fun k t ht ↦ hvn_ol (φ k) t ht)
        (hδ.comp hφ.tendsto_atTop) hl1_sub hw_cont hw_mono hw_bd
        (fun k ↦ (isFilippovTrajectoryOn_iff.mp (hzn (φ k))).2) (fun t ht ↦ hunif.tendsto_at ht)
    have hy_traj : IsFilippovTrajectoryOn w v t₀ T x₀ y := by
      refine isFilippovTrajectoryOn_iff.mpr ⟨tendsto_nhds_unique
        (hunif.tendsto_at (left_mem_Icc.mpr hlt.le))
        (by simp [fun k ↦ (isFilippovTrajectoryOn_iff.mp (hzn (φ k))).1]), ?_⟩
      exact hy_sol.mono_field fun t ht z _ hz_mem ↦ by
        rwa [filippovVelSet_eq_Icc_laxOleinik_convex hf hM hc hf'' hv₀ hv₀_bd hv hw
          (ht₀.trans_le ht.1) z]
    exact eqOn_filippovTrajectoryOn_convex hf hM hc hf'' hv₀ hv₀_bd hv hw hw_lip ht₀ hlt.le
      hy_traj hz

/-- **General trajectory continuity under upper Oleĭnik approximation
(`\label{thm:trajectory_cont}`, concave case)**: for uniformly concave $C^2$ flux `f`, if
approximations `v_n n` satisfy the jump-continuous upper Oleĭnik bound with error `δ n → 0` and
converge to `v` in $L^1_{\mathrm{loc}}(\mathbb{R})$ at every `t ∈ [t₀, T]`, then their Filippov
trajectories `z_n n` converge uniformly on `[t₀, T]` to the unique Filippov trajectory `z`. -/
theorem tendstoUniformlyOn_filippovTrajectory_of_upper_oleinik {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hconc : ∀ s ∈ Icc (-M) M, deriv (deriv f) s ≤ -c)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    {w : ℝ → ℝ} (hw : SatisfiesVelocityConcaveAssump w) {Lw : ℝ≥0}
    (hw_lip : LipschitzOnWith Lw w (Icc (-M) M)) {t₀ T x₀ : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T)
    {v_n : ℕ → ℝ → ℝ → ℝ} {δ : ℕ → ℝ}
    (hvn_jc : ∀ n, ∀ t ∈ Icc t₀ T, IsJumpContinuous (v_n n t))
    (hvn_ol : ∀ n, ∀ t ∈ Icc t₀ T, HasUpperOleinikBoundAe (1 / (c * t)) (v_n n t) (δ n))
    (hδ : Tendsto δ atTop (𝓝 0))
    (hl1 : ∀ t ∈ Icc t₀ T, ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ v_n n t x - v t x) 1 (volume.restrict K)) atTop (𝓝 0))
    {z_n : ℕ → ℝ → ℝ} (hzn : ∀ n, IsFilippovTrajectoryOn w (v_n n) t₀ T x₀ (z_n n))
    {z : ℝ → ℝ} (hz : IsFilippovTrajectoryOn w v t₀ T x₀ z) :
    TendstoUniformlyOn z_n z atTop (Icc t₀ T) := by
  let vneg : ℝ → ℝ → ℝ := fun s y ↦ -v s y
  let wneg : ℝ → ℝ := fun s ↦ w (-s)
  let v_n_neg : ℕ → ℝ → ℝ → ℝ := fun n s y ↦ -v_n n s y
  have hzn_neg : ∀ n, IsFilippovTrajectoryOn wneg (v_n_neg n) t₀ T x₀ (z_n n) := fun n ↦ by
    have h := isFilippovTrajectoryOn_iff.mp (hzn n)
    refine isFilippovTrajectoryOn_iff.mpr ⟨h.1, h.2.mono_field fun t ht y _ hy ↦ ?_⟩
    have hjc := hvn_jc n t ht
    have hr1 : essRightTrace (v_n n t) y = rightLimit (v_n n t) y :=
      essRightTrace_eq_rightLimit hjc y
    have hl1' : essLeftTrace (v_n n t) y = leftLimit (v_n n t) y :=
      essLeftTrace_eq_leftLimit hjc y
    have hr2 : essRightTrace (v_n_neg n t) y = -rightLimit (v_n n t) y :=
      (essRightTrace_eq_rightLimit hjc.neg y).trans (hjc.rightLimit_neg y)
    have hl2 : essLeftTrace (v_n_neg n t) y = -leftLimit (v_n n t) y :=
      (essLeftTrace_eq_leftLimit hjc.neg y).trans (hjc.leftLimit_neg y)
    simpa only [filippovVelSet_apply, hr1, hl1', hr2, hl2, wneg, neg_neg] using hy
  have hz_neg : IsFilippovTrajectoryOn wneg vneg t₀ T x₀ z := by
    have h := isFilippovTrajectoryOn_iff.mp hz
    exact isFilippovTrajectoryOn_iff.mpr ⟨h.1, h.2.mono_field fun t ht y ↦
      (filippovVelSet_concave_eq_convex hf hM hc hconc hv₀ hv₀_bd hv w
        (ht₀.trans_le ht.1) y).subset⟩
  have hl1_neg : ∀ t ∈ Icc t₀ T, ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ v_n_neg n t x - vneg t x) 1 (volume.restrict K))
        atTop (𝓝 0) := fun t ht K hK ↦ (hl1 t ht K hK).congr fun n ↦ by
    rw [← eLpNorm_neg (fun x ↦ v_n n t x - v t x)]
    congr 1; ext x; simp only [Pi.neg_apply, v_n_neg, vneg]; ring
  exact tendstoUniformlyOn_filippovTrajectory_of_oleinik (hf.comp contDiff_neg).neg hM hc
    (fun _ hs ↦ deriv_deriv_neg_comp_neg_ge hf hconc hs) hv₀.neg (ae_abs_neg_le hv₀_bd)
    (isKruzkovEntropySolution1D_neg_flux hv) (satisfiesVelocityConvexAssump_comp_neg hw)
    (lipschitzOnWith_comp_neg hw_lip) ht₀ ht₀T (fun n t ht ↦ (hvn_jc n t ht).neg)
    (fun n t ht ↦ (hvn_ol n t ht).neg) hδ hl1_neg hzn_neg hz_neg

/-- **Exact-solution trajectory continuity (`\label{thm:trajectory_cont}`), convex case**: if
`v₀_n n → v₀` in $L^1_{\mathrm{loc}}(\mathbb{R})$ with uniform `[-M, M]` a.e. bounds, then the
Filippov trajectories `z_n n` for the corresponding exact entropy solutions `v_n n` converge
uniformly on `[t₀, T]` to `z`. -/
theorem tendstoUniformlyOn_filippovTrajectory_convex {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hf'' : ∀ s ∈ Icc (-M) M, c ≤ deriv (deriv f) s)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    {v₀_n : ℕ → ℝ → ℝ} (hv₀n : ∀ n, MemLp (v₀_n n) ∞ volume)
    (hv₀n_bd : ∀ n, ∀ᵐ x ∂volume, |v₀_n n x| ≤ M)
    (hv₀n_l1 : ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ v₀_n n x - v₀ x) 1 (volume.restrict K)) atTop (𝓝 0))
    {v_n : ℕ → ℝ → ℝ → ℝ} (hvn : ∀ n, IsKruzkovEntropySolution1D f (v₀_n n) (v_n n))
    {w : ℝ → ℝ} (hw : SatisfiesVelocityConvexAssump w) {Lw : ℝ≥0}
    (hw_lip : LipschitzOnWith Lw w (Icc (-M) M)) {t₀ T x₀ : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T)
    {z_n : ℕ → ℝ → ℝ} (hzn : ∀ n, IsFilippovTrajectoryOn w (v_n n) t₀ T x₀ (z_n n))
    {z : ℝ → ℝ} (hz : IsFilippovTrajectoryOn w v t₀ T x₀ z) :
    TendstoUniformlyOn z_n z atTop (Icc t₀ T) := by
  let vtilde_n : ℕ → ℝ → ℝ → ℝ := fun n ↦
    laxOleinikCanonicalSol (convexFluxExtension f M) M (v₀_n n)
  have hf_loc := locallyLipschitz_of_contDiff2 hf
  have hvn_ae : ∀ n, ∀ t ∈ Icc t₀ T, v_n n t =ᵐ[volume] vtilde_n n t := fun n t ht ↦ by
    have hsol := isKruzkovEntropySolution1D_laxOleinik_convexFluxExtension hf hM hc hf''
      ((hv₀n n).locallyIntegrable le_top) (hv₀n_bd n)
    exact kruzkov1D_uniqueness_ae_locLip hf_loc (hv₀n n) hsol (hvn n) (ht₀.trans_le ht.1).le
  have hzn_tilde : ∀ n, IsFilippovTrajectoryOn w (vtilde_n n) t₀ T x₀ (z_n n) := fun n ↦ by
    have hzn_n := isFilippovTrajectoryOn_iff.mp (hzn n)
    refine isFilippovTrajectoryOn_iff.mpr ⟨hzn_n.1, hzn_n.2.mono_field fun t ht x _ hx ↦ ?_⟩
    rw [filippovVelSet_apply, ← essRightTrace_congr_ae (hvn_ae n t ht) x,
      ← essLeftTrace_congr_ae (hvn_ae n t ht) x, ← filippovVelSet_apply]
    exact hx
  have hvn_ol : ∀ n, ∀ t ∈ Icc t₀ T,
      HasLowerOleinikBoundAe (1 / (c * t)) (vtilde_n n t) 0 := fun n t ht ↦
    (hasLowerOleinikBound_laxOleinikCanonicalSol_extension hf hM hc hf''
      ((hv₀n n).locallyIntegrable le_top) (hv₀n_bd n)
      (ht₀.trans_le ht.1)).hasLowerOleinikBoundAe
  have hvn_jc : ∀ n, ∀ t ∈ Icc t₀ T, IsJumpContinuous (vtilde_n n t) := fun n t ht ↦
    (hasLowerOleinikBound_laxOleinikCanonicalSol_extension hf hM hc hf''
      ((hv₀n n).locallyIntegrable le_top) (hv₀n_bd n) (ht₀.trans_le ht.1)).isJumpContinuous
  obtain ⟨Lf, hf_lip⟩ := locallyLipschitz_exists_lipschitzOnWith_Icc hf_loc M
  have heLp_le_M : ∀ (g : ℝ → ℝ), MemLp g ∞ volume → (∀ᵐ x ∂volume, |g x| ≤ M) →
      (eLpNorm g ∞ volume).toReal ≤ M := fun g hg hg_bd ↦ by
    have hle : eLpNorm g ∞ volume ≤ ENNReal.ofReal M := by
      rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound (hg_bd.mono fun x hx ↦ by rwa [Real.norm_eq_abs])
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hM)
  have hl1 : ∀ t ∈ Icc t₀ T, ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ vtilde_n n t x - v t x) 1 (volume.restrict K))
        atTop (𝓝 0) := by
    intro t ht K hK
    obtain ⟨R, hRK⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    let R0 := max R 0
    have hK_sub : K ⊆ Icc (-R0) R0 := fun x hx ↦
      abs_le.mp ((by simpa [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hRK hx :
        |x| ≤ R).trans (le_max_left R 0))
    let Kbig : Set ℝ := Icc (-R0 - (Lf : ℝ) * T) (R0 + (Lf : ℝ) * T)
    have ht_nn : 0 ≤ t := (ht₀.trans_le ht.1).le
    have hinit_lim : Tendsto (fun n ↦ ∫ x in Kbig, |v₀_n n x - v₀ x|) atTop (𝓝 0) := by
      have htr : Tendsto (fun n ↦ (eLpNorm (fun x ↦ v₀_n n x - v₀ x) 1
          (volume.restrict Kbig)).toReal) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hv₀n_l1 Kbig isCompact_Icc)
      refine htr.congr fun n ↦ ?_
      have hi : IntegrableOn (fun x ↦ v₀_n n x - v₀ x) Kbig volume :=
        (((hv₀n n).locallyIntegrable le_top).sub (hv₀.locallyIntegrable le_top)
          ).integrableOn_isCompact isCompact_Icc
      rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hi,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp only [Real.norm_eq_abs]
    have hbound : ∀ n, eLpNorm (fun x ↦ vtilde_n n t x - v t x) 1 (volume.restrict K) ≤
        ENNReal.ofReal (∫ x in Kbig, |v₀_n n x - v₀ x|) := fun n ↦ by
      have heq_vn : eLpNorm (fun x ↦ vtilde_n n t x - v t x) 1 (volume.restrict K) =
          eLpNorm (fun x ↦ v_n n t x - v t x) 1 (volume.restrict K) :=
        eLpNorm_congr_ae ((ae_restrict_of_ae (hvn_ae n t ht)).mono fun x hx ↦ by
          dsimp only; rw [hx])
      have hiK_n : IntegrableOn (fun x ↦ v_n n t x - v t x) K volume :=
        (((hvn n).locallyIntegrable ht_nn).sub (hv.locallyIntegrable ht_nn)
          ).integrableOn_isCompact hK
      rw [heq_vn, eLpNorm_one_eq_lintegral_eNorm hiK_n.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hiK_n]
      simp only [Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have hiR0 : IntegrableOn (fun x ↦ |v_n n t x - v t x|) (Icc (-R0) R0) volume :=
        ((((hvn n).locallyIntegrable ht_nn).sub (hv.locallyIntegrable ht_nn)
          ).integrableOn_isCompact isCompact_Icc).abs
      have h1 : ∫ x in K, |v_n n t x - v t x| ≤ ∫ x in Icc (-R0) R0, |v_n n t x - v t x| :=
        setIntegral_mono_set hiR0 (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Eventually.of_forall hK_sub)
      have hf_lip_n : LipschitzOnWith Lf f
          (Icc (-max (eLpNorm (v₀_n n) ∞ volume).toReal (eLpNorm v₀ ∞ volume).toReal)
            (max (eLpNorm (v₀_n n) ∞ volume).toReal (eLpNorm v₀ ∞ volume).toReal)) :=
        hf_lip.mono fun s hs ↦ by
          have hm := max_le (heLp_le_M (v₀_n n) (hv₀n n) (hv₀n_bd n)) (heLp_le_M v₀ hv₀ hv₀_bd)
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hcone := kruzkov1D_cone_l1_contraction_locLip hf_loc (hv₀n n) hv₀ (hvn n) hv hf_lip_n
        ht_nn (show -R0 ≤ R0 by linarith [le_max_right R 0])
      have hi_big : IntegrableOn (fun x ↦ |v₀_n n x - v₀ x|) Kbig volume :=
        ((((hv₀n n).locallyIntegrable le_top).sub (hv₀.locallyIntegrable le_top)
          ).integrableOn_isCompact isCompact_Icc).abs
      have hsub_cone : Icc (-R0 - (Lf : ℝ) * t) (R0 + (Lf : ℝ) * t) ⊆ Kbig := fun x hx ↦ by
        have hLt : (Lf : ℝ) * t ≤ (Lf : ℝ) * T := mul_le_mul_of_nonneg_left ht.2 Lf.coe_nonneg
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h2 := setIntegral_mono_set hi_big (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall hsub_cone)
      exact h1.trans (hcone.trans h2)
    have hlim_ofReal : Tendsto (fun n ↦ ENNReal.ofReal (∫ x in Kbig, |v₀_n n x - v₀ x|))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hinit_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_ofReal
      (fun _ ↦ zero_le) hbound
  exact tendstoUniformlyOn_filippovTrajectory_of_oleinik hf hM hc hf'' hv₀ hv₀_bd hv hw hw_lip
    ht₀ ht₀T hvn_jc hvn_ol tendsto_const_nhds hl1 hzn_tilde hz

/-- **Exact-solution trajectory continuity (`\label{thm:trajectory_cont}`), concave case**: if
`v₀_n n → v₀` in $L^1_{\mathrm{loc}}(\mathbb{R})$ with uniform `[-M, M]` a.e. bounds, then the
Filippov trajectories `z_n n` for the corresponding exact entropy solutions `v_n n` converge
uniformly on `[t₀, T]` to `z`. -/
theorem tendstoUniformlyOn_filippovTrajectory_concave {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hconc : ∀ s ∈ Icc (-M) M, deriv (deriv f) s ≤ -c)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    {v₀_n : ℕ → ℝ → ℝ} (hv₀n : ∀ n, MemLp (v₀_n n) ∞ volume)
    (hv₀n_bd : ∀ n, ∀ᵐ x ∂volume, |v₀_n n x| ≤ M)
    (hv₀n_l1 : ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ v₀_n n x - v₀ x) 1 (volume.restrict K)) atTop (𝓝 0))
    {v_n : ℕ → ℝ → ℝ → ℝ} (hvn : ∀ n, IsKruzkovEntropySolution1D f (v₀_n n) (v_n n))
    {w : ℝ → ℝ} (hw : SatisfiesVelocityConcaveAssump w) {Lw : ℝ≥0}
    (hw_lip : LipschitzOnWith Lw w (Icc (-M) M)) {t₀ T x₀ : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T)
    {z_n : ℕ → ℝ → ℝ} (hzn : ∀ n, IsFilippovTrajectoryOn w (v_n n) t₀ T x₀ (z_n n))
    {z : ℝ → ℝ} (hz : IsFilippovTrajectoryOn w v t₀ T x₀ z) :
    TendstoUniformlyOn z_n z atTop (Icc t₀ T) := by
  let vneg : ℝ → ℝ → ℝ := fun s y ↦ -v s y
  let wneg : ℝ → ℝ := fun s ↦ w (-s)
  let v_n_neg : ℕ → ℝ → ℝ → ℝ := fun n s y ↦ -v_n n s y
  have hv₀n_neg_l1 : ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ (-v₀_n n) x - (-v₀) x) 1 (volume.restrict K))
        atTop (𝓝 0) := fun K hK ↦ (hv₀n_l1 K hK).congr fun n ↦ by
    rw [← eLpNorm_neg (fun x ↦ v₀_n n x - v₀ x)]; congr 1; ext x; simp only [Pi.neg_apply]; ring
  have hzn_neg : ∀ n, IsFilippovTrajectoryOn wneg (v_n_neg n) t₀ T x₀ (z_n n) := fun n ↦ by
    have h := isFilippovTrajectoryOn_iff.mp (hzn n)
    exact isFilippovTrajectoryOn_iff.mpr ⟨h.1, h.2.mono_field fun t ht y ↦
      (filippovVelSet_concave_eq_convex hf hM hc hconc (hv₀n n) (hv₀n_bd n) (hvn n) w
        (ht₀.trans_le ht.1) y).subset⟩
  have hz_neg : IsFilippovTrajectoryOn wneg vneg t₀ T x₀ z := by
    have h := isFilippovTrajectoryOn_iff.mp hz
    exact isFilippovTrajectoryOn_iff.mpr ⟨h.1, h.2.mono_field fun t ht y ↦
      (filippovVelSet_concave_eq_convex hf hM hc hconc hv₀ hv₀_bd hv w
        (ht₀.trans_le ht.1) y).subset⟩
  exact tendstoUniformlyOn_filippovTrajectory_convex (hf.comp contDiff_neg).neg hM hc
    (fun _ hs ↦ deriv_deriv_neg_comp_neg_ge hf hconc hs) hv₀.neg (ae_abs_neg_le hv₀_bd)
    (isKruzkovEntropySolution1D_neg_flux hv) (fun n ↦ (hv₀n n).neg)
    (fun n ↦ ae_abs_neg_le (hv₀n_bd n)) hv₀n_neg_l1
    (fun n ↦ isKruzkovEntropySolution1D_neg_flux (hvn n))
    (satisfiesVelocityConvexAssump_comp_neg hw) (lipschitzOnWith_comp_neg hw_lip) ht₀ ht₀T
    hzn_neg hz_neg

end TrajectoryContinuity

/-! ### Section 2: Convergence of Vanishing-Viscosity Particle Trajectories (`thm:cont_vis`) -/

section VanishingViscosityTrajectories

/-- **Existence of ODE trajectories along classical viscous solutions**: for any classical
parabolic viscosity solution `uε` (`IsViscousConservationSolutionOn f ε v₀ uε`), continuous bounded
velocity map `w`, and `0 < t₀ ≤ T`, there exists an absolutely continuous trajectory `z` on
`[t₀, T]` with `z t₀ = x₀` solving `deriv z t = w (uε t (z t))` a.e. on `[t₀, T]`. -/
theorem exists_viscous_ode_trajectory {f : ℝ → ℝ} {ε : ℝ} {v₀ : ℝ → ℝ} {uε : ℝ → ℝ → ℝ}
    (hu : IsViscousConservationSolutionOn f ε v₀ uε) {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_bdd : IsBounded (range w)) {t₀ T : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T) (x₀ : ℝ) :
    ∃ z : ℝ → ℝ, ODE.IsAbsolutelyContinuousOn z t₀ T ∧ z t₀ = x₀ ∧
      ∀ᵐ t ∂(volume.restrict (Icc t₀ T)), deriv z t = w (uε t (z t)) := by
  rcases ht₀T.eq_or_lt with rfl | hlt
  · refine ⟨fun _ ↦ x₀, ⟨fun _ ↦ 0, intervalIntegrable_const, fun t ht ↦ by simp⟩, rfl, ?_⟩
    have h0 : (volume.restrict (Icc t₀ t₀)) {t | deriv (fun _ : ℝ ↦ x₀) t ≠ w (uε t x₀)} = 0 :=
      measure_mono_null (fun _ _ ↦ trivial)
        (by rw [Measure.restrict_apply_univ, Icc_self, Real.volume_singleton])
    exact ae_iff.mpr h0
  · obtain ⟨Mw, hMw, hw_bd⟩ := exists_abs_le_of_isBounded_range hw_bdd
    let F : ℝ → ℝ → Set ℝ := fun t x ↦ {w (uε t x)}
    have hF_val : ∀ t ∈ Icc t₀ T, ∀ x : ℝ, (F t x).Nonempty ∧ IsClosed (F t x) ∧ Convex ℝ (F t x) :=
      fun _ _ _ ↦ ⟨singleton_nonempty _, isClosed_singleton, convex_singleton _⟩
    have hF_bdd : ∀ t ∈ Icc t₀ T, ∀ x ξ : ℝ, ξ ∈ F t x → ‖ξ‖ ≤ Mw := fun _ _ _ _ hξ ↦ by
      rw [mem_singleton_iff.mp hξ, Real.norm_eq_abs]; exact hw_bd _
    have hF_usc : ∀ t ∈ Icc t₀ T, ∀ x : ℝ, ∀ η₀ > 0, ∃ η > 0,
        ∀ s ∈ Icc t₀ T, |s - t| < η → ∀ y : ℝ, dist y x < η →
          ∀ ξ ∈ F s y, Metric.infDist ξ (F t x) < η₀ := fun t ht x η₀ hη₀ ↦ by
      have hca : ContinuousAt (fun p : ℝ × ℝ ↦ w (uε p.1 p.2)) (t, x) :=
        hw_cont.continuousAt.comp (hu.contDiffOn.continuousOn.continuousAt
          ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀.trans_le ht.1, trivial⟩))
      obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hca η₀ hη₀
      refine ⟨η, hη_pos, fun s _ hst y hyx ξ hξ ↦ ?_⟩
      rw [mem_singleton_iff.mp hξ, Metric.infDist_singleton]
      exact @hη (s, y) (Prod.dist_eq.trans_lt (max_lt (by rwa [Real.dist_eq]) hyx))
    obtain ⟨z, hz_init, hz_sol⟩ := ODE.exists_isNonautDiffInclusionSolOn_filippov hlt hMw
      hF_val hF_bdd hF_usc x₀
    refine ⟨z, hz_sol.isAbsolutelyContinuousOn, hz_init, ?_⟩
    filter_upwards [hz_sol.ae_hasDerivAt_mem hlt.le] with t ⟨_, hmem⟩
    exact mem_singleton_iff.mp hmem

/-- **Vanishing-viscosity particle trajectory convergence (`\label{thm:cont_vis}`), convex case**:
for uniformly convex $C^3$ flux `f`, `v₀ ∈ L^∞(ℝ)` with `|v₀| ≤ M` a.e., and any sequence
`ε_n → 0⁺`, `ConservationLaw.oleinik_kruzkov_vanishingViscosity_seq` yields classical viscous
approximations `u_n n` converging to `v` in $L^1_{\mathrm{loc}}(\mathbb{R})$ such that any
sequence of absolutely continuous ODE trajectories `z_n n` solving
`deriv (z_n n) t = w (u_n n t (z_n n t))` a.e. on `[t₀, T]` with `z_n n t₀ = x₀` converges
uniformly on `[t₀, T]` to the unique Filippov trajectory `z`. -/
theorem tendstoUniformlyOn_vanishingViscosity_trajectory_convex {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hf'' : ∀ s ∈ Icc (-M) M, c ≤ deriv (deriv f) s)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    {w : ℝ → ℝ} (hw : SatisfiesVelocityConvexAssump w) {Lw : ℝ≥0}
    (hw_lip : LipschitzOnWith Lw w (Icc (-M) M)) {t₀ T x₀ : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T)
    {z : ℝ → ℝ} (hz : IsFilippovTrajectoryOn w v t₀ T x₀ z)
    {ε_n : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε_n n) (hε_lim : Tendsto ε_n atTop (𝓝 0)) :
    ∃ u_n : ℕ → ℝ → ℝ → ℝ,
      (∀ n, IsViscousConservationSolutionOn f (ε_n n) v₀ (u_n n)) ∧
      (∀ n (u' : ℝ → ℝ → ℝ), IsViscousConservationSolutionOn f (ε_n n) v₀ u' →
        (∃ C : ℝ, ∀ t > 0, ∀ x : ℝ, |u' t x| ≤ C) → ∀ t > 0, ∀ x : ℝ, u' t x = u_n n t x) ∧
      (∀ n, ∀ t > 0, ∀ x : ℝ, |u_n n t x| ≤ M) ∧
      (∀ n, ∀ t > 0, HasLowerOleinikBound (1 / (c * t)) (u_n n t) 0) ∧
      (∀ t > 0, ∀ K : Set ℝ, IsCompact K →
        Tendsto (fun n ↦ eLpNorm (fun x ↦ u_n n t x - v t x) 1 (volume.restrict K))
          atTop (𝓝 0)) ∧
      ∀ z_n : ℕ → ℝ → ℝ, (∀ n, ODE.IsAbsolutelyContinuousOn (z_n n) t₀ T) →
        (∀ n, z_n n t₀ = x₀) →
        (∀ n, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)), deriv (z_n n) t = w (u_n n t (z_n n t))) →
        TendstoUniformlyOn z_n z atTop (Icc t₀ T) := by
  obtain ⟨u_n, hu_sol, hu_uniq, hu_bd, hu_ol, hu_l1⟩ :=
    oleinik_kruzkov_vanishingViscosity_seq hf hM hc hf'' hv₀ hv₀_bd hε_pos hε_lim
  refine ⟨u_n, hu_sol, hu_uniq, hu_bd, hu_ol, hu_l1 v hv, ?_⟩
  intro z_n hzn_ac hzn_init hzn_ode
  obtain ⟨hw_cont, hw_bdd_rng, hw_mono⟩ := satisfiesVelocityConvexAssump_iff.mp hw
  obtain ⟨Mw, hMw, hw_bd⟩ := exists_abs_le_of_isBounded_range hw_bdd_rng
  let MwNN : ℝ≥0 := ⟨Mw, hMw⟩
  have hzn_lip : ∀ n, LipschitzOnWith MwNN (z_n n) (Icc t₀ T) := fun n ↦ by
    obtain ⟨g, hg_int, hg_rep⟩ := hzn_ac n
    refine ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hg_int hg_rep ?_
    filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₀T hg_int hg_rep, hzn_ode n]
      with t hdt hode
    rw [Real.norm_eq_abs, ← hdt.deriv, hode]; exact hw_bd _
  refine tendstoUniformlyOn_of_subseq_lipschitz ht₀T hzn_init hzn_lip fun φ y hφ hunif ↦ ?_
  rcases ht₀T.eq_or_lt with hEq | hlt
  · intro t ht
    have hy0 : y t₀ = x₀ := tendsto_nhds_unique (hunif.tendsto_at (left_mem_Icc.mpr ht₀T))
      (by simp [hzn_init])
    have hteq : t = t₀ := le_antisymm (ht.2.trans_eq hEq.symm) ht.1
    rw [hteq, hy0, (isFilippovTrajectoryOn_iff.mp hz).1]
  · have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
    let vtilde := laxOleinikCanonicalSol (convexFluxExtension f M) M v₀
    have hv₀_loc := hv₀.locallyIntegrable le_top
    have hvtilde_sol :=
      isKruzkovEntropySolution1D_laxOleinik_convexFluxExtension hf2 hM hc hf'' hv₀_loc hv₀_bd
    have hv_ae : ∀ t ∈ Icc t₀ T, v t =ᵐ[volume] vtilde t := fun t ht ↦
      kruzkov1D_uniqueness_ae_locLip (locallyLipschitz_of_contDiff2 hf2) hv₀ hvtilde_sol hv
        (ht₀.trans_le ht.1).le
    have hv_jc : ∀ t ∈ Icc t₀ T, IsJumpContinuous (vtilde t) := fun t ht ↦
      (hasLowerOleinikBound_laxOleinikCanonicalSol_extension hf2 hM hc hf'' hv₀_loc hv₀_bd
        (ht₀.trans_le ht.1)).isJumpContinuous
    have hl1_sub : ∀ t ∈ Icc t₀ T, ∀ K : Set ℝ, IsCompact K →
        Tendsto (fun k ↦ eLpNorm (fun x ↦ u_n (φ k) t x - vtilde t x) 1 (volume.restrict K))
          atTop (𝓝 0) := fun t ht K hK ↦ by
      have htend := (hu_l1 v hv t (ht₀.trans_le ht.1) K hK).comp hφ.tendsto_atTop
      refine htend.congr fun k ↦ eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (hv_ae t ht)] with x hx; rw [hx]
    have hy_sol := filippovSol_of_tendsto_l1_oleinik_caratheodory_bdd ht₀ hlt.le hc hM
      (v := vtilde) (v_n := fun k ↦ u_n (φ k)) (δ := fun _ ↦ 0) (w := w) (z_n := fun k ↦ z_n (φ k))
      (z := y) hv_jc
      (fun k t ht ↦ (hu_ol (φ k) t (ht₀.trans_le ht.1)).isJumpContinuous.locallyIntegrable)
      (fun k t ht x ↦ hu_bd (φ k) t (ht₀.trans_le ht.1) x)
      (fun k t ht ↦ hu_ol (φ k) t (ht₀.trans_le ht.1))
      tendsto_const_nhds hl1_sub hw_cont hw_mono (fun k ↦ hzn_ac (φ k)) (fun k ↦ hzn_ode (φ k))
      (fun t ht ↦ hunif.tendsto_at ht)
    have hy_traj : IsFilippovTrajectoryOn w v t₀ T x₀ y := by
      refine isFilippovTrajectoryOn_iff.mpr ⟨tendsto_nhds_unique
        (hunif.tendsto_at (left_mem_Icc.mpr hlt.le)) (by simp [hzn_init]), ?_⟩
      exact hy_sol.mono_field fun t ht z _ hz_mem ↦ by
        rwa [filippovVelSet_eq_Icc_laxOleinik_convex hf2 hM hc hf'' hv₀ hv₀_bd hv hw
          (ht₀.trans_le ht.1) z]
    exact eqOn_filippovTrajectoryOn_convex hf2 hM hc hf'' hv₀ hv₀_bd hv hw hw_lip ht₀ hlt.le
      hy_traj hz

/-- **Vanishing-viscosity particle trajectory convergence (`\label{thm:cont_vis}`), concave case**:
for uniformly concave $C^3$ flux `f`, `v₀ ∈ L^∞(ℝ)` with `|v₀| ≤ M` a.e., and any sequence
`ε_n → 0⁺`, yields classical viscous approximations `u_n n` converging to `v` in
$L^1_{\mathrm{loc}}(\mathbb{R})$ such that any sequence of absolutely continuous ODE trajectories
`z_n n` solving `deriv (z_n n) t = w (u_n n t (z_n n t))` a.e. on `[t₀, T]` with `z_n n t₀ = x₀`
converges uniformly on `[t₀, T]` to the unique Filippov trajectory `z`. -/
theorem tendstoUniformlyOn_vanishingViscosity_trajectory_concave {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hconc : ∀ s ∈ Icc (-M) M, deriv (deriv f) s ≤ -c)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    {w : ℝ → ℝ} (hw : SatisfiesVelocityConcaveAssump w) {Lw : ℝ≥0}
    (hw_lip : LipschitzOnWith Lw w (Icc (-M) M)) {t₀ T x₀ : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T)
    {z : ℝ → ℝ} (hz : IsFilippovTrajectoryOn w v t₀ T x₀ z)
    {ε_n : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε_n n) (hε_lim : Tendsto ε_n atTop (𝓝 0)) :
    ∃ u_n : ℕ → ℝ → ℝ → ℝ,
      (∀ n, IsViscousConservationSolutionOn f (ε_n n) v₀ (u_n n)) ∧
      (∀ n (u' : ℝ → ℝ → ℝ), IsViscousConservationSolutionOn f (ε_n n) v₀ u' →
        (∃ C : ℝ, ∀ t > 0, ∀ x : ℝ, |u' t x| ≤ C) → ∀ t > 0, ∀ x : ℝ, u' t x = u_n n t x) ∧
      (∀ n, ∀ t > 0, ∀ x : ℝ, |u_n n t x| ≤ M) ∧
      (∀ n, ∀ t > 0, HasUpperOleinikBound (1 / (c * t)) (u_n n t) 0) ∧
      (∀ t > 0, ∀ K : Set ℝ, IsCompact K →
        Tendsto (fun n ↦ eLpNorm (fun x ↦ u_n n t x - v t x) 1 (volume.restrict K))
          atTop (𝓝 0)) ∧
      ∀ z_n : ℕ → ℝ → ℝ, (∀ n, ODE.IsAbsolutelyContinuousOn (z_n n) t₀ T) →
        (∀ n, z_n n t₀ = x₀) →
        (∀ n, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)), deriv (z_n n) t = w (u_n n t (z_n n t))) →
        TendstoUniformlyOn z_n z atTop (Icc t₀ T) := by
  let fneg : ℝ → ℝ := fun s ↦ -f (-s)
  let vneg : ℝ → ℝ → ℝ := fun s y ↦ -v s y
  let wneg : ℝ → ℝ := fun s ↦ w (-s)
  have hf_neg : ContDiff ℝ 3 fneg := (hf.comp contDiff_neg).neg
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hz_neg : IsFilippovTrajectoryOn wneg vneg t₀ T x₀ z := by
    have h := isFilippovTrajectoryOn_iff.mp hz
    exact isFilippovTrajectoryOn_iff.mpr ⟨h.1, h.2.mono_field fun t ht y ↦
      (filippovVelSet_concave_eq_convex hf2 hM hc hconc hv₀ hv₀_bd hv w
        (ht₀.trans_le ht.1) y).subset⟩
  obtain ⟨u_neg, hu_sol, hu_uniq, hu_bd, hu_ol, hu_l1, htraj⟩ :=
    tendstoUniformlyOn_vanishingViscosity_trajectory_convex hf_neg hM hc
      (fun _ hs ↦ deriv_deriv_neg_comp_neg_ge hf2 hconc hs) hv₀.neg (ae_abs_neg_le hv₀_bd)
      (isKruzkovEntropySolution1D_neg_flux hv) (satisfiesVelocityConvexAssump_comp_neg hw)
      (lipschitzOnWith_comp_neg hw_lip) ht₀ ht₀T hz_neg hε_pos hε_lim
  refine ⟨fun n t x ↦ -u_neg n t x, fun n ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hu_eq : (fun t x ↦ -(-u_neg n t x)) = u_neg n := by ext t x; simp only [neg_neg]
    have hsol' : IsViscousConservationSolutionOn (fun s ↦ -f (-s)) (ε_n n) (-v₀)
        (fun t x ↦ -(-u_neg n t x)) := by rw [hu_eq]; exact hu_sol n
    exact isViscousConservationSolutionOn_neg_flux_iff.mp hsol'
  · intro n u' hu' ⟨C, hC⟩ t ht x
    have heq := hu_uniq n (fun s y ↦ -u' s y) (isViscousConservationSolutionOn_neg_flux hu')
      ⟨C, fun s hs y ↦ by simpa only [abs_neg] using hC s hs y⟩ t ht x
    linarith
  · intro n t ht x; simpa only [abs_neg] using hu_bd n t ht x
  · intro n t ht; exact (hu_ol n t ht).neg
  · intro t ht K hK
    refine (hu_l1 t ht K hK).congr fun n ↦ ?_
    rw [← eLpNorm_neg (fun x ↦ u_neg n t x - vneg t x)]
    congr 1; ext x; simp only [Pi.neg_apply, vneg]; ring
  · intro z_n hzn_ac hzn_init hzn_ode
    exact htraj z_n hzn_ac hzn_init fun n ↦ (hzn_ode n).mono fun t hode ↦ by
      simpa only [wneg, neg_neg] using hode

end VanishingViscosityTrajectories

end Papers.arxiv_2307_14536
