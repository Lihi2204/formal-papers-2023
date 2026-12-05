/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Glendinning, S. John Hogan, Martin
   Homer, Mike R. Jeffrey, Robert Szalai, "Uncountably many cases of Filippov's sewed focus",
   arXiv:2306.09743v1, https://arxiv.org/abs/2306.09743v1, DOI:
   https://doi.org/10.1007/s00332-023-09910-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09743.InfOrbitsField
public import Papers.arxiv_2306_09743.SewedFocus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2306_09743.ArcUniqueness

/-!
# Infinitely Many Alternating Periodic Orbits of `infOrbitsField`

Establishes the dynamical properties of the `C^∞_*` strong sewed focus `infOrbitsField`:
* `infOrbitsField_periodic_at_inv_nat`: for every `n ≥ 1`, `x₀ = 1 / n` lies on an explicit
  `4 / n`-periodic crossing orbit remaining inside `ball 0 (2 / n)` (with `returnDiff = 0`).
* `infOrbitsField_stability_alternation`: under the Poincaré return map `R(x) = σ⁺(σ⁻(x))`,
  `x = 1 / n` is an isolated fixed point, attracting from both sides (`R^[m] x → 1 / n`) for even
  `n ≥ 2` and repelling on `(1 / (n + 1), 1 / n)` for odd `n ≥ 1`.

## Source correspondence

* Section 4 (Eq. (17), Eq. (18) even-stable / odd-unstable alternation) of
  `sewedfocusv6.tex` (`arXiv:2306.09743v1`).
-/

public section

open Filter Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2306_09743

/-- Periodic crossing orbit at `x₀ = 1 / n` (`n ≥ 1`) for `infOrbitsField`, staying inside
`ball 0 (2 / n)` (with `returnDiff = 0` at `± 1 / n`). -/
theorem infOrbitsField_periodic_at_inv_nat {n : ℕ} (hn : 1 ≤ n) :
    returnDiff infOrbitsField (-(1 / (n : ℝ))) = 0 ∧
    returnDiff infOrbitsField (1 / (n : ℝ)) = 0 ∧
    IsPeriodicCrossingOrbitWithin infOrbitsField (Metric.ball (0 : ℝ × ℝ) (2 / (n : ℝ)))
      (1 / (n : ℝ)) := by
  let a : ℝ := 1 / (n : ℝ)
  have ha : 0 < a := by positivity
  have hsin : Real.sin (Real.pi / a) = 0 := by
    rw [show Real.pi / a = (n : ℝ) * Real.pi by dsimp [a]; field_simp]
    exact Real.sin_nat_mul_pi n
  have hchi_neg : returnDiff infOrbitsField (-a) = 0 :=
    (infOrbitsField_returnDiff_neg_sign ha).2.1.mpr hsin
  have hu_neg : upperReturnMap infOrbitsField (-a) = a := by
    have h1 := hchi_neg
    rw [returnDiff_def, infOrbitsField_lowerReturnMap, neg_neg, sub_eq_zero] at h1
    exact h1
  have hpot_eq : infPotential a = infPotential (-a) := by
    have h1 := infPotential_sub_neg_eq a
    simp only [infTrig_def, ha.ne', ↓reduceIte, hsin, mul_zero, sub_eq_zero] at h1
    exact h1
  have hconn_up : UpperArcConnects infOrbitsField (-a) a :=
    infOrbitsField_upperArcConnects (neg_lt_zero.mpr ha) ha hpot_eq
  have hu_pos : upperReturnMap infOrbitsField a = -a :=
    (upperReturnMap_eq_of_connects (neg_lt_zero.mpr ha) ha hconn_up).2
  have hchi_pos : returnDiff infOrbitsField a = 0 := by
    rw [returnDiff_def, hu_pos, infOrbitsField_lowerReturnMap, sub_self]
  refine ⟨hchi_neg, hchi_pos, ?_⟩
  let T : ℝ := 4 * a
  let γ₀ : ℝ → ℝ × ℝ := fun u ↦
    if u ≤ 2 * a then (a - u, (a - u) ^ 2 - a ^ 2)
    else (-a + (u - 2 * a), infPotential (-a + (u - 2 * a)) - infPotential (-a))
  let phase : ℝ → ℝ := fun t ↦ t - T * (⌊t / T⌋ : ℝ)
  let γ : ℝ → ℝ × ℝ := fun t ↦ γ₀ (phase t)
  have hT : 0 < T := by positivity
  have hphase_mem : ∀ t, phase t ∈ Ico 0 T := fun t ↦ by
    have h1 : (⌊t / T⌋ : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
    have h2 : t < ((⌊t / T⌋ : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
    exact ⟨by dsimp [phase]; linarith, by dsimp [phase]; linarith⟩
  have hphase_add : ∀ t, phase (t + T) = phase t := fun t ↦ by
    dsimp [phase]
    rw [show (t + T) / T = t / T + 1 by field_simp [hT.ne'], Int.floor_add_one]
    push_cast; ring
  have hphase_m : ∀ (m : ℤ) (s : ℝ), s ∈ Ico ((m : ℝ) * T) (((m : ℝ) + 1) * T) →
      phase s = s - T * (m : ℝ) := fun m s hs ↦ by
    have h0 : (m : ℝ) ≤ s / T := (le_div_iff₀ hT).mpr hs.1
    have h1 : s / T < (m : ℝ) + 1 := (div_lt_iff₀ hT).mpr hs.2
    simp [phase, Int.floor_eq_iff.mpr ⟨h0, h1⟩]
  have hγ₀_left : ∀ u ≤ 2 * a, γ₀ u = (a - u, (a - u) ^ 2 - a ^ 2) := fun u hu ↦ by
    dsimp [γ₀]; simp [hu]
  have hγ₀_right : ∀ u, 2 * a < u →
      γ₀ u = (-a + (u - 2 * a), infPotential (-a + (u - 2 * a)) - infPotential (-a)) :=
    fun u hu ↦ by dsimp [γ₀]; simp [hu.not_ge]
  have hγ₀_cont : ContinuousOn γ₀ (Icc 0 T) := by
    have h1 : ContinuousOn γ₀ (Icc 0 (2 * a)) := by
      have hc : Continuous (fun u : ℝ ↦ (a - u, (a - u) ^ 2 - a ^ 2)) := by fun_prop
      exact hc.continuousOn.congr fun u hu ↦ hγ₀_left u hu.2
    have h2 : ContinuousOn γ₀ (Icc (2 * a) T) := by
      have hc : Continuous (fun u : ℝ ↦
          (-a + (u - 2 * a), infPotential (-a + (u - 2 * a)) - infPotential (-a))) :=
        (continuous_const.add (continuous_id.sub continuous_const)).prodMk
          ((contDiff_infPotential.continuous.comp
            (continuous_const.add (continuous_id.sub continuous_const))).sub continuous_const)
      refine hc.continuousOn.congr fun u hu ↦ ?_
      rcases eq_or_lt_of_le hu.1 with rfl | hgt
      · rw [hγ₀_left (2 * a) le_rfl]
        ext <;> simp <;> ring
      · exact hγ₀_right u hgt
    have hun : Icc 0 (2 * a) ∪ Icc (2 * a) T = Icc 0 T :=
      Icc_union_Icc_eq_Icc (by linarith) (by dsimp [T]; linarith)
    exact hun ▸ h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hγ₀_T : γ₀ T = γ₀ 0 := by
    rw [hγ₀_right T (by dsimp [T]; linarith), hγ₀_left 0 (by linarith)]
    ext
    · dsimp [T]; ring
    · rw [show -a + (T - 2 * a) = a by dsimp [T]; ring, hpot_eq]
      ring
  have hγ_Icc : ∀ m : ℤ, ContinuousOn γ (Icc ((m : ℝ) * T) (((m : ℝ) + 1) * T)) := fun m ↦ by
    have hsub : ContinuousOn (fun s ↦ γ₀ (s - T * (m : ℝ)))
        (Icc ((m : ℝ) * T) (((m : ℝ) + 1) * T)) :=
      hγ₀_cont.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine hsub.congr fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.2 with rfl | hslt
    · have hp : phase (((m : ℝ) + 1) * T) = 0 := by
        have h := hphase_m (m + 1) (((m : ℝ) + 1) * T)
          ⟨by push_cast; linarith, by push_cast; linarith⟩
        rw [h]; push_cast; ring
      dsimp [γ]; rw [hp, show ((m : ℝ) + 1) * T - T * (m : ℝ) = T by ring, hγ₀_T]
    · dsimp [γ]; rw [hphase_m m s ⟨hs.1, hslt⟩]
  have hγ_cont : Continuous γ := by
    rw [continuous_iff_continuousAt]
    intro t
    let m : ℤ := ⌊t / T⌋
    have hm_le : (m : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
    have hm_lt : t < ((m : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
    have hjoin : ContinuousOn γ (Icc (((m - 1 : ℤ) : ℝ) * T) (((m : ℝ) + 1) * T)) := by
      have hun : Icc (((m - 1 : ℤ) : ℝ) * T) ((m : ℝ) * T) ∪
          Icc ((m : ℝ) * T) (((m : ℝ) + 1) * T) =
          Icc (((m - 1 : ℤ) : ℝ) * T) (((m : ℝ) + 1) * T) :=
        Icc_union_Icc_eq_Icc (by push_cast; linarith) (by linarith)
      have hp1 : ContinuousOn γ (Icc (((m - 1 : ℤ) : ℝ) * T) ((m : ℝ) * T)) := by
        simpa [show ((m - 1 : ℤ) : ℝ) + 1 = (m : ℝ) by push_cast; ring] using hγ_Icc (m - 1)
      exact hun ▸ hp1.union_of_isClosed (hγ_Icc m) isClosed_Icc isClosed_Icc
    exact hjoin.continuousAt (mem_of_superset
      (Ioo_mem_nhds (by push_cast; linarith) hm_lt) Ioo_subset_Icc_self)
  have hup_pos : ∀ u ∈ Ioo (2 * a) T, 0 < (γ₀ u).2 := fun u hu ↦ by
    rw [hγ₀_right u hu.1]
    have hx1 : -a < -a + (u - 2 * a) := by linarith [hu.1]
    have hx2 : -a + (u - 2 * a) < a := by dsimp [T] at hu; linarith [hu.2]
    rcases le_or_gt (-a + (u - 2 * a)) 0 with hle | hgt
    · exact sub_pos.mpr (infPotential_strictMonoOn_nonpos (neg_nonpos.mpr ha.le) hle hx1)
    · rw [← hpot_eq]
      exact sub_pos.mpr (infPotential_strictAntiOn_nonneg hgt.le ha.le hx2)
  have hlo_neg : ∀ u ∈ Ioo 0 (2 * a), (γ₀ u).2 < 0 := fun u hu ↦ by
    rw [hγ₀_left u hu.2.le]
    nlinarith [hu.1, hu.2]
  have hdiffV : Differentiable ℝ infPotential := contDiff_infPotential.differentiable (by simp)
  have hγ_sol : IsPiecewiseCrossingSol infOrbitsField univ γ := by
    refine ⟨hγ_cont.continuousOn, ?_, ?_, ?_⟩
    · intro t _ hy
      let m : ℤ := ⌊t / T⌋
      have hpm := hphase_mem t
      have hp_eq : phase t = t - T * (m : ℝ) := rfl
      have hgt2a : 2 * a < phase t := by
        by_contra hle
        rw [show γ t = γ₀ (phase t) from rfl, hγ₀_left _ (not_lt.mp hle)] at hy
        rcases eq_or_lt_of_le hpm.1 with h0 | hp0
        · rw [← h0] at hy; nlinarith
        · rcases eq_or_lt_of_le (not_lt.mp hle) with h2 | hp2
          · rw [h2] at hy; nlinarith
          · have hlt := hlo_neg (phase t) ⟨hp0, hp2⟩
            rw [hγ₀_left _ (not_lt.mp hle)] at hlt
            linarith
      have hev : γ =ᶠ[𝓝 t] fun s : ℝ ↦ (-a + ((s - T * (m : ℝ)) - 2 * a),
          infPotential (-a + ((s - T * (m : ℝ)) - 2 * a)) - infPotential (-a)) := by
        filter_upwards [Ioo_mem_nhds (by linarith [hp_eq] : (m : ℝ) * T + 2 * a < t)
          (by linarith [hp_eq, hpm.2] : t < ((m : ℝ) + 1) * T)] with s hs
        have hps := hphase_m m s ⟨by linarith [hs.1], hs.2⟩
        dsimp [γ]; rw [hps, hγ₀_right _ (by linarith [hs.1])]
      have hd1 : HasDerivAt (fun s : ℝ ↦ -a + ((s - T * (m : ℝ)) - 2 * a)) 1 t := by
        simpa using (((hasDerivAt_id t).sub_const (T * (m : ℝ))).sub_const (2 * a)).const_add (-a)
      have hd2 : HasDerivAt (fun s : ℝ ↦
          infPotential (-a + ((s - T * (m : ℝ)) - 2 * a)) - infPotential (-a))
          (deriv infPotential (-a + ((t - T * (m : ℝ)) - 2 * a))) t := by
        simpa using ((hdiffV _).hasDerivAt.comp t hd1).sub_const (infPotential (-a))
      have hγt_eq : γ t = (-a + ((t - T * (m : ℝ)) - 2 * a),
          infPotential (-a + ((t - T * (m : ℝ)) - 2 * a)) - infPotential (-a)) := by
        dsimp [γ]; rw [hγ₀_right _ hgt2a, hp_eq]
      rw [hasDerivWithinAt_univ, hγt_eq]
      exact ((hd1.prodMk hd2).congr_of_eventuallyEq hev).congr_deriv
        (by simp [PlanarSwitchedField.upperVec_apply, infOrbitsField_pPlus, infOrbitsField_qPlus])
    · intro t _ hy
      let m : ℤ := ⌊t / T⌋
      have hpm := hphase_mem t
      have hp_eq : phase t = t - T * (m : ℝ) := rfl
      have hlt2a : phase t < 2 * a := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with h2 | hgt
        · have hy0 : (γ t).2 = 0 := by dsimp [γ]; rw [hγ₀_left _ h2.symm.le, ← h2]; ring_nf
          linarith
        · have := hup_pos (phase t) ⟨hgt, hpm.2⟩
          change 0 < (γ t).2 at this
          linarith
      have hp0 : 0 < phase t := lt_of_le_of_ne hpm.1 fun h0 ↦ by
        have hy0 : (γ t).2 = 0 := by dsimp [γ]; rw [hγ₀_left _ hlt2a.le, ← h0]; ring_nf
        linarith
      have hev : γ =ᶠ[𝓝 t] fun s : ℝ ↦ (a - (s - T * (m : ℝ)),
          (a - (s - T * (m : ℝ))) ^ 2 - a ^ 2) := by
        filter_upwards [Ioo_mem_nhds (by linarith [hp_eq] : (m : ℝ) * T < t)
          (by linarith [hp_eq] : t < (m : ℝ) * T + 2 * a)] with s hs
        have hps := hphase_m m s ⟨hs.1.le, by linarith [hs.2]⟩
        dsimp [γ]; rw [hps, hγ₀_left _ (by linarith [hs.2])]
      have hd1 : HasDerivAt (fun s : ℝ ↦ a - (s - T * (m : ℝ))) (-1) t := by
        simpa using ((hasDerivAt_id t).sub_const (T * (m : ℝ))).const_sub a
      have hd2 : HasDerivAt (fun s : ℝ ↦ (a - (s - T * (m : ℝ))) ^ 2 - a ^ 2)
          (-2 * (a - (t - T * (m : ℝ)))) t :=
        ((hd1.pow 2).sub_const (a ^ 2)).congr_deriv (by ring)
      have hγt_eq : γ t = (a - (t - T * (m : ℝ)), (a - (t - T * (m : ℝ))) ^ 2 - a ^ 2) := by
        dsimp [γ]; rw [hγ₀_left _ hlt2a.le, hp_eq]
      rw [hasDerivWithinAt_univ, hγt_eq]
      exact ((hd1.prodMk hd2).congr_of_eventuallyEq hev).congr_deriv
        (by simp [PlanarSwitchedField.lowerVec_apply, infOrbitsField_pMinus, infOrbitsField_qMinus])
    · intro t _ hy0 _
      let m : ℤ := ⌊t / T⌋
      have hpm := hphase_mem t
      have hp_eq : phase t = t - T * (m : ℝ) := rfl
      have hpt : phase t = 0 ∨ phase t = 2 * a := by
        by_contra hne
        push Not at hne
        rcases lt_or_gt_of_ne hne.2 with hlt | hgt
        · have h1 := hlo_neg (phase t) ⟨lt_of_le_of_ne hpm.1 (Ne.symm hne.1), hlt⟩
          change (γ t).2 < 0 at h1; linarith
        · have h1 := hup_pos (phase t) ⟨hgt, hpm.2⟩
          change 0 < (γ t).2 at h1; linarith
      refine ⟨a, ha, fun s _ hst hd ↦ ?_⟩
      rw [abs_lt] at hd
      rcases hpt with hp0 | hp2
      · have htm : t = (m : ℝ) * T := by linarith [hp_eq]
        rcases lt_or_gt_of_ne hst with hslt | hsgt
        · have hps := hphase_m (m - 1) s
            ⟨by push_cast; linarith [hd.1, htm], by push_cast; linarith [hslt, htm]⟩
          have hu : phase s ∈ Ioo (2 * a) T :=
            ⟨by rw [hps]; push_cast; linarith [hd.1, htm],
              by rw [hps]; push_cast; linarith [hslt, htm]⟩
          exact (hup_pos (phase s) hu).ne'
        · have hps := hphase_m m s
            ⟨by linarith [hsgt, htm], by linarith [hd.2, htm]⟩
          have hu : phase s ∈ Ioo 0 (2 * a) :=
            ⟨by rw [hps]; linarith [hsgt, htm], by rw [hps]; linarith [hd.2, htm]⟩
          exact (hlo_neg (phase s) hu).ne
      · have htm : t = (m : ℝ) * T + 2 * a := by linarith [hp_eq]
        have hps := hphase_m m s ⟨by linarith [hd.1, htm], by linarith [hd.2, htm]⟩
        rcases lt_or_gt_of_ne hst with hslt | hsgt
        · have hu : phase s ∈ Ioo 0 (2 * a) :=
            ⟨by rw [hps]; linarith [hd.1, htm], by rw [hps]; linarith [hslt, htm]⟩
          exact (hlo_neg (phase s) hu).ne
        · have hu : phase s ∈ Ioo (2 * a) T :=
            ⟨by rw [hps]; linarith [hsgt, htm], by rw [hps]; linarith [hd.2, htm]⟩
          exact (hup_pos (phase s) hu).ne'
  have hmem_ball : ∀ t : ℝ, γ t ∈ Metric.ball (0 : ℝ × ℝ) (2 / (n : ℝ)) := fun t ↦ by
    have hpm := hphase_mem t
    have ha1 : a ≤ 1 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact div_le_one_of_le₀ hn1 (by positivity)
    have htwo_a : 2 * a = 2 / (n : ℝ) := by dsimp [a]; ring
    rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
    by_cases hle : phase t ≤ 2 * a
    · have hval : γ t = (a - phase t, (a - phase t) ^ 2 - a ^ 2) := by
        dsimp [γ]; rw [hγ₀_left _ hle]
      rw [hval]
      have hx_abs : |a - phase t| ≤ a := abs_le.mpr ⟨by linarith, by linarith [hpm.1]⟩
      have hy_abs : |(a - phase t) ^ 2 - a ^ 2| ≤ a ^ 2 := by
        rw [abs_le]
        constructor <;> nlinarith [hpm.1]
      exact ⟨by linarith [hx_abs, htwo_a], by nlinarith [sq_nonneg a, ha1, htwo_a]⟩
    · have hval : γ t = (-a + (phase t - 2 * a),
          infPotential (-a + (phase t - 2 * a)) - infPotential (-a)) := by
        dsimp [γ]; rw [hγ₀_right _ (lt_of_not_ge hle)]
      rw [hval]
      have hx_abs : |-a + (phase t - 2 * a)| ≤ a :=
        abs_le.mpr ⟨by linarith [not_le.mp hle], by dsimp [T] at hpm; linarith [hpm.2]⟩
      have hx_sq : (-a + (phase t - 2 * a)) ^ 2 ≤ a ^ 2 := by
        nlinarith [abs_le.mp hx_abs]
      have hpos : 0 ≤ infPotential (-a + (phase t - 2 * a)) - infPotential (-a) := by
        rcases le_or_gt (-a + (phase t - 2 * a)) 0 with h0 | h0
        · exact sub_nonneg.mpr (infPotential_strictMonoOn_nonpos.monotoneOn
            (neg_nonpos.mpr ha.le) h0 (by linarith [not_le.mp hle]))
        · rw [← hpot_eq]
          exact sub_nonneg.mpr (infPotential_strictAntiOn_nonneg.antitoneOn
            h0.le ha.le (by dsimp [T] at hpm; linarith [hpm.2]))
      have hub :
          infPotential (-a + (phase t - 2 * a)) - infPotential (-a) ≤ (21 / 20 : ℝ) * a ^ 2 := by
        have h1 := (infPotential_quad_bounds (-a + (phase t - 2 * a))).2
        have h2 := (infPotential_quad_bounds (-a)).1
        have hnn : 0 ≤ (-a + (phase t - 2 * a)) ^ 2 := sq_nonneg _
        nlinarith [show (-a) ^ 2 = a ^ 2 by ring]
      rw [abs_of_nonneg hpos]
      exact ⟨by linarith [hx_abs, htwo_a], by nlinarith [sq_nonneg a, ha1, htwo_a]⟩
  have hp0 : phase 0 = 0 := by
    have h := hphase_m 0 0 ⟨by simp, by simpa using hT⟩
    simpa using h
  refine ⟨T, hT, γ, hγ_sol, ?_, fun t ↦ by simp only [γ, hphase_add], hmem_ball, fun hc ↦ ?_⟩
  · dsimp [γ]; rw [hp0, hγ₀_left 0 (by linarith)]; simp [a]
  · have hpa : phase a = a := by
      have h := hphase_m 0 a ⟨by simp [ha.le], by dsimp [T]; simp; linarith⟩
      simpa using h
    have h0 := congrArg Prod.fst (hc a)
    dsimp [γ] at h0
    rw [hpa, hp0, hγ₀_left a (by linarith), hγ₀_left 0 (by linarith)] at h0
    linarith

/-- Even-stable / odd-unstable alternation and isolation of the periodic orbits `x_n = 1 / n`
for `infOrbitsField` under the Poincaré return map `R x = σ⁺(σ⁻(x))`:
* For `n ≥ 1`, `x = 1/n` is an isolated fixed point of `R` in `(1/(n+1), 1/n)` and `(1/n, 1/(n-1))`.
* For even `n ≥ 2`, `R` pushes points strictly toward `1/n` on both sides and `R^[m] x → 1/n`.
* For odd `n ≥ 3`, `R` pushes points strictly away from `1/n` on both sides. -/
theorem infOrbitsField_stability_alternation :
    let R : ℝ → ℝ := fun x ↦ upperReturnMap infOrbitsField (lowerReturnMap infOrbitsField x)
    (∀ n : ℕ, 1 ≤ n → Even n →
      ∀ x ∈ Ioo (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)), x < R x ∧ R x < 1 / (n : ℝ)) ∧
    (∀ n : ℕ, 1 ≤ n → Odd n →
      ∀ x ∈ Ioo (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)), 1 / ((n : ℝ) + 1) < R x ∧ R x < x) ∧
    (∀ n : ℕ, 2 ≤ n → Even n →
      ∀ x ∈ Ioo (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) - 1)),
        Tendsto (fun m : ℕ ↦ R^[m] x) atTop (𝓝 (1 / (n : ℝ)))) := by
  intro R
  have hR_eq : ∀ x : ℝ, R x = upperReturnMap infOrbitsField (-x) := fun x ↦ by
    dsimp [R]; rw [infOrbitsField_lowerReturnMap]
  have hR_strictMono : StrictMonoOn R (Ioi 0) := fun x hx y hy hxy ↦ by
    rw [hR_eq x, hR_eq y]
    obtain ⟨hx_pos, hpot_x⟩ := infOrbitsField_upperReturnMap_neg (neg_lt_zero.mpr hx)
    obtain ⟨hy_pos, hpot_y⟩ := infOrbitsField_upperReturnMap_neg (neg_lt_zero.mpr hy)
    have hpot_lt : infPotential (-y) < infPotential (-x) :=
      infPotential_strictMonoOn_nonpos (neg_lt_zero.mpr hy).le (neg_lt_zero.mpr hx).le
        (neg_lt_neg hxy)
    by_contra hle
    have hanti := infPotential_strictAntiOn_nonneg.antitoneOn hy_pos.le hx_pos.le (not_lt.mp hle)
    linarith
  have hR_inv : ∀ n : ℕ, 1 ≤ n → R (1 / (n : ℝ)) = 1 / (n : ℝ) := fun n hn ↦ by
    have hchi := (infOrbitsField_periodic_at_inv_nat hn).1
    rw [returnDiff_def, infOrbitsField_lowerReturnMap, neg_neg, sub_eq_zero] at hchi
    simpa [hR_eq] using hchi
  have hsin_band : ∀ n : ℕ, ∀ x ∈ Ioo (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)), 1 ≤ n →
      (Even n → 0 < Real.sin (Real.pi / x)) ∧ (Odd n → Real.sin (Real.pi / x) < 0) := by
    intro n x hx hn
    have hx_pos : 0 < x := lt_trans (by positivity) hx.1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hpi_lt : (n : ℝ) * Real.pi < Real.pi / x := by
      rw [lt_div_iff₀ hx_pos]
      have h1 := (lt_div_iff₀ hn_pos).mp hx.2
      nlinarith [Real.pi_pos]
    have hpi_gt : Real.pi / x < ((n : ℝ) + 1) * Real.pi := by
      rw [div_lt_iff₀ hx_pos]
      have h1 := (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp hx.1
      nlinarith [Real.pi_pos]
    have hy_mem : Real.pi / x - (n : ℝ) * Real.pi ∈ Ioo 0 Real.pi :=
      ⟨by linarith, by linarith⟩
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hy_mem.1 hy_mem.2
    have hsin_id : Real.sin (Real.pi / x) =
        (-1 : ℝ) ^ n * Real.sin (Real.pi / x - (n : ℝ) * Real.pi) := by
      simpa [sub_add_cancel] using
        Real.sin_add_nat_mul_pi (Real.pi / x - (n : ℝ) * Real.pi) n
    constructor
    · intro hev
      rw [hsin_id, hev.neg_one_pow, one_mul]
      exact hsin_pos
    · intro hodd
      rw [hsin_id, hodd.neg_one_pow, neg_one_mul]
      linarith
  have heven_step : ∀ n : ℕ, 1 ≤ n → Even n →
      ∀ x ∈ Ioo (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)), x < R x ∧ R x < 1 / (n : ℝ) := by
    intro n hn hev x hx
    have hx_pos : 0 < x := lt_trans (by positivity) hx.1
    have hchi_pos : 0 < returnDiff infOrbitsField (-x) :=
      (infOrbitsField_returnDiff_neg_sign hx_pos).1.mpr ((hsin_band n x hx hn).1 hev)
    rw [returnDiff_def, infOrbitsField_lowerReturnMap, neg_neg, sub_pos, ← hR_eq] at hchi_pos
    have hlt_inv := hR_strictMono hx_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ)) hx.2
    rw [hR_inv n hn] at hlt_inv
    exact ⟨hchi_pos, hlt_inv⟩
  have hodd_step : ∀ n : ℕ, 1 ≤ n → Odd n →
      ∀ x ∈ Ioo (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)), 1 / ((n : ℝ) + 1) < R x ∧ R x < x := by
    intro n hn hodd x hx
    have hx_pos : 0 < x := lt_trans (by positivity) hx.1
    have hchi_neg : returnDiff infOrbitsField (-x) < 0 :=
      (infOrbitsField_returnDiff_neg_sign hx_pos).2.2.mpr ((hsin_band n x hx hn).2 hodd)
    rw [returnDiff_def, infOrbitsField_lowerReturnMap, neg_neg, sub_neg, ← hR_eq] at hchi_neg
    have hgt_inv := hR_strictMono (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hx_pos hx.1
    have hr1 : R (1 / ((n + 1 : ℕ) : ℝ)) = 1 / ((n + 1 : ℕ) : ℝ) := hR_inv (n + 1) (by omega)
    push_cast at hr1
    rw [hr1] at hgt_inv
    exact ⟨hgt_inv, hchi_neg⟩
  refine ⟨heven_step, hodd_step, fun n hn hev x hx ↦ ?_⟩
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpot_R_eq : ∀ u : ℝ, 0 < u → infPotential (R u) = infPotential (-u) := fun u hu ↦ by
    rw [hR_eq]
    exact (infOrbitsField_upperReturnMap_neg (neg_lt_zero.mpr hu)).2
  rcases lt_trichotomy x (1 / (n : ℝ)) with hx_lt | rfl | hx_gt
  · have hseq_step : ∀ m : ℕ, R^[m] x ∈ Ioo (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) ∧
        R^[m] x < R^[m + 1] x := by
      intro m
      induction m with
      | zero =>
        have h1 := heven_step n (by omega) hev x ⟨hx.1, hx_lt⟩
        exact ⟨⟨hx.1, hx_lt⟩, h1.1⟩
      | succ m ih =>
        have hmem : R^[m + 1] x ∈ Ioo (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) := by
          have hs := heven_step n (by omega) hev (R^[m] x) ih.1
          have ih_lt : R^[m] x < R (R^[m] x) := by
            simpa [Function.iterate_succ_apply'] using ih.2
          rw [Function.iterate_succ_apply']
          exact ⟨ih.1.1.trans ih_lt, hs.2⟩
        have hlt := heven_step n (by omega) hev (R^[m + 1] x) hmem
        rw [Function.iterate_succ_apply' (f := R) (m + 1)]
        exact ⟨hmem, hlt.1⟩
    have hmono : Monotone (fun m : ℕ ↦ R^[m] x) :=
      monotone_nat_of_le_succ fun m ↦ (hseq_step m).2.le
    have hbdd : BddAbove (range fun m : ℕ ↦ R^[m] x) :=
      ⟨1 / (n : ℝ), by rintro _ ⟨m, rfl⟩; exact (hseq_step m).1.2.le⟩
    let L := ⨆ m : ℕ, R^[m] x
    have htend : Tendsto (fun m : ℕ ↦ R^[m] x) atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
    have hL_ge : x ≤ L := le_ciSup hbdd 0
    have hL_le : L ≤ 1 / (n : ℝ) := ciSup_le fun m ↦ (hseq_step m).1.2.le
    have hL_mem : L ∈ Ioo (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) - 1)) :=
      ⟨hx.1.trans_le hL_ge, hL_le.trans_lt (one_div_lt_one_div_of_lt hn1_pos (by linarith))⟩
    have hL_pot : infPotential L = infPotential (-L) := by
      have h1 : Tendsto (fun m : ℕ ↦ infPotential (R^[m + 1] x)) atTop (𝓝 (infPotential L)) :=
        (contDiff_infPotential.continuous.continuousAt).tendsto.comp
          (htend.comp (tendsto_add_atTop_nat 1))
      have h2 : Tendsto (fun m : ℕ ↦ infPotential (-(R^[m] x))) atTop (𝓝 (infPotential (-L))) :=
        (contDiff_infPotential.continuous.continuousAt).tendsto.comp (htend.neg)
      have heq_fn : (fun m : ℕ ↦ infPotential (R^[m + 1] x)) =
          fun m : ℕ ↦ infPotential (-(R^[m] x)) := funext fun m ↦ by
        rw [Function.iterate_succ_apply']
        exact hpot_R_eq _ (lt_trans (by positivity) (hseq_step m).1.1)
      rw [heq_fn] at h1
      exact tendsto_nhds_unique h1 h2
    have hL_eq : L = 1 / (n : ℝ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos := (hsin_band n L ⟨hL_mem.1, hlt⟩ (by omega)).1 hev
        have h1 := infPotential_sub_neg_eq L
        have hL_ne : L ≠ 0 := (lt_trans (by positivity) hL_mem.1).ne'
        simp only [hL_pot, sub_self, infTrig_def, hL_ne, ↓reduceIte] at h1
        have hexp := Real.exp_pos (-(L ^ 2)⁻¹)
        nlinarith
      · linarith
    rwa [← hL_eq]
  · have hfix : ∀ m : ℕ, R^[m] (1 / (n : ℝ)) = 1 / (n : ℝ) := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, hR_inv n (by omega)]
    simp_rw [hfix]
    exact tendsto_const_nhds
  · have hodd_prev : Odd (n - 1) := by
      obtain ⟨m, hm⟩ := hev
      refine ⟨m - 1, ?_⟩
      omega
    have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have h1 : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel (by omega)
      exact_mod_cast h1
    have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have h1 : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel (by omega)
      have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h1
      linarith
    have hr_step : ∀ y ∈ Ioo (1 / (n : ℝ)) (1 / ((n : ℝ) - 1)), 1 / (n : ℝ) < R y ∧ R y < y := by
      intro y hy
      have hy' : y ∈ Ioo (1 / (((n - 1 : ℕ) : ℝ) + 1)) (1 / ((n - 1 : ℕ) : ℝ)) := by
        rw [hn_cast, hm_cast]; exact hy
      have h1 := hodd_step (n - 1) (by omega) hodd_prev y hy'
      rwa [hn_cast] at h1
    have hseq_step : ∀ m : ℕ, R^[m] x ∈ Ioo (1 / (n : ℝ)) (1 / ((n : ℝ) - 1)) ∧
        R^[m + 1] x < R^[m] x := by
      intro m
      induction m with
      | zero =>
        have h1 := hr_step x ⟨hx_gt, hx.2⟩
        exact ⟨⟨hx_gt, hx.2⟩, h1.2⟩
      | succ m ih =>
        have hmem : R^[m + 1] x ∈ Ioo (1 / (n : ℝ)) (1 / ((n : ℝ) - 1)) := by
          have hs := hr_step (R^[m] x) ih.1
          have ih_lt : R (R^[m] x) < R^[m] x := by
            simpa [Function.iterate_succ_apply'] using ih.2
          rw [Function.iterate_succ_apply']
          exact ⟨hs.1, ih_lt.trans ih.1.2⟩
        have hlt := hr_step (R^[m + 1] x) hmem
        rw [Function.iterate_succ_apply' (f := R) (m + 1)]
        exact ⟨hmem, hlt.2⟩
    have hanti : Antitone (fun m : ℕ ↦ R^[m] x) :=
      antitone_nat_of_succ_le fun m ↦ (hseq_step m).2.le
    have hbdd : BddBelow (range fun m : ℕ ↦ R^[m] x) :=
      ⟨1 / (n : ℝ), by rintro _ ⟨m, rfl⟩; exact (hseq_step m).1.1.le⟩
    let L := ⨅ m : ℕ, R^[m] x
    have htend : Tendsto (fun m : ℕ ↦ R^[m] x) atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
    have hL_ge : 1 / (n : ℝ) ≤ L := le_ciInf fun m ↦ (hseq_step m).1.1.le
    have hL_le : L ≤ x := ciInf_le hbdd 0
    have hL_mem : L ∈ Ioo (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) - 1)) :=
      ⟨lt_of_lt_of_le (one_div_lt_one_div_of_lt (by positivity) (by linarith)) hL_ge,
        hL_le.trans_lt hx.2⟩
    have hL_pot : infPotential L = infPotential (-L) := by
      have h1 : Tendsto (fun m : ℕ ↦ infPotential (R^[m + 1] x)) atTop (𝓝 (infPotential L)) :=
        (contDiff_infPotential.continuous.continuousAt).tendsto.comp
          (htend.comp (tendsto_add_atTop_nat 1))
      have h2 : Tendsto (fun m : ℕ ↦ infPotential (-(R^[m] x))) atTop (𝓝 (infPotential (-L))) :=
        (contDiff_infPotential.continuous.continuousAt).tendsto.comp (htend.neg)
      have heq_fn : (fun m : ℕ ↦ infPotential (R^[m + 1] x)) =
          fun m : ℕ ↦ infPotential (-(R^[m] x)) := funext fun m ↦ by
        rw [Function.iterate_succ_apply']
        exact hpot_R_eq _ (lt_trans (by positivity) (hseq_step m).1.1)
      rw [heq_fn] at h1
      exact tendsto_nhds_unique h1 h2
    have hL_eq : L = 1 / (n : ℝ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith
      · have hL' : L ∈ Ioo (1 / (((n - 1 : ℕ) : ℝ) + 1)) (1 / ((n - 1 : ℕ) : ℝ)) := by
          rw [hn_cast, hm_cast]; exact ⟨hgt, hL_mem.2⟩
        have hneg := (hsin_band (n - 1) L hL' (by omega)).2 hodd_prev
        have h1 := infPotential_sub_neg_eq L
        have hL_ne : L ≠ 0 := (lt_trans (by positivity) hL_mem.1).ne'
        simp only [hL_pot, sub_self, infTrig_def, hL_ne, ↓reduceIte] at h1
        have hexp := Real.exp_pos (-(L ^ 2)⁻¹)
        nlinarith
    rwa [← hL_eq]

end Papers.arxiv_2306_09743
