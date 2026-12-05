module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.PerfectMatchingCore

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Maximal Solution, Rational Lyapunov Exit Bound, and Blowup Threshold for ODE `(8)`

Maximal ODE `(8)` solution `(x, r)`, invariant `0 ≤ r ≤ x < 1 - ε / 3`, rational-barrier Lyapunov
proof of `pmMaxTime k ε ≤ 35 / 18 < 2`, intermediate hitting time `x(σ₀) = 1 - ε / 2`, and the
canonical blowup threshold `pmThreshold k` ($u_k \in [1 / 2, 2)$) under standard Lean axioms for
*Power of $k$ Choices in the Semi-Random Graph Process* by Paweł Prałat and Harjas Singh
(`arXiv:2302.13330`).

## Main declarations

* `pmMaxTime`, `pmMaxSol`, `pmMaxSol_maximal`, `pmMaxSol_invariant`: maximal solution of ODE `(8)`
  and invariant `0 ≤ r ≤ x < 1 - ε / 3` on `[0, pmMaxTime k ε)`.
* `pmMaxTime_le`, `pmMaxTime_lt_two`, `exists_pmHitTime`, `pmMaxTime_antitone`: analytic exit
  bound `pmMaxTime k ε ≤ 35 / 18 < 2` and existence of `σ₀` where `x(σ₀) = 1 - ε / 2`.
* `pmThreshold`, `one_half_le_pmThreshold`, `pmThreshold_lt_two`: canonical ODE `(8)` blowup
  threshold $u_k \ge 1 / 2$ with $u_k < 2$.

## Source correspondence

Source file: `main.tex`:
* Section 4.1 (`\label{sec:pm_upperbound}`, lines 446--495).

## Formalization Notes

* None in ODE `(8)` analysis.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

/-! ### Section 4: Maximal ODE `(8)` Solution and Invariant `0 ≤ r ≤ x < 1 - ε / 3` -/

section MaximalODESolution

private noncomputable def pmMaxSpec (k : ℕ) (ε : ℝ) :
    {p : ℝ × (ℝ → Fin 2 → ℝ) // 0 < ε ∧ ε ≤ 1 / 8 →
      IsMaximalODESystemSol (pmODEField k) (pmODEDomain ε) 0 p.1 p.2 ∧
      (∀ s ∈ Set.Ioo 0 p.1, ∀ j : Fin 2,
        HasDerivAt (fun u ↦ p.2 u j) (pmODEField k j (s, p.2 s)) s) ∧
      Filter.Tendsto (fun s ↦ Metric.infDist (s, p.2 s) (pmODEDomain ε)ᶜ) (𝓝[<] p.1) (nhds 0) ∧
      (∀ (σ₀ : ℝ) (z : ℝ → Fin 2 → ℝ),
        IsODESystemSolOn (pmODEField k) (pmODEDomain ε) 0 σ₀ z →
        σ₀ ≤ p.1 ∧ Set.EqOn z p.2 (Set.Ico 0 σ₀))} :=
  if hε : 0 < ε ∧ ε ≤ 1 / 8 then
    let ex := exists_maximal_ode_solution (isOpen_pmODEDomain ε)
      (isBounded_pmODEDomain ε) (zero_mem_pmODEDomain hε.1 hε.2)
      (fun j _ _ ↦ ⟨pmODELipConst k ε, pmODEDomain ε, self_mem_nhdsWithin,
        pmODEField_lipschitzOn hε.1 hε.2 j⟩)
    ⟨(ex.choose, ex.choose_spec.choose), fun _ ↦
      ⟨ex.choose_spec.choose_spec.1, ex.choose_spec.choose_spec.2.1,
        ex.choose_spec.choose_spec.2.2.2.1, ex.choose_spec.choose_spec.2.2.2.2.1⟩⟩
  else ⟨(1, 0), fun h ↦ absurd h hε⟩

/-- Maximal existence time of ODE `(8)` on `pmODEDomain ε`. -/
noncomputable def pmMaxTime (k : ℕ) (ε : ℝ) : ℝ := (pmMaxSpec k ε).1.1
/-- Maximal solution `(x, r)` of ODE `(8)` on `[0, pmMaxTime k ε)` with `(x(0), r(0)) = (0, 0)`. -/
noncomputable def pmMaxSol (k : ℕ) (ε : ℝ) : ℝ → Fin 2 → ℝ := (pmMaxSpec k ε).1.2

theorem pmMaxSol_maximal {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) :
    IsMaximalODESystemSol (pmODEField k) (pmODEDomain ε) 0 (pmMaxTime k ε) (pmMaxSol k ε) :=
  ((pmMaxSpec k ε).2 ⟨hε0, hε_le⟩).1
theorem pmMaxSol_hasDerivAt {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 (pmMaxTime k ε)) (j : Fin 2) :
    HasDerivAt (fun u ↦ pmMaxSol k ε u j) (pmODEField k j (s, pmMaxSol k ε s)) s :=
  ((pmMaxSpec k ε).2 ⟨hε0, hε_le⟩).2.1 s hs j
theorem pmMaxSol_tendsto_compl {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) :
    Filter.Tendsto (fun s ↦ Metric.infDist (s, pmMaxSol k ε s) (pmODEDomain ε)ᶜ)
      (𝓝[<] pmMaxTime k ε) (nhds 0) := ((pmMaxSpec k ε).2 ⟨hε0, hε_le⟩).2.2.1
theorem pmMaxSol_unique_on {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    {σ₀ : ℝ} {z : ℝ → Fin 2 → ℝ} (hz : IsODESystemSolOn (pmODEField k) (pmODEDomain ε) 0 σ₀ z) :
    σ₀ ≤ pmMaxTime k ε ∧ Set.EqOn z (pmMaxSol k ε) (Set.Ico 0 σ₀) :=
  ((pmMaxSpec k ε).2 ⟨hε0, hε_le⟩).2.2.2 σ₀ z hz
theorem pmMaxSol_pos {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) : 0 < pmMaxTime k ε :=
  (isMaximalODESystemSol_iff.mp (pmMaxSol_maximal hε0 hε_le)).1
theorem pmMaxSol_zero {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (j : Fin 2) :
    pmMaxSol k ε 0 j = 0 :=
  congrFun (isMaximalODESystemSol_iff.mp (pmMaxSol_maximal hε0 hε_le)).2.1 j
theorem pmMaxSol_mem_domain {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    {s : ℝ} (hs : s ∈ Set.Ico 0 (pmMaxTime k ε)) : (s, pmMaxSol k ε s) ∈ pmODEDomain ε :=
  (isMaximalODESystemSol_iff.mp (pmMaxSol_maximal hε0 hε_le)).2.2.1 s hs
theorem pmMaxSol_continuousOn {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (j : Fin 2) :
    ContinuousOn (fun u ↦ pmMaxSol k ε u j) (Set.Ico 0 (pmMaxTime k ε)) := fun s hs ↦
  ((isMaximalODESystemSol_iff.mp (pmMaxSol_maximal hε0 hε_le)).2.2.2.1 s hs j).continuousWithinAt
theorem pmMaxSol_deriv_zero {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    {s : ℝ} (hs : s ∈ Set.Ico 0 (pmMaxTime k ε)) :
    HasDerivWithinAt (fun u ↦ pmMaxSol k ε u 0)
      (2 * (1 - (pmMaxSol k ε s 0 - pmMaxSol k ε s 1) ^ k)) (Set.Ico 0 (pmMaxTime k ε)) s := by
  simpa [pmODEField_zero] using
    (isMaximalODESystemSol_iff.mp (pmMaxSol_maximal hε0 hε_le)).2.2.2.1 s hs 0
theorem pmMaxSol_deriv_one {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    {s : ℝ} (hs : s ∈ Set.Ico 0 (pmMaxTime k ε)) :
    HasDerivWithinAt (fun u ↦ pmMaxSol k ε u 1)
      (-2 * (1 - (pmMaxSol k ε s 0 - pmMaxSol k ε s 1) ^ k) * pmMaxSol k ε s 1 /
          (1 - pmMaxSol k ε s 0) - (pmMaxSol k ε s 0) ^ k +
        2 * (pmMaxSol k ε s 0 - pmMaxSol k ε s 1) ^ k - (pmMaxSol k ε s 1) ^ k)
      (Set.Ico 0 (pmMaxTime k ε)) s := by
  simpa [pmODEField_one] using
    (isMaximalODESystemSol_iff.mp (pmMaxSol_maximal hε0 hε_le)).2.2.2.1 s hs 1

private lemma mono_of_hasDerivAt_nonneg {f : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hfc : ContinuousOn f (Set.Icc c d))
    (hfd : ∀ w ∈ Set.Ioo c d, ∃ d', HasDerivAt f d' w ∧ 0 ≤ d') : f c ≤ f d :=
  monotoneOn_of_deriv_nonneg (convex_Icc c d) hfc
    (fun w hw ↦ (hfd w (interior_Icc (α := ℝ) ▸
      hw)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun w hw ↦ let ⟨_, hd', hn⟩ := hfd w (interior_Icc (α := ℝ) ▸ hw); hd'.deriv.symm ▸ hn)
    ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩ hcd

/-- **Invariant of ODE `(8)`**: on `[0, pmMaxTime k ε)`, `0 ≤ r s ≤ x s < 1 - ε / 3`. -/
theorem pmMaxSol_invariant (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    {s : ℝ} (hs : s ∈ Set.Ico 0 (pmMaxTime k ε)) :
    0 ≤ pmMaxSol k ε s 1 ∧ pmMaxSol k ε s 1 ≤ pmMaxSol k ε s 0 ∧
      pmMaxSol k ε s 0 < 1 - ε / 3 := by
  let x : ℝ → ℝ := fun u ↦ pmMaxSol k ε u 0; let r : ℝ → ℝ := fun u ↦ pmMaxSol k ε u 1
  have hx_lt : ∀ u ∈ Set.Ico 0 (pmMaxTime k ε), x u < 1 - ε / 3 :=
    fun u hu ↦ (pmODEDomain_iff ε _).mp (pmMaxSol_mem_domain hε0 hε_le hu) |>.2.2.2.1
  suffices h : 0 ≤ r s ∧ r s ≤ x s from ⟨h.1, h.2, hx_lt s hs⟩
  have hIcc : Set.Icc (0 : ℝ) s ⊆ Set.Ico 0 (pmMaxTime k ε) := Set.Icc_subset_Ico_right hs.2
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hconst (j : Fin 2) : pmMaxSol 0 ε s j = 0 := by
      simpa [pmMaxSol_zero (k := 0) hε0 hε_le j] using
        norm_image_sub_le_of_norm_deriv_right_le_segment
          ((pmMaxSol_continuousOn hε0 hε_le j).mono hIcc) (fun w hw ↦ by
            have h := (isMaximalODESystemSol_iff.mp (pmMaxSol_maximal hε0 hε_le)).2.2.2.1 w
              (hIcc ⟨hw.1, hw.2.le⟩) j
            have h0 : pmODEField 0 j (w, pmMaxSol 0 ε w) = 0 := by fin_cases j <;> simp; ring
            exact ((h0 ▸ h).mono (Set.Ico_subset_Ico_left hw.1)).mono_of_mem_nhdsWithin
              (inter_mem_nhdsWithin (Set.Ici w) (Iio_mem_nhds (hw.2.trans hs.2))))
          (C := 0) (fun _ _ ↦ by simp) s ⟨hs.1, le_rfl⟩
    simp [x, r, hconst 0, hconst 1]
  · let T : Set ℝ := {u ∈ Set.Icc (0 : ℝ) s | ∀ w ∈ Set.Icc 0 u, 0 ≤ r w ∧ r w ≤ x w}
    have hT0 : 0 ∈ T := ⟨⟨le_rfl, hs.1⟩, fun w hw ↦ by
      obtain rfl : w = 0 := le_antisymm hw.2 hw.1; simp [x, r, pmMaxSol_zero hε0 hε_le]⟩
    have hTbdd : BddAbove T := ⟨s, fun _ hu ↦ hu.1.2⟩; let a := sSup T
    have ha_0 : 0 ≤ a := le_csSup hTbdd hT0; have ha_s : a ≤ s := csSup_le ⟨0, hT0⟩ fun _ h ↦ h.1.2
    have hx_c := (pmMaxSol_continuousOn hε0 hε_le 0).mono hIcc
    have hr_c := (pmMaxSol_continuousOn hε0 hε_le 1).mono hIcc
    have ha_hold : ∀ w ∈ Set.Icc (0 : ℝ) a, 0 ≤ r w ∧ r w ≤ x w := fun w hw ↦ by
      rcases hw.2.eq_or_lt with rfl | hwa
      · rcases ha_0.eq_or_lt with h0 | ha_pos; · rw [← h0]; simp [x, r, pmMaxSol_zero hε0 hε_le]
        · have hle_lt : 𝓝[<] a ≤ 𝓝[Set.Icc (0 : ℝ) s] a := nhdsWithin_le_iff.mpr
            (Filter.mem_of_superset (Ioo_mem_nhdsLT ha_pos) fun _ hu ↦
              ⟨hu.1.le, hu.2.le.trans ha_s⟩)
          have hev : ∀ᶠ u in 𝓝[<] a, 0 ≤ r u ∧ r u ≤ x u := Filter.mem_of_superset
            (Ioo_mem_nhdsLT ha_pos) fun u hu ↦ by
              obtain ⟨v, hvT, huv⟩ := exists_lt_of_lt_csSup ⟨0, hT0⟩ hu.2
              exact hvT.2 u ⟨hu.1.le, huv.le⟩
          exact ⟨ge_of_tendsto ((hr_c a ⟨ha_0, ha_s⟩).tendsto.mono_left hle_lt)
            (hev.mono fun _ h ↦ h.1), le_of_tendsto_of_tendsto
            ((hr_c a ⟨ha_0, ha_s⟩).tendsto.mono_left hle_lt)
            ((hx_c a ⟨ha_0, ha_s⟩).tendsto.mono_left hle_lt) (hev.mono fun _ h ↦ h.2)⟩
      · obtain ⟨v, hvT, hwv⟩ := exists_lt_of_lt_csSup ⟨0, hT0⟩ hwa; exact hvT.2 w ⟨hw.1, hwv.le⟩
    by_contra hnot; have has : a < s := ha_s.lt_of_ne fun h ↦ hnot (ha_hold s ⟨hs.1, h.symm.le⟩)
    obtain ⟨hra_nn, hra_le⟩ := ha_hold a ⟨ha_0, le_rfl⟩
    have ha_ico : a ∈ Set.Ico 0 (pmMaxTime k ε) := ⟨ha_0, has.trans hs.2⟩
    have hxa_lt1 : x a < 1 := (hx_lt a ha_ico).trans (by linarith)
    have hle_gt : 𝓝[>] a ≤ 𝓝[Set.Icc (0 : ℝ) s] a := nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioc_mem_nhdsGT has) fun _ hu ↦ ⟨ha_0.trans hu.1.le, hu.2⟩)
    have hev_rx : ∀ᶠ u in 𝓝[>] a, r u ≤ x u := by
      rcases hra_le.eq_or_lt with heq | hlt
      · have hda : HasDerivWithinAt (fun u ↦ x u - r u) (2 + 2 * r a / (1 - x a) + (x a) ^ k +
            (r a) ^ k) (Set.Ico 0 (pmMaxTime k ε)) a := by
          convert (pmMaxSol_deriv_zero hε0 hε_le ha_ico).sub (pmMaxSol_deriv_one hε0 hε_le ha_ico)
            using 1; dsimp only [x, r] at heq ⊢; rw [heq, sub_self, zero_pow hk.ne']; ring
        have hpos : 0 < 2 + 2 * r a / (1 - x a) + (x a) ^ k + (r a) ^ k := by
          have : 0 ≤ 2 * r a / (1 - x a) := div_nonneg (by positivity) (by linarith)
          linarith [pow_nonneg (hra_nn.trans hra_le) k, pow_nonneg hra_nn k]
        filter_upwards [(hasDerivWithinAt_iff_tendsto_slope.mp hda).mono_left (nhdsWithin_le_iff.mpr
          (Filter.mem_of_superset (Ioc_mem_nhdsGT has) fun _ hu ↦ ⟨⟨ha_0.trans hu.1.le,
            hu.2.trans_lt hs.2⟩, hu.1.ne'⟩)) |>.eventually (lt_mem_nhds hpos),
          self_mem_nhdsWithin] with u hu hau
        rw [slope_def_field, show x a - r a = 0 by linarith, sub_zero,
          div_pos_iff_of_pos_right (sub_pos.mpr (Set.mem_Ioi.mp hau))] at hu; linarith
      · filter_upwards [((hx_c.sub hr_c) a ⟨ha_0, ha_s⟩).tendsto.mono_left hle_gt |>.eventually
          (lt_mem_nhds (sub_pos.mpr hlt))] with u hu; change 0 < x u - r u at hu; linarith
    obtain ⟨δ, _, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hev_rx.and ((((hx_c.sub hr_c) a
      ⟨ha_0, ha_s⟩).tendsto.mono_left hle_gt |>.eventually (gt_mem_nhds (show x a - r a < 1 by
        linarith))).and (((hx_c a ⟨ha_0, ha_s⟩).tendsto.mono_left hle_gt |>.eventually
      (gt_mem_nhds hxa_lt1)).and (Ioc_mem_nhdsGT has))))
    let b : ℝ := min s (a + δ / 2)
    have hb_gt : a < b := lt_min has (by linarith); have hb_le : b ≤ s := min_le_left _ _
    have hb_prop : ∀ u ∈ Set.Icc a b, r u ≤ x u ∧ x u - r u < 1 ∧ x u < 1 := fun u hu ↦ by
      rcases hu.1.eq_or_lt with rfl | hau; · exact ⟨hra_le, by linarith, hxa_lt1⟩
      · have h := hδ_sub ⟨Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hau)]
          linarith [hu.2, min_le_right s (a + δ / 2)]),
          hau⟩; exact ⟨h.1, h.2.1, h.2.2.1⟩
    have hda : ∀ w ∈ Set.Ioo a b, ∀ j, HasDerivAt (fun v ↦ pmMaxSol k ε v j)
        (pmODEField k j (w, pmMaxSol k ε w)) w := fun w hw j ↦
      pmMaxSol_hasDerivAt hε0 hε_le ⟨ha_0.trans_lt hw.1, (hw.2.trans_le hb_le).trans hs.2⟩ j
    have hx_nn : ∀ u ∈ Set.Icc a b, 0 ≤ x u := fun u hu ↦ (hra_nn.trans hra_le).trans
      (mono_of_hasDerivAt_nonneg hu.1 (hx_c.mono (Set.Icc_subset_Icc ha_0 (hu.2.trans hb_le)))
        fun w hw ↦ ⟨_, hda w ⟨hw.1, hw.2.trans_le hu.2⟩ 0, by
          have hp := hb_prop w ⟨hw.1.le, (hw.2.trans_le hu.2).le⟩
          have : (x w - r w) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp.1) hp.2.1.le
          rw [pmODEField_zero]; dsimp only [x, r] at *; linarith⟩)
    have hr_nn : ∀ u ∈ Set.Icc a b, 0 ≤ r u := fun u hu ↦ by
      by_contra! hru; let A₀ : Set ℝ := Set.Icc a u ∩ r ⁻¹' Set.Ici 0
      have hA₀a : a ∈ A₀ := ⟨⟨le_rfl, hu.1⟩, hra_nn⟩
      have hA₀b : BddAbove A₀ := ⟨u, fun _ h ↦ h.1.2⟩
      let a₀ := sSup A₀; have ha₀_ge : a ≤ a₀ := le_csSup hA₀b hA₀a
      have ha₀_le : a₀ ≤ u := csSup_le ⟨a, hA₀a⟩ fun _ h ↦ h.1.2
      have ha₀_nn : 0 ≤ r a₀ := ((hr_c.mono (Set.Icc_subset_Icc ha_0
        (hu.2.trans hb_le))).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici |>.csSup_mem
        ⟨a, hA₀a⟩ hA₀b).2
      have hneg : ∀ w ∈ Set.Ioo a₀ u, r w < 0 := fun w hw ↦ by
        by_contra! h
        exact absurd (le_csSup hA₀b ⟨⟨ha₀_ge.trans hw.1.le, hw.2.le⟩, h⟩) (not_le_of_gt hw.1)
      have hle := mono_of_hasDerivAt_nonneg (ha₀_le.lt_of_ne fun h ↦ by linarith [h ▸ ha₀_nn]).le
        (hr_c.mono (Set.Icc_subset_Icc (ha_0.trans ha₀_ge) (hu.2.trans hb_le)))
        fun w hw ↦ ⟨_, hda w ⟨ha₀_ge.trans_lt hw.1, hw.2.trans_le hu.2⟩ 1, by
          have hw_ab : w ∈ Set.Icc a b := ⟨ha₀_ge.trans hw.1.le, hw.2.le.trans hu.2⟩
          have hrw := hneg w hw; have hp := hb_prop w hw_ab
          have hpow1 : (x w - r w) ^ k ≤ 1 := pow_le_one₀ (by linarith) hp.2.1.le
          have ht1 : 0 ≤ -2 * (1 - (x w - r w) ^ k) * r w / (1 - x w) :=
            div_nonneg (by nlinarith) (by linarith)
          have hpx : (x w) ^ k ≤ (x w - r w) ^ k := pow_le_pow_left₀ (hx_nn w hw_ab) (by linarith) k
          have hpr : (r w) ^ k ≤ (x w - r w) ^ k := (le_abs_self _).trans ((by rw [abs_pow,
            abs_of_neg hrw] : |(r w) ^ k| = (-r w) ^ k) ▸ pow_le_pow_left₀ (by linarith)
            (by linarith only [hx_nn w hw_ab]) k)
          rw [pmODEField_one]; dsimp only [x, r] at *; linarith⟩
      linarith
    exact absurd (le_csSup hTbdd ⟨⟨ha_0.trans hb_gt.le, hb_le⟩, fun w hw ↦ by
      rcases le_or_gt w a with hwa | haw
      exacts [ha_hold w ⟨hw.1, hwa⟩, ⟨hr_nn w ⟨haw.le, hw.2⟩, (hb_prop w ⟨haw.le, hw.2⟩).1⟩]⟩)
      (not_le_of_gt hb_gt)

/-! ### Section 5: Analytic Exit Time Bound, ODE Threshold `u_k`, and Theorem 4.1 -/

private lemma one_add_nat_mul_le_pow (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    1 + (k : ℝ) * c ≤ (1 + c) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    push_cast
    calc 1 + ((m : ℝ) + 1) * c = (1 + (m : ℝ) * c) + c := by ring
      _ ≤ (1 + c) ^ m + c := by linarith
      _ ≤ (1 + c) ^ m + (1 + c) ^ m * c := by
          linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith : 1 ≤ 1 + c) (n := m)) hc]
      _ = (1 + c) ^ (m + 1) := by rw [pow_succ]; ring

private lemma one_sub_nat_mul_le_pow (k : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    1 - (k : ℝ) * c ≤ (1 - c) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    push_cast
    have hpow : (1 - c) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    calc 1 - ((m : ℝ) + 1) * c = (1 - (m : ℝ) * c) - c := by ring
      _ ≤ (1 - c) ^ m - c := by linarith
      _ ≤ (1 - c) ^ m - (1 - c) ^ m * c := by
          linarith [mul_le_of_le_one_left hc0 hpow]
      _ = (1 - c) ^ (m + 1) := by rw [pow_succ]; ring

private lemma pow_le_self_of_pos {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ k ≤ r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  calc r ^ (m + 1) = r ^ m * r := pow_succ r m
    _ ≤ 1 * r := mul_le_mul_of_nonneg_right (pow_le_one₀ hr0 hr1) hr0
    _ = r := one_mul r

private lemma pm_bernoulli_bounds {k : ℕ} (hk : 1 ≤ k) {x r : ℝ}
    (hr0 : 0 ≤ r) (hrx : r ≤ x) (hx1 : x < 1) :
    let u := 1 - x
    let s := Real.sqrt ((k : ℝ) * u)
    let a := (k : ℝ) * r
    (s ^ 2 + a) / (1 + s ^ 2 + a) ≤ 1 - (x - r) ^ k ∧
      -2 * a ≤ -x ^ k + 2 * (x - r) ^ k - r ^ k ∧
      1 - s ^ 2 - 3 * a ≤ -x ^ k + 2 * (x - r) ^ k - r ^ k := by
  dsimp only
  set u := 1 - x
  set s := Real.sqrt ((k : ℝ) * u)
  set a := (k : ℝ) * r
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hs2 : s ^ 2 = (k : ℝ) * u := Real.sq_sqrt (by positivity)
  have hc0 : 0 ≤ u + r := by positivity
  have hc1 : u + r ≤ 1 := by dsimp [u]; linarith
  have hxr_eq : x - r = 1 - (u + r) := by dsimp [u]; ring
  have hkc : (k : ℝ) * (u + r) = s ^ 2 + a := by rw [hs2]; dsimp [a]; ring
  have hbern1 : (x - r) ^ k * (1 + s ^ 2 + a) ≤ 1 := by
    rw [hxr_eq, show 1 + s ^ 2 + a = 1 + (k : ℝ) * (u + r) by linarith]
    calc (1 - (u + r)) ^ k * (1 + (k : ℝ) * (u + r))
        ≤ (1 - (u + r)) ^ k * (1 + (u + r)) ^ k :=
          mul_le_mul_of_nonneg_left (one_add_nat_mul_le_pow k hc0)
            (pow_nonneg (by linarith) k)
      _ = (1 - (u + r) ^ 2) ^ k := by rw [← mul_pow]; ring_nf
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  have hz : (s ^ 2 + a) / (1 + s ^ 2 + a) ≤ 1 - (x - r) ^ k := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hdiff : x ^ k - (x - r) ^ k ≤ a := by
    have h := pm_abs_pow_sub_pow_le k 1 x (x - r) zero_le_one
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have habs : |x - (x - r)| = r := by rw [show x - (x - r) = r by ring, abs_of_nonneg hr0]
    rw [one_pow, mul_one, habs] at h
    exact (le_abs_self _).trans h
  have hrk : r ^ k ≤ a := (pow_le_self_of_pos hk hr0 (by linarith)).trans
    (by dsimp [a]; exact le_mul_of_one_le_left hr0 (Nat.one_le_cast.mpr hk))
  have hxr_nn : 0 ≤ (x - r) ^ k := pow_nonneg (sub_nonneg.mpr hrx) k
  have hxr_low : 1 - s ^ 2 - a ≤ (x - r) ^ k := by
    rw [hxr_eq, show 1 - s ^ 2 - a = 1 - (k : ℝ) * (u + r) by linarith]
    exact one_sub_nat_mul_le_pow k hc0 hc1
  exact ⟨hz, by linarith, by linarith⟩

private lemma pm_lyapunov_algebraic {s a Q : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hQ1 : -2 * a ≤ Q) (hQ2 : 1 - s ^ 2 - 3 * a ≤ Q) :
    let z := (s ^ 2 + a) / (1 + s ^ 2 + a)
    9 / 10 ≤ z + (21 / 20) * z / s + (2 / 5) * Q * s ^ 2 / (s ^ 2 + 2 * a) ^ 2 := by
  dsimp only
  set z := (s ^ 2 + a) / (1 + s ^ 2 + a)
  have hden1 : 0 < 1 + s ^ 2 + a := by positivity
  have hden2 : 0 < s ^ 2 + 2 * a := by positivity
  rcases le_or_gt 1 s with hs1 | hs1
  · have hz_ge : s ^ 2 / (1 + s ^ 2) ≤ z := by
      dsimp [z]; rw [div_le_div_iff₀ (by positivity) hden1]; nlinarith
    have h1 : 1 ≤ z + (21 / 20) * z / s := by
      have hfac : z + (21 / 20) * z / s = z * ((20 * s + 21) / (20 * s)) := by
        field_simp [hs.ne']
      rw [hfac]
      calc (1 : ℝ) ≤ (s ^ 2 / (1 + s ^ 2)) * ((20 * s + 21) / (20 * s)) := by
            rw [div_mul_div_comm, one_le_div (by positivity)]; nlinarith
        _ ≤ z * ((20 * s + 21) / (20 * s)) :=
            mul_le_mul_of_nonneg_right hz_ge (by positivity)
    have h2 : -(1 / 10 : ℝ) ≤ (2 / 5) * Q * s ^ 2 / (s ^ 2 + 2 * a) ^ 2 := by
      calc -(1 / 10 : ℝ) ≤ (2 / 5) * (-2 * a) * s ^ 2 / (s ^ 2 + 2 * a) ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hden2)]
            nlinarith [sq_nonneg (s ^ 2 - 2 * a)]
        _ ≤ (2 / 5) * Q * s ^ 2 / (s ^ 2 + 2 * a) ^ 2 := by
            gcongr
    linarith
  · have hstep : z + (21 / 20) * z / s +
        (2 / 5) * (1 - s ^ 2 - 3 * a) * s ^ 2 / (s ^ 2 + 2 * a) ^ 2 ≤
        z + (21 / 20) * z / s + (2 / 5) * Q * s ^ 2 / (s ^ 2 + 2 * a) ^ 2 := by gcongr
    refine le_trans ?_ hstep
    let t : ℝ := a / s
    have ht : 0 ≤ t := div_nonneg ha hs.le
    have ha_eq : a = t * s := (div_mul_cancel₀ a hs.ne').symm
    have hus : 0 ≤ 1 - s := by linarith
    dsimp [z]
    have hclear : 9 / 10 ≤ (s ^ 2 + a) / (1 + s ^ 2 + a) +
        21 / 20 * ((s ^ 2 + a) / (1 + s ^ 2 + a)) / s +
        2 / 5 * (1 - s ^ 2 - 3 * a) * s ^ 2 / (s ^ 2 + 2 * a) ^ 2 ↔
        0 ≤ (s ^ 2 + a) * (20 * s + 21) * (s ^ 2 + 2 * a) ^ 2 +
          8 * (1 - s ^ 2 - 3 * a) * s ^ 3 * (1 + s ^ 2 + a) -
          18 * s * (1 + s ^ 2 + a) * (s ^ 2 + 2 * a) ^ 2 := by
      have hd : 0 < 20 * s * (1 + s ^ 2 + a) * (s ^ 2 + 2 * a) ^ 2 := by positivity
      constructor <;> intro h
      · have hm := mul_le_mul_of_nonneg_right h hd.le
        field_simp [hs.ne', hden1.ne', hden2.ne'] at hm; linarith
      · rw [ ← sub_nonneg]
        have hq : (s ^ 2 + a) / (1 + s ^ 2 + a) +
            21 / 20 * ((s ^ 2 + a) / (1 + s ^ 2 + a)) / s +
            2 / 5 * (1 - s ^ 2 - 3 * a) * s ^ 2 / (s ^ 2 + 2 * a) ^ 2 - 9 / 10 =
            ((s ^ 2 + a) * (20 * s + 21) * (s ^ 2 + 2 * a) ^ 2 +
              8 * (1 - s ^ 2 - 3 * a) * s ^ 3 * (1 + s ^ 2 + a) -
              18 * s * (1 + s ^ 2 + a) * (s ^ 2 + 2 * a) ^ 2) /
              (20 * s * (1 + s ^ 2 + a) * (s ^ 2 + 2 * a) ^ 2) := by
          field_simp [hs.ne', hden1.ne', hden2.ne']; ring
        rw [hq]; exact div_nonneg h hd.le
    rw [hclear, ha_eq]
    let c0 := 84 * t * (t - 3 / 5) ^ 2 + 144 / 5 * (t - 21 / 40) ^ 2 + 31 / 500
    let c1 := 428 * t * (t - 3 / 7) ^ 2 + 1224 / 7 * (t - 2041 / 4284) ^ 2 + 32639 / 104958
    let c2 := 872 * t * (t - 1 / 3) ^ 2 + 1576 / 3 * (t - 3095 / 9456) ^ 2 + 973871 / 170208
    let c3 := 888 * t * (t - 1 / 2) ^ 2 + 1152 * (t - 457 / 2304) ^ 2 + 7727 / 4608
    let c4 := 452 * t ^ 3 + 288 * (t - 9 / 64) ^ 2 + 2087 / 128
    let c5 := 92 * t ^ 3 + 88 * (t - 5 / 176) ^ 2 + 1735 / 352
    have hc0 : 0 ≤ c0 := by dsimp [c0]; positivity
    have hc1 : 0 ≤ c1 := by dsimp [c1]; positivity
    have hc2 : 0 ≤ c2 := by dsimp [c2]; positivity
    have hc3 : 0 ≤ c3 := by dsimp [c3]; positivity
    have hc4 : 0 ≤ c4 := by dsimp [c4]; positivity
    have hc5 : 0 ≤ c5 := by dsimp [c5]; positivity
    rw [show (s ^ 2 + t * s) * (20 * s + 21) * (s ^ 2 + 2 * (t * s)) ^ 2 +
        8 * (1 - s ^ 2 - 3 * (t * s)) * s ^ 3 * (1 + s ^ 2 + t * s) -
        18 * s * (1 + s ^ 2 + t * s) * (s ^ 2 + 2 * (t * s)) ^ 2 =
        s ^ 3 * ((1 - s) ^ 5 * c0 + s * (1 - s) ^ 4 * c1 + s ^ 2 * (1 - s) ^ 3 * c2 +
          s ^ 3 * (1 - s) ^ 2 * c3 + s ^ 4 * (1 - s) * c4 + s ^ 5 * c5) by
      dsimp [c0, c1, c2, c3, c4, c5]; ring]
    positivity

/-- **Analytic Exit-Time Upper Bound for ODE `(8)`**: for every `k ≥ 1` and `0 < ε ≤ 1 / 8`,
`pmMaxTime k ε ≤ 35 / 18`. -/
theorem pmMaxTime_le {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) :
    pmMaxTime k ε ≤ 35 / 18 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqrt_k_ge : 1 ≤ Real.sqrt k := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hk)
  let x : ℝ → ℝ := fun w ↦ pmMaxSol k ε w 0
  let r : ℝ → ℝ := fun w ↦ pmMaxSol k ε w 1
  let u : ℝ → ℝ := fun w ↦ 1 - x w
  let den : ℝ → ℝ := fun w ↦ u w + 2 * r w
  let V : ℝ → ℝ := fun w ↦
    (1 / 2) * u w + (21 / (20 * Real.sqrt k)) * Real.sqrt (u w) -
      (2 / (5 * (k : ℝ))) * (r w / den w)
  have hbound : ∀ τ ∈ Set.Ioo 0 (pmMaxTime k ε), τ ≤ 35 / 18 := fun τ hτ ↦ by
    have hIcc : Set.Icc 0 τ ⊆ Set.Ico 0 (pmMaxTime k ε) := Set.Icc_subset_Ico_right hτ.2
    have hx_c := (pmMaxSol_continuousOn hε0 hε_le 0).mono hIcc
    have hr_c := (pmMaxSol_continuousOn hε0 hε_le 1).mono hIcc
    have hu_c : ContinuousOn u (Set.Icc 0 τ) := continuousOn_const.sub hx_c
    have hden_ne : ∀ w ∈ Set.Icc 0 τ, den w ≠ 0 := fun w hw ↦ by
      obtain ⟨hr0, _, hx1⟩ := pmMaxSol_invariant k hε0 hε_le (hIcc hw)
      dsimp [den, u]; linarith
    have hV_c : ContinuousOn V (Set.Icc 0 τ) :=
      ((hu_c.const_mul _).add ((Real.continuous_sqrt.comp_continuousOn hu_c).const_mul _)).sub
        ((hr_c.div (hu_c.add (hr_c.const_mul 2)) hden_ne).const_mul _)
    have hmono := mono_of_hasDerivAt_nonneg (f := fun w ↦ -V w - (9 / 10) * w) hτ.1.le
      (hV_c.neg.sub ((continuousOn_id' _).const_mul _)) fun w hw ↦ by
        have hw_ioo : w ∈ Set.Ioo 0 (pmMaxTime k ε) := ⟨hw.1, hw.2.trans hτ.2⟩
        obtain ⟨hr0, hrx, hxlt⟩ := pmMaxSol_invariant k hε0 hε_le ⟨hw.1.le, hw_ioo.2⟩
        have hx1 : x w < 1 := hxlt.trans (by linarith)
        have hu_pos : 0 < u w := by dsimp [u]; linarith
        have hden_pos : 0 < den w := by dsimp [den]; linarith
        let Z := (x w - r w) ^ k
        let dx := 2 * (1 - Z)
        let Q := -(x w) ^ k + 2 * Z - (r w) ^ k
        let dr := -dx * r w / u w + Q
        have hxd : HasDerivAt x dx w := by
          simpa [x, dx, Z, pmODEField_zero] using pmMaxSol_hasDerivAt hε0 hε_le hw_ioo 0
        have hrd : HasDerivAt r dr w := by
          convert pmMaxSol_hasDerivAt hε0 hε_le hw_ioo 1 using 1
          simp only [pmODEField_one, dr, dx, Z, Q, x, r, u]; ring
        have hud : HasDerivAt u (-dx) w :=
          ((hasDerivAt_const w (1 : ℝ)).sub hxd).congr_deriv (by ring)
        have husqrt : HasDerivAt (fun v ↦ Real.sqrt (u v)) (-dx / (2 * Real.sqrt (u w))) w :=
          hud.sqrt hu_pos.ne'
        have hquot : HasDerivAt (fun v ↦ r v / den v) (Q * u w / (den w) ^ 2) w := by
          convert hrd.div (hud.add (hrd.const_mul 2)) hden_pos.ne' using 1
          dsimp [den, dr]; field_simp [hu_pos.ne']; ring
        have hVd : HasDerivAt V ((1 / 2) * (-dx) +
            (21 / (20 * Real.sqrt k)) * (-dx / (2 * Real.sqrt (u w))) -
            (2 / (5 * (k : ℝ))) * (Q * u w / (den w) ^ 2)) w :=
          ((hud.const_mul (1 / 2)).add (husqrt.const_mul _)).sub (hquot.const_mul _)
        refine ⟨_, hVd.neg.sub ((hasDerivAt_id w).const_mul (9 / 10)), ?_⟩
        let s := Real.sqrt ((k : ℝ) * u w)
        let a := (k : ℝ) * r w
        have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
        have hs_eq : Real.sqrt k * Real.sqrt (u w) = s :=
          (Real.sqrt_mul (Nat.cast_nonneg k) (u w)).symm
        have hs2 : s ^ 2 = (k : ℝ) * u w := Real.sq_sqrt (by positivity)
        obtain ⟨hz_le, hQ1, hQ2⟩ := pm_bernoulli_bounds hk hr0 hrx hx1
        have halg := pm_lyapunov_algebraic hs_pos (by positivity : 0 ≤ a) hQ1 hQ2
        have hrew : -((1 / 2) * (-dx) +
            (21 / (20 * Real.sqrt k)) * (-dx / (2 * Real.sqrt (u w))) -
            (2 / (5 * (k : ℝ))) * (Q * u w / (den w) ^ 2)) =
            (1 - Z) + (21 / 20) * (1 - Z) / s +
              (2 / 5) * Q * s ^ 2 / (s ^ 2 + 2 * a) ^ 2 := by
          have hs_den : s ^ 2 + 2 * a = (k : ℝ) * den w := by rw [hs2]; dsimp [a, den]; ring
          have hu_ne : Real.sqrt (u w) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
          have hk_s_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
          rw [hs_den, hs2, ← hs_eq]; dsimp [dx]
          field_simp [hk_pos.ne', hden_pos.ne', hu_ne, hk_s_ne]; ring
        rw [hrew]
        have hmono_z : (s ^ 2 + a) / (1 + s ^ 2 + a) +
            (21 / 20) * ((s ^ 2 + a) / (1 + s ^ 2 + a)) / s ≤
            (1 - Z) + (21 / 20) * (1 - Z) / s :=
          add_le_add hz_le (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hz_le (by norm_num)) hs_pos.le)
        linarith
    have hV0 : V 0 ≤ 31 / 20 := by
      have hx0 : x 0 = 0 := pmMaxSol_zero hε0 hε_le 0
      have hr0 : r 0 = 0 := pmMaxSol_zero hε0 hε_le 1
      have hdiv : 21 / (20 * Real.sqrt k) ≤ 21 / 20 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      dsimp [V, u, den]; rw [hx0, hr0]; simp only [sub_zero, Real.sqrt_one, mul_one, zero_div]
      linarith
    have hVτ : -(1 / 5 : ℝ) ≤ V τ := by
      obtain ⟨hr0, _, hxlt⟩ := pmMaxSol_invariant k hε0 hε_le ⟨hτ.1.le, hτ.2⟩
      have hu_pos : 0 < u τ := by dsimp [u]; linarith
      have hden_pos : 0 < den τ := by dsimp [den]; linarith
      have hq_le : r τ / den τ ≤ 1 / 2 := by
        rw [div_le_iff₀ hden_pos]; dsimp [den]; linarith
      have hcoef : (2 / (5 * (k : ℝ))) * (r τ / den τ) ≤ 1 / 5 := by
        have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
        have h25 : 2 / (5 * (k : ℝ)) ≤ 2 / 5 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        nlinarith [div_nonneg hr0 hden_pos.le]
      have h1 : 0 ≤ (1 / 2) * u τ + (21 / (20 * Real.sqrt k)) * Real.sqrt (u τ) := by positivity
      dsimp [V]; linarith
    linarith
  by_contra! hgt
  have hpos := pmMaxSol_pos (k := k) hε0 hε_le
  let τ := (35 / 18 + min 2 (pmMaxTime k ε)) / 2
  have hmin : 35 / 18 < min 2 (pmMaxTime k ε) := lt_min (by norm_num) hgt
  exact absurd (hbound τ ⟨by dsimp [τ]; linarith,
    by dsimp [τ]; linarith [min_le_right (2 : ℝ) (pmMaxTime k ε)]⟩) (by dsimp [τ]; linarith)

/-- Strictly under the `s = 2` boundary: `pmMaxTime k ε < 2` for `k ≥ 1` and `0 < ε ≤ 1 / 8`. -/
theorem pmMaxTime_lt_two {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) :
    pmMaxTime k ε < 2 :=
  (pmMaxTime_le hk hε0 hε_le).trans_lt (by norm_num)

private lemma pmMaxSol_zero_mono {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) :
    MonotoneOn (fun s ↦ pmMaxSol k ε s 0) (Set.Ico 0 (pmMaxTime k ε)) := fun a ha b hb hab ↦ by
  have hIcc : Set.Icc a b ⊆ Set.Ico 0 (pmMaxTime k ε) :=
    fun w hw ↦ ⟨ha.1.trans hw.1, hw.2.trans_lt hb.2⟩
  exact mono_of_hasDerivAt_nonneg hab ((pmMaxSol_continuousOn hε0 hε_le 0).mono hIcc) fun w hw ↦ by
    have hw_ioo : w ∈ Set.Ioo 0 (pmMaxTime k ε) := ⟨ha.1.trans_lt hw.1, hw.2.trans hb.2⟩
    obtain ⟨_, hrx, hxlt⟩ := pmMaxSol_invariant k hε0 hε_le ⟨hw_ioo.1.le, hw_ioo.2⟩
    refine ⟨_, pmMaxSol_hasDerivAt hε0 hε_le hw_ioo 0, ?_⟩
    rw [pmODEField_zero]
    have hpow : (pmMaxSol k ε w 0 - pmMaxSol k ε w 1) ^ k ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hrx) (by linarith)
    linarith

theorem pmMaxSol_zero_lipschitz {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < pmMaxTime k ε) :
    pmMaxSol k ε b 0 - pmMaxSol k ε a 0 ≤ 2 * (b - a) := by
  have hIcc : Set.Icc a b ⊆ Set.Ico 0 (pmMaxTime k ε) :=
    fun w hw ↦ ⟨ha.trans hw.1, hw.2.trans_lt hb⟩
  have hm := mono_of_hasDerivAt_nonneg (f := fun w ↦ 2 * w - pmMaxSol k ε w 0) hab
    (((continuousOn_id' _).const_mul 2).sub ((pmMaxSol_continuousOn hε0 hε_le 0).mono hIcc))
    fun w hw ↦ by
      have hw_ioo : w ∈ Set.Ioo 0 (pmMaxTime k ε) := ⟨ha.trans_lt hw.1, hw.2.trans hb⟩
      obtain ⟨_, hrx, _⟩ := pmMaxSol_invariant k hε0 hε_le ⟨hw_ioo.1.le, hw_ioo.2⟩
      refine ⟨_, ((hasDerivAt_id w).const_mul 2).sub (pmMaxSol_hasDerivAt hε0 hε_le hw_ioo 0), ?_⟩
      rw [pmODEField_zero]
      linarith [pow_nonneg (sub_nonneg.mpr hrx) k]
  linarith

/-- Existence of a hitting time `σ₀ ∈ [0, pmMaxTime k ε)` where `x(σ₀) = 1 - ε / 2` and `(s, y s)`
maintains `ℓ^∞`-distance at least `ε / 6` from `frontier (pmODEDomain ε)` on `[0, σ₀)`. -/
theorem exists_pmHitTime {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) :
    ∃ σ₀ ∈ Set.Ico (0 : ℝ) (pmMaxTime k ε),
      pmMaxSol k ε σ₀ 0 = 1 - ε / 2 ∧
      (∀ s ∈ Set.Ico 0 σ₀,
        ε / 6 ≤ Metric.infDist (s, pmMaxSol k ε s) (frontier (pmODEDomain ε))) := by
  have hmax_le := pmMaxTime_le hk hε0 hε_le
  have hex_gt : ∃ s₁ ∈ Set.Ico (0 : ℝ) (pmMaxTime k ε), 1 - ε / 2 < pmMaxSol k ε s₁ 0 := by
    by_contra! hall
    have hdist_ge : ∀ s ∈ Set.Ico (0 : ℝ) (pmMaxTime k ε),
        ε / 6 ≤ Metric.infDist (s, pmMaxSol k ε s) (pmODEDomain ε)ᶜ := fun s hs ↦ by
      have hmem := pmMaxSol_mem_domain (k := k) hε0 hε_le hs
      obtain ⟨hr0, hrx, _⟩ := pmMaxSol_invariant k hε0 hε_le hs
      have hxs := hall s hs
      have hs_le : s ≤ 35 / 18 := hs.2.le.trans hmax_le
      rw [infDist_compl_eq_infDist_frontier_of_isBounded (isBounded_pmODEDomain ε) hmem]
      exact le_infDist_frontier_pmODEDomain hmem (by positivity)
        (by dsimp; linarith [hs.1]) (by dsimp; linarith)
        (by dsimp; linarith) (by dsimp; linarith)
        (by dsimp; linarith) (by dsimp; linarith)
    have hev : ∀ᶠ s in 𝓝[<] pmMaxTime k ε,
        ε / 6 ≤ Metric.infDist (s, pmMaxSol k ε s) (pmODEDomain ε)ᶜ :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT (pmMaxSol_pos hε0 hε_le))
        fun s hs ↦ hdist_ge s ⟨hs.1.le, hs.2⟩
    have hle0 : ε / 6 ≤ 0 := ge_of_tendsto (pmMaxSol_tendsto_compl hε0 hε_le) hev
    linarith
  obtain ⟨s₁, hs₁, hgt⟩ := hex_gt
  have hivt : 1 - ε / 2 ∈ (fun s ↦ pmMaxSol k ε s 0) '' Set.Icc 0 s₁ :=
    intermediate_value_Icc hs₁.1
      ((pmMaxSol_continuousOn hε0 hε_le 0).mono (Set.Icc_subset_Ico_right hs₁.2))
      ⟨by rw [pmMaxSol_zero hε0 hε_le 0]; linarith, hgt.le⟩
  obtain ⟨σ₀, hσ₀_mem, hσ₀_eq⟩ := hivt
  have hσ₀_ico : σ₀ ∈ Set.Ico 0 (pmMaxTime k ε) := ⟨hσ₀_mem.1, hσ₀_mem.2.trans_lt hs₁.2⟩
  refine ⟨σ₀, hσ₀_ico, hσ₀_eq, fun s hs ↦ ?_⟩
  have hs_ico : s ∈ Set.Ico 0 (pmMaxTime k ε) := ⟨hs.1, hs.2.trans hσ₀_ico.2⟩
  have hmem := pmMaxSol_mem_domain (k := k) hε0 hε_le hs_ico
  obtain ⟨hr0, hrx, _⟩ := pmMaxSol_invariant k hε0 hε_le hs_ico
  have hxs : pmMaxSol k ε s 0 ≤ 1 - ε / 2 :=
    (pmMaxSol_zero_mono hε0 hε_le hs_ico hσ₀_ico hs.2.le).trans_eq hσ₀_eq
  have hs_le : s ≤ 35 / 18 := hs_ico.2.le.trans hmax_le
  exact le_infDist_frontier_pmODEDomain hmem (by positivity)
    (by dsimp; linarith [hs.1]) (by dsimp; linarith)
    (by dsimp; linarith) (by dsimp; linarith)
    (by dsimp; linarith) (by dsimp; linarith)

/-- Monotonicity of `pmMaxTime k ε` as `ε` decreases: for `0 < ε₁ ≤ ε₂ ≤ 1 / 8`,
`pmMaxTime k ε₂ ≤ pmMaxTime k ε₁`. -/
theorem pmMaxTime_antitone {k : ℕ} (hk : 1 ≤ k) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (h12 : ε₁ ≤ ε₂) (hε₂ : ε₂ ≤ 1 / 8) :
    pmMaxTime k ε₂ ≤ pmMaxTime k ε₁ := by
  have hε₂0 : 0 < ε₂ := hε₁.trans_le h12
  have hε₁_le : ε₁ ≤ 1 / 8 := h12.trans hε₂
  by_contra! hgt
  let σ₀ := (pmMaxTime k ε₁ + pmMaxTime k ε₂) / 2
  have hpos₁ := pmMaxSol_pos (k := k) hε₁ hε₁_le
  have hσ₀_pos : 0 ≤ σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_lt₂ : σ₀ < pmMaxTime k ε₂ := by dsimp [σ₀]; linarith
  have hsol_on : IsODESystemSolOn (pmODEField k) (pmODEDomain ε₁) 0 σ₀ (pmMaxSol k ε₂) := by
    have hsub_cc : Set.Icc 0 σ₀ ⊆ Set.Ico 0 (pmMaxTime k ε₂) := Set.Icc_subset_Ico_right hσ₀_lt₂
    have hsub_co : Set.Ico 0 σ₀ ⊆ Set.Ico 0 (pmMaxTime k ε₂) :=
      Set.Ico_subset_Ico_right hσ₀_lt₂.le
    rw [isODESystemSolOn_iff]
    refine ⟨hσ₀_pos, (isMaximalODESystemSol_iff.mp (pmMaxSol_maximal hε₂0 hε₂)).2.1,
      continuousOn_pi.mpr fun j ↦ (pmMaxSol_continuousOn hε₂0 hε₂ j).mono hsub_cc,
      fun s hs ↦ ?_, fun s hs j ↦ ((isMaximalODESystemSol_iff.mp
        (pmMaxSol_maximal hε₂0 hε₂)).2.2.2.1 s (hsub_co hs) j).mono hsub_co⟩
    obtain ⟨hr0, hrx, hxlt⟩ := pmMaxSol_invariant k hε₂0 hε₂ (hsub_co hs)
    have hs_lt2 : s < 2 :=
      (hsub_co hs).2.trans_le ((pmMaxTime_le hk hε₂0 hε₂).trans (by norm_num))
    exact (pmODEDomain_iff ε₁ _).mpr
      ⟨by linarith [hs.1], hs_lt2, by linarith, by linarith, by linarith, by linarith⟩
  have hle := (pmMaxSol_unique_on hε₁ hε₁_le hsol_on).1
  dsimp [σ₀] at hle; linarith

/-- **Canonical ODE `(8)` Blowup Threshold `u_k`**: supremum of `pmMaxTime k ε` over
`ε ∈ (0, 1 / 8)`. -/
noncomputable def pmThreshold (k : ℕ) : ℝ :=
  sSup (pmMaxTime k '' Set.Ioo (0 : ℝ) (1 / 8))

/-- Every `ε ∈ (0, 1 / 8)` satisfies `pmMaxTime k ε ≤ pmThreshold k` for `k ≥ 1`. -/
theorem pmMaxTime_le_pmThreshold {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 8)) :
    pmMaxTime k ε ≤ pmThreshold k :=
  le_csSup ⟨35 / 18, by rintro _ ⟨ε', hε', rfl⟩; exact pmMaxTime_le hk hε'.1 hε'.2.le⟩
    ⟨ε, hε, rfl⟩

/-- **Theorem 4.1 Lower Bound (`1 / 2 ≤ u_k`)**: for every `k ≥ 1`, `1 / 2 ≤ pmThreshold k`. -/
theorem one_half_le_pmThreshold {k : ℕ} (hk : 1 ≤ k) :
    1 / 2 ≤ pmThreshold k := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε := min (1 / 16 : ℝ) (2 * δ)
  have hε_ioo : ε ∈ Set.Ioo (0 : ℝ) (1 / 8) :=
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  obtain ⟨σ₀, hσ₀_ico, hσ₀_eq, _⟩ := exists_pmHitTime hk hε_ioo.1 hε_ioo.2.le
  have hlip := pmMaxSol_zero_lipschitz (k := k) hε_ioo.1 hε_ioo.2.le le_rfl hσ₀_ico.1 hσ₀_ico.2
  rw [pmMaxSol_zero hε_ioo.1 hε_ioo.2.le 0, hσ₀_eq, sub_zero, sub_zero] at hlip
  have hσ_le : σ₀ ≤ pmThreshold k := hσ₀_ico.2.le.trans (pmMaxTime_le_pmThreshold hk hε_ioo)
  have hε_le_δ : ε ≤ 2 * δ := min_le_right _ _
  linarith

/-- Upper bound `pmThreshold k ≤ 35 / 18 < 2` for every `k ≥ 1`. -/
theorem pmThreshold_lt_two {k : ℕ} (hk : 1 ≤ k) :
    pmThreshold k < 2 := by
  have hne : (pmMaxTime k '' Set.Ioo (0 : ℝ) (1 / 8)).Nonempty :=
    ⟨pmMaxTime k (1 / 16), 1 / 16, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hle : pmThreshold k ≤ 35 / 18 :=
    csSup_le hne (by rintro _ ⟨ε, hε, rfl⟩; exact pmMaxTime_le hk hε.1 hε.2.le)
  exact hle.trans_lt (by norm_num)

end MaximalODESolution

end Papers.arxiv_2302_13330
