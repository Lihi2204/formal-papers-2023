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

public import Papers.arxiv_2306_09743.ForwardUniqueness

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2306_09743.ReturnMap

/-!
# Local Sewed Centres via the Return Difference `χ`

Establishes the exact return-difference characterization of local sewed centres for `C¹_*` forward
sewed focuses (`isLocalSewedCentre_iff_eventually_returnDiff_zero`) and verifies the
intended-domain centre witness `harmonicSewedFocusField`.

## Main declarations

* `isLocalSewedCentre_of_returnDiff_eventually_zero`: vanishing `χ = σ⁺ - σ⁻` near `0`
  yields a local sewed centre at `(0, 0)`.
* `eventually_returnDiff_zero_of_isLocalSewedCentre`: conversely, a local sewed centre
  forces `χ = 0` on a neighborhood of `0` via an infinite-intersection barrier argument.
* `isLocalSewedCentre_iff_eventually_returnDiff_zero`: characterization `IsLocalSewedCentre F ↔
  ∀ᶠ x in 𝓝 0, returnDiff F x = 0` for any `C¹_*` forward sewed focus.
* `harmonicSewedFocus_isLocalSewedCentre`: active witness verifying `σ^±(x) = -x`, `χ = 0`,
  and `IsLocalSewedCentre harmonicSewedFocusField`.

## Source correspondence

* Section 2 (centre case `χ ≡ 0`) and Section 4 case `(b)` of
  `sewedfocusv6.tex` (`arXiv:2306.09743v1`).

## Formalization notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2306_09743

private lemma periodicGlueUpperLower {F : PlanarSwitchedField} {W : Set (ℝ × ℝ)}
    {T₁ T₂ : ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (hγ₁ : IsUpperOrbitArc F 0 T₁ γ₁) (hγ₂ : IsLowerOrbitArc F 0 T₂ γ₂)
    (h12 : γ₁ T₁ = γ₂ 0) (h21 : γ₂ T₂ = γ₁ 0)
    (hW1 : ∀ t ∈ Icc 0 T₁, γ₁ t ∈ W) (hW2 : ∀ t ∈ Icc 0 T₂, γ₂ t ∈ W) :
    ∀ s ∈ Icc 0 (T₁ + T₂),
      IsPeriodicCrossingOrbitFrom F W
        (if s ≤ T₁ then γ₁ s else γ₂ (s - T₁)) := by
  let T := T₁ + T₂
  have hT₁ : 0 < T₁ := hγ₁.1
  have hT₂ : 0 < T₂ := hγ₂.1
  have hT : 0 < T := add_pos hT₁ hT₂
  let γ₀ : ℝ → ℝ × ℝ := fun u ↦ if u ≤ T₁ then γ₁ u else γ₂ (u - T₁)
  let phase : ℝ → ℝ := fun t ↦ t - T * (⌊t / T⌋ : ℝ)
  let γ : ℝ → ℝ × ℝ := fun t ↦ γ₀ (phase t)
  have hphase_mem : ∀ t, phase t ∈ Ico 0 T := fun t ↦ by
    have h1 : (⌊t / T⌋ : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
    have h2 : t < ((⌊t / T⌋ : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
    exact ⟨by dsimp [phase]; linarith, by dsimp [phase]; linarith⟩
  have hphase_add : ∀ t, phase (t + T) = phase t := fun t ↦ by
    dsimp [phase]
    rw [show (t + T) / T = t / T + 1 by field_simp [hT.ne'], Int.floor_add_one]
    push_cast; ring
  have hγ_per : ∀ t, γ (t + T) = γ t := fun t ↦ by simp only [γ, hphase_add]
  have hphase_m : ∀ (m : ℤ) (s : ℝ), s ∈ Ico ((m : ℝ) * T) (((m : ℝ) + 1) * T) →
      phase s = s - T * (m : ℝ) := fun m s hs ↦ by
    have h0 : (m : ℝ) ≤ s / T := (le_div_iff₀ hT).mpr hs.1
    have h1 : s / T < (m : ℝ) + 1 := (div_lt_iff₀ hT).mpr hs.2
    simp [phase, Int.floor_eq_iff.mpr ⟨h0, h1⟩]
  have hγ₀_eq_left : ∀ u ≤ T₁, γ₀ u = γ₁ u := fun u hu ↦ by dsimp [γ₀]; split_ifs; rfl
  have hγ₀_eq_right : ∀ u, T₁ < u → γ₀ u = γ₂ (u - T₁) := fun u hu ↦ by
    have hnot : ¬ u ≤ T₁ := by linarith
    simp [γ₀, hnot]
  have hγ₀_T₁ : γ₀ T₁ = γ₂ 0 := by rw [hγ₀_eq_left T₁ le_rfl, h12]
  have hγ₀_T : γ₀ T = γ₀ 0 := by
    rw [hγ₀_eq_right T (by linarith), show T - T₁ = T₂ by ring, h21, hγ₀_eq_left 0 hT₁.le]
  have hγ₀_cont : ContinuousOn γ₀ (Icc 0 T) := by
    have h1 : ContinuousOn γ₀ (Icc 0 T₁) :=
      hγ₁.2.1.congr fun u hu ↦ hγ₀_eq_left u hu.2
    have h2 : ContinuousOn γ₀ (Icc T₁ T) := by
      have h2' : ContinuousOn (fun u ↦ γ₂ (u - T₁)) (Icc T₁ T) :=
        hγ₂.2.1.comp (continuousOn_id.sub continuousOn_const) fun u hu ↦
          ⟨by linarith [hu.1], by linarith [hu.2]⟩
      refine h2'.congr fun u hu ↦ ?_
      rcases eq_or_lt_of_le hu.1 with rfl | hlt
      · simpa using hγ₀_T₁
      · exact hγ₀_eq_right u hlt
    have hunion : Icc 0 T₁ ∪ Icc T₁ T = Icc 0 T := Icc_union_Icc_eq_Icc hT₁.le (by linarith)
    rw [← hunion]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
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
    have hm_lt : t < ((m : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
    have hjoin : ContinuousOn γ (Icc (((m - 1 : ℤ) : ℝ) * T) (((m : ℝ) + 1) * T)) := by
      have hunion : Icc (((m - 1 : ℤ) : ℝ) * T) ((m : ℝ) * T) ∪
          Icc ((m : ℝ) * T) (((m : ℝ) + 1) * T) =
          Icc (((m - 1 : ℤ) : ℝ) * T) (((m : ℝ) + 1) * T) :=
        Icc_union_Icc_eq_Icc (by push_cast; linarith) (by linarith)
      rw [← hunion]
      have hprev := hγ_Icc (m - 1)
      have hprev' : ContinuousOn γ (Icc (((m - 1 : ℤ) : ℝ) * T) ((m : ℝ) * T)) := by
        simpa [show ((m - 1 : ℤ) : ℝ) + 1 = (m : ℝ) by push_cast; ring] using hprev
      exact hprev'.union_of_isClosed (hγ_Icc m) isClosed_Icc isClosed_Icc
    have hm_le : (m : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
    exact hjoin.continuousAt (mem_of_superset
      (Ioo_mem_nhds (show (((m - 1 : ℤ) : ℝ) * T) < t by push_cast; linarith) hm_lt)
      Ioo_subset_Icc_self)
  have hγ_mem : ∀ t, γ t ∈ W := fun t ↦ by
    have hp := hphase_mem t
    by_cases hle : phase t ≤ T₁
    · simpa [γ, hγ₀_eq_left _ hle] using hW1 (phase t) ⟨hp.1, hle⟩
    · simpa [γ, hγ₀_eq_right _ (lt_of_not_ge hle)] using
        hW2 (phase t - T₁) ⟨by linarith, by linarith [hp.2]⟩
  have hγ_sol : IsPiecewiseCrossingSol F univ γ := by
    refine ⟨hγ_cont.continuousOn, ?_, ?_, ?_⟩
    · intro t _ hy
      let m : ℤ := ⌊t / T⌋
      have hp_mem := hphase_mem t
      have hp_eq : phase t = t - T * (m : ℝ) := rfl
      have hle : phase t ≤ T₁ := by
        by_contra hgt
        have hmem2 : phase t - T₁ ∈ Ioo 0 T₂ := ⟨by linarith, by linarith [hp_mem.2]⟩
        have hneg : (γ t).2 < 0 := by
          dsimp [γ]; rw [hγ₀_eq_right _ (lt_of_not_ge hgt)]; exact (hγ₂.2.2.1 _ hmem2).1
        linarith
      have hlt0 : 0 < phase t := lt_of_le_of_ne hp_mem.1 fun h0 ↦ by
        have hy0 : (γ t).2 = 0 := by dsimp [γ]; rw [hγ₀_eq_left _ hle, ← h0]; exact hγ₁.2.2.2.1
        linarith
      have hlt1 : phase t < T₁ := lt_of_le_of_ne hle fun h1 ↦ by
        have hy0 : (γ t).2 = 0 := by dsimp [γ]; rw [hγ₀_eq_left _ hle, h1]; exact hγ₁.2.2.2.2
        linarith
      have hfl_ev : ∀ᶠ s in 𝓝 t, γ s = γ₁ (s - T * (m : ℝ)) := by
        filter_upwards [Ioo_mem_nhds (show (m : ℝ) * T < t by linarith [hp_eq])
          (show t < (m : ℝ) * T + T₁ by linarith [hp_eq])] with s hs
        have hps := hphase_m m s ⟨hs.1.le, by linarith [hs.2]⟩
        dsimp [γ]; rw [hps, hγ₀_eq_left _ (by linarith [hs.2])]
      have hd0 : HasDerivAt γ₁ (F.upperVec (γ₁ (phase t))) (t - T * (m : ℝ)) := by
        simpa [hp_eq] using (hγ₁.2.2.1 (phase t) ⟨hlt0, hlt1⟩).2
      have hd1 : HasDerivAt (fun s ↦ γ₁ (s - T * (m : ℝ))) (F.upperVec (γ₁ (phase t))) t := by
        have hc := hd0.scomp t ((hasDerivAt_id t).sub_const (T * (m : ℝ)))
        rw [one_smul] at hc
        exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have hγt : γ t = γ₁ (phase t) := by dsimp [γ]; rw [hγ₀_eq_left _ hle]
      rw [hγt, hasDerivWithinAt_univ]
      exact hd1.congr_of_eventuallyEq hfl_ev
    · intro t _ hy
      let m : ℤ := ⌊t / T⌋
      have hp_mem := hphase_mem t
      have hp_eq : phase t = t - T * (m : ℝ) := rfl
      have hgt : T₁ < phase t := by
        by_contra hle
        have hle' := not_lt.mp hle
        rcases eq_or_lt_of_le hp_mem.1 with h0 | hpos0
        · have hy0 : (γ t).2 = 0 := by dsimp [γ]; rw [hγ₀_eq_left _ hle', ← h0]; exact hγ₁.2.2.2.1
          linarith
        · rcases eq_or_lt_of_le hle' with h1 | hlt1
          · have hy0 : (γ t).2 = 0 := by dsimp [γ]; rw [hγ₀_eq_left _ hle', h1]; exact hγ₁.2.2.2.2
            linarith
          · have hpos : 0 < (γ t).2 := by
              dsimp [γ]; rw [hγ₀_eq_left _ hle']; exact (hγ₁.2.2.1 _ ⟨hpos0, hlt1⟩).1
            linarith
      have hfl_ev : ∀ᶠ s in 𝓝 t, γ s = γ₂ (s - T * (m : ℝ) - T₁) := by
        filter_upwards [Ioo_mem_nhds (show (m : ℝ) * T + T₁ < t by linarith [hp_eq])
          (show t < ((m : ℝ) + 1) * T by linarith [hp_eq, hp_mem.2])] with s hs
        have hps := hphase_m m s ⟨by linarith [hs.1], hs.2⟩
        dsimp [γ]; rw [hps, hγ₀_eq_right _ (by linarith [hs.1])]
      have hd0 : HasDerivAt γ₂ (F.lowerVec (γ₂ (phase t - T₁))) (t - T * (m : ℝ) - T₁) := by
        simpa [hp_eq] using (hγ₂.2.2.1 (phase t - T₁) ⟨by linarith, by linarith [hp_mem.2]⟩).2
      have hd2 : HasDerivAt (fun s ↦ γ₂ (s - T * (m : ℝ) - T₁))
          (F.lowerVec (γ₂ (phase t - T₁))) t := by
        have hc := hd0.scomp t (((hasDerivAt_id t).sub_const (T * (m : ℝ))).sub_const T₁)
        rw [one_smul] at hc
        exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have hγt : γ t = γ₂ (phase t - T₁) := by dsimp [γ]; rw [hγ₀_eq_right _ hgt]
      rw [hγt, hasDerivWithinAt_univ]
      exact hd2.congr_of_eventuallyEq hfl_ev
    · intro t _ hy0 _
      let m : ℤ := ⌊t / T⌋
      have hp_mem := hphase_mem t
      have hp_eq : phase t = t - T * (m : ℝ) := rfl
      have hpt : phase t = 0 ∨ phase t = T₁ := by
        by_contra hne
        push Not at hne
        rcases lt_or_gt_of_ne hne.2 with hlt1 | hgt1
        · have hypos : 0 < (γ t).2 := by
            dsimp [γ]; rw [hγ₀_eq_left _ hlt1.le]
            exact (hγ₁.2.2.1 _ ⟨lt_of_le_of_ne hp_mem.1 (Ne.symm hne.1), hlt1⟩).1
          linarith
        · have hyneg : (γ t).2 < 0 := by
            dsimp [γ]; rw [hγ₀_eq_right _ hgt1]
            exact (hγ₂.2.2.1 _ ⟨by linarith, by linarith [hp_mem.2]⟩).1
          linarith
      refine ⟨min T₁ T₂, lt_min hT₁ hT₂, fun s _ hst hdist ↦ ?_⟩
      have hd := abs_lt.mp hdist
      rcases hpt with hp0 | hp1
      · have htm : t = (m : ℝ) * T := by linarith [hp_eq]
        rcases lt_or_gt_of_ne hst with hslt | hsgt
        · have hps := hphase_m (m - 1) s
            ⟨by push_cast; linarith [hd.1, min_le_right T₁ T₂, htm],
              by push_cast; linarith [hslt, htm]⟩
          have hmem2 : phase s - T₁ ∈ Ioo 0 T₂ := by
            have hTdef : T = T₁ + T₂ := rfl
            refine ⟨by rw [hps]; push_cast; linarith [hd.1, min_le_right T₁ T₂, htm, hTdef],
              by rw [hps]; push_cast; linarith [hslt, htm, hTdef]⟩
          dsimp [γ]; rw [hγ₀_eq_right _ (by linarith [hmem2.1])]
          exact (hγ₂.2.2.1 _ hmem2).1.ne
        · have hps := hphase_m m s
            ⟨by linarith [hsgt, htm], by linarith [hd.2, min_le_left T₁ T₂, htm]⟩
          have hmem1 : phase s ∈ Ioo 0 T₁ :=
            ⟨by rw [hps]; linarith [hsgt, htm],
              by rw [hps]; linarith [hd.2, min_le_left T₁ T₂, htm]⟩
          dsimp [γ]; rw [hγ₀_eq_left _ hmem1.2.le]
          exact (hγ₁.2.2.1 _ hmem1).1.ne'
      · have htm : t = (m : ℝ) * T + T₁ := by linarith [hp_eq]
        have hps := hphase_m m s
          ⟨by linarith [hd.1, min_le_left T₁ T₂, htm],
            by linarith [hd.2, min_le_right T₁ T₂, htm]⟩
        rcases lt_or_gt_of_ne hst with hslt | hsgt
        · have hmem1 : phase s ∈ Ioo 0 T₁ :=
            ⟨by rw [hps]; linarith [hd.1, min_le_left T₁ T₂, htm],
              by rw [hps]; linarith [hslt, htm]⟩
          dsimp [γ]; rw [hγ₀_eq_left _ hmem1.2.le]
          exact (hγ₁.2.2.1 _ hmem1).1.ne'
        · have hmem2 : phase s - T₁ ∈ Ioo 0 T₂ :=
            ⟨by rw [hps]; linarith [hsgt, htm],
              by rw [hps]; linarith [hd.2, min_le_right T₁ T₂, htm]⟩
          dsimp [γ]; rw [hγ₀_eq_right _ (by linarith [hmem2.1])]
          exact (hγ₂.2.2.1 _ hmem2).1.ne
  have hnc_base : (γ (T₁ / 2)).2 ≠ (γ 0).2 := by
    have hp0 : phase 0 = 0 := by
      simpa using hphase_m 0 0 ⟨by simp, by simpa using hT⟩
    have hp_half : phase (T₁ / 2) = T₁ / 2 := by
      simpa using hphase_m 0 (T₁ / 2) ⟨by simp; linarith, by simp; linarith⟩
    have hy0 : (γ 0).2 = 0 := by
      dsimp [γ]; rw [hp0, hγ₀_eq_left 0 hT₁.le]; exact hγ₁.2.2.2.1
    have hyh : 0 < (γ (T₁ / 2)).2 := by
      dsimp [γ]; rw [hp_half, hγ₀_eq_left _ (by linarith)]
      exact (hγ₁.2.2.1 (T₁ / 2) ⟨by linarith, by linarith⟩).1
    linarith
  have hshift_orb : ∀ s : ℝ, IsPeriodicCrossingOrbitFrom F W (γ s) := fun s ↦ by
    refine ⟨T, hT, fun t ↦ γ (t + s), ?_, by simp, fun t ↦ ?_, fun _ ↦ hγ_mem _,
      fun hc ↦ hnc_base ?_⟩
    · simpa [preimage_univ] using isPiecewiseCrossingSol_comp_add_const hγ_sol (t₀ := s)
    · dsimp only; rw [show t + T + s = (t + s) + T by ring]; exact hγ_per (t + s)
    · have h1 := congrArg Prod.snd (hc (T₁ / 2 - s))
      have h2 := congrArg Prod.snd (hc (-s))
      simp only [show T₁ / 2 - s + s = T₁ / 2 by ring, show -s + s = 0 by ring] at h1 h2
      linarith
  intro s hs
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · have hp0 : phase 0 = 0 := by
      simpa using hphase_m 0 0 ⟨by simp, by simpa using hT⟩
    have hγT : γ (T₁ + T₂) = γ₁ 0 := by
      have h0 : γ 0 = γ₁ 0 := by dsimp [γ]; rw [hp0, hγ₀_eq_left 0 hT₁.le]
      calc γ (T₁ + T₂) = γ (0 + T) := by rw [zero_add]
      _ = γ 0 := hγ_per 0
      _ = γ₁ 0 := h0
    have hif : (if T₁ + T₂ ≤ T₁ then γ₁ (T₁ + T₂) else γ₂ (T₁ + T₂ - T₁)) = γ₁ 0 := by
      split_ifs with hle
      · linarith
      · rw [show T₁ + T₂ - T₁ = T₂ by ring, h21]
    rw [hif, ← hγT]
    exact hshift_orb (T₁ + T₂)
  · have hp_s : phase s = s := by
      simpa using hphase_m 0 s ⟨by simpa using hs.1, by simpa using hs_lt⟩
    have hγs : γ s = if s ≤ T₁ then γ₁ s else γ₂ (s - T₁) := by dsimp [γ, γ₀]; rw [hp_s]
    rw [← hγs]
    exact hshift_orb s

/-- If `returnDiff F x = 0` on a neighborhood of `0` for a `C¹_*` forward sewed focus `F`, then
`F` has a local sewed centre at `(0, 0)`. -/
theorem isLocalSewedCentre_of_returnDiff_eventually_zero {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin 1 F) (hFf : IsForwardSewedFocus F)
    (hzero : ∀ᶠ x in 𝓝 (0 : ℝ), returnDiff F x = 0) :
    IsLocalSewedCentre F := by
  intro W hW
  obtain ⟨ε₁, hε₁, hW_sub⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨ε₂, hε₂, hzero_ball⟩ := Metric.mem_nhds_iff.mp hzero
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  obtain ⟨r₀, δ₀, hδ₀, hδ₀_r₀, hr₀_ε, hu_mn, hu_mp, _, _, hu_inv, hl_inv, _, _, _, _, _,
    _, _, _, _, _, _, _, hu_arc, hl_arc, _⟩ :=
    exists_returnDiff_props (le_refl 1) hFm hFf hε
  obtain ⟨ρ₁, hρ₁, hup_entry⟩ := exists_upperHalfPlane_entry hFm hFf hδ₀
  obtain ⟨ρ₂, hρ₂, hlo_entry⟩ := exists_lowerHalfPlane_entry hFm hFf hδ₀
  let ρ := min (min δ₀ ρ₁) ρ₂
  have hρ : 0 < ρ := lt_min (lt_min hδ₀ hρ₁) hρ₂
  refine ⟨ball (0 : ℝ × ℝ) ρ, ball_mem_nhds 0 hρ, fun z₀ hz₀ hne0 ↦ ?_⟩
  have hcycle_from_x : ∀ x ∈ Ioo (-r₀) 0,
      upperReturnMap F x ∈ Ioo 0 r₀ →
      ∃ T₁ T₂ : ℝ, ∃ γ₁ γ₂ : ℝ → ℝ × ℝ,
        IsUpperOrbitArc F 0 T₁ γ₁ ∧ IsLowerOrbitArc F 0 T₂ γ₂ ∧
        γ₁ 0 = (x, 0) ∧ γ₁ T₁ = (upperReturnMap F x, 0) ∧
        γ₂ 0 = (upperReturnMap F x, 0) ∧ γ₂ T₂ = (x, 0) ∧
        (∀ t ∈ Icc 0 T₁, γ₁ t ∈ ball (0 : ℝ × ℝ) ε) ∧
        (∀ t ∈ Icc 0 T₂, γ₂ t ∈ ball (0 : ℝ × ℝ) ε) ∧
        (∀ t ∈ Icc 0 T₁, ContDiffAt ℝ 1 F.upperVec (γ₁ t)) ∧
        (∀ t ∈ Icc 0 T₂, ContDiffAt ℝ 1 F.lowerVec (γ₂ t)) := by
    intro x hx hy
    have hx_ball : x ∈ ball (0 : ℝ) ε₂ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hx.1, hr₀_ε, min_le_right ε₁ ε₂],
        by linarith [hx.2, hε, min_le_right ε₁ ε₂]⟩
    have hchi0 : returnDiff F x = 0 := hzero_ball hx_ball
    rw [returnDiff_def] at hchi0
    have hl_eq : lowerReturnMap F x = upperReturnMap F x := by linarith
    have hl_y : lowerReturnMap F (upperReturnMap F x) = x := by
      rw [← hl_eq]
      exact hl_inv x ⟨hx.1, hx.2.trans (hδ₀.trans_le hδ₀_r₀)⟩
    obtain ⟨T₁, _, γ₁, hγ₁, hg₁0, hg₁T, hg₁b, hg₁cd, _⟩ := hu_arc x hx
    obtain ⟨T₂, _, γ₂, hγ₂, hg₂0, hg₂T, hg₂b, hg₂cd, _⟩ := hl_arc (upperReturnMap F x) hy
    exact ⟨T₁, T₂, γ₁, γ₂, hγ₁, hγ₂, hg₁0, hg₁T, hg₂0, by rwa [hl_y] at hg₂T,
      hg₁b, hg₂b, hg₁cd, hg₂cd⟩
  have hW_ball : ∀ z, z ∈ ball (0 : ℝ × ℝ) ε → z ∈ W := fun z hz ↦
    hW_sub (ball_subset_ball (min_le_left ε₁ ε₂) hz)
  rcases lt_trichotomy z₀.2 0 with hyneg | hy0 | hypos
  · have hz_ρ₂ : (z₀.1, z₀.2) ∈ ball (0 : ℝ × ℝ) ρ₂ :=
      ball_subset_ball (min_le_right _ _) hz₀
    obtain ⟨T_e, hT_e, x₁, hx₁, γ_e, hγec, hγein, hγe0, hγeT, _, _⟩ :=
      hlo_entry z₀.1 z₀.2 hz_ρ₂ hyneg
    have hx₁_r : x₁ ∈ Ioo (-r₀) 0 := ⟨by linarith [hx₁.1, hδ₀_r₀], hx₁.2⟩
    have hy_r : upperReturnMap F x₁ ∈ Ioo 0 r₀ := hu_mn hx₁
    obtain ⟨T₁, T₂, γ₁, γ₂, hγ₁, hγ₂, hg₁0, hg₁T, hg₂0, hg₂T, hg₁b, hg₂b, _, hg₂cd⟩ :=
      hcycle_from_x x₁ hx₁_r hy_r
    obtain ⟨hTe_lt, hz_eq⟩ := entry_lies_on_arc (v := F.lowerVec) hT_e hγ₂.1 hγec
      (fun t ht ↦ (hγein t ht).1.ne)
      (fun t ht ↦ (hγein t ⟨ht.1.le, ht.2⟩).2)
      hγ₂.2.1 (fun t ht ↦ (hγ₂.2.2.1 t ht).2) hγ₂.2.2.2.1
      (by rw [hγeT, hg₂T]) hg₂cd
    have hper := periodicGlueUpperLower hγ₁ hγ₂ (hg₁T.trans hg₂0.symm) (hg₂T.trans hg₁0.symm)
      (fun t ht ↦ hW_ball _ (hg₁b t ht)) (fun t ht ↦ hW_ball _ (hg₂b t ht))
      (T₁ + (T₂ - T_e)) ⟨by linarith [hγ₁.1], by linarith⟩
    have hgt : ¬ (T₁ + (T₂ - T_e) ≤ T₁) := by linarith
    have hz₀_eq : z₀ = γ₂ (T₂ - T_e) := by rw [← hz_eq, hγe0]
    simpa [hgt, hz₀_eq] using hper
  · have hx_ne : z₀.1 ≠ 0 := fun h0 ↦ hne0 (Prod.ext h0 hy0)
    have hz_ball : z₀.1 ∈ Ioo (-δ₀) δ₀ := by
      have hz' := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz₀
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz'
      simpa [Real.norm_eq_abs] using abs_lt.mp hz'.1
    have hz_eq : (z₀.1, (0 : ℝ)) = z₀ := Prod.ext rfl hy0.symm
    rcases lt_or_gt_of_ne hx_ne with hxn | hxp
    · have hx_d : z₀.1 ∈ Ioo (-δ₀) 0 := ⟨hz_ball.1, hxn⟩
      have hx_r : z₀.1 ∈ Ioo (-r₀) 0 := ⟨by linarith [hz_ball.1, hδ₀_r₀], hxn⟩
      have hy_r : upperReturnMap F z₀.1 ∈ Ioo 0 r₀ := hu_mn hx_d
      obtain ⟨T₁, T₂, γ₁, γ₂, hγ₁, hγ₂, hg₁0, hg₁T, hg₂0, hg₂T, hg₁b, hg₂b, _, _⟩ :=
        hcycle_from_x z₀.1 hx_r hy_r
      have hper := periodicGlueUpperLower hγ₁ hγ₂ (hg₁T.trans hg₂0.symm) (hg₂T.trans hg₁0.symm)
        (fun t ht ↦ hW_ball _ (hg₁b t ht)) (fun t ht ↦ hW_ball _ (hg₂b t ht))
        0 ⟨le_rfl, add_nonneg hγ₁.1.le hγ₂.1.le⟩
      simpa [hγ₁.1.le, hg₁0, hz_eq] using hper
    · have hy_d : z₀.1 ∈ Ioo 0 δ₀ := ⟨hxp, hz_ball.2⟩
      have hx_r : upperReturnMap F z₀.1 ∈ Ioo (-r₀) 0 := hu_mp hy_d
      have huy_eq : upperReturnMap F (upperReturnMap F z₀.1) = z₀.1 :=
        hu_inv z₀.1 ⟨by linarith [hxp, hδ₀], hz_ball.2.trans_le hδ₀_r₀⟩
      have hy_r : upperReturnMap F (upperReturnMap F z₀.1) ∈ Ioo 0 r₀ := by
        rw [huy_eq]; exact ⟨hxp, hz_ball.2.trans_le hδ₀_r₀⟩
      obtain ⟨T₁, T₂, γ₁, γ₂, hγ₁, hγ₂, hg₁0, hg₁T, hg₂0, hg₂T, hg₁b, hg₂b, _, _⟩ :=
        hcycle_from_x (upperReturnMap F z₀.1) hx_r hy_r
      have hper := periodicGlueUpperLower hγ₁ hγ₂ (hg₁T.trans hg₂0.symm) (hg₂T.trans hg₁0.symm)
        (fun t ht ↦ hW_ball _ (hg₁b t ht)) (fun t ht ↦ hW_ball _ (hg₂b t ht))
        T₁ ⟨hγ₁.1.le, le_add_of_nonneg_right hγ₂.1.le⟩
      simpa [hg₁T, huy_eq, hz_eq] using hper
  · have hz_ρ₁ : (z₀.1, z₀.2) ∈ ball (0 : ℝ × ℝ) ρ₁ :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz₀
    obtain ⟨T_e, hT_e, x₁, hx₁, γ_e, hγec, hγein, hγe0, hγeT, _, _⟩ :=
      hup_entry z₀.1 z₀.2 hz_ρ₁ hypos
    have hx_r : upperReturnMap F x₁ ∈ Ioo (-r₀) 0 := hu_mp hx₁
    have hux_eq : upperReturnMap F (upperReturnMap F x₁) = x₁ :=
      hu_inv x₁ ⟨by linarith [hx₁.1, hδ₀], hx₁.2.trans_le hδ₀_r₀⟩
    have hx₁_r : upperReturnMap F (upperReturnMap F x₁) ∈ Ioo 0 r₀ := by
      rw [hux_eq]; exact ⟨hx₁.1, hx₁.2.trans_le hδ₀_r₀⟩
    obtain ⟨T₁, T₂, γ₁, γ₂, hγ₁, hγ₂, hg₁0, hg₁T, hg₂0, hg₂T, hg₁b, hg₂b, hg₁cd, _⟩ :=
      hcycle_from_x (upperReturnMap F x₁) hx_r hx₁_r
    obtain ⟨hTe_lt, hz_eq⟩ := entry_lies_on_arc (v := F.upperVec) hT_e hγ₁.1 hγec
      (fun t ht ↦ (hγein t ht).1.ne')
      (fun t ht ↦ (hγein t ⟨ht.1.le, ht.2⟩).2)
      hγ₁.2.1 (fun t ht ↦ (hγ₁.2.2.1 t ht).2) hγ₁.2.2.2.1
      (by rw [hγeT, hg₁T, hux_eq]) hg₁cd
    have hper := periodicGlueUpperLower hγ₁ hγ₂ (hg₁T.trans hg₂0.symm) (hg₂T.trans hg₁0.symm)
      (fun t ht ↦ hW_ball _ (hg₁b t ht)) (fun t ht ↦ hW_ball _ (hg₂b t ht))
      (T₁ - T_e) ⟨by linarith, by linarith [hγ₂.1]⟩
    have hle : T₁ - T_e ≤ T₁ := by linarith
    have hz₀_eq : z₀ = γ₁ (T₁ - T_e) := by rw [← hz_eq, hγe0]
    simpa [hle, hz₀_eq] using hper

private lemma step_return_lt {F : PlanarSwitchedField} {r₀ δ₀ x b : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀_r₀ : δ₀ ≤ r₀)
    (hu_mn : MapsTo (upperReturnMap F) (Ioo (-δ₀) 0) (Ioo 0 r₀))
    (hl_mn : MapsTo (lowerReturnMap F) (Ioo (-δ₀) 0) (Ioo 0 r₀))
    (hu_anti : StrictAntiOn (upperReturnMap F) (Ioo (-r₀) r₀))
    (hl_anti : StrictAntiOn (lowerReturnMap F) (Ioo (-r₀) r₀))
    (hl_inv : ∀ z ∈ Ioo (-r₀) r₀, lowerReturnMap F (lowerReturnMap F z) = z)
    (hx : x ∈ Ioo (-δ₀) 0) (hxb : x < b) (hb0 : b ≤ 0)
    (hchi : returnDiff F x < 0) (hb_zero : returnDiff F b = 0) :
    x < lowerReturnMap F (upperReturnMap F x) ∧ lowerReturnMap F (upperReturnMap F x) < b := by
  have hr₀ : 0 < r₀ := hδ₀.trans_le hδ₀_r₀
  have hx_r : x ∈ Ioo (-r₀) r₀ := ⟨by linarith [hx.1], hx.2.trans hr₀⟩
  have hy_r : upperReturnMap F x ∈ Ioo 0 r₀ := hu_mn hx
  have hl_r : lowerReturnMap F x ∈ Ioo 0 r₀ := hl_mn hx
  rw [returnDiff_def] at hchi hb_zero
  have h1 : upperReturnMap F x < lowerReturnMap F x := by linarith
  have hgt : x < lowerReturnMap F (upperReturnMap F x) := by
    have h2 := hl_anti ⟨(neg_lt_zero.mpr hr₀).trans hy_r.1, hy_r.2⟩
      ⟨(neg_lt_zero.mpr hr₀).trans hl_r.1, hl_r.2⟩ h1
    rwa [hl_inv x hx_r] at h2
  refine ⟨hgt, ?_⟩
  rcases eq_or_lt_of_le hb0 with rfl | hb_neg
  · have h2 := hl_anti ⟨neg_lt_zero.mpr hr₀, hr₀⟩
      ⟨(neg_lt_zero.mpr hr₀).trans hy_r.1, hy_r.2⟩ hy_r.1
    simpa [lowerReturnMap_zero] using h2
  · have hb_r : b ∈ Ioo (-r₀) r₀ := ⟨by linarith [hx.1], hb_neg.trans hr₀⟩
    have hb_d : b ∈ Ioo (-δ₀) 0 := ⟨by linarith [hx.1], hb_neg⟩
    have h1' : upperReturnMap F b < upperReturnMap F x := hu_anti hx_r hb_r hxb
    have hyb_eq : upperReturnMap F b = lowerReturnMap F b := by linarith
    have hyb_r : upperReturnMap F b ∈ Ioo (-r₀) r₀ := by
      have hbl := hl_mn hb_d
      rw [hyb_eq]; exact ⟨(neg_lt_zero.mpr hr₀).trans hbl.1, hbl.2⟩
    have h2 := hl_anti hyb_r ⟨(neg_lt_zero.mpr hr₀).trans hy_r.1, hy_r.2⟩ h1'
    rwa [hyb_eq, hl_inv b hb_r] at h2

private lemma flipX_invol (z : ℝ × ℝ) : (-(-z.1), z.2) = z := by ext <;> simp

private lemma not_periodic_of_returnDiff_neg_on_Ico {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin 1 F) (hFf : IsForwardSewedFocus F)
    {R r₀ δ₀ a b : ℝ} (hR : 0 < R) (hδ₀ : 0 < δ₀) (hδ₀_r₀ : δ₀ ≤ r₀)
    (huniq_F : ∀ {T : ℝ} {γ η : ℝ → ℝ × ℝ}, 0 ≤ T →
      IsPiecewiseCrossingSol F (Icc 0 T) γ → IsPiecewiseCrossingSol F (Icc 0 T) η →
      γ 0 = η 0 → (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) R) →
      (∀ t ∈ Ico 0 T, γ t ≠ (0, 0)) → ∀ t ∈ Icc 0 T, γ t = η t)
    (huniq_x : ∀ {T : ℝ} {γ η : ℝ → ℝ × ℝ}, 0 ≤ T →
      IsPiecewiseCrossingSol F.xFlip (Icc 0 T) γ → IsPiecewiseCrossingSol F.xFlip (Icc 0 T) η →
      γ 0 = η 0 → (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) R) →
      (∀ t ∈ Ico 0 T, γ t ≠ (0, 0)) → ∀ t ∈ Icc 0 T, γ t = η t)
    (hu_mn : MapsTo (upperReturnMap F) (Ioo (-δ₀) 0) (Ioo 0 r₀))
    (hl_mn : MapsTo (lowerReturnMap F) (Ioo (-δ₀) 0) (Ioo 0 r₀))
    (hu_anti : StrictAntiOn (upperReturnMap F) (Ioo (-r₀) r₀))
    (hl_anti : StrictAntiOn (lowerReturnMap F) (Ioo (-r₀) r₀))
    (hu_inv : ∀ x ∈ Ioo (-r₀) r₀, upperReturnMap F (upperReturnMap F x) = x)
    (hl_inv : ∀ x ∈ Ioo (-r₀) r₀, lowerReturnMap F (lowerReturnMap F x) = x)
    (hu_arc : ∀ x ∈ Ioo (-r₀) 0, ∃ T > 0, ∃ γ, IsUpperOrbitArc F 0 T γ ∧
      γ 0 = (x, 0) ∧ γ T = (upperReturnMap F x, 0) ∧
      (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) R) ∧
      (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 F.upperVec (γ t)) ∧
      (upperReturnMap F x - x) / (2 * F.pPlus (0, 0)) ≤ T ∧
      T ≤ (upperReturnMap F x - x) / (F.pPlus (0, 0) / 2))
    (hl_arc : ∀ x ∈ Ioo 0 r₀, ∃ T > 0, ∃ γ, IsLowerOrbitArc F 0 T γ ∧
      γ 0 = (x, 0) ∧ γ T = (lowerReturnMap F x, 0) ∧
      (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) R) ∧
      (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 F.lowerVec (γ t)) ∧
      (x - lowerReturnMap F x) / (2 * (-F.pMinus (0, 0))) ≤ T ∧
      T ≤ (x - lowerReturnMap F x) / ((-F.pMinus (0, 0)) / 2))
    (ha : a ∈ Ioo (-δ₀) 0) (hab : a < b) (hb0 : b ≤ 0)
    (hneg : ∀ z ∈ Ico a b, returnDiff F z < 0) (hb_zero : returnDiff F b = 0)
    {T : ℝ} {γ : ℝ → ℝ × ℝ} (hT : 0 < T) (hγ_sol : IsPiecewiseCrossingSol F univ γ)
    (hγ0 : γ 0 = (a, 0)) (hγ_per : ∀ t, γ (t + T) = γ t) :
    False := by
  have hr₀ : 0 < r₀ := hδ₀.trans_le hδ₀_r₀
  let a_seq : ℕ → ℝ := Nat.rec a fun _ x ↦ lowerReturnMap F (upperReturnMap F x)
  have ha_mem : ∀ n : ℕ, a_seq n ∈ Ico a b ∧ a_seq n ∈ Ioo (-δ₀) 0 ∧
      a_seq n < a_seq (n + 1) ∧ a_seq (n + 1) < b := by
    intro n
    induction n with
    | zero =>
      obtain ⟨hgt, hltb⟩ := step_return_lt hδ₀ hδ₀_r₀ hu_mn hl_mn hu_anti hl_anti hl_inv
        ha hab hb0 (hneg a ⟨le_rfl, hab⟩) hb_zero
      exact ⟨⟨le_rfl, hab⟩, ha, hgt, hltb⟩
    | succ n ih =>
      rcases ih with ⟨ih_ab, ih_d, ih_lt, ih_hlt⟩
      have ha_d : a_seq (n + 1) ∈ Ioo (-δ₀) 0 :=
        ⟨by linarith [ih_d.1, ih_lt], ih_hlt.trans_le hb0⟩
      have ha_ab : a_seq (n + 1) ∈ Ico a b := ⟨ih_ab.1.trans ih_lt.le, ih_hlt⟩
      obtain ⟨hgt, hltb⟩ := step_return_lt hδ₀ hδ₀_r₀ hu_mn hl_mn hu_anti hl_anti hl_inv
        ha_d ih_hlt hb0 (hneg _ ha_ab) hb_zero
      exact ⟨ha_ab, ha_d, hgt, hltb⟩
  have hstep_data : ∀ n : ℕ, ∃ τ₁ > 0, ∃ τ₂ > 0, ∃ γ₁ γ₂ : ℝ → ℝ × ℝ,
      IsUpperOrbitArc F 0 τ₁ γ₁ ∧ IsLowerOrbitArc F 0 τ₂ γ₂ ∧
      γ₁ 0 = (a_seq n, 0) ∧ γ₁ τ₁ = (upperReturnMap F (a_seq n), 0) ∧
      γ₂ 0 = (upperReturnMap F (a_seq n), 0) ∧ γ₂ τ₂ = (a_seq (n + 1), 0) ∧
      (∀ t ∈ Icc 0 τ₁, γ₁ t ∈ ball (0 : ℝ × ℝ) R) ∧
      (∀ t ∈ Icc 0 τ₂, γ₂ t ∈ ball (0 : ℝ × ℝ) R) ∧
      (upperReturnMap F (a_seq n) - a_seq n) / (2 * F.pPlus (0, 0)) ≤ τ₁ := by
    intro n
    have hn_d := (ha_mem n).2.1
    have hn_r : a_seq n ∈ Ioo (-r₀) 0 := ⟨by linarith [hn_d.1, hδ₀_r₀], hn_d.2⟩
    have hy_r : upperReturnMap F (a_seq n) ∈ Ioo 0 r₀ := hu_mn hn_d
    obtain ⟨τ₁, hτ₁, γ₁, hγ₁, hg₁0, hg₁T, hg₁b, _, hτ₁_lb, _⟩ := hu_arc (a_seq n) hn_r
    obtain ⟨τ₂, hτ₂, γ₂, hγ₂, hg₂0, hg₂T, hg₂b, _, _, _⟩ := hl_arc (upperReturnMap F (a_seq n)) hy_r
    exact ⟨τ₁, hτ₁, τ₂, hτ₂, γ₁, γ₂, hγ₁, hγ₂, hg₁0, hg₁T, hg₂0, hg₂T, hg₁b, hg₂b, hτ₁_lb⟩
  let τ₁ : ℕ → ℝ := fun n ↦ (hstep_data n).choose
  let τ₂ : ℕ → ℝ := fun n ↦ (hstep_data n).choose_spec.2.choose
  let S : ℕ → ℝ := Nat.rec 0 fun n s ↦ s + τ₁ n + τ₂ n
  have hS_lt : ∀ n : ℕ, S n < T ∧ γ (S n) = (a_seq n, 0) := by
    intro n
    have hγT_eq : γ T = (a, 0) := by simpa [zero_add] using (hγ_per 0).trans hγ0
    have hγTy : (γ T).2 = 0 := by rw [hγT_eq]
    induction n with
    | zero => exact ⟨hT, hγ0⟩
    | succ n ih =>
      rcases ih with ⟨ih_lt, ih_eq⟩
      obtain ⟨_, γ₁, γ₂, hγ₁, hγ₂, hg₁0, hg₁T, hg₂0, hg₂T, hg₁b, hg₂b, _⟩ :=
        (hstep_data n).choose_spec.2.choose_spec
      have hy_r : upperReturnMap F (a_seq n) ∈ Ioo 0 r₀ := hu_mn (ha_mem n).2.1
      have hfu := isPiecewiseCrossingSol_follow_upperArc huniq_F ih_lt hγ_sol hγ₁
        (isPiecewiseCrossingSol_of_isUpperOrbitArc hγ₁) hg₁b
        (by rw [hg₁0]; exact (ha_mem n).2.1.2) (ih_eq.trans hg₁0.symm) hγTy
      have hmid_lt : S n + τ₁ n < T := lt_of_le_of_ne hfu.1 fun hEq ↦ by
        have h1 : (a, (0 : ℝ)) = (upperReturnMap F (a_seq n), 0) :=
          hγT_eq.symm.trans (hEq ▸ hfu.2.trans hg₁T)
        linarith [congrArg Prod.fst h1, ha.2, hy_r.1]
      have hfl := isPiecewiseCrossingSol_follow_lowerArc huniq_F hmid_lt hγ_sol hγ₂
        (isPiecewiseCrossingSol_of_isLowerOrbitArc hγ₂) hg₂b
        (by rw [hg₂0]; exact hy_r.1) (hfu.2.trans (hg₁T.trans hg₂0.symm)) hγTy
      have hnext_lt : S n + τ₁ n + τ₂ n < T := lt_of_le_of_ne hfl.1 fun hEq ↦ by
        have h1 : (a, (0 : ℝ)) = (a_seq (n + 1), 0) :=
          hγT_eq.symm.trans (hEq ▸ hfl.2.trans hg₂T)
        have hlt_a : a < a_seq (n + 1) := (ha_mem n).1.1.trans_lt (ha_mem n).2.2.1
        linarith [congrArg Prod.fst h1]
      exact ⟨hnext_lt, hfl.2.trans hg₂T⟩
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun n ↦ by
    have hτ₁ : 0 < τ₁ n := (hstep_data n).choose_spec.1
    have hτ₂ : 0 < τ₂ n := (hstep_data n).choose_spec.2.choose_spec.1
    change S n ≤ S n + τ₁ n + τ₂ n; linarith
  have hS_bdd : BddAbove (range S) := ⟨T, by rintro _ ⟨n, rfl⟩; exact (hS_lt n).1.le⟩
  let Tstar := ⨆ n : ℕ, S n
  have hS_tend : Tendsto S atTop (𝓝 Tstar) := tendsto_atTop_ciSup hS_mono hS_bdd
  have hTstar_le : Tstar ≤ T := ciSup_le fun n ↦ (hS_lt n).1.le
  have hτ₁_tend : Tendsto τ₁ atTop (𝓝 0) := by
    have hdiff : Tendsto (fun n ↦ S (n + 1) - S n) atTop (𝓝 (Tstar - Tstar)) :=
      (hS_tend.comp (tendsto_add_atTop_nat 1)).sub hS_tend
    rw [sub_self] at hdiff
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
      (fun n ↦ (hstep_data n).choose_spec.1.le) fun n ↦ ?_
    have hτ₂ : 0 < τ₂ n := (hstep_data n).choose_spec.2.choose_spec.1
    change τ₁ n ≤ S n + τ₁ n + τ₂ n - S n; linarith
  have ha_tend : Tendsto a_seq atTop (𝓝 0) := by
    have hp_pos : 0 < F.pPlus (0, 0) := hFf.1
    have hbound : ∀ n : ℕ, 0 ≤ -a_seq n ∧ -a_seq n ≤ 2 * F.pPlus (0, 0) * τ₁ n := fun n ↦ by
      have hn_d := (ha_mem n).2.1
      have hy_pos : 0 < upperReturnMap F (a_seq n) := (hu_mn hn_d).1
      rcases (hstep_data n).choose_spec.2.choose_spec with
        ⟨_, _, _, _, _, _, _, _, _, _, _, hlb⟩
      have h1 : -a_seq n ≤ upperReturnMap F (a_seq n) - a_seq n := by linarith
      have h2 := (div_le_iff₀ (by linarith : 0 < 2 * F.pPlus (0, 0))).mp hlb
      exact ⟨by linarith [hn_d.2], by linarith⟩
    have hneg_tend : Tendsto (fun n ↦ -a_seq n) atTop (𝓝 0) := by
      simpa using tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := 2 * F.pPlus (0, 0))).mul hτ₁_tend)
        (fun n ↦ (hbound n).1) (fun n ↦ (hbound n).2)
    simpa using hneg_tend.neg
  have hγ_cont : Continuous γ := continuousOn_univ.mp hγ_sol.1
  have hγ_Tstar : γ Tstar = (0, 0) := by
    have h1 : Tendsto (fun n ↦ γ (S n)) atTop (𝓝 (γ Tstar)) :=
      (hγ_cont.continuousAt).tendsto.comp hS_tend
    have h2 : Tendsto (fun n ↦ γ (S n)) atTop (𝓝 (0, 0)) := by
      have heq : (fun n ↦ γ (S n)) = fun n ↦ (a_seq n, (0 : ℝ)) :=
        funext fun n ↦ (hS_lt n).2
      rw [heq]; exact ha_tend.prodMk_nhds tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hb_eq0 : b = 0 := by
    have hge : 0 ≤ b := le_of_tendsto ha_tend (Eventually.of_forall fun n ↦ (ha_mem n).1.2.le)
    linarith
  have hTstar_lt : Tstar < T := lt_of_le_of_ne hTstar_le fun hEq ↦ by
    have h1 : (0, (0 : ℝ)) = (a, 0) :=
      hγ_Tstar.symm.trans (hEq ▸ by simpa [zero_add] using (hγ_per 0).trans hγ0)
    linarith [congrArg Prod.fst h1, ha.2]
  let Z : Set ℝ := {t ∈ Icc Tstar T | γ t = (0, 0)}
  have hZ_closed : IsClosed Z := isClosed_Icc.inter (isClosed_singleton.preimage hγ_cont)
  have hZ_ne : Z.Nonempty := ⟨Tstar, ⟨le_rfl, hTstar_lt.le⟩, hγ_Tstar⟩
  have hZ_bdd : BddAbove Z := ⟨T, fun _ ht ↦ ht.1.2⟩
  let t_last := sSup Z
  have ht_last_mem : t_last ∈ Z := hZ_closed.csSup_mem hZ_ne hZ_bdd
  have ht_last_lt : t_last < T := lt_of_le_of_ne ht_last_mem.1.2 fun hEq ↦ by
    have h1 : (0, (0 : ℝ)) = (a, 0) := ht_last_mem.2.symm.trans
      (hEq ▸ by simpa [zero_add] using (hγ_per 0).trans hγ0)
    linarith [congrArg Prod.fst h1, ha.2]
  have h_nz_after : ∀ t ∈ Ioc t_last T, γ t ≠ (0, 0) := fun t ht h0 ↦
    not_lt_of_ge (le_csSup hZ_bdd ⟨⟨ht_last_mem.1.1.trans ht.1.le, ht.2⟩, h0⟩) ht.1
  let ρ_exit := min (-a) (lowerReturnMap F a)
  have hρ_exit : 0 < ρ_exit := lt_min (neg_pos.mpr ha.2) (hl_mn ha).1
  have hchi_neg_exit : ∀ z ∈ Ioo (-ρ_exit) ρ_exit, z ≠ 0 → returnDiff F z < 0 := by
    have hneg_Ico : ∀ z ∈ Ico a 0, returnDiff F z < 0 := by rwa [hb_eq0] at hneg
    intro z hz hne
    rcases lt_or_gt_of_ne hne with hzn | hzp
    · exact hneg_Ico z ⟨by linarith [hz.1, min_le_left (-a) (lowerReturnMap F a)], hzn⟩
    · have hz_lt_la : z < lowerReturnMap F a :=
        hz.2.trans_le (min_le_right (-a) (lowerReturnMap F a))
      have h_la_r : lowerReturnMap F a ∈ Ioo 0 r₀ := hl_mn ha
      have hz_r : z ∈ Ioo (-r₀) r₀ := ⟨(neg_lt_zero.mpr hr₀).trans hzp, hz_lt_la.trans h_la_r.2⟩
      have hla_r : lowerReturnMap F a ∈ Ioo (-r₀) r₀ :=
        ⟨(neg_lt_zero.mpr hr₀).trans h_la_r.1, h_la_r.2⟩
      have ha_r : a ∈ Ioo (-r₀) r₀ := ⟨by linarith [ha.1, hδ₀_r₀], ha.2.trans hr₀⟩
      have hw_gt : a < lowerReturnMap F z := by
        have h1 := hl_anti hz_r hla_r hz_lt_la
        rwa [hl_inv a ha_r] at h1
      have hw_lt : lowerReturnMap F z < 0 := by
        have h1 := hl_anti ⟨neg_lt_zero.mpr hr₀, hr₀⟩ hz_r hzp
        simpa [lowerReturnMap_zero] using h1
      have hw_Ico : lowerReturnMap F z ∈ Ico a 0 := ⟨hw_gt.le, hw_lt⟩
      have hw_d : lowerReturnMap F z ∈ Ioo (-δ₀) 0 := ⟨by linarith [ha.1, hw_gt], hw_lt⟩
      have hchi_w := hneg_Ico _ hw_Ico
      rw [returnDiff_def] at hchi_w ⊢
      have hl_w : lowerReturnMap F (lowerReturnMap F z) = z := hl_inv z hz_r
      have huw_lt : upperReturnMap F (lowerReturnMap F z) < z := by linarith
      have huw_r : upperReturnMap F (lowerReturnMap F z) ∈ Ioo (-r₀) r₀ := by
        have h1 := hu_mn hw_d
        exact ⟨(neg_lt_zero.mpr hr₀).trans h1.1, h1.2⟩
      have h2 := hu_anti huw_r hz_r huw_lt
      have huu_w : upperReturnMap F (upperReturnMap F (lowerReturnMap F z)) =
          lowerReturnMap F z := hu_inv _ ⟨by linarith [ha.1, hδ₀_r₀, hw_gt], hw_lt.trans hr₀⟩
      linarith
  have hchi_x_pos : ∀ x ∈ Ioo (-ρ_exit) ρ_exit, x ≠ 0 → 0 < returnDiff F.xFlip x :=
    fun x hx hne ↦ by
    rw [returnDiff_xFlip]
    exact neg_pos.mpr
      (hchi_neg_exit (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_ne_zero.mpr hne))
  let R_x := min ρ_exit R
  have hR_x : 0 < R_x := lt_min hρ_exit hR
  have hFf_x : IsForwardSewedFocus F.xFlip := isForwardSewedFocus_xFlip_iff.mpr hFf
  obtain ⟨r₀x, δ₀x, hδ₀x, hδ₀x_r₀x, hr₀x_Rx, hu_mnx, _, _, hl_mpx, _, hl_invx, _, hl_antix, _, _,
    _, _, _, _, _, _, _, _, hu_arcx, hl_arcx, _⟩ :=
    exists_returnDiff_props (le_refl 1) hFm.xFlip hFf_x hR_x
  have hr₀x : 0 < r₀x := hδ₀x.trans_le hδ₀x_r₀x
  have hRx_le : R_x ≤ R := min_le_right _ _
  have hr₀x_R : r₀x < R := hr₀x_Rx.trans_le hRx_le
  obtain ⟨ρ₁x, hρ₁x, hup_entryx⟩ := exists_upperHalfPlane_entry hFm.xFlip hFf_x hδ₀x
  obtain ⟨ρ₂x, hρ₂x, hlo_entryx⟩ := exists_lowerHalfPlane_entry hFm.xFlip hFf_x hδ₀x
  let ρ_in := min δ₀x (min ρ₁x ρ₂x)
  have hρ_in : 0 < ρ_in := lt_min hδ₀x (lt_min hρ₁x hρ₂x)
  obtain ⟨δ_in, hδ_in, hball_in⟩ := Metric.continuousAt_iff.mp (hγ_cont.continuousAt) ρ_in hρ_in
  let t_in := t_last + min (δ_in / 2) ((T - t_last) / 2)
  have ht_in_gt : t_last < t_in :=
    lt_add_of_pos_right _ (lt_min (half_pos hδ_in) (half_pos (sub_pos.mpr ht_last_lt)))
  have ht_in_lt : t_in < T := by
    have h1 : min (δ_in / 2) ((T - t_last) / 2) ≤ (T - t_last) / 2 := min_le_right _ _
    linarith [ht_last_lt]
  let Δ := t_in - t_last
  have hΔ : 0 < Δ := sub_pos.mpr ht_in_gt
  let ξ : ℝ → ℝ × ℝ := fun s ↦ (-(γ (t_in - s)).1, (γ (t_in - s)).2)
  have hξ_sol : IsPiecewiseCrossingSol F.xFlip univ ξ := by
    have h1 : IsPiecewiseCrossingSol F univ (fun u ↦ γ (u + t_in)) := by
      simpa [preimage_univ] using isPiecewiseCrossingSol_comp_add_const hγ_sol (t₀ := t_in)
    have h2 : IsPiecewiseCrossingSol F.timeReverse univ (fun u ↦ γ (-u + t_in)) :=
      isPiecewiseCrossingSol_comp_neg_univ h1
    have h3 : IsPiecewiseCrossingSol F.xFlip univ
        (fun u ↦ (-(γ (-u + t_in)).1, (γ (-u + t_in)).2)) :=
      (@isPiecewiseCrossingSol_timeReverse_iff_xFlip F univ (fun u ↦ γ (-u + t_in))).mp h2
    have heq_fn : (fun u ↦ (-(γ (-u + t_in)).1, (γ (-u + t_in)).2)) = ξ := by
      ext u <;> simp [ξ, sub_eq_neg_add]
    rwa [heq_fn] at h3
  have hξ_ball : ∀ s ∈ Icc 0 Δ, ξ s ∈ ball (0 : ℝ × ℝ) δ₀x := fun s hs ↦ by
    have hdist : dist (t_in - s) t_last < δ_in := by
      rw [Real.dist_eq, abs_lt]
      have hmin1 : min (δ_in / 2) ((T - t_last) / 2) ≤ δ_in / 2 := min_le_left _ _
      exact ⟨by linarith [hs.2, hδ_in], by linarith [hs.1, hmin1, hδ_in]⟩
    have hγb : γ (t_in - s) ∈ ball (0 : ℝ × ℝ) ρ_in := by
      have h1 : dist (γ (t_in - s)) (γ t_last) < ρ_in := hball_in hdist
      rwa [ht_last_mem.2, ← Prod.zero_eq_mk, ← mem_ball] at h1
    have hξ_in : ξ s ∈ ball (0 : ℝ × ℝ) ρ_in := by
      simpa [ξ, mem_ball_zero_iff, Prod.norm_def] using hγb
    exact ball_subset_ball (min_le_left _ _) hξ_in
  have hξ_Δ : ξ Δ = (0, 0) := by
    have hsub : t_in - Δ = t_last := by ring
    simp [ξ, hsub, ht_last_mem.2]
  have hξ_Δy : (ξ Δ).2 = 0 := by rw [hξ_Δ]
  have hξ_0_ne : ξ 0 ≠ (0, 0) := fun h0 ↦ by
    have hγin : γ t_in = (0, 0) := by
      have h1 := congrArg (fun z : ℝ × ℝ ↦ (-z.1, z.2)) h0
      simpa [ξ, flipX_invol] using h1
    exact h_nz_after t_in ⟨ht_in_gt, ht_in_lt.le⟩ hγin
  have hξ_0_ρin : ξ 0 ∈ ball (0 : ℝ × ℝ) ρ_in := by
    have hdist : dist t_in t_last < δ_in := by
      rw [Real.dist_eq, abs_lt]
      have hmin1 : min (δ_in / 2) ((T - t_last) / 2) ≤ δ_in / 2 := min_le_left _ _
      exact ⟨by linarith [ht_in_gt, hδ_in], by linarith [hmin1, hδ_in]⟩
    have hγb : γ t_in ∈ ball (0 : ℝ × ℝ) ρ_in := by
      have h1 : dist (γ t_in) (γ t_last) < ρ_in := hball_in hdist
      rwa [ht_last_mem.2, ← Prod.zero_eq_mk, ← mem_ball] at h1
    simpa [ξ, mem_ball_zero_iff, Prod.norm_def] using hγb
  have h_start_neg : ∃ s₁ ∈ Ico (0 : ℝ) Δ, ∃ w₁ ∈ Ioo (-δ₀x) 0, ξ s₁ = (w₁, 0) := by
    rcases lt_trichotomy (ξ 0).2 0 with hyneg | hy0 | hypos
    · have hz2 : ((ξ 0).1, (ξ 0).2) ∈ ball (0 : ℝ × ℝ) ρ₂x :=
        ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hξ_0_ρin
      obtain ⟨T_e, hT_e, w₁, hw₁, γ_e, hγec, hγein, hγe0, hγeT, hγeb, _⟩ :=
        hlo_entryx (ξ 0).1 (ξ 0).2 hz2 hyneg
      have hsol_e := isPiecewiseCrossingSol_of_halfPlaneEntry hT_e hγec
        (by rw [hγeT]) (Or.inr hγein)
      have hnz_e : ∀ s ∈ Ico 0 T_e, γ_e s ≠ (0, 0) := fun s hs h0 ↦
        (hγein s hs).1.ne (congrArg Prod.snd h0)
      have hfe := isPiecewiseCrossingSol_follow_arc huniq_x hΔ hT_e hξ_sol hsol_e
        (fun s hs ↦ ball_subset_ball (hδ₀x_r₀x.trans hr₀x_R.le) (hγeb s hs))
        hnz_e (fun s hs ↦ (hγein s ⟨hs.1.le, hs.2⟩).1.ne) (by simpa using hγe0.symm) hξ_Δy
      rw [zero_add] at hfe
      have hfe1 : T_e ≤ Δ := hfe.1
      have hfe2 : ξ T_e = γ_e T_e := hfe.2.1
      have hTe_lt : T_e < Δ := lt_of_le_of_ne hfe1 fun hEq ↦ by
        have h1 : (0, (0 : ℝ)) = (w₁, 0) := hξ_Δ.symm.trans (hEq ▸ hfe2.trans hγeT)
        linarith [congrArg Prod.fst h1, hw₁.2]
      exact ⟨T_e, ⟨hT_e.le, hTe_lt⟩, w₁, hw₁, hfe2.trans hγeT⟩
    · have hx_ne : (ξ 0).1 ≠ 0 := fun h0 ↦ hξ_0_ne (Prod.ext h0 hy0)
      have hx_d : (ξ 0).1 ∈ Ioo (-δ₀x) δ₀x := by
        have h0 := hξ_ball 0 ⟨le_rfl, hΔ.le⟩
        rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at h0
        simpa [Real.norm_eq_abs] using abs_lt.mp h0.1
      rcases lt_or_gt_of_ne hx_ne with hxn | hxp
      · exact ⟨0, ⟨le_rfl, hΔ⟩, (ξ 0).1, ⟨hx_d.1, hxn⟩, Prod.ext rfl hy0⟩
      · have hw_d : (ξ 0).1 ∈ Ioo 0 δ₀x := ⟨hxp, hx_d.2⟩
        have hw₁_r : lowerReturnMap F.xFlip (ξ 0).1 ∈ Ioo (-r₀x) 0 := hl_mpx hw_d
        obtain ⟨τ₂, hτ₂, γ₂, hγ₂, hg₂0, hg₂T, hg₂b, _, _, _⟩ := hl_arcx (ξ 0).1
          ⟨hxp, hx_d.2.trans_le hδ₀x_r₀x⟩
        have hfl := isPiecewiseCrossingSol_follow_lowerArc huniq_x hΔ hξ_sol hγ₂
          (isPiecewiseCrossingSol_of_isLowerOrbitArc hγ₂)
          (fun t ht ↦ ball_subset_ball hRx_le (hg₂b t ht))
          (by rw [hg₂0]; exact hxp) (by rw [hg₂0]; exact Prod.ext rfl hy0) hξ_Δy
        rw [zero_add] at hfl
        have hτ₂_lt : τ₂ < Δ := lt_of_le_of_ne hfl.1 fun hEq ↦ by
          have h1 : (0, (0 : ℝ)) = (lowerReturnMap F.xFlip (ξ 0).1, 0) :=
            hξ_Δ.symm.trans (hEq ▸ hfl.2.trans hg₂T)
          linarith [congrArg Prod.fst h1, hw₁_r.2]
        have hball2 := hξ_ball τ₂ ⟨hτ₂.le, hτ₂_lt.le⟩
        rw [hfl.2.trans hg₂T, mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hball2
        have h_abs : |lowerReturnMap F.xFlip (ξ 0).1| < δ₀x := by
          simpa only [Real.norm_eq_abs] using hball2.1
        exact ⟨τ₂, ⟨hτ₂.le, hτ₂_lt⟩, lowerReturnMap F.xFlip (ξ 0).1,
          ⟨(abs_lt.mp h_abs).1, hw₁_r.2⟩, hfl.2.trans hg₂T⟩
    · have hz1 : ((ξ 0).1, (ξ 0).2) ∈ ball (0 : ℝ × ℝ) ρ₁x :=
        ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hξ_0_ρin
      obtain ⟨T_e, hT_e, w₀, hw₀, γ_e, hγec, hγein, hγe0, hγeT, hγeb, _⟩ :=
        hup_entryx (ξ 0).1 (ξ 0).2 hz1 hypos
      have hsol_e := isPiecewiseCrossingSol_of_halfPlaneEntry hT_e hγec
        (by rw [hγeT]) (Or.inl hγein)
      have hnz_e : ∀ s ∈ Ico 0 T_e, γ_e s ≠ (0, 0) := fun s hs h0 ↦
        (hγein s hs).1.ne' (congrArg Prod.snd h0)
      have hfe := isPiecewiseCrossingSol_follow_arc huniq_x hΔ hT_e hξ_sol hsol_e
        (fun s hs ↦ ball_subset_ball (hδ₀x_r₀x.trans hr₀x_R.le) (hγeb s hs))
        hnz_e (fun s hs ↦ (hγein s ⟨hs.1.le, hs.2⟩).1.ne') (by simpa using hγe0.symm) hξ_Δy
      rw [zero_add] at hfe
      have hTe_lt : T_e < Δ := lt_of_le_of_ne hfe.1 fun hEq ↦ by
        have h1 : (0, (0 : ℝ)) = (w₀, 0) := hξ_Δ.symm.trans (hEq ▸ hfe.2.1.trans hγeT)
        linarith [congrArg Prod.fst h1, hw₀.1]
      have hw₁_r : lowerReturnMap F.xFlip w₀ ∈ Ioo (-r₀x) 0 := hl_mpx hw₀
      obtain ⟨τ₂, hτ₂, γ₂, hγ₂, hg₂0, hg₂T, hg₂b, _, _, _⟩ := hl_arcx w₀
        ⟨hw₀.1, hw₀.2.trans_le hδ₀x_r₀x⟩
      have hfl := isPiecewiseCrossingSol_follow_lowerArc huniq_x hTe_lt hξ_sol hγ₂
        (isPiecewiseCrossingSol_of_isLowerOrbitArc hγ₂)
        (fun t ht ↦ ball_subset_ball hRx_le (hg₂b t ht))
        (by rw [hg₂0]; exact hw₀.1) ((hfe.2.1.trans hγeT).trans hg₂0.symm) hξ_Δy
      have h_lt : T_e + τ₂ < Δ := lt_of_le_of_ne hfl.1 fun hEq ↦ by
        have h1 : (0, (0 : ℝ)) = (lowerReturnMap F.xFlip w₀, 0) :=
          hξ_Δ.symm.trans (hEq ▸ hfl.2.trans hg₂T)
        linarith [congrArg Prod.fst h1, hw₁_r.2]
      have hball2 := hξ_ball (T_e + τ₂) ⟨by linarith [hT_e, hτ₂], h_lt.le⟩
      rw [hfl.2.trans hg₂T, mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hball2
      have h_abs : |lowerReturnMap F.xFlip w₀| < δ₀x := by
        simpa only [Real.norm_eq_abs] using hball2.1
      exact ⟨T_e + τ₂, ⟨by linarith [hT_e, hτ₂], h_lt⟩, lowerReturnMap F.xFlip w₀,
        ⟨(abs_lt.mp h_abs).1, hw₁_r.2⟩, hfl.2.trans hg₂T⟩
  obtain ⟨s₁, hs₁_mem, w₁, hw₁_d, hξ_s₁⟩ := h_start_neg
  let c := (-w₁) / (2 * F.xFlip.pPlus (0, 0))
  have hc_pos : 0 < c := div_pos (neg_pos.mpr hw₁_d.2) (by linarith [hFf_x.1])
  let w_seq : ℕ → ℝ := Nat.rec w₁ fun _ x ↦ lowerReturnMap F.xFlip (upperReturnMap F.xFlip x)
  have hwalk : ∀ k : ℕ, ∃ s ∈ Ico (0 : ℝ) Δ, w_seq k ∈ Ioo (-δ₀x) 0 ∧ w_seq k ≤ w₁ ∧
      ξ s = (w_seq k, 0) ∧ (k : ℝ) * c ≤ s := by
    intro k
    induction k with
    | zero => exact ⟨s₁, hs₁_mem, hw₁_d, le_rfl, hξ_s₁, by simp [hs₁_mem.1]⟩
    | succ k ih =>
      rcases ih with ⟨s, hs_mem, hw_d, hw_le, hξs, hks⟩
      have hw_r : w_seq k ∈ Ioo (-r₀x) 0 := ⟨by linarith [hw_d.1, hδ₀x_r₀x], hw_d.2⟩
      have hy_r : upperReturnMap F.xFlip (w_seq k) ∈ Ioo 0 r₀x := hu_mnx hw_d
      obtain ⟨τ₁, hτ₁, γ₁, hγ₁, hg₁0, hg₁T, hg₁b, _, hτ₁_lb, _⟩ := hu_arcx (w_seq k) hw_r
      have hfu := isPiecewiseCrossingSol_follow_upperArc huniq_x hs_mem.2 hξ_sol hγ₁
        (isPiecewiseCrossingSol_of_isUpperOrbitArc hγ₁)
        (fun t ht ↦ ball_subset_ball hRx_le (hg₁b t ht))
        (by rw [hg₁0]; exact hw_d.2) (hξs.trans hg₁0.symm) hξ_Δy
      have hmid_lt : s + τ₁ < Δ := lt_of_le_of_ne hfu.1 fun hEq ↦ by
        have h1 : (0, (0 : ℝ)) = (upperReturnMap F.xFlip (w_seq k), 0) :=
          hξ_Δ.symm.trans (hEq ▸ hfu.2.trans hg₁T)
        linarith [congrArg Prod.fst h1, hy_r.1]
      have hmid_ball := hξ_ball (s + τ₁) ⟨by linarith [hs_mem.1, hτ₁], hmid_lt.le⟩
      rw [hfu.2.trans hg₁T, mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hmid_ball
      have hmid_abs : |upperReturnMap F.xFlip (w_seq k)| < δ₀x := by
        simpa only [Real.norm_eq_abs] using hmid_ball.1
      have hy_d : upperReturnMap F.xFlip (w_seq k) ∈ Ioo 0 δ₀x :=
        ⟨hy_r.1, (abs_lt.mp hmid_abs).2⟩
      have hnext_r : w_seq (k + 1) ∈ Ioo (-r₀x) 0 := hl_mpx hy_d
      obtain ⟨τ₂, hτ₂, γ₂, hγ₂, hg₂0, hg₂T, hg₂b, _, _, _⟩ := hl_arcx _ hy_r
      have hfl := isPiecewiseCrossingSol_follow_lowerArc huniq_x hmid_lt hξ_sol hγ₂
        (isPiecewiseCrossingSol_of_isLowerOrbitArc hγ₂)
        (fun t ht ↦ ball_subset_ball hRx_le (hg₂b t ht))
        (by rw [hg₂0]; exact hy_r.1) ((hfu.2.trans hg₁T).trans hg₂0.symm) hξ_Δy
      have hnext_lt : s + τ₁ + τ₂ < Δ := lt_of_le_of_ne hfl.1 fun hEq ↦ by
        have h1 : (0, (0 : ℝ)) = (w_seq (k + 1), 0) := hξ_Δ.symm.trans (hEq ▸ hfl.2.trans hg₂T)
        linarith [congrArg Prod.fst h1, hnext_r.2]
      have hnext_ball := hξ_ball (s + τ₁ + τ₂) ⟨by linarith [hs_mem.1, hτ₁, hτ₂], hnext_lt.le⟩
      rw [hfl.2.trans hg₂T, mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hnext_ball
      have hnext_d : w_seq (k + 1) ∈ Ioo (-δ₀x) 0 := by
        have h_abs : |w_seq (k + 1)| < δ₀x := by
          simpa only [Real.norm_eq_abs] using hnext_ball.1
        exact ⟨(abs_lt.mp h_abs).1, hnext_r.2⟩
      have hnext_dec : w_seq (k + 1) < w_seq k := by
        have hw_exit : w_seq k ∈ Ioo (-ρ_exit) ρ_exit :=
          ⟨by linarith [hw_d.1, hr₀x_Rx, min_le_left ρ_exit R], hw_d.2.trans hρ_exit⟩
        have hchi_w := hchi_x_pos (w_seq k) hw_exit hw_d.2.ne
        rw [returnDiff_def] at hchi_w
        have h1 : lowerReturnMap F.xFlip (w_seq k) < upperReturnMap F.xFlip (w_seq k) := by linarith
        have hwl_r : lowerReturnMap F.xFlip (w_seq k) ∈ Ioo (-r₀x) r₀x := by
          have hpos : 0 < lowerReturnMap F.xFlip (w_seq k) := by
            have := hl_antix ⟨by linarith [hw_d.1, hδ₀x_r₀x], hw_d.2.trans hr₀x⟩
              ⟨neg_lt_zero.mpr hr₀x, hr₀x⟩ hw_d.2
            simpa [lowerReturnMap_zero] using this
          have hlt : lowerReturnMap F.xFlip (w_seq k) < r₀x := by
            have : upperReturnMap F.xFlip (w_seq k) < r₀x := hy_r.2
            linarith
          exact ⟨(neg_lt_zero.mpr hr₀x).trans hpos, hlt⟩
        have h2 := hl_antix hwl_r ⟨(neg_lt_zero.mpr hr₀x).trans hy_r.1, hy_r.2⟩ h1
        rwa [hl_invx (w_seq k) ⟨by linarith [hw_d.1, hδ₀x_r₀x], hw_d.2.trans hr₀x⟩] at h2
      have hc_le_τ₁ : c ≤ τ₁ := by
        have hc1 : c ≤ (upperReturnMap F.xFlip (w_seq k) - w_seq k) /
            (2 * F.xFlip.pPlus (0, 0)) :=
          div_le_div_of_nonneg_right (by linarith [hy_r.1, hw_le]) (by linarith [hFf_x.1])
        exact hc1.trans hτ₁_lb
      refine ⟨s + τ₁ + τ₂, ⟨by linarith [hs_mem.1, hτ₁, hτ₂], hnext_lt⟩, hnext_d,
        hnext_dec.le.trans hw_le, hfl.2.trans hg₂T, ?_⟩
      push_cast
      linarith [hks, hc_le_τ₁, hτ₂]
  obtain ⟨k, hk⟩ := exists_nat_gt (Δ / c)
  obtain ⟨s, hs_mem, _, _, _, hks⟩ := hwalk k
  have hlt : Δ < (k : ℝ) * c := (div_lt_iff₀ hc_pos).mp hk
  linarith [hs_mem.2, hks, hlt]

/-- Converse to `isLocalSewedCentre_of_returnDiff_eventually_zero`: if a `C¹_*` forward sewed
focus `F` has a local sewed centre at `(0, 0)`, then `returnDiff F x = 0` on a neighborhood
of `0`. -/
theorem eventually_returnDiff_zero_of_isLocalSewedCentre {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin 1 F) (hFf : IsForwardSewedFocus F)
    (hcen : IsLocalSewedCentre F) :
    ∀ᶠ x in 𝓝 (0 : ℝ), returnDiff F x = 0 := by
  by_contra hnot
  obtain ⟨ρ₀, hρ₀, huniq_F⟩ := isPiecewiseCrossingSol_eqOn_of_mem_ball hFm (Or.inl hFf)
  have hFf_x : IsForwardSewedFocus F.xFlip := isForwardSewedFocus_xFlip_iff.mpr hFf
  obtain ⟨ρ₀x, hρ₀x, huniq_x⟩ := isPiecewiseCrossingSol_eqOn_of_mem_ball hFm.xFlip (Or.inl hFf_x)
  let R := min ρ₀ ρ₀x
  have hR : 0 < R := lt_min hρ₀ hρ₀x
  have huniq_F' : ∀ {T : ℝ} {γ η : ℝ → ℝ × ℝ}, 0 ≤ T →
      IsPiecewiseCrossingSol F (Icc 0 T) γ → IsPiecewiseCrossingSol F (Icc 0 T) η →
      γ 0 = η 0 → (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) R) →
      (∀ t ∈ Ico 0 T, γ t ≠ (0, 0)) → ∀ t ∈ Icc 0 T, γ t = η t :=
    fun hT hγ hη h0 hb hnz ↦
      huniq_F hT hγ hη h0 (fun t ht ↦ ball_subset_ball (min_le_left _ _) (hb t ht)) hnz
  have huniq_x' : ∀ {T : ℝ} {γ η : ℝ → ℝ × ℝ}, 0 ≤ T →
      IsPiecewiseCrossingSol F.xFlip (Icc 0 T) γ → IsPiecewiseCrossingSol F.xFlip (Icc 0 T) η →
      γ 0 = η 0 → (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) R) →
      (∀ t ∈ Ico 0 T, γ t ≠ (0, 0)) → ∀ t ∈ Icc 0 T, γ t = η t :=
    fun hT hγ hη h0 hb hnz ↦
      huniq_x hT hγ hη h0 (fun t ht ↦ ball_subset_ball (min_le_right _ _) (hb t ht)) hnz
  obtain ⟨r₀, δ₀, hδ₀, hδ₀_r₀, hr₀_R, hu_mn, _, hl_mn, _, hu_inv, hl_inv, hu_anti, hl_anti,
    hu_cont, _, hchi_cont, _, _, _, _, _, _, _, hu_arc, hl_arc, _⟩ :=
    exists_returnDiff_props (le_refl 1) hFm hFf hR
  obtain ⟨r₀x, δ₀x, hδ₀x, hδ₀x_r₀x, hr₀x_R, hu_mnx, _, hl_mnx, _, hu_invx, hl_invx, hu_antix,
    hl_antix, _, _, _, _, _, _, _, _, _, _, hu_arcx, hl_arcx, _⟩ :=
    exists_returnDiff_props (le_refl 1) hFm.xFlip hFf_x hR
  have hr₀ : 0 < r₀ := hδ₀.trans_le hδ₀_r₀
  obtain ⟨U, hU, hperU⟩ := hcen (ball (0 : ℝ × ℝ) R) (ball_mem_nhds 0 hR)
  obtain ⟨r_U, hr_U, hU_sub⟩ := Metric.mem_nhds_iff.mp hU
  let m₁ := min r_U (min δ₀ δ₀x)
  have hm₁ : 0 < m₁ := lt_min hr_U (lt_min hδ₀ hδ₀x)
  have hu_cont0 : ContinuousAt (upperReturnMap F) 0 :=
    (hu_cont.continuousWithinAt ⟨neg_lt_zero.mpr hr₀, hr₀⟩).continuousAt
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr₀, hr₀⟩)
  obtain ⟨r_c, hr_c, hrc_ball⟩ := Metric.continuousAt_iff.mp hu_cont0 m₁ hm₁
  let r₁ := min m₁ r_c
  have hr₁ : 0 < r₁ := lt_min hm₁ hr_c
  have hne_exists : ∃ a ∈ Ioo (-r₁) 0, returnDiff F a ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsym := exists_returnDiff_sign_symm hFm hFf
    obtain ⟨r₂, hr₂, hzero_all⟩ := hsym.2.2.1.mp ⟨r₁, hr₁, fun x hx ↦ hall x hx⟩
    exact hnot (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hr₂) hr₂) hzero_all)
  obtain ⟨a, ha_r₁, hchi_a_ne⟩ := hne_exists
  have ha_r₀ : a ∈ Ioo (-r₀) r₀ :=
    ⟨by linarith [ha_r₁.1, min_le_left m₁ r_c, min_le_right r_U (min δ₀ δ₀x),
      min_le_left δ₀ δ₀x, hδ₀_r₀], ha_r₁.2.trans hr₀⟩
  have ha_δ₀ : a ∈ Ioo (-δ₀) 0 :=
    ⟨by linarith [ha_r₁.1, min_le_left m₁ r_c, min_le_right r_U (min δ₀ δ₀x), min_le_left δ₀ δ₀x],
      ha_r₁.2⟩
  let Z : Set ℝ := {z ∈ Icc a 0 | returnDiff F z = 0}
  have hIcc_sub : Icc a 0 ⊆ Ioo (-r₀) r₀ := fun z hz ↦
    ⟨ha_r₀.1.trans_le hz.1, hz.2.trans_lt hr₀⟩
  have hZ_closed : IsClosed Z := by
    have hcont_sub : Continuous (fun z : Icc a 0 ↦ returnDiff F z.1) :=
      continuousOn_iff_continuous_domRestrict.mp (hchi_cont.mono hIcc_sub)
    have hZ_sub : IsClosed {z : Icc a 0 | returnDiff F z.1 = 0} :=
      isClosed_singleton.preimage hcont_sub
    have hZ_eq : Subtype.val '' {z : Icc a 0 | returnDiff F z.1 = 0} = Z := by
      ext z; simp [Z, and_comm]
    rw [← hZ_eq]
    exact isClosed_Icc.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hZ_sub
  have hZ_ne : Z.Nonempty := ⟨0, ⟨ha_r₁.2.le, le_rfl⟩, returnDiff_zero F⟩
  have hZ_bdd : BddBelow Z := ⟨a, fun _ hz ↦ hz.1.1⟩
  let b := sInf Z
  have hb_mem : b ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have hab : a < b := lt_of_le_of_ne hb_mem.1.1 fun hEq ↦ hchi_a_ne (hEq ▸ hb_mem.2)
  have hnz_Ico : ∀ z ∈ Ico a b, returnDiff F z ≠ 0 := fun z hz h0 ↦
    not_lt_of_ge (csInf_le hZ_bdd ⟨⟨hz.1, hz.2.le.trans hb_mem.1.2⟩, h0⟩) hz.2
  have h_same_sign : (∀ z ∈ Ico a b, returnDiff F z < 0) ∨
      (∀ z ∈ Ico a b, 0 < returnDiff F z) := by
    rcases lt_or_gt_of_ne hchi_a_ne with hneg_a | hpos_a
    · left
      intro z hz
      by_contra hge
      have hge' : 0 ≤ returnDiff F z := not_lt.mp hge
      have hIcc_az : Icc a z ⊆ Ioo (-r₀) r₀ := fun w hw ↦
        hIcc_sub ⟨hw.1, hw.2.trans (hz.2.le.trans hb_mem.1.2)⟩
      obtain ⟨w, hw_mem, hw0⟩ := intermediate_value_Icc hz.1 (hchi_cont.mono hIcc_az)
        ⟨hneg_a.le, hge'⟩
      exact hnz_Ico w ⟨hw_mem.1, hw_mem.2.trans_lt hz.2⟩ hw0
    · right
      intro z hz
      by_contra hle
      have hle' : returnDiff F z ≤ 0 := not_lt.mp hle
      have hIcc_az : Icc a z ⊆ Ioo (-r₀) r₀ := fun w hw ↦
        hIcc_sub ⟨hw.1, hw.2.trans (hz.2.le.trans hb_mem.1.2)⟩
      obtain ⟨w, hw_mem, hw0⟩ := intermediate_value_Icc' hz.1 (hchi_cont.mono hIcc_az)
        ⟨hle', hpos_a.le⟩
      exact hnz_Ico w ⟨hw_mem.1, hw_mem.2.trans_lt hz.2⟩ hw0
  rcases h_same_sign with hneg | hpos
  · have ha_U : (a, (0 : ℝ)) ∈ U := hU_sub (by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      have ha_rU : |a| < r_U := by
        rw [abs_of_neg ha_r₁.2]
        linarith [ha_r₁.1, min_le_left m₁ r_c, min_le_left r_U (min δ₀ δ₀x)]
      exact ⟨by simpa [Real.norm_eq_abs] using ha_rU, by simpa using hr_U⟩)
    obtain ⟨T, hT, γ, hγ_sol, hγ0, hγ_per, _, _⟩ :=
      hperU (a, 0) ha_U (by simp [ha_r₁.2.ne])
    exact not_periodic_of_returnDiff_neg_on_Ico hFm hFf hR hδ₀ hδ₀_r₀ huniq_F' huniq_x'
      hu_mn hl_mn hu_anti hl_anti hu_inv hl_inv hu_arc hl_arc ha_δ₀ hab hb_mem.1.2
      hneg hb_mem.2 hT hγ_sol hγ0 hγ_per
  · have ha_rc : dist a 0 < r_c := by
      rw [Real.dist_eq, sub_zero, abs_of_neg ha_r₁.2]
      linarith [ha_r₁.1, min_le_right m₁ r_c]
    have hua_lt : upperReturnMap F a < m₁ := by
      have h1 := hrc_ball ha_rc
      rw [upperReturnMap_zero, Real.dist_eq, sub_zero] at h1
      exact (abs_lt.mp h1).2
    have hua_pos : 0 < upperReturnMap F a := (hu_mn ha_δ₀).1
    have hua_U : (upperReturnMap F a, (0 : ℝ)) ∈ U := hU_sub (by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      have h1 : |upperReturnMap F a| < r_U := by
        rw [abs_of_pos hua_pos]
        exact hua_lt.trans_le (min_le_left _ _)
      exact ⟨by simpa [Real.norm_eq_abs] using h1, by simpa using hr_U⟩)
    obtain ⟨T, hT, γ, hγ_sol, hγ0, hγ_per, _, _⟩ :=
      hperU (upperReturnMap F a, 0) hua_U (by simp [hua_pos.ne'])
    let a' := -upperReturnMap F a
    let b' := -upperReturnMap F b
    have ha'_d : a' ∈ Ioo (-δ₀x) 0 :=
      ⟨by linarith [hua_lt, min_le_right r_U (min δ₀ δ₀x), min_le_right δ₀ δ₀x],
        neg_lt_zero.mpr hua_pos⟩
    have hb_r₀ : b ∈ Ioo (-r₀) r₀ := ⟨ha_r₀.1.trans_le hab.le, hb_mem.1.2.trans_lt hr₀⟩
    have ha'b' : a' < b' := neg_lt_neg (hu_anti ha_r₀ hb_r₀ hab)
    have hb'0 : b' ≤ 0 := by
      rcases eq_or_lt_of_le hb_mem.1.2 with hb0 | hbneg
      · simp [b', hb0]
      · have hb_d : b ∈ Ioo (-δ₀) 0 := ⟨ha_δ₀.1.trans_le hab.le, hbneg⟩
        exact (neg_lt_zero.mpr (hu_mn hb_d).1).le
    have hneg' : ∀ w ∈ Ico a' b', returnDiff F.xFlip w < 0 := by
      intro w hw
      let y := -w
      have hy_pos : 0 < y := by dsimp [y, b'] at *; linarith [hw.2, hb'0]
      have hy_le : y ≤ upperReturnMap F a := by dsimp [y, a'] at *; linarith [hw.1]
      have hy_r₀ : y ∈ Ioo (-r₀) r₀ :=
        ⟨(neg_lt_zero.mpr hr₀).trans hy_pos, hy_le.trans_lt (hu_mn ha_δ₀).2⟩
      have hua_r₀ : upperReturnMap F a ∈ Ioo (-r₀) r₀ :=
        ⟨(neg_lt_zero.mpr hr₀).trans hua_pos, (hu_mn ha_δ₀).2⟩
      have h_u_ge : a ≤ upperReturnMap F y := by
        have h1 := hu_anti.antitoneOn hy_r₀ hua_r₀ hy_le
        rwa [hu_inv a ha_r₀] at h1
      have h_u_lt_b : upperReturnMap F y < b := by
        have hy_gt : upperReturnMap F b < y := by dsimp [y, b'] at *; linarith [hw.2]
        have hub_r₀ : upperReturnMap F b ∈ Ioo (-r₀) r₀ := by
          rcases eq_or_lt_of_le hb_mem.1.2 with hb0 | hbneg
          · rw [hb0, upperReturnMap_zero]; exact ⟨neg_lt_zero.mpr hr₀, hr₀⟩
          · have hb_d : b ∈ Ioo (-δ₀) 0 := ⟨ha_δ₀.1.trans_le hab.le, hbneg⟩
            have hub := hu_mn hb_d
            exact ⟨(neg_lt_zero.mpr hr₀).trans hub.1, hub.2⟩
        have h1 := hu_anti hub_r₀ hy_r₀ hy_gt
        rwa [hu_inv b hb_r₀] at h1
      have hz_Ico : upperReturnMap F y ∈ Ico a b := ⟨h_u_ge, h_u_lt_b⟩
      have hz_d : upperReturnMap F y ∈ Ioo (-δ₀) 0 :=
        ⟨ha_δ₀.1.trans_le h_u_ge, h_u_lt_b.trans_le hb_mem.1.2⟩
      have hchi_z := hpos _ hz_Ico
      rw [returnDiff_def, hu_inv y hy_r₀] at hchi_z
      have hlz_lt : lowerReturnMap F (upperReturnMap F y) < y := by linarith [hchi_z]
      have hlz_r₀ : lowerReturnMap F (upperReturnMap F y) ∈ Ioo (-r₀) r₀ := by
        have h1 := hl_mn hz_d
        exact ⟨(neg_lt_zero.mpr hr₀).trans h1.1, h1.2⟩
      have h2 := hl_anti hlz_r₀ hy_r₀ hlz_lt
      have hll_z : lowerReturnMap F (lowerReturnMap F (upperReturnMap F y)) =
          upperReturnMap F y :=
        hl_inv _ ⟨ha_r₀.1.trans_le h_u_ge, (h_u_lt_b.trans_le hb_mem.1.2).trans hr₀⟩
      rw [hll_z] at h2
      rw [returnDiff_xFlip, returnDiff_def]
      change -(upperReturnMap F y - lowerReturnMap F y) < 0
      linarith
    have hb'_zero : returnDiff F.xFlip b' = 0 := by
      rw [returnDiff_xFlip]
      rcases eq_or_lt_of_le hb_mem.1.2 with hb0 | hbneg
      · simp [b', hb0]
      · have hchib := hb_mem.2
        rw [returnDiff_def] at hchib
        have hub_eq : upperReturnMap F b = lowerReturnMap F b := by linarith
        have h1 : lowerReturnMap F (upperReturnMap F b) = b := by rw [hub_eq, hl_inv b hb_r₀]
        have h2 : upperReturnMap F (upperReturnMap F b) = b := hu_inv b hb_r₀
        rw [show -b' = upperReturnMap F b by dsimp [b']; ring, returnDiff_def, h1, h2]
        ring
    let η : ℝ → ℝ × ℝ := fun t ↦ (-(γ (-t)).1, (γ (-t)).2)
    have hη_sol : IsPiecewiseCrossingSol F.xFlip univ η := by
      have h1 : IsPiecewiseCrossingSol F.timeReverse univ (fun t ↦ γ (-t)) :=
        isPiecewiseCrossingSol_comp_neg_univ hγ_sol
      exact (@isPiecewiseCrossingSol_timeReverse_iff_xFlip F univ (fun t ↦ γ (-t))).mp h1
    have hη0 : η 0 = (a', 0) := by simp [η, hγ0, a']
    have hη_per : ∀ t, η (t + T) = η t := fun t ↦ by
      dsimp [η]
      rw [show -(t + T) = (-t - T) by ring]
      calc (-(γ (-t - T)).1, (γ (-t - T)).2) =
          (-(γ (-t - T + T)).1, (γ (-t - T + T)).2) := by rw [hγ_per (-t - T)]
      _ = (-(γ (-t)).1, (γ (-t)).2) := by ring_nf
    have huniq_xx : ∀ {T : ℝ} {g h : ℝ → ℝ × ℝ}, 0 ≤ T →
        IsPiecewiseCrossingSol F.xFlip.xFlip (Icc 0 T) g →
        IsPiecewiseCrossingSol F.xFlip.xFlip (Icc 0 T) h →
        g 0 = h 0 → (∀ t ∈ Icc 0 T, g t ∈ ball (0 : ℝ × ℝ) R) →
        (∀ t ∈ Ico 0 T, g t ≠ (0, 0)) → ∀ t ∈ Icc 0 T, g t = h t := by
      intro T g h hT hg hh h0 hb hnz
      rw [PlanarSwitchedField.xFlip_xFlip] at hg hh
      exact huniq_F' hT hg hh h0 hb hnz
    exact not_periodic_of_returnDiff_neg_on_Ico hFm.xFlip hFf_x hR hδ₀x hδ₀x_r₀x
      huniq_x' huniq_xx hu_mnx hl_mnx hu_antix hl_antix hu_invx hl_invx hu_arcx hl_arcx
      ha'_d ha'b' hb'0 hneg' hb'_zero hT hη_sol hη0 hη_per

/-- Characterization of local sewed centres for `C¹_*` forward sewed focuses via the return
difference function `χ = σ⁺ - σ⁻`. -/
theorem isLocalSewedCentre_iff_eventually_returnDiff_zero {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin 1 F) (hFf : IsForwardSewedFocus F) :
    IsLocalSewedCentre F ↔ ∀ᶠ x in 𝓝 (0 : ℝ), returnDiff F x = 0 :=
  ⟨eventually_returnDiff_zero_of_isLocalSewedCentre hFm hFf,
    isLocalSewedCentre_of_returnDiff_eventually_zero hFm hFf⟩

private lemma harmonicSewedFocus_upper_arc {x : ℝ} (hx : x < 0) :
    UpperArcConnects harmonicSewedFocusField x (-x) := by
  let T := 2 * (-x)
  let γ : ℝ → ℝ × ℝ := fun t ↦ (x + t, x ^ 2 - (x + t) ^ 2)
  have hT : 0 < T := by linarith
  have hu_eq : harmonicSewedFocusField.upperVec = fun z : ℝ × ℝ ↦ (1, -2 * z.1) := rfl
  refine ⟨0, T, γ, ⟨hT, by fun_prop, fun t ht ↦ ?_, by simp [γ], by simp [γ, T]; ring⟩,
    fun _ _ ↦ by rw [hu_eq]; fun_prop,
    by simp [γ], by ext <;> simp [γ, T] <;> ring⟩
  refine ⟨?_, ?_⟩
  · have h1 : x < x + t := by linarith [ht.1]
    have h2 : x + t < -x := by dsimp [T] at ht; linarith [ht.2]
    nlinarith
  · have hd1 : HasDerivAt (fun s ↦ x + s) 1 t := by simpa using (hasDerivAt_id t).const_add x
    have hd2 : HasDerivAt (fun s ↦ x ^ 2 - (x + s) ^ 2) (-2 * (x + t)) t := by
      have hp := (hd1.pow 2).const_sub (x ^ 2)
      refine hp.congr_deriv ?_
      ring
    exact (hd1.prodMk hd2).congr_deriv (by rw [hu_eq])

private lemma harmonicSewedFocus_lower_arc {x : ℝ} (hx : 0 < x) :
    LowerArcConnects harmonicSewedFocusField x (-x) := by
  let T := 2 * x
  let γ : ℝ → ℝ × ℝ := fun t ↦ (x - t, -(x ^ 2 - (x - t) ^ 2))
  have hT : 0 < T := by linarith
  have hl_eq : harmonicSewedFocusField.lowerVec = fun z : ℝ × ℝ ↦ (-1, -2 * z.1) := rfl
  refine ⟨0, T, γ, ⟨hT, by fun_prop, fun t ht ↦ ?_, by simp [γ], by simp [γ, T]; ring⟩,
    fun _ _ ↦ by rw [hl_eq]; fun_prop,
    by simp [γ], by ext <;> simp [γ, T] <;> ring⟩
  refine ⟨?_, ?_⟩
  · have h1 : -x < x - t := by dsimp [T] at ht; linarith [ht.2]
    have h2 : x - t < x := by linarith [ht.1]
    nlinarith
  · have hd1 : HasDerivAt (fun s ↦ x - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub x
    have hd2 : HasDerivAt (fun s ↦ -(x ^ 2 - (x - s) ^ 2)) (-2 * (x - t)) t := by
      have hp := ((hd1.pow 2).const_sub (x ^ 2)).neg
      refine hp.congr_deriv ?_
      ring
    exact (hd1.prodMk hd2).congr_deriv (by rw [hl_eq])

/-- Exact global return maps (`σ⁺(x) = σ⁻(x) = -x`, `χ(x) = 0`) and local sewed-centre property
for `harmonicSewedFocusField`. -/
theorem harmonicSewedFocus_isLocalSewedCentre :
    (∀ x : ℝ, upperReturnMap harmonicSewedFocusField x = -x) ∧
    (∀ x : ℝ, lowerReturnMap harmonicSewedFocusField x = -x) ∧
    (∀ x : ℝ, returnDiff harmonicSewedFocusField x = 0) ∧
    IsLocalSewedCentre harmonicSewedFocusField := by
  have hu_all : ∀ x : ℝ, upperReturnMap harmonicSewedFocusField x = -x := by
    intro x
    rcases lt_trichotomy x 0 with hxn | rfl | hxp
    · exact (upperReturnMap_eq_of_connects hxn (neg_pos.mpr hxn)
        (harmonicSewedFocus_upper_arc hxn)).1
    · simp
    · exact (upperReturnMap_eq_of_connects (neg_lt_zero.mpr hxp) hxp
        (by simpa using harmonicSewedFocus_upper_arc (neg_lt_zero.mpr hxp))).2
  have hl_all : ∀ x : ℝ, lowerReturnMap harmonicSewedFocusField x = -x := by
    intro x
    rcases lt_trichotomy x 0 with hxn | rfl | hxp
    · exact (lowerReturnMap_eq_of_connects (neg_pos.mpr hxn) hxn
        (by simpa using harmonicSewedFocus_lower_arc (neg_pos.mpr hxn))).2
    · simp
    · exact (lowerReturnMap_eq_of_connects hxp (neg_lt_zero.mpr hxp)
        (harmonicSewedFocus_lower_arc hxp)).1
  have hchi_all : ∀ x : ℝ, returnDiff harmonicSewedFocusField x = 0 := fun x ↦ by
    rw [returnDiff_def, hu_all, hl_all, sub_self]
  have hFm : IsCkStarNearOrigin 1 harmonicSewedFocusField :=
    (harmonicSewedFocusField_witness.1.of_le (by simp)).isCkStarNearOrigin
  have hFf : IsForwardSewedFocus harmonicSewedFocusField := by
    rcases harmonicSewedFocusField_witness.2.1 with h | h
    · exact h.isForwardSewedFocus
    · exfalso
      have h1 := h.1
      have hp : harmonicSewedFocusField.pPlus (0, 0) = 1 := rfl
      simp only [PlanarSwitchedField.timeReverse_pPlus, hp] at h1
      linarith
  exact ⟨hu_all, hl_all, hchi_all, isLocalSewedCentre_of_returnDiff_eventually_zero hFm hFf
    (Eventually.of_forall hchi_all)⟩

end Papers.arxiv_2306_09743
