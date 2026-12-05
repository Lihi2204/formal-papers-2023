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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2306_09743.ForwardUniqueness

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.PSeries
import Papers.arxiv_2306_09743.ReturnMap

/-!
# Infinite-Time Approach to the Sewed Focus

Proves infinite-time approach to the origin under quadratic bounds on the Bautin-Leontovich
return difference `χ = σ⁺ - σ⁻` (`approachesOriginInInfiniteTimeOn_of_returnDiff_bounds`
and `approachesOriginInInfiniteTimeOn_timeReverse_of_returnDiff_bounds`), and establishes
Theorem `thm:strong`: if `χ` is `C^{2p}` near `0` (`p ≥ 1`, `2p ≤ k`) with `χ^{(s)}(0) = 0` for
`1 ≤ s < 2p` and `χ^{(2p)}(0) ≠ 0`, then local trajectories approach `(0, 0)` in infinite time as
`t → +∞` when `χ^{(2p)}(0) < 0` and as `t → -∞` when `χ^{(2p)}(0) > 0`.

## Main declarations

* `approachesOriginInInfiniteTimeOn_of_returnDiff_bounds`: infinite-time forward approach
  when `-C x² ≤ returnDiff F x < 0` on a punctured neighborhood of `0` and `lowerReturnMap F`
  satisfies a linear lower bound near `0⁺`.
* `approachesOriginInInfiniteTimeOn_timeReverse_of_returnDiff_bounds`: infinite-time backward
  approach when `0 < returnDiff F x ≤ C x²` on a punctured neighborhood of `0` and
  `lowerReturnMap F` satisfies a linear upper bound near `0⁻`.
* `orientedField`: time-orientation normalization aligning any `IsSewedFocus` with
  Eq. (3).
* `thm_strong_of_forward`, `thm_strong`: Theorem `thm:strong` for forward and general
  `C^k_*` sewed focuses.

## Source correspondence

* Section 2 (infinite-time divergence comparison, Eq. (10)-based argument) and Section 3,
  Theorem `thm:strong`, of `sewedfocusv6.tex` (`arXiv:2306.09743v1`).

## Formalization notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff Nat

namespace Papers.arxiv_2306_09743

/-! ### 1. Infinite Forward-Time Gluing, Arc Comparison, and Quadratic Divergence -/

private lemma exists_nat_gt_tendsto {S : ℕ → ℝ} (hS_tend : Tendsto S atTop atTop) (t : ℝ) :
    ∃ n : ℕ, t < S n := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hS_tend) (t + 1)
  exact ⟨N, by linarith [hN N le_rfl]⟩

private lemma isPiecewiseCrossingSol_Ici_of_eqOn_Icc {F : PlanarSwitchedField}
    {S : ℕ → ℝ} (hS_tend : Tendsto S atTop atTop) {pref : ℕ → ℝ → ℝ × ℝ}
    (hpref_sol : ∀ n : ℕ, IsPiecewiseCrossingSol F (Icc 0 (S n)) (pref n))
    (hpref_agree : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ t ∈ Icc 0 (S m), pref n t = pref m t) :
    ∃ γ : ℝ → ℝ × ℝ, IsPiecewiseCrossingSol F (Ici 0) γ ∧
      ∀ n : ℕ, ∀ t ∈ Icc 0 (S n), γ t = pref n t := by
  classical
  let idx : ℝ → ℕ := fun t ↦ Nat.find (exists_nat_gt_tendsto hS_tend t)
  let γ : ℝ → ℝ × ℝ := fun t ↦ pref (idx t) t
  have hγ_eq : ∀ n : ℕ, ∀ t ∈ Icc 0 (S n), γ t = pref n t := fun n t ht ↦ by
    have hlt : t < S (idx t) := Nat.find_spec (exists_nat_gt_tendsto hS_tend t)
    dsimp [γ]
    rcases le_total n (idx t) with hle | hle
    · exact hpref_agree hle t ht
    · exact (hpref_agree hle t ⟨ht.1, hlt.le⟩).symm
  have hmem_nhds : ∀ t : ℝ, ∀ n : ℕ, t < S n → Icc 0 (S n) ∈ 𝓝[Ici 0] t := fun t n hn ↦ by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio (S n), Iio_mem_nhds hn, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
  refine ⟨γ, ⟨?_, ?_, ?_, ?_⟩, hγ_eq⟩
  · intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt_tendsto hS_tend t
    rw [ContinuousWithinAt, hγ_eq n t ⟨ht, hn.le⟩]
    exact (((hpref_sol n).1.continuousWithinAt ⟨ht, hn.le⟩).mono_left
      (nhdsWithin_le_iff.mpr (hmem_nhds t n hn))).congr'
      (Filter.eventually_of_mem (hmem_nhds t n hn) fun s hs ↦ (hγ_eq n s hs).symm)
  · intro t ht hy
    obtain ⟨n, hn⟩ := exists_nat_gt_tendsto hS_tend t
    have hgt : 0 < (pref n t).2 := by rwa [← hγ_eq n t ⟨ht, hn.le⟩]
    have hd := ((hpref_sol n).2.1 t ⟨ht, hn.le⟩ hgt).mono_of_mem_nhdsWithin (hmem_nhds t n hn)
    have hev := Filter.eventually_of_mem (hmem_nhds t n hn) fun s hs ↦ hγ_eq n s hs
    simpa [hγ_eq n t ⟨ht, hn.le⟩] using hd.congr_of_eventuallyEq hev (hγ_eq n t ⟨ht, hn.le⟩)
  · intro t ht hy
    obtain ⟨n, hn⟩ := exists_nat_gt_tendsto hS_tend t
    have hlt : (pref n t).2 < 0 := by rwa [← hγ_eq n t ⟨ht, hn.le⟩]
    have hd := ((hpref_sol n).2.2.1 t ⟨ht, hn.le⟩ hlt).mono_of_mem_nhdsWithin (hmem_nhds t n hn)
    have hev := Filter.eventually_of_mem (hmem_nhds t n hn) fun s hs ↦ hγ_eq n s hs
    simpa [hγ_eq n t ⟨ht, hn.le⟩] using hd.congr_of_eventuallyEq hev (hγ_eq n t ⟨ht, hn.le⟩)
  · intro t ht hy0 hne
    obtain ⟨n, hn⟩ := exists_nat_gt_tendsto hS_tend t
    have ht_mem : t ∈ Icc 0 (S n) := ⟨ht, hn.le⟩
    have hpy : (pref n t).2 = 0 := by rwa [← hγ_eq n t ht_mem]
    have hpne : pref n t ≠ (0, 0) := by rwa [← hγ_eq n t ht_mem]
    obtain ⟨ε, hε, hloc⟩ := (hpref_sol n).2.2.2 t ht_mem hpy hpne
    refine ⟨min ε (S n - t), lt_min hε (sub_pos.mpr hn), fun s hs hst hdist ↦ ?_⟩
    have hd_sn : s < S n := by
      have h1 : dist s t < S n - t := hdist.trans_le (min_le_right _ _)
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    rw [hγ_eq n s ⟨hs, hd_sn.le⟩]
    exact hloc s ⟨hs, hd_sn.le⟩ hst (hdist.trans_le (min_le_left _ _))

private lemma glue_infinite_turns {F : PlanarSwitchedField} {R : ℝ}
    {x_seq : ℕ → ℝ} {T_turn S_pos : ℕ → ℝ} {α : ℕ → ℝ → ℝ × ℝ}
    (hS0 : S_pos 0 = 0) (hS_succ : ∀ n : ℕ, S_pos (n + 1) = S_pos n + T_turn n)
    (hx_pos : ∀ n : ℕ, 0 < x_seq n)
    (hα_spec : ∀ n : ℕ, 0 < T_turn n ∧
      IsPiecewiseCrossingSol F (Icc 0 (T_turn n)) (α n) ∧
      α n 0 = (x_seq n, 0) ∧ α n (T_turn n) = (x_seq (n + 1), 0) ∧
      ∀ t ∈ Icc 0 (T_turn n), α n t ∈ ball (0 : ℝ × ℝ) R ∧ α n t ≠ (0, 0))
    (hS_tend : Tendsto S_pos atTop atTop) :
    ∃ γ_pos : ℝ → ℝ × ℝ, IsPiecewiseCrossingSol F (Ici 0) γ_pos ∧
      γ_pos 0 = (x_seq 0, 0) ∧
      (∀ t ≥ 0, γ_pos t ∈ ball (0 : ℝ × ℝ) R ∧ γ_pos t ≠ (0, 0)) ∧
      (∀ n : ℕ, ∀ t ∈ Icc (S_pos n) (S_pos (n + 1)), γ_pos t = α n (t - S_pos n)) := by
  classical
  have hS_strict : StrictMono S_pos := strictMono_nat_of_lt_succ fun n ↦ by
    rw [hS_succ]; linarith [(hα_spec n).1]
  let pref : ℕ → ℝ → ℝ × ℝ := by
    classical
    exact Nat.rec (fun _ ↦ (x_seq 0, 0)) fun n p t ↦
      if t ≤ S_pos n then p t else α n (t - S_pos n)
  have hpref_props : ∀ n : ℕ, IsPiecewiseCrossingSol F (Icc 0 (S_pos n)) (pref n) ∧
      pref n 0 = (x_seq 0, 0) ∧ pref n (S_pos n) = (x_seq n, 0) ∧
      (∀ t ∈ Icc 0 (S_pos n), pref n t ∈ ball (0 : ℝ × ℝ) R ∧ pref n t ≠ (0, 0)) := by
    intro n
    induction n with
    | zero =>
      have h0_mem : (x_seq 0, (0 : ℝ)) ∈ ball (0 : ℝ × ℝ) R ∧ (x_seq 0, (0 : ℝ)) ≠ (0, 0) :=
        (hα_spec 0).2.2.1 ▸ (hα_spec 0).2.2.2.2 0 ⟨le_rfl, (hα_spec 0).1.le⟩
      rw [hS0]
      refine ⟨?_, rfl, rfl, fun _ _ ↦ h0_mem⟩
      refine ⟨continuousOn_const, fun _ _ hy ↦ by exfalso; exact lt_irrefl 0 hy,
        fun _ _ hy ↦ by exfalso; exact lt_irrefl 0 hy,
        fun t ht _ _ ↦ ⟨1, zero_lt_one, fun s hs hst _ ↦ ?_⟩⟩
      exfalso; exact hst (by linarith [ht.1, ht.2, hs.1, hs.2])
    | succ n ih =>
      have hSn_nn : 0 ≤ S_pos n := hS0 ▸ hS_strict.monotone (Nat.zero_le n)
      have hαn := hα_spec n
      have hsol := isPiecewiseCrossingSol_glue_Icc hSn_nn hαn.1.le ih.1 hαn.2.1
        (ih.2.2.1.trans hαn.2.2.1.symm) (by rw [ih.2.2.1])
        (by rw [ih.2.2.1]; exact fun h ↦ (hx_pos n).ne' (congrArg Prod.fst h))
      refine ⟨?_, ?_, ?_, fun t ht ↦ ?_⟩
      · simpa [hS_succ] using hsol
      · change (if (0 : ℝ) ≤ S_pos n then pref n 0 else α n (0 - S_pos n)) = (x_seq 0, 0)
        simp [hSn_nn, ih.2.1]
      · rw [hS_succ]
        have hnot : ¬ S_pos n + T_turn n ≤ S_pos n := by linarith [hαn.1]
        change (if S_pos n + T_turn n ≤ S_pos n then pref n (S_pos n + T_turn n)
          else α n (S_pos n + T_turn n - S_pos n)) = (x_seq (n + 1), 0)
        simp [hnot, hαn.2.2.2.1]
      · rw [hS_succ] at ht
        change (if t ≤ S_pos n then pref n t else α n (t - S_pos n)) ∈ ball (0 : ℝ × ℝ) R ∧
          (if t ≤ S_pos n then pref n t else α n (t - S_pos n)) ≠ (0, 0)
        by_cases hle : t ≤ S_pos n
        · simp only [hle, ↓reduceIte]; exact ih.2.2.2 t ⟨ht.1, hle⟩
        · simp only [hle, ↓reduceIte]
          exact hαn.2.2.2.2 (t - S_pos n) ⟨by linarith, by linarith [ht.2]⟩
  have hpref_succ : ∀ n : ℕ, ∀ t ∈ Icc 0 (S_pos n), pref (n + 1) t = pref n t := fun n t ht ↦ by
    change (if t ≤ S_pos n then pref n t else α n (t - S_pos n)) = pref n t
    simp [ht.2]
  have hpref_agree : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ t ∈ Icc 0 (S_pos m), pref n t = pref m t := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step k hk ih =>
      intro t ht
      exact (hpref_succ k t ⟨ht.1, ht.2.trans (hS_strict.monotone hk)⟩).trans (ih t ht)
  obtain ⟨γ_pos, hγ_pos_sol, hγ_pos_eq⟩ :=
    isPiecewiseCrossingSol_Ici_of_eqOn_Icc hS_tend (fun n ↦ (hpref_props n).1) hpref_agree
  refine ⟨γ_pos, hγ_pos_sol, ?_, fun t ht ↦ ?_, fun n t ht ↦ ?_⟩
  · rw [hγ_pos_eq 0 0 ⟨le_rfl, hS0.ge⟩]; exact (hpref_props 0).2.1
  · obtain ⟨n, hn⟩ := exists_nat_gt_tendsto hS_tend t
    rw [hγ_pos_eq n t ⟨ht, hn.le⟩]
    exact (hpref_props n).2.2.2 t ⟨ht, hn.le⟩
  · have hnn : 0 ≤ S_pos n := hS0 ▸ hS_strict.monotone (Nat.zero_le n)
    rw [hγ_pos_eq (n + 1) t ⟨hnn.trans ht.1, ht.2⟩]
    change (if t ≤ S_pos n then pref n t else α n (t - S_pos n)) = α n (t - S_pos n)
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [(hpref_props n).2.2.1, (hα_spec n).2.2.1]
    · simp [hlt.not_ge]

private lemma orbitArc_eq_of_ball {F : PlanarSwitchedField} {R : ℝ}
    (huniq : ∀ {T : ℝ} {g h : ℝ → ℝ × ℝ}, 0 ≤ T →
      IsPiecewiseCrossingSol F (Icc 0 T) g → IsPiecewiseCrossingSol F (Icc 0 T) h →
      g 0 = h 0 → (∀ t ∈ Icc 0 T, g t ∈ ball (0 : ℝ × ℝ) R) →
      (∀ t ∈ Ico 0 T, g t ≠ (0, 0)) → ∀ t ∈ Icc 0 T, g t = h t)
    {τ τ' : ℝ} {γ γ' : ℝ → ℝ × ℝ}
    (hτ : 0 < τ) (hτ' : 0 < τ')
    (hsol : IsPiecewiseCrossingSol F (Icc 0 τ) γ)
    (hsol' : IsPiecewiseCrossingSol F (Icc 0 τ') γ')
    (hin : ∀ t ∈ Ioo 0 τ, (γ t).2 ≠ 0) (hin' : ∀ t ∈ Ioo 0 τ', (γ' t).2 ≠ 0)
    (hT0 : (γ τ).2 = 0) (hT0' : (γ' τ').2 = 0)
    (h0 : γ 0 = γ' 0) (hx0 : γ 0 ≠ (0, 0))
    (hb : ∀ t ∈ Icc 0 τ, γ t ∈ ball (0 : ℝ × ℝ) R) :
    τ = τ' ∧ ∀ t ∈ Icc 0 τ, γ t = γ' t := by
  let m := min τ τ'
  have hm : 0 ≤ m := le_min hτ.le hτ'.le
  have hnz : ∀ t ∈ Ico 0 m, γ t ≠ (0, 0) := fun t ht h0_pt ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hx0 h0_pt
    · exact hin t ⟨ht0, ht.2.trans_le (min_le_left _ _)⟩ (congrArg Prod.snd h0_pt)
  have h_eq := huniq hm (isPiecewiseCrossingSol_mono hsol (Icc_subset_Icc_right (min_le_left _ _)))
    (isPiecewiseCrossingSol_mono hsol' (Icc_subset_Icc_right (min_le_right _ _))) h0
    (fun t ht ↦ hb t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩) hnz
  have hτ_eq : τ = τ' := by
    rcases lt_trichotomy τ τ' with hlt | heq | hgt
    · have h_at := h_eq τ ⟨hτ.le, (min_eq_left hlt.le).ge⟩
      exact absurd (by rw [← h_at]; exact hT0) (hin' τ ⟨hτ, hlt⟩)
    · exact heq
    · have h_at := h_eq τ' ⟨hτ'.le, (min_eq_right hgt.le).ge⟩
      exact absurd (by rw [h_at]; exact hT0') (hin τ' ⟨hτ', hgt⟩)
  refine ⟨hτ_eq, fun t ht ↦ h_eq t ⟨ht.1, ?_⟩⟩
  simp only [m, ← hτ_eq, min_self]
  exact ht.2

private lemma quad_seq_sum_diverges {x_seq : ℕ → ℝ} {B : ℝ} (hB : 0 < B)
    (hx0 : 0 < x_seq 0) (hx0_ub : x_seq 0 < 1 / (2 * B))
    (hdec : ∀ n : ℕ, x_seq (n + 1) < x_seq n)
    (hstep : ∀ n : ℕ, x_seq n - B * x_seq n ^ 2 ≤ x_seq (n + 1)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, x_seq n) atTop atTop := by
  have hx_ub : ∀ n : ℕ, x_seq n < 1 / (2 * B) := fun n ↦ by
    induction n with
    | zero => exact hx0_ub
    | succ n ih => exact (hdec n).trans ih
  let v : ℕ → ℝ := fun n ↦ x_seq 0 / (2 * ((n : ℝ) + 1))
  have hv_lt : ∀ n : ℕ, v n < x_seq n := by
    intro n
    induction n with
    | zero =>
      dsimp [v]
      simp only [Nat.cast_zero, zero_add, mul_one]
      linarith
    | succ n ih =>
      have hv_pos : 0 < v n := by dsimp [v]; positivity
      have hquad : v n - B * v n ^ 2 < x_seq n - B * x_seq n ^ 2 := by
        have hsum : B * (v n + x_seq n) < 1 := by
          have h1 : v n + x_seq n < 2 * x_seq n := by linarith
          have h2 : 2 * x_seq n < 1 / B := by
            have hxn := hx_ub n
            rw [lt_div_iff₀ (by positivity)] at hxn
            rw [lt_div_iff₀ hB]; linarith
          rw [lt_div_iff₀ hB] at h2
          have h3 : B * (v n + x_seq n) < B * (2 * x_seq n) := mul_lt_mul_of_pos_left h1 hB
          linarith
        have hdiff : (x_seq n - B * x_seq n ^ 2) - (v n - B * v n ^ 2) =
            (x_seq n - v n) * (1 - B * (v n + x_seq n)) := by ring
        have hpos : 0 < (x_seq n - v n) * (1 - B * (v n + x_seq n)) :=
          mul_pos (sub_pos.mpr ih) (sub_pos.mpr hsum)
        linarith
      have hv_step : v (n + 1) ≤ v n - B * v n ^ 2 := by
        dsimp [v]
        have hBx : B * x_seq 0 < 1 / 2 := by
          rw [lt_div_iff₀ (by positivity)] at hx0_ub; linarith
        have hnum : B * x_seq 0 * (((n + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((n : ℝ) + 1) := by
          have hle1 : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
          rw [hle1]; nlinarith
        have hdiff : (x_seq 0 / (2 * ((n : ℝ) + 1)) - B * (x_seq 0 / (2 * ((n : ℝ) + 1))) ^ 2) -
            x_seq 0 / (2 * (((n + 1 : ℕ) : ℝ) + 1)) =
            x_seq 0 * (2 * ((n : ℝ) + 1) - B * x_seq 0 * (((n + 1 : ℕ) : ℝ) + 1)) /
              (4 * ((n : ℝ) + 1) ^ 2 * (((n + 1 : ℕ) : ℝ) + 1)) := by
          push_cast; field_simp; ring
        have hnonneg : 0 ≤ x_seq 0 * (2 * ((n : ℝ) + 1) - B * x_seq 0 * (((n + 1 : ℕ) : ℝ) + 1)) /
            (4 * ((n : ℝ) + 1) ^ 2 * (((n + 1 : ℕ) : ℝ) + 1)) :=
          div_nonneg (mul_nonneg hx0.le (sub_nonneg.mpr hnum)) (by positivity)
        linarith
      exact hv_step.trans_lt (hquad.trans_le (hstep n))
  have hv_tend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, v n) atTop atTop := by
    have hmul : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, v n) =
        fun N : ℕ ↦ (x_seq 0 / 2) * ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1) := by
      ext N; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_; dsimp [v]; field_simp
    rw [hmul]
    exact Tendsto.const_mul_atTop (by positivity) Real.tendsto_sum_range_one_div_nat_succ_atTop
  exact tendsto_atTop_mono (fun N ↦ Finset.sum_le_sum fun n _ ↦ (hv_lt n).le) hv_tend

private lemma exists_entry_to_posX {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin 1 F) (hFf : IsForwardSewedFocus F)
    {R r₀ δ₀ δ_cap δ₁ : ℝ} (hδ₀_r₀ : δ₀ ≤ r₀) (hr₀_R : r₀ < R)
    (hδ_cap_le : δ_cap ≤ δ₀) (hδ₁ : 0 < δ₁) (hδ₁_le : δ₁ ≤ δ_cap)
    (hu_maps : MapsTo (upperReturnMap F) (Ioo (-δ₁) 0) (Ioo 0 δ_cap))
    (hu_arc : ∀ x ∈ Ioo (-r₀) 0, ∃ T > 0, ∃ γ : ℝ → ℝ × ℝ, IsUpperOrbitArc F 0 T γ ∧
      γ 0 = (x, 0) ∧ γ T = (upperReturnMap F x, 0) ∧
      (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) R) ∧
      (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 F.upperVec (γ t)) ∧
      (upperReturnMap F x - x) / (2 * F.pPlus (0, 0)) ≤ T ∧
      T ≤ (upperReturnMap F x - x) / (F.pPlus (0, 0) / 2)) :
    ∃ ρ > 0, ∀ z₀ ∈ ball (0 : ℝ × ℝ) ρ, z₀ ≠ (0, 0) →
      ∃ T ≥ 0, ∃ x₀ ∈ Ioo 0 δ_cap, ∃ γ : ℝ → ℝ × ℝ,
        IsPiecewiseCrossingSol F (Icc 0 T) γ ∧
        γ 0 = z₀ ∧ γ T = (x₀, 0) ∧
        (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) R ∧ γ t ≠ (0, 0)) := by
  have hδ₁_R : δ₁ < R := ((hδ₁_le.trans hδ_cap_le).trans hδ₀_r₀).trans_lt hr₀_R
  obtain ⟨ρ₁, hρ₁, hup⟩ := exists_upperHalfPlane_entry hFm hFf hδ₁
  obtain ⟨ρ₂, hρ₂, hlo⟩ := exists_lowerHalfPlane_entry hFm hFf hδ₁
  let ρ := min δ₁ (min ρ₁ ρ₂)
  refine ⟨ρ, lt_min hδ₁ (lt_min hρ₁ hρ₂), fun z₀ hz hne ↦ ?_⟩
  rcases lt_trichotomy z₀.2 0 with hyneg | hy0 | hypos
  · have hz2 : (z₀.1, z₀.2) ∈ ball (0 : ℝ × ℝ) ρ₂ :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz
    obtain ⟨T₁, hT₁, x₁, hx₁, γ₁, hcont₁, hin₁, hg₁0, hg₁T, hball₁, _⟩ :=
      hlo z₀.1 z₀.2 hz2 hyneg
    have hsol₁ := isPiecewiseCrossingSol_of_halfPlaneEntry hT₁ hcont₁ (by rw [hg₁T]) (Or.inr hin₁)
    have hx₁_r₀ : x₁ ∈ Ioo (-r₀) 0 :=
      ⟨by linarith [hx₁.1, hδ₁_le, hδ_cap_le, hδ₀_r₀], hx₁.2⟩
    have hx₀_mem : upperReturnMap F x₁ ∈ Ioo 0 δ_cap := hu_maps hx₁
    obtain ⟨T₂, hT₂, γ₂, hγ₂, hg₂0, hg₂T, hball₂, _, _, _⟩ := hu_arc x₁ hx₁_r₀
    let γ : ℝ → ℝ × ℝ := fun t ↦ if t ≤ T₁ then γ₁ t else γ₂ (t - T₁)
    refine ⟨T₁ + T₂, by linarith, upperReturnMap F x₁, hx₀_mem, γ,
      isPiecewiseCrossingSol_glue_Icc hT₁.le hT₂.le hsol₁
        (isPiecewiseCrossingSol_of_isUpperOrbitArc hγ₂) (hg₁T.trans hg₂0.symm) (by rw [hg₁T])
        (by rw [hg₁T]; exact fun h ↦ hx₁.2.ne (congrArg Prod.fst h)),
      by simp [γ, hT₁.le, hg₁0],
      by dsimp [γ]; simp [show ¬ T₁ + T₂ ≤ T₁ by linarith, hg₂T],
      fun t ht ↦ ?_⟩
    by_cases hle : t ≤ T₁
    · dsimp only [γ]; simp only [hle, ↓reduceIte]
      refine ⟨ball_subset_ball hδ₁_R.le (hball₁ t ⟨ht.1, hle⟩), fun h0 ↦ ?_⟩
      rcases eq_or_lt_of_le hle with rfl | htlt
      · rw [hg₁T] at h0; exact hx₁.2.ne (congrArg Prod.fst h0)
      · have hy := (hin₁ t ⟨ht.1, htlt⟩).1
        rw [h0] at hy; exact lt_irrefl 0 hy
    · have ht₂ : t - T₁ ∈ Icc 0 T₂ := ⟨by linarith, by linarith [ht.2]⟩
      dsimp only [γ]; simp only [hle, ↓reduceIte]
      refine ⟨hball₂ (t - T₁) ht₂, fun h0 ↦ ?_⟩
      rcases eq_or_lt_of_le ht₂.2 with heq | htlt
      · rw [heq, hg₂T] at h0
        exact hx₀_mem.1.ne' (congrArg Prod.fst h0)
      · have hy := (hγ₂.2.2.1 (t - T₁) ⟨by linarith, htlt⟩).1
        rw [h0] at hy; exact lt_irrefl 0 hy
  · have hx_ne : z₀.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 hy0)
    have hzx : z₀.1 ∈ Ioo (-δ₁) δ₁ := by
      have hz' := ball_subset_ball (min_le_left _ _) hz
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz'
      simpa [Real.norm_eq_abs] using abs_lt.mp hz'.1
    rcases lt_or_gt_of_ne hx_ne with hxn | hxp
    · have hx₁_r₀ : z₀.1 ∈ Ioo (-r₀) 0 :=
        ⟨by linarith [hzx.1, hδ₁_le, hδ_cap_le, hδ₀_r₀], hxn⟩
      have hx₀_mem : upperReturnMap F z₀.1 ∈ Ioo 0 δ_cap := hu_maps ⟨hzx.1, hxn⟩
      obtain ⟨T₂, hT₂, γ₂, hγ₂, hg₂0, hg₂T, hball₂, _, _, _⟩ := hu_arc z₀.1 hx₁_r₀
      refine ⟨T₂, hT₂.le, upperReturnMap F z₀.1, hx₀_mem, γ₂,
        isPiecewiseCrossingSol_of_isUpperOrbitArc hγ₂,
        by rw [hg₂0]; exact Prod.ext rfl hy0.symm, hg₂T, fun t ht ↦ ⟨hball₂ t ht, fun h0 ↦ ?_⟩⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [hg₂0] at h0
        exact hne (Prod.ext (Prod.mk.inj h0).1 hy0)
      · rcases eq_or_lt_of_le ht.2 with rfl | htT
        · rw [hg₂T] at h0; exact hx₀_mem.1.ne' (congrArg Prod.fst h0)
        · exact (hγ₂.2.2.1 t ⟨ht0, htT⟩).1.ne' (congrArg Prod.snd h0)
    · refine ⟨0, le_rfl, z₀.1, ⟨hxp, hzx.2.trans_le hδ₁_le⟩, fun _ ↦ z₀, ?_, rfl,
        Prod.ext rfl hy0, fun _ _ ↦ ⟨ball_subset_ball ((min_le_left _ _).trans hδ₁_R.le) hz, hne⟩⟩
      refine ⟨continuousOn_const, fun _ _ hy ↦ by exfalso; linarith,
        fun _ _ hy ↦ by exfalso; linarith, fun t ht _ _ ↦ ⟨1, zero_lt_one, fun s hs hst _ ↦ ?_⟩⟩
      exfalso; exact hst (by linarith [ht.1, ht.2, hs.1, hs.2])
  · have hz1 : (z₀.1, z₀.2) ∈ ball (0 : ℝ × ℝ) ρ₁ :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz
    obtain ⟨T₁, hT₁, x₁, hx₁, γ₁, hcont₁, hin₁, hg₁0, hg₁T, hball₁, _⟩ :=
      hup z₀.1 z₀.2 hz1 hypos
    refine ⟨T₁, hT₁.le, x₁, ⟨hx₁.1, hx₁.2.trans_le hδ₁_le⟩, γ₁,
      isPiecewiseCrossingSol_of_halfPlaneEntry hT₁ hcont₁ (by rw [hg₁T]) (Or.inl hin₁),
      by simpa using hg₁0, hg₁T, fun t ht ↦ ⟨ball_subset_ball hδ₁_R.le (hball₁ t ht), fun h0 ↦ ?_⟩⟩
    rcases eq_or_lt_of_le ht.2 with rfl | htT
    · rw [hg₁T] at h0; exact hx₁.1.ne' (congrArg Prod.fst h0)
    · exact (hin₁ t ⟨ht.1, htT⟩).1.ne' (congrArg Prod.snd h0)

/-! ### 2. Infinite-Time Approach under Quadratic Bounds on `χ` -/

private lemma tail_tendsto_zero {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin 1 F) (hFf : IsForwardSewedFocus F) {R : ℝ} (hR : 0 < R)
    (huniq_R : ∀ {T : ℝ} {g h : ℝ → ℝ × ℝ}, 0 ≤ T →
      IsPiecewiseCrossingSol F (Icc 0 T) g → IsPiecewiseCrossingSol F (Icc 0 T) h →
      g 0 = h 0 → (∀ t ∈ Icc 0 T, g t ∈ ball (0 : ℝ × ℝ) R) →
      (∀ t ∈ Ico 0 T, g t ≠ (0, 0)) → ∀ t ∈ Icc 0 T, g t = h t)
    {x_seq : ℕ → ℝ} (hx_pos : ∀ n : ℕ, 0 < x_seq n) (hx_tend : Tendsto x_seq atTop (𝓝 0))
    {τ_lo τ_up T_turn S_pos : ℕ → ℝ} {γ_lo γ_up α : ℕ → ℝ → ℝ × ℝ}
    (hT_eq : ∀ n : ℕ, T_turn n = τ_lo n + τ_up n)
    (hS0 : S_pos 0 = 0) (hS_succ : ∀ n : ℕ, S_pos (n + 1) = S_pos n + T_turn n)
    (hα_lo : ∀ n : ℕ, ∀ s : ℝ, s ≤ τ_lo n → α n s = γ_lo n s)
    (hα_up : ∀ n : ℕ, ∀ s : ℝ, ¬ s ≤ τ_lo n → α n s = γ_up n (s - τ_lo n))
    (hlo_spec : ∀ n : ℕ, 0 < τ_lo n ∧ IsLowerOrbitArc F 0 (τ_lo n) (γ_lo n) ∧
      γ_lo n 0 = (x_seq n, 0) ∧ γ_lo n (τ_lo n) = (lowerReturnMap F (x_seq n), 0) ∧
      (∀ t ∈ Icc 0 (τ_lo n), γ_lo n t ∈ ball (0 : ℝ × ℝ) R) ∧ lowerReturnMap F (x_seq n) < 0)
    (hup_spec : ∀ n : ℕ, 0 < τ_up n ∧ IsUpperOrbitArc F 0 (τ_up n) (γ_up n) ∧
      γ_up n 0 = (lowerReturnMap F (x_seq n), 0) ∧
      ∀ t ∈ Icc 0 (τ_up n), γ_up n t ∈ ball (0 : ℝ × ℝ) R)
    {γ_pos : ℝ → ℝ × ℝ} (hS_strict : StrictMono S_pos) (hS_tend : Tendsto S_pos atTop atTop)
    (hγ_pos_seg : ∀ n : ℕ, ∀ t ∈ Icc (S_pos n) (S_pos (n + 1)), γ_pos t = α n (t - S_pos n)) :
    Tendsto γ_pos atTop (𝓝 (0, 0)) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' := min ε R
  have hε' : 0 < ε' := lt_min hε hR
  obtain ⟨r_ε, δ_ε, hδ_ε, hδ_ε_rε, _, _, _, _, _, _, _, _, _, _,
    hl_cont_ε, _, _, _, _, _, _, _, _, hu_arc_ε, hl_arc_ε, _⟩ :=
    exists_returnDiff_props (le_refl 1) hFm hFf hε'
  have hr_ε : 0 < r_ε := hδ_ε.trans_le hδ_ε_rε
  have hl_tend_ε : Tendsto (lowerReturnMap F) (𝓝 0) (𝓝 0) := by
    simpa [lowerReturnMap_zero] using
      (hl_cont_ε.continuousAt (Ioo_mem_nhds (neg_lt_zero.mpr hr_ε) hr_ε)).tendsto
  obtain ⟨δ_w, hδ_w, hδ_w_sub⟩ := Metric.mem_nhds_iff.mp
    (hl_tend_ε.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hr_ε) hr_ε))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx_tend (min r_ε δ_w) (lt_min hr_ε hδ_w)
  have hα_small : ∀ n ≥ N, ∀ s ∈ Icc 0 (T_turn n), α n s ∈ ball (0 : ℝ × ℝ) ε' := by
    intro n hn s hs
    have hxn_ball : x_seq n ∈ ball (0 : ℝ) (min r_ε δ_w) := by simpa using hN n hn
    have hxn_pos : 0 < x_seq n := hx_pos n
    have hxn_lt : x_seq n < min r_ε δ_w := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hxn_pos] at hxn_ball; exact hxn_ball
    have hxn_rε : x_seq n ∈ Ioo 0 r_ε := ⟨hxn_pos, hxn_lt.trans_le (min_le_left _ _)⟩
    have hw_rε : lowerReturnMap F (x_seq n) ∈ Ioo (-r_ε) 0 :=
      ⟨(hδ_w_sub (ball_subset_ball (min_le_right _ _) hxn_ball)).1, (hlo_spec n).2.2.2.2.2⟩
    obtain ⟨hτ_lo, hγ_lo, hlo0, _, hlo_b, hwn_neg⟩ := hlo_spec n
    obtain ⟨hτ_up, hγ_up, hup0, hup_b⟩ := hup_spec n
    obtain ⟨τ'_lo, hτ'_lo, γ'_lo, hγ'_lo, hlo0', _, hlo_b', _, _, _⟩ :=
      hl_arc_ε (x_seq n) hxn_rε
    obtain ⟨τ'_up, hτ'_up, γ'_up, hγ'_up, hup0', _, hup_b', _, _, _⟩ :=
      hu_arc_ε (lowerReturnMap F (x_seq n)) hw_rε
    obtain ⟨hτ_lo_eq, hγ_lo_eq⟩ := orbitArc_eq_of_ball huniq_R hτ_lo hτ'_lo
      (isPiecewiseCrossingSol_of_isLowerOrbitArc hγ_lo)
      (isPiecewiseCrossingSol_of_isLowerOrbitArc hγ'_lo)
      (fun t ht ↦ (hγ_lo.2.2.1 t ht).1.ne) (fun t ht ↦ (hγ'_lo.2.2.1 t ht).1.ne)
      hγ_lo.2.2.2.2 hγ'_lo.2.2.2.2 (hlo0.trans hlo0'.symm)
      (by rw [hlo0]; exact fun h ↦ hxn_pos.ne' (congrArg Prod.fst h)) hlo_b
    obtain ⟨hτ_up_eq, hγ_up_eq⟩ := orbitArc_eq_of_ball huniq_R hτ_up hτ'_up
      (isPiecewiseCrossingSol_of_isUpperOrbitArc hγ_up)
      (isPiecewiseCrossingSol_of_isUpperOrbitArc hγ'_up)
      (fun t ht ↦ (hγ_up.2.2.1 t ht).1.ne') (fun t ht ↦ (hγ'_up.2.2.1 t ht).1.ne')
      hγ_up.2.2.2.2 hγ'_up.2.2.2.2 (hup0.trans hup0'.symm)
      (by rw [hup0]; exact fun h ↦ hwn_neg.ne (congrArg Prod.fst h)) hup_b
    by_cases hle : s ≤ τ_lo n
    · rw [hα_lo n s hle, hγ_lo_eq s ⟨hs.1, hle⟩]
      exact hlo_b' s ⟨hs.1, hτ_lo_eq ▸ hle⟩
    · have hs2 : s - τ_lo n ∈ Icc 0 (τ_up n) := ⟨by linarith, by linarith [hs.2, hT_eq n]⟩
      rw [hα_up n s hle, hγ_up_eq (s - τ_lo n) hs2]
      exact hup_b' (s - τ_lo n) ⟨hs2.1, hτ_up_eq ▸ hs2.2⟩
  refine ⟨S_pos N, fun t ht ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt_tendsto hS_tend t
  have hn_ne : ∃ k : ℕ, t < S_pos k := ⟨m, hm⟩
  let k := Nat.find hn_ne
  have hk_lt : t < S_pos k := Nat.find_spec hn_ne
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · exfalso; have hnn : 0 ≤ t := hS0 ▸ (hS_strict.monotone (Nat.zero_le N)).trans ht
      rw [h0, hS0] at hk_lt; linarith
    · exact hpos
  let n := k - 1
  have hn_succ : n + 1 = k := Nat.sub_add_cancel hk_pos
  have hSn_le : S_pos n ≤ t := by
    by_contra hlt
    exact absurd (not_le.mp hlt) (Nat.find_min hn_ne (by omega : n < k))
  have hNn : N ≤ n := by
    by_contra hlt
    have h1 : S_pos (n + 1) ≤ S_pos N := hS_strict.monotone (not_le.mp hlt)
    rw [hn_succ] at h1; linarith
  rw [hγ_pos_seg n t ⟨hSn_le, hn_succ.symm ▸ hk_lt.le⟩]
  have hdiff_mem : t - S_pos n ∈ Icc 0 (T_turn n) :=
    ⟨by linarith, by linarith [hn_succ.symm ▸ hk_lt, hS_succ n]⟩
  exact ball_subset_ball (min_le_left _ _) (hα_small n hNn (t - S_pos n) hdiff_mem)

/-- If `F` is a `C¹_*` forward sewed focus satisfying `-C x² ≤ χ(x) < 0` near `0` together with a
linear lower bound `-L x ≤ σ⁻(x)` for small `x > 0`, then trajectories in a small neighborhood of
the origin approach `(0, 0)` in infinite forward time inside any target neighborhood `W`. -/
theorem approachesOriginInInfiniteTimeOn_of_returnDiff_bounds {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin 1 F) (hFf : IsForwardSewedFocus F)
    {r C L : ℝ} (hr : 0 < r)
    (hbound : ∀ x ∈ Ioo (-r) r, x ≠ 0 → -C * x ^ 2 ≤ returnDiff F x ∧ returnDiff F x < 0)
    (hL : ∀ x ∈ Ioo 0 r, -L * x ≤ lowerReturnMap F x) :
    ∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∃ U ∈ 𝓝 (0 : ℝ × ℝ), ApproachesOriginInInfiniteTimeOn F U W := by
  intro W hW
  classical
  obtain ⟨R_W, hRW, hW_sub⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨ρ₀, hρ₀, huniq_F⟩ := isPiecewiseCrossingSol_eqOn_of_mem_ball hFm (Or.inl hFf)
  let R := min R_W (min r ρ₀)
  have hR : 0 < R := lt_min hRW (lt_min hr hρ₀)
  have hR_RW : R ≤ R_W := min_le_left _ _
  have hR_r : R ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hR_ρ₀ : R ≤ ρ₀ := (min_le_right _ _).trans (min_le_right _ _)
  have huniq_R : ∀ {T : ℝ} {g h : ℝ → ℝ × ℝ}, 0 ≤ T →
      IsPiecewiseCrossingSol F (Icc 0 T) g → IsPiecewiseCrossingSol F (Icc 0 T) h →
      g 0 = h 0 → (∀ t ∈ Icc 0 T, g t ∈ ball (0 : ℝ × ℝ) R) →
      (∀ t ∈ Ico 0 T, g t ≠ (0, 0)) → ∀ t ∈ Icc 0 T, g t = h t :=
    fun hT hg hh h0 hb hnz ↦ huniq_F hT hg hh h0 (fun t ht ↦ ball_subset_ball hR_ρ₀ (hb t ht)) hnz
  obtain ⟨r₀, δ₀, hδ₀, hδ₀_r₀, hr₀_R, _, _, _, hl_mp, _, hl_inv, _, _,
    hu_cont, hl_cont, _, _, _, _, _, _, _, hsign, hu_arc, hl_arc, _⟩ :=
    exists_returnDiff_props (le_refl 1) hFm hFf hR
  have hr₀ : 0 < r₀ := hδ₀.trans_le hδ₀_r₀
  let A := max C 1
  let L₁ := max L 1
  let B := A * L₁ ^ 2
  have hA : 0 < A := by positivity
  have hL₁ : 0 < L₁ := by positivity
  have hB : 0 < B := mul_pos hA (sq_pos_of_pos hL₁)
  have hL₁_bound : ∀ x ∈ Ioo 0 r, -L₁ * x ≤ lowerReturnMap F x := fun x hx ↦
    (show -L₁ * x ≤ -L * x by nlinarith [le_max_left L 1, hx.1]).trans (hL x hx)
  have hA_bound : ∀ x ∈ Ioo (-r) r, x ≠ 0 → -A * x ^ 2 ≤ returnDiff F x ∧ returnDiff F x < 0 :=
    fun x hx hne ↦ ⟨(show -A * x ^ 2 ≤ -C * x ^ 2 by
      nlinarith [le_max_left C 1, sq_nonneg x]).trans (hbound x hx hne).1, (hbound x hx hne).2⟩
  let δ_cap := min δ₀ (1 / (2 * B))
  have hδ_cap : 0 < δ_cap := lt_min hδ₀ (by positivity)
  have hδ_cap_le : δ_cap ≤ δ₀ := min_le_left _ _
  have hu_tend : Tendsto (upperReturnMap F) (𝓝 0) (𝓝 0) := by
    simpa [upperReturnMap_zero] using
      (hu_cont.continuousAt (Ioo_mem_nhds (neg_lt_zero.mpr hr₀) hr₀)).tendsto
  obtain ⟨δ_u, hδ_u, hδ_u_sub⟩ := Metric.mem_nhds_iff.mp
    (hu_tend.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hδ_cap) hδ_cap))
  let δ₁ := min δ_cap δ_u
  have hδ₁ : 0 < δ₁ := lt_min hδ_cap hδ_u
  have hδ₁_le : δ₁ ≤ δ_cap := min_le_left _ _
  have hu_maps : MapsTo (upperReturnMap F) (Ioo (-δ₁) 0) (Ioo 0 δ_cap) := fun x hx ↦ by
    have hxb : x ∈ ball (0 : ℝ) δ_u := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hx.1, min_le_right δ_cap δ_u], by linarith [hx.2, hδ₁]⟩
    have hm := (hsign x ⟨by linarith [hx.1, hδ₁_le, hδ_cap_le, hδ₀_r₀], hx.2.trans hr₀⟩ hx.2.ne).1
    exact ⟨by nlinarith [hx.2], (hδ_u_sub hxb).2⟩
  obtain ⟨ρ, hρ_pos, hentry⟩ := exists_entry_to_posX hFm hFf hδ₀_r₀ hr₀_R hδ_cap_le
    hδ₁ hδ₁_le hu_maps hu_arc
  refine ⟨ball (0 : ℝ × ℝ) ρ, ball_mem_nhds 0 hρ_pos, fun z₀ hz₀ hz₀_ne ↦ ?_⟩
  obtain ⟨T_init, hT_init, x₀, hx₀, γ_init, hγ_init_sol, hγ_init_0, hγ_init_T, hγ_init_prop⟩ :=
    hentry z₀ hz₀ hz₀_ne
  let x_seq : ℕ → ℝ := Nat.rec x₀ fun _ x ↦ upperReturnMap F (lowerReturnMap F x)
  have hx_props : ∀ n : ℕ, x_seq n ∈ Ioo 0 δ_cap ∧ x_seq (n + 1) < x_seq n ∧
      x_seq n - B * x_seq n ^ 2 ≤ x_seq (n + 1) := by
    have hstep_gen : ∀ x ∈ Ioo 0 δ_cap,
        upperReturnMap F (lowerReturnMap F x) ∈ Ioo 0 δ_cap ∧
        upperReturnMap F (lowerReturnMap F x) < x ∧
        x - B * x ^ 2 ≤ upperReturnMap F (lowerReturnMap F x) := by
      intro x hx
      have hx_δ₀ : x ∈ Ioo 0 δ₀ := ⟨hx.1, hx.2.trans_le hδ_cap_le⟩
      have hx_r₀ : x ∈ Ioo (-r₀) r₀ := ⟨(neg_lt_zero.mpr hr₀).trans hx.1, hx_δ₀.2.trans_le hδ₀_r₀⟩
      have hw_r₀ : lowerReturnMap F x ∈ Ioo (-r₀) 0 := hl_mp hx_δ₀
      have hchi := hA_bound (lowerReturnMap F x)
        ⟨by linarith [hw_r₀.1, hr₀_R, hR_r], hw_r₀.2.trans hr⟩ hw_r₀.2.ne
      have heq_diff : upperReturnMap F (lowerReturnMap F x) - x =
          returnDiff F (lowerReturnMap F x) := by rw [returnDiff_def, hl_inv x hx_r₀]
      have hnext_pos : 0 < upperReturnMap F (lowerReturnMap F x) := by
        have hm := (hsign (lowerReturnMap F x) ⟨hw_r₀.1, hw_r₀.2.trans hr₀⟩ hw_r₀.2.ne).1
        nlinarith [hw_r₀.2]
      have hLw := hL₁_bound x ⟨hx.1, hx_δ₀.2.trans_le (hδ₀_r₀.trans (hr₀_R.le.trans hR_r))⟩
      have hw_sq : (lowerReturnMap F x) ^ 2 ≤ L₁ ^ 2 * x ^ 2 := by
        have hneg : 0 < -lowerReturnMap F x := neg_pos.mpr hw_r₀.2
        have hle : -lowerReturnMap F x ≤ L₁ * x := by linarith
        nlinarith
      have h1 : -B * x ^ 2 ≤ -A * (lowerReturnMap F x) ^ 2 := by dsimp [B]; nlinarith [hA, hw_sq]
      exact ⟨⟨hnext_pos, by linarith [hchi.2, heq_diff, hx.2]⟩, by linarith [hchi.2, heq_diff],
        by linarith [hchi.1, heq_diff]⟩
    have hmem : ∀ n : ℕ, x_seq n ∈ Ioo 0 δ_cap := fun n ↦ by
      induction n with
      | zero => exact hx₀
      | succ n ih => exact (hstep_gen (x_seq n) ih).1
    exact fun n ↦ ⟨hmem n, (hstep_gen (x_seq n) (hmem n)).2⟩
  have hx_tend : Tendsto x_seq atTop (𝓝 0) := by
    have hanti : Antitone x_seq := antitone_nat_of_succ_le fun n ↦ (hx_props n).2.1.le
    have hbdd : BddBelow (range x_seq) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hx_props n).1.1.le⟩
    let x_lim := ⨅ n : ℕ, x_seq n
    have htend : Tendsto x_seq atTop (𝓝 x_lim) := tendsto_atTop_ciInf hanti hbdd
    rcases eq_or_lt_of_le (le_ciInf fun n ↦ (hx_props n).1.1.le) with h0 | hpos
    · rw [show x_lim = 0 from h0.symm] at htend; exact htend
    · exfalso
      have hxlim_δ₀ : x_lim ∈ Ioo 0 δ₀ :=
        ⟨hpos, ((ciInf_le hbdd 0).trans_lt hx₀.2).trans_le hδ_cap_le⟩
      have hxlim_r₀ : x_lim ∈ Ioo (-r₀) r₀ :=
        ⟨(neg_lt_zero.mpr hr₀).trans hpos, hxlim_δ₀.2.trans_le hδ₀_r₀⟩
      have hw_lim : lowerReturnMap F x_lim ∈ Ioo (-r₀) 0 := hl_mp hxlim_δ₀
      have hchi := (hA_bound (lowerReturnMap F x_lim)
        ⟨by linarith [hw_lim.1, hr₀_R, hR_r], hw_lim.2.trans hr⟩ hw_lim.2.ne).2
      rw [returnDiff_def, hl_inv x_lim hxlim_r₀] at hchi
      have hstep_cont : ContinuousAt (fun x ↦ upperReturnMap F (lowerReturnMap F x)) x_lim :=
        (hu_cont.continuousAt (Ioo_mem_nhds hw_lim.1 (hw_lim.2.trans hr₀))).comp
          (hl_cont.continuousAt (Ioo_mem_nhds hxlim_r₀.1 hxlim_r₀.2))
      linarith [tendsto_nhds_unique (htend.comp (tendsto_add_atTop_nat 1))
        (hstep_cont.tendsto.comp htend)]
  have hx_sum_div := quad_seq_sum_diverges hB hx₀.1 (hx₀.2.trans_le (min_le_right _ _))
    (fun n ↦ (hx_props n).2.1) (fun n ↦ (hx_props n).2.2)
  have hxn_r₀ : ∀ n : ℕ, x_seq n ∈ Ioo 0 r₀ := fun n ↦
    ⟨(hx_props n).1.1, ((hx_props n).1.2.trans_le hδ_cap_le).trans_le hδ₀_r₀⟩
  have hwn_r₀ : ∀ n : ℕ, lowerReturnMap F (x_seq n) ∈ Ioo (-r₀) 0 := fun n ↦
    hl_mp ⟨(hx_props n).1.1, (hx_props n).1.2.trans_le hδ_cap_le⟩
  let τ_lo : ℕ → ℝ := fun n ↦ (hl_arc (x_seq n) (hxn_r₀ n)).choose
  let γ_lo : ℕ → ℝ → ℝ × ℝ := fun n ↦ (hl_arc (x_seq n) (hxn_r₀ n)).choose_spec.2.choose
  let τ_up : ℕ → ℝ := fun n ↦ (hu_arc (lowerReturnMap F (x_seq n)) (hwn_r₀ n)).choose
  let γ_up : ℕ → ℝ → ℝ × ℝ :=
    fun n ↦ (hu_arc (lowerReturnMap F (x_seq n)) (hwn_r₀ n)).choose_spec.2.choose
  have hlo_spec : ∀ n : ℕ, 0 < τ_lo n ∧ IsLowerOrbitArc F 0 (τ_lo n) (γ_lo n) ∧
      γ_lo n 0 = (x_seq n, 0) ∧ γ_lo n (τ_lo n) = (lowerReturnMap F (x_seq n), 0) ∧
      (∀ t ∈ Icc 0 (τ_lo n), γ_lo n t ∈ ball (0 : ℝ × ℝ) R) ∧
      (x_seq n - lowerReturnMap F (x_seq n)) / (2 * (-F.pMinus (0, 0))) ≤ τ_lo n := fun n ↦ by
    have h := (hl_arc (x_seq n) (hxn_r₀ n)).choose_spec
    exact ⟨h.1, h.2.choose_spec.1, h.2.choose_spec.2.1, h.2.choose_spec.2.2.1,
      h.2.choose_spec.2.2.2.1, h.2.choose_spec.2.2.2.2.2.1⟩
  have hup_spec : ∀ n : ℕ, 0 < τ_up n ∧ IsUpperOrbitArc F 0 (τ_up n) (γ_up n) ∧
      γ_up n 0 = (lowerReturnMap F (x_seq n), 0) ∧ γ_up n (τ_up n) = (x_seq (n + 1), 0) ∧
      (∀ t ∈ Icc 0 (τ_up n), γ_up n t ∈ ball (0 : ℝ × ℝ) R) := fun n ↦ by
    have h := (hu_arc (lowerReturnMap F (x_seq n)) (hwn_r₀ n)).choose_spec
    exact ⟨h.1, h.2.choose_spec.1, h.2.choose_spec.2.1, h.2.choose_spec.2.2.1,
      h.2.choose_spec.2.2.2.1⟩
  let T_turn : ℕ → ℝ := fun n ↦ τ_lo n + τ_up n
  let α : ℕ → ℝ → ℝ × ℝ := by
    classical
    exact fun n t ↦ if t ≤ τ_lo n then γ_lo n t else γ_up n (t - τ_lo n)
  have hα_spec : ∀ n : ℕ, 0 < T_turn n ∧
      IsPiecewiseCrossingSol F (Icc 0 (T_turn n)) (α n) ∧
      α n 0 = (x_seq n, 0) ∧ α n (T_turn n) = (x_seq (n + 1), 0) ∧
      (∀ t ∈ Icc 0 (T_turn n), α n t ∈ ball (0 : ℝ × ℝ) R ∧ α n t ≠ (0, 0)) := fun n ↦ by
    obtain ⟨hτ_lo, hγ_lo, hlo0, hloT, hlo_b, _⟩ := hlo_spec n
    obtain ⟨hτ_up, hγ_up, hup0, hupT, hup_b⟩ := hup_spec n
    refine ⟨add_pos hτ_lo hτ_up,
      isPiecewiseCrossingSol_glue_Icc hτ_lo.le hτ_up.le
        (isPiecewiseCrossingSol_of_isLowerOrbitArc hγ_lo)
        (isPiecewiseCrossingSol_of_isUpperOrbitArc hγ_up)
        (hloT.trans hup0.symm) (by rw [hloT])
        (by rw [hloT]; exact fun h ↦ (hwn_r₀ n).2.ne (congrArg Prod.fst h)),
      by simp [α, hτ_lo.le, hlo0],
      by dsimp only [α, T_turn]; simp [show ¬ τ_lo n + τ_up n ≤ τ_lo n by linarith, hupT],
      fun t ht ↦ ?_⟩
    by_cases hle : t ≤ τ_lo n
    · dsimp only [α]; simp only [hle, ↓reduceIte]
      refine ⟨hlo_b t ⟨ht.1, hle⟩, fun h0 ↦ ?_⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [hlo0] at h0; exact (hx_props n).1.1.ne' (congrArg Prod.fst h0)
      · rcases eq_or_lt_of_le hle with rfl | htlt
        · rw [hloT] at h0; exact (hwn_r₀ n).2.ne (congrArg Prod.fst h0)
        · have hy := (hγ_lo.2.2.1 t ⟨ht0, htlt⟩).1; rw [h0] at hy; exact lt_irrefl 0 hy
    · have ht2 : t - τ_lo n ∈ Icc 0 (τ_up n) := ⟨by linarith, by linarith [ht.2]⟩
      dsimp only [α]; simp only [hle, ↓reduceIte]
      refine ⟨hup_b (t - τ_lo n) ht2, fun h0 ↦ ?_⟩
      rcases eq_or_lt_of_le ht2.2 with heq | htlt
      · rw [heq, hupT] at h0; exact (hx_props (n + 1)).1.1.ne' (congrArg Prod.fst h0)
      · have hy := (hγ_up.2.2.1 (t - τ_lo n) ⟨by linarith, htlt⟩).1
        rw [h0] at hy; exact lt_irrefl 0 hy
  let S_pos : ℕ → ℝ := Nat.rec 0 fun n s ↦ s + T_turn n
  have hS_strict : StrictMono S_pos := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp [S_pos]; linarith [(hα_spec n).1]
  have hS_tend : Tendsto S_pos atTop atTop := by
    have hsum_eq : ∀ N : ℕ, S_pos N = ∑ n ∈ Finset.range N, T_turn n := fun N ↦ by
      induction N with | zero => rfl | succ n ih => rw [Finset.sum_range_succ, ← ih]
    have hlb : ∀ N : ℕ, (1 / (2 * (-F.pMinus (0, 0)))) *
        ∑ n ∈ Finset.range N, x_seq n ≤ S_pos N := fun N ↦ by
      rw [hsum_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hnum : x_seq n / (2 * (-F.pMinus (0, 0))) ≤
          (x_seq n - lowerReturnMap F (x_seq n)) / (2 * (-F.pMinus (0, 0))) :=
        div_le_div_of_nonneg_right (by linarith [(hwn_r₀ n).2]) (by linarith [hFf.2.1])
      have hle : x_seq n / (2 * (-F.pMinus (0, 0))) ≤ T_turn n :=
        hnum.trans ((hlo_spec n).2.2.2.2.2.trans (le_add_of_nonneg_right (hup_spec n).1.le))
      simpa [div_eq_inv_mul] using hle
    exact tendsto_atTop_mono hlb
      (Tendsto.const_mul_atTop (div_pos one_pos (by linarith [hFf.2.1])) hx_sum_div)
  obtain ⟨γ_pos, hγ_pos_sol, hγ_pos_0, hγ_pos_ball, hγ_pos_seg⟩ :=
    glue_infinite_turns rfl (fun _ ↦ rfl) (fun n ↦ (hx_props n).1.1) hα_spec hS_tend
  have hγ_pos_tend : Tendsto γ_pos atTop (𝓝 (0, 0)) :=
    tail_tendsto_zero hFm hFf hR huniq_R (fun n ↦ (hx_props n).1.1) hx_tend (fun _ ↦ rfl) rfl
      (fun _ ↦ rfl)
      (fun n s hle ↦ by dsimp only [α]; simp only [hle, ↓reduceIte])
      (fun n s hle ↦ by dsimp only [α]; simp only [hle, ↓reduceIte])
      (fun n ↦ let h := hlo_spec n; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, (hwn_r₀ n).2⟩)
      (fun n ↦ let h := hup_spec n; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩)
      hS_strict hS_tend hγ_pos_seg
  let γ : ℝ → ℝ × ℝ := fun t ↦ if t ≤ T_init then γ_init t else γ_pos (t - T_init)
  have hγ_sol := isPiecewiseCrossingSol_glue_Ici hT_init hγ_init_sol hγ_pos_sol
    (hγ_init_T.trans hγ_pos_0.symm) (by rw [hγ_init_T])
    (by rw [hγ_init_T]; exact fun h ↦ hx₀.1.ne' (congrArg Prod.fst h))
  have hγ_0 : γ 0 = z₀ := by simp [γ, hT_init, hγ_init_0]
  have hγ_mem : ∀ t ≥ 0, γ t ∈ ball (0 : ℝ × ℝ) R ∧ γ t ≠ (0, 0) := fun t ht ↦ by
    by_cases hle : t ≤ T_init
    · simp only [γ, hle, ↓reduceIte]; exact hγ_init_prop t ⟨ht, hle⟩
    · simp only [γ, hle, ↓reduceIte]; exact hγ_pos_ball (t - T_init) (by linarith)
  have hγ_tend : Tendsto γ atTop (𝓝 (0, 0)) := by
    have hev : ∀ᶠ t in atTop, γ t = γ_pos (t - T_init) := by
      filter_upwards [eventually_gt_atTop T_init] with t ht; simp [γ, ht.not_ge]
    exact (hγ_pos_tend.comp (tendsto_atTop_add_const_right atTop (-T_init) tendsto_id)).congr'
      (hev.mono fun _ h ↦ h.symm)
  refine ⟨⟨γ, hγ_sol, hγ_0, fun t ht ↦ ⟨hW_sub (ball_subset_ball hR_RW (hγ_mem t ht).1),
    (hγ_mem t ht).2⟩, hγ_tend⟩, fun T hT η hη_sol hη_0 _ ↦ ?_⟩
  have heq := huniq_F hT (isPiecewiseCrossingSol_mono hγ_sol Icc_subset_Ici_self) hη_sol
    (hγ_0.trans hη_0.symm) (fun t ht ↦ ball_subset_ball hR_ρ₀ (hγ_mem t ht.1).1)
    (fun t ht ↦ (hγ_mem t ht.1).2) T ⟨hT, le_rfl⟩
  rw [← heq]
  exact (hγ_mem T hT).2

/-- Dual of `approachesOriginInInfiniteTimeOn_of_returnDiff_bounds` for `0 < χ(x) ≤ C x²` near
`0` and `σ⁻(x) ≤ L (-x)` for small `x < 0`: trajectories approach `(0, 0)` in infinite backward
time (i.e., forward time for `F.timeReverse`) inside any target neighborhood `W`. -/
theorem approachesOriginInInfiniteTimeOn_timeReverse_of_returnDiff_bounds
    {F : PlanarSwitchedField} (hFm : IsCkStarNearOrigin 1 F) (hFf : IsForwardSewedFocus F)
    {r C L : ℝ} (hr : 0 < r)
    (hbound : ∀ x ∈ Ioo (-r) r, x ≠ 0 → 0 < returnDiff F x ∧ returnDiff F x ≤ C * x ^ 2)
    (hL : ∀ x ∈ Ioo (-r) 0, lowerReturnMap F x ≤ L * (-x)) :
    ∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∃ U ∈ 𝓝 (0 : ℝ × ℝ),
      ApproachesOriginInInfiniteTimeOn F.timeReverse U W := by
  have hbound_x : ∀ x ∈ Ioo (-r) r, x ≠ 0 →
      -C * x ^ 2 ≤ returnDiff F.xFlip x ∧ returnDiff F.xFlip x < 0 := fun x hx hne ↦ by
    have h1 := hbound (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_ne_zero.mpr hne)
    rw [returnDiff_xFlip]
    exact ⟨by have hsq : (-x) ^ 2 = x ^ 2 := neg_sq x; linarith [h1.2, hsq],
      neg_neg_iff_pos.mpr h1.1⟩
  have hL_x : ∀ x ∈ Ioo 0 r, -L * x ≤ lowerReturnMap F.xFlip x := fun x hx ↦ by
    rw [lowerReturnMap_xFlip]
    linarith [hL (-x) ⟨neg_lt_neg hx.2, neg_lt_zero.mpr hx.1⟩]
  intro W hW
  let flipX : ℝ × ℝ → ℝ × ℝ := fun z ↦ (-z.1, z.2)
  have hfc : Continuous flipX := continuous_fst.neg.prodMk continuous_snd
  have hfz : flipX 0 = 0 := Prod.ext (by simp [flipX]) (by simp [flipX])
  obtain ⟨U_x, hU_x, happ⟩ := approachesOriginInInfiniteTimeOn_of_returnDiff_bounds
    hFm.xFlip (isForwardSewedFocus_xFlip_iff.mpr hFf) hr hbound_x hL_x (flipX ⁻¹' W)
    (hfc.continuousAt.preimage_mem_nhds (by simpa [hfz] using hW))
  refine ⟨flipX ⁻¹' U_x, hfc.continuousAt.preimage_mem_nhds (by simpa [hfz] using hU_x), ?_⟩
  intro z₀ hz₀ hz₀_ne
  have hfz_ne : flipX z₀ ≠ (0, 0) := fun h ↦ hz₀_ne (by simpa [flipX] using congrArg flipX h)
  obtain ⟨⟨η, hη_sol, hη_0, hη_mem, hη_tend⟩, hη_never⟩ := happ (flipX z₀) hz₀ hfz_ne
  refine ⟨⟨fun t ↦ flipX (η t),
    isPiecewiseCrossingSol_timeReverse_iff_xFlip.mpr (by simpa [flipX] using hη_sol),
    by simp [flipX, hη_0],
    fun t ht ↦ ⟨(hη_mem t ht).1,
      fun h0 ↦ (hη_mem t ht).2 (by simpa [flipX] using congrArg flipX h0)⟩,
    by have hfz0 : flipX (0, 0) = (0, 0) := Prod.ext (by simp [flipX]) (by simp [flipX])
       exact hfz0 ▸ (hfc.continuousAt.tendsto.comp hη_tend)⟩,
    fun T hT γ hγ_sol hγ_0 hγ_W hT0 ↦ ?_⟩
  exact hη_never T hT (fun t ↦ flipX (γ t)) (isPiecewiseCrossingSol_timeReverse_iff_xFlip.mp hγ_sol)
    (by simp [flipX, hγ_0]) (fun t ht ↦ by simpa [flipX] using hγ_W t ht) (by simp [flipX, hT0])

/-! ### 3. Taylor Bounds, Lower-Return Linear Bound, and Theorem `thm:strong` -/

private lemma pow_succ_sub_pow_succ_ge {n : ℕ} {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    ((n + 1 : ℕ) : ℝ) * b ^ n * (a - b) ≤ a ^ (n + 1) - b ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : a ^ (n + 2) - b ^ (n + 2) =
        a * (a ^ (n + 1) - b ^ (n + 1)) + b ^ (n + 1) * (a - b) := by ring
    have h2 : b * (((n + 1 : ℕ) : ℝ) * b ^ n * (a - b)) ≤
        a * (a ^ (n + 1) - b ^ (n + 1)) :=
      mul_le_mul hba ih (by positivity) (hb.trans hba)
    have hpow : b * (((n + 1 : ℕ) : ℝ) * b ^ n * (a - b)) =
        ((n + 1 : ℕ) : ℝ) * b ^ (n + 1) * (a - b) := by
      rw [pow_succ']; ring
    rw [hpow] at h2; rw [h1]; push_cast at *
    linarith [show ((n : ℝ) + 1) * b ^ (n + 1) * (a - b) + b ^ (n + 1) * (a - b) =
        ((n : ℝ) + 2) * b ^ (n + 1) * (a - b) by ring]

private lemma pow_succ_sub_pow_succ_le {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ (n + 1) - a ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) * b ^ n * (b - a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : b ^ (n + 2) - a ^ (n + 2) =
        b * (b ^ (n + 1) - a ^ (n + 1)) + a ^ (n + 1) * (b - a) := by ring
    have h2 : b * (b ^ (n + 1) - a ^ (n + 1)) ≤
        b * (((n + 1 : ℕ) : ℝ) * b ^ n * (b - a)) :=
      mul_le_mul_of_nonneg_left ih (ha.trans hab)
    have h3 : a ^ (n + 1) * (b - a) ≤ b ^ (n + 1) * (b - a) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab _) (sub_nonneg.mpr hab)
    have hpow : b * (((n + 1 : ℕ) : ℝ) * b ^ n * (b - a)) =
        ((n + 1 : ℕ) : ℝ) * b ^ (n + 1) * (b - a) := by
      rw [pow_succ']; ring
    rw [hpow] at h2; rw [h1]; push_cast at *
    linarith [show ((n : ℝ) + 1) * b ^ (n + 1) * (b - a) + b ^ (n + 1) * (b - a) =
        ((n : ℝ) + 2) * b ^ (n + 1) * (b - a) by ring]

private lemma taylor_abs_interval_bound {f : ℝ → ℝ} {a x : ℝ} {m : ℕ}
    (hxm_pos : 0 < x ^ m) (herr : |(f x - a * x ^ m) / x ^ m| < |a| / 2) :
    (a - |a| / 2) * x ^ m ≤ f x ∧ f x ≤ (a + |a| / 2) * x ^ m := by
  have hdiv := abs_lt.mp herr
  have h1 : -(|a| / 2) * x ^ m ≤ ((f x - a * x ^ m) / x ^ m) * x ^ m :=
    mul_le_mul_of_nonneg_right hdiv.1.le hxm_pos.le
  have h2 : ((f x - a * x ^ m) / x ^ m) * x ^ m ≤ (|a| / 2) * x ^ m :=
    mul_le_mul_of_nonneg_right hdiv.2.le hxm_pos.le
  rw [div_mul_cancel₀ _ hxm_pos.ne'] at h1 h2
  exact ⟨by linarith, by linarith⟩

private lemma taylor_returnDiff_bounds {F : PlanarSwitchedField} {p : ℕ} (hp : 1 ≤ p)
    (hchi_c : ContDiffAt ℝ (2 * p : ℕ) (returnDiff F) 0)
    (hchi_van : ∀ s ∈ Ico 1 (2 * p), iteratedDeriv s (returnDiff F) 0 = 0)
    (hchi_ne : iteratedDeriv (2 * p) (returnDiff F) 0 ≠ 0) :
    ∃ r c₁ c₂ : ℝ, 0 < r ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ((iteratedDeriv (2 * p) (returnDiff F) 0 < 0 →
        ∀ x ∈ Ioo (-r) r, x ≠ 0 →
          -c₂ * x ^ (2 * p) ≤ returnDiff F x ∧ returnDiff F x ≤ -c₁ * x ^ (2 * p)) ∧
       (0 < iteratedDeriv (2 * p) (returnDiff F) 0 →
        ∀ x ∈ Ioo (-r) r, x ≠ 0 →
          c₁ * x ^ (2 * p) ≤ returnDiff F x ∧ returnDiff F x ≤ c₂ * x ^ (2 * p))) := by
  let f := returnDiff F
  let m := 2 * p
  let d := iteratedDeriv m f 0
  let a := d / (m ! : ℝ)
  have hm_pos : 0 < m := by omega
  have ha_ne : a ≠ 0 := div_ne_zero hchi_ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  obtain ⟨U, hU, hcd_U⟩ := hchi_c.contDiffOn (m := m) le_rfl (by simp)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU
  have hIoo_sub : Ioo (-δ) δ ⊆ U := fun x hx ↦
    hδ_sub (by simpa [mem_ball_zero_iff, Real.norm_eq_abs] using abs_lt.mpr hx)
  have htay := Real.taylor_tendsto (convex_Ioo (-δ) δ) ⟨neg_lt_zero.mpr hδ, hδ⟩
    (hcd_U.mono hIoo_sub)
  rw [nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)] at htay
  have hpoly : ∀ x : ℝ, taylorWithinEval f m (Ioo (-δ) δ) 0 x = a * x ^ m := fun x ↦ by
    rw [taylor_within_apply, Finset.sum_range_succ]
    have hzero : ∑ k ∈ Finset.range m,
        (((k ! : ℝ)⁻¹ * (x - 0) ^ k) • iteratedDerivWithin k f (Ioo (-δ) δ) 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k < m := Finset.mem_range.mp hk
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo (-δ) δ)
        (hchi_c.of_le (by exact_mod_cast hk_lt.le)) ⟨neg_lt_zero.mpr hδ, hδ⟩]
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      · dsimp [f]; rw [hchi_van k ⟨hk_pos, hk_lt⟩]; simp
    rw [hzero, zero_add, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo (-δ) δ) hchi_c
      ⟨neg_lt_zero.mpr hδ, hδ⟩]
    simp [a, smul_eq_mul, div_eq_inv_mul]; ring
  have htay' : Tendsto (fun x ↦ (f x - a * x ^ m) / x ^ m) (𝓝 0) (𝓝 0) :=
    htay.congr fun x ↦ by rw [hpoly x, sub_zero]
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
    (htay'.eventually (ball_mem_nhds 0 (half_pos (abs_pos.mpr ha_ne))))
  let r := min r₁ 1
  let c₁ := |a| / 2
  let c₂ := 3 * |a| / 2
  have hc₁ : 0 < c₁ := half_pos (abs_pos.mpr ha_ne)
  refine ⟨r, c₁, c₂, lt_min hr₁ zero_lt_one, hc₁, by dsimp [c₁, c₂]; linarith [abs_pos.mpr ha_ne],
    ⟨?_, ?_⟩⟩
  · intro hd_neg x hx hne
    have hxr : x ∈ ball (0 : ℝ) r := by
      simpa [mem_ball_zero_iff, Real.norm_eq_abs] using abs_lt.mpr hx
    have herr := hr₁_sub (ball_subset_ball (min_le_left _ _) hxr)
    change dist ((f x - a * x ^ m) / x ^ m) 0 < |a| / 2 at herr
    rw [Real.dist_eq, sub_zero] at herr
    have hxm : 0 < x ^ m := by
      rw [show m = 2 * p by rfl, pow_mul]; exact pow_pos (sq_pos_of_ne_zero hne) p
    obtain ⟨h1, h2⟩ := taylor_abs_interval_bound hxm herr
    have habs : |a| = -a :=
      abs_of_neg (div_neg_of_neg_of_pos hd_neg (Nat.cast_pos.mpr (Nat.factorial_pos m)))
    exact ⟨by simpa [show -c₂ = a - |a| / 2 by dsimp [c₂]; linarith] using h1,
      by simpa [show -c₁ = a + |a| / 2 by dsimp [c₁]; linarith] using h2⟩
  · intro hd_pos x hx hne
    have hxr : x ∈ ball (0 : ℝ) r := by
      simpa [mem_ball_zero_iff, Real.norm_eq_abs] using abs_lt.mpr hx
    have herr := hr₁_sub (ball_subset_ball (min_le_left _ _) hxr)
    change dist ((f x - a * x ^ m) / x ^ m) 0 < |a| / 2 at herr
    rw [Real.dist_eq, sub_zero] at herr
    have hxm : 0 < x ^ m := by
      rw [show m = 2 * p by rfl, pow_mul]; exact pow_pos (sq_pos_of_ne_zero hne) p
    obtain ⟨h1, h2⟩ := taylor_abs_interval_bound hxm herr
    have habs : |a| = a := abs_of_pos (div_pos hd_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)))
    exact ⟨by simpa [show c₁ = a - |a| / 2 by dsimp [c₁]; linarith] using h1,
      by simpa [show c₂ = a + |a| / 2 by dsimp [c₂]; linarith] using h2⟩

private lemma linear_bound_step_monotone {F : PlanarSwitchedField} {p : ℕ} (hp : 1 ≤ p)
    {r r₀ δ₀ δ_y r_t c₁ c₂ m : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀) (hδ₀_r₀ : δ₀ ≤ r₀) (hr₀_r : r₀ < r)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hm_pos : 0 < m)
    (hm_pow_le : m ^ (2 * p + 1) ≤ c₁ / (2 ^ (2 * p) * c₂))
    (hr_t_δ₀ : r_t ≤ δ₀) (hr_t_δy : r_t ≤ δ_y) (hr_t_1 : r_t ≤ 1) (hr_t_c₂ : c₂ * r_t ≤ 1)
    (hy_pos : ∀ t ∈ Ioo 0 r₀, 0 < lowerReturnMap F (-t))
    (hy_mono : StrictMonoOn (fun t ↦ lowerReturnMap F (-t)) (Ico 0 r₀))
    (hδy_sub : ∀ z ∈ ball (0 : ℝ) δ_y, lowerReturnMap F z ∈ Ioo (-δ₀) δ₀)
    (hu_mp : MapsTo (upperReturnMap F) (Ioo 0 δ₀) (Ioo (-r₀) 0))
    (hu_inv : ∀ x ∈ Ioo (-r₀) r₀, upperReturnMap F (upperReturnMap F x) = x)
    (hl_inv : ∀ x ∈ Ioo (-r₀) r₀, lowerReturnMap F (lowerReturnMap F x) = x)
    (hbound : ∀ x ∈ Ioo (-r) r, x ≠ 0 →
      -c₂ * x ^ (2 * p) ≤ returnDiff F x ∧ returnDiff F x ≤ -c₁ * x ^ (2 * p)) :
    let y : ℝ → ℝ := fun t ↦ lowerReturnMap F (-t)
    let g : ℝ → ℝ := fun t ↦ y t ^ (2 * p + 1) - m ^ (2 * p + 1) * t ^ (2 * p + 1)
    (∀ t ∈ Ioo 0 r_t, t < t - returnDiff F (y t) ∧ t - returnDiff F (y t) ∈ Ioo 0 r₀ ∧
      c₁ * (y t) ^ (2 * p) ≤ -returnDiff F (y t) ∧ -returnDiff F (y t) ≤ c₂ * (y t) ^ (2 * p) ∧
      c₁ * t ^ (2 * p) ≤ y (t - returnDiff F (y t)) - y t) ∧
    (∀ t ∈ Ioo 0 r_t, y t ≤ t → g t ≤ g (t - returnDiff F (y t))) := by
  let y : ℝ → ℝ := fun t ↦ lowerReturnMap F (-t)
  let g : ℝ → ℝ := fun t ↦ y t ^ (2 * p + 1) - m ^ (2 * p + 1) * t ^ (2 * p + 1)
  have hΦ_prop : ∀ t ∈ Ioo 0 r_t, t < t - returnDiff F (y t) ∧ t - returnDiff F (y t) ∈ Ioo 0 r₀ ∧
      c₁ * (y t) ^ (2 * p) ≤ -returnDiff F (y t) ∧ -returnDiff F (y t) ≤ c₂ * (y t) ^ (2 * p) ∧
      c₁ * t ^ (2 * p) ≤ y (t - returnDiff F (y t)) - y t := fun t ht ↦ by
    have ht_δy : -t ∈ ball (0 : ℝ) δ_y := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos ht.1]
      exact ht.2.trans_le hr_t_δy
    have hyt_pos : 0 < y t := hy_pos t ⟨ht.1, ht.2.trans_le (hr_t_δ₀.trans hδ₀_r₀)⟩
    have hyt_δ₀ : y t ∈ Ioo 0 δ₀ := ⟨hyt_pos, (hδy_sub (-t) ht_δy).2⟩
    have hchi_x := hbound (y t) ⟨(neg_lt_zero.mpr hr).trans hyt_pos,
      (hyt_δ₀.2.trans_le hδ₀_r₀).trans hr₀_r⟩ hyt_pos.ne'
    have hneg_chi : returnDiff F (y t) < 0 :=
      hchi_x.2.trans_lt (by have hcp := mul_pos hc₁ (pow_pos hyt_pos (2 * p)); linarith)
    have h_l_inv : lowerReturnMap F (y t) = -t :=
      hl_inv (-t) ⟨neg_lt_neg (ht.2.trans_le (hr_t_δ₀.trans hδ₀_r₀)),
        (neg_lt_zero.mpr ht.1).trans hr₀⟩
    have hu_mem : upperReturnMap F (y t) ∈ Ioo (-r₀) 0 := hu_mp hyt_δ₀
    let t' := t - returnDiff F (y t)
    have ht'_eq : -t' = upperReturnMap F (y t) := by
      dsimp [t']; rw [returnDiff_def, h_l_inv]; ring
    have ht'_mem : t' ∈ Ioo 0 r₀ := ⟨by linarith [ht.1, hneg_chi], by linarith [ht'_eq, hu_mem.1]⟩
    have hchi_u := hbound (-t') ⟨by linarith [hu_mem.1, hr₀_r], by linarith [ht'_mem.1, hr]⟩
      (neg_ne_zero.mpr ht'_mem.1.ne')
    have hu_inv_eq : upperReturnMap F (-t') = y t := by
      rw [ht'_eq]
      exact hu_inv (y t) ⟨(neg_lt_zero.mpr hr₀).trans hyt_pos, hyt_δ₀.2.trans_le hδ₀_r₀⟩
    have hyt'_sub : y t' - y t = -returnDiff F (-t') := by
      dsimp [y]; rw [returnDiff_def, hu_inv_eq]; ring
    have heven : (-t') ^ (2 * p) = t' ^ (2 * p) := by rw [pow_mul, neg_sq, ← pow_mul]
    have hpow_le : t ^ (2 * p) ≤ t' ^ (2 * p) :=
      pow_le_pow_left₀ ht.1.le (by linarith [hneg_chi]) (2 * p)
    refine ⟨by linarith [hneg_chi], ht'_mem, by linarith [hchi_x.2], by linarith [hchi_x.1], ?_⟩
    have hchi_u2 : c₁ * t' ^ (2 * p) ≤ -returnDiff F (-t') := by
      have h := hchi_u.2
      rw [heven] at h
      linarith
    have hc1_le : c₁ * t ^ (2 * p) ≤ c₁ * t' ^ (2 * p) :=
      mul_le_mul_of_nonneg_left hpow_le hc₁.le
    rw [hyt'_sub]; linarith
  refine ⟨hΦ_prop, fun t ht hy_le ↦ ?_⟩
  obtain ⟨hlt, ht'_mem, _, ht'_ub, hy_diff⟩ := hΦ_prop t ht
  let t' := t - returnDiff F (y t)
  have hyt_pos : 0 < y t := hy_pos t ⟨ht.1, ht.2.trans_le (hr_t_δ₀.trans hδ₀_r₀)⟩
  have hy_mono_t : y t ≤ y t' :=
    (hy_mono ⟨ht.1.le, ht.2.trans_le (hr_t_δ₀.trans hδ₀_r₀)⟩ ⟨ht'_mem.1.le, ht'_mem.2⟩ hlt).le
  have ht'_le_2t : t' ≤ 2 * t := by
    have hpow_2 : t ^ (2 * p) ≤ t ^ 2 :=
      pow_le_pow_of_le_one ht.1.le (ht.2.le.trans hr_t_1) (by omega : 2 ≤ 2 * p)
    have h2 : c₂ * y t ^ (2 * p) ≤ c₂ * t ^ 2 :=
      mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hyt_pos.le hy_le (2 * p)).trans hpow_2) hc₂.le
    have hct : c₂ * t ≤ 1 := (mul_le_mul_of_nonneg_left ht.2.le hc₂.le).trans hr_t_c₂
    have hc2t : c₂ * t ^ 2 ≤ t := by nlinarith [ht.1]
    dsimp [t'] at *; linarith [ht'_ub]
  have h_lhs := pow_succ_sub_pow_succ_ge (n := 2 * p) hyt_pos.le hy_mono_t
  have h_rhs := pow_succ_sub_pow_succ_le (n := 2 * p) ht.1.le hlt.le
  have h_lhs' : ((2 * p + 1 : ℕ) : ℝ) * c₁ * t ^ (2 * p) * y t ^ (2 * p) ≤
      y t' ^ (2 * p + 1) - y t ^ (2 * p + 1) := by
    have h1 : ((2 * p + 1 : ℕ) : ℝ) * y t ^ (2 * p) * (c₁ * t ^ (2 * p)) ≤
        ((2 * p + 1 : ℕ) : ℝ) * y t ^ (2 * p) * (y t' - y t) :=
      mul_le_mul_of_nonneg_left hy_diff (by positivity)
    linarith
  have h2t_nn : 0 ≤ (2 * t) ^ (2 * p) := pow_nonneg (mul_nonneg zero_le_two ht.1.le) _
  have h1 : t' ^ (2 * p) * (t' - t) ≤ (2 * t) ^ (2 * p) * (c₂ * y t ^ (2 * p)) :=
    mul_le_mul (pow_le_pow_left₀ ht'_mem.1.le ht'_le_2t _) (by linarith [ht'_ub])
      (sub_nonneg.mpr hlt.le) h2t_nn
  have h2 : ((2 * p + 1 : ℕ) : ℝ) * (t' ^ (2 * p) * (t' - t)) ≤
      ((2 * p + 1 : ℕ) : ℝ) * ((2 * t) ^ (2 * p) * (c₂ * y t ^ (2 * p))) :=
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have h3 : m ^ (2 * p + 1) * (t' ^ (2 * p + 1) - t ^ (2 * p + 1)) ≤
      m ^ (2 * p + 1) * (((2 * p + 1 : ℕ) : ℝ) * (2 * t) ^ (2 * p) * (c₂ * y t ^ (2 * p))) :=
    mul_le_mul_of_nonneg_left (by linarith [h_rhs, h2]) (pow_nonneg hm_pos.le _)
  have h4 : m ^ (2 * p + 1) * (2 ^ (2 * p) * c₂) ≤ c₁ := by
    rw [← le_div_iff₀ (mul_pos (by positivity) hc₂)]; exact hm_pow_le
  have h5 : m ^ (2 * p + 1) * (((2 * p + 1 : ℕ) : ℝ) * (2 * t) ^ (2 * p) * (c₂ * y t ^ (2 * p))) =
      (m ^ (2 * p + 1) * (2 ^ (2 * p) * c₂)) *
        (((2 * p + 1 : ℕ) : ℝ) * t ^ (2 * p) * y t ^ (2 * p)) := by
    rw [mul_pow]; ring
  have hty_nn : 0 ≤ ((2 * p + 1 : ℕ) : ℝ) * t ^ (2 * p) * y t ^ (2 * p) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le _)) (pow_nonneg hyt_pos.le _)
  have h6 : (m ^ (2 * p + 1) * (2 ^ (2 * p) * c₂)) *
        (((2 * p + 1 : ℕ) : ℝ) * t ^ (2 * p) * y t ^ (2 * p)) ≤
      c₁ * (((2 * p + 1 : ℕ) : ℝ) * t ^ (2 * p) * y t ^ (2 * p)) :=
    mul_le_mul_of_nonneg_right h4 hty_nn
  dsimp [g]; linarith

private lemma linear_bound_lowerReturnMap_of_two_sided_bounds {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin 1 F) (hFf : IsForwardSewedFocus F)
    {p : ℕ} (hp : 1 ≤ p) {r c₁ c₂ : ℝ} (hr : 0 < r) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hbound : ∀ x ∈ Ioo (-r) r, x ≠ 0 →
      -c₂ * x ^ (2 * p) ≤ returnDiff F x ∧ returnDiff F x ≤ -c₁ * x ^ (2 * p)) :
    ∃ L > 0, ∃ r₁ > 0, ∀ x ∈ Ioo 0 r₁, -L * x ≤ lowerReturnMap F x := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  obtain ⟨r₀, δ₀, hδ₀, hδ₀_r₀, hr₀_r, _, hu_mp, _, _, hu_inv, hl_inv, _, hl_anti,
    _, hl_cont, _, _, _, _, _, _, _, hsign, _, _, _⟩ :=
    exists_returnDiff_props (le_refl 1) hFm hFf hr
  have hr₀ : 0 < r₀ := hδ₀.trans_le hδ₀_r₀
  let y : ℝ → ℝ := fun t ↦ lowerReturnMap F (-t)
  have hy_pos : ∀ t ∈ Ioo 0 r₀, 0 < y t := fun t ht ↦ by
    have hm := (hsign (-t) ⟨neg_lt_neg ht.2, by linarith [ht.1, hr₀]⟩
      (neg_ne_zero.mpr ht.1.ne')).2
    nlinarith [ht.1]
  have hy_mono : StrictMonoOn y (Ico 0 r₀) := fun a ha b hb hab ↦ by
    dsimp [y]
    exact hl_anti ⟨neg_lt_neg hb.2, by linarith [hb.1]⟩ ⟨neg_lt_neg ha.2, by linarith [ha.1]⟩
      (neg_lt_neg hab)
  have hl_tend : Tendsto (lowerReturnMap F) (𝓝 0) (𝓝 0) := by
    simpa [lowerReturnMap_zero] using
      (hl_cont.continuousAt (Ioo_mem_nhds (neg_lt_zero.mpr hr₀) hr₀)).tendsto
  obtain ⟨δ_y, hδ_y, hδ_y_sub⟩ := Metric.mem_nhds_iff.mp
    (hl_tend.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hδ₀) hδ₀))
  let r_t := min δ₀ (min δ_y (min 1 (1 / c₂)))
  have hr_t : 0 < r_t := lt_min hδ₀ (lt_min hδ_y (lt_min zero_lt_one (div_pos one_pos hc₂)))
  have hr_t_δ₀ : r_t ≤ δ₀ := min_le_left _ _
  have hr_t_δy : r_t ≤ δ_y := (min_le_right _ _).trans (min_le_left _ _)
  have hr_t_1 : r_t ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_t_c₂ : c₂ * r_t ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))) hc₂.le).trans_eq (mul_div_cancel₀ 1 hc₂.ne')
  let m := min (1 / 2) (c₁ / (2 ^ (2 * p) * c₂))
  have hm_pos : 0 < m := lt_min (by norm_num) (div_pos hc₁ (mul_pos (by positivity) hc₂))
  have hm_le1 : m ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hm_pow_le : m ^ (2 * p + 1) ≤ c₁ / (2 ^ (2 * p) * c₂) :=
    (pow_le_of_le_one hm_pos.le hm_le1 (by omega : 2 * p + 1 ≠ 0)).trans (min_le_right _ _)
  let g : ℝ → ℝ := fun t ↦ y t ^ (2 * p + 1) - m ^ (2 * p + 1) * t ^ (2 * p + 1)
  obtain ⟨hΦ_prop, hg_step⟩ := linear_bound_step_monotone hp hr hr₀ hδ₀_r₀ hr₀_r hc₁ hc₂ hm_pos
    hm_pow_le hr_t_δ₀ hr_t_δy hr_t_1 hr_t_c₂ hy_pos hy_mono hδ_y_sub hu_mp hu_inv hl_inv hbound
  have hy_lb : ∀ T ∈ Ioo 0 r_t, (m / 4) * T ≤ y T := by
    intro T hT
    classical
    by_contra hlt_m4
    have hyT_lt : y T < (m / 4) * T := not_le.mp hlt_m4
    have h_all_lt : ∀ t ∈ Icc (T / 4) T, y t < m * t := fun t ht ↦ by
      have h1 : y t ≤ y T :=
        hy_mono.monotoneOn
          ⟨by linarith [hT.1, ht.1], ht.2.trans_lt (hT.2.trans_le (hr_t_δ₀.trans hδ₀_r₀))⟩
          ⟨hT.1.le, hT.2.trans_le (hr_t_δ₀.trans hδ₀_r₀)⟩ ht.2
      nlinarith [ht.1, hm_pos]
    let Φ : ℝ → ℝ := fun t ↦ t - returnDiff F (y t)
    let s : ℕ → ℝ := Nat.rec (T / 4) fun _ t ↦ Φ t
    let δ_step := c₁ * y (T / 4) ^ (2 * p)
    have hT4_r₀ : T / 4 ∈ Ioo 0 r₀ := ⟨by linarith [hT.1], by linarith [hT.2, hr_t_δ₀, hδ₀_r₀]⟩
    have hδ_step : 0 < δ_step := mul_pos hc₁ (pow_pos (hy_pos (T / 4) hT4_r₀) _)
    have hs0 : s 0 = T / 4 := rfl
    have hinv : ∀ k : ℕ, (∃ j ≤ k, T < s j) ∨
        (T / 4 ≤ s k ∧ s k ≤ T ∧ g (s 0) ≤ g (s k) ∧ s k + δ_step ≤ s (k + 1)) := by
      intro k
      induction k with
      | zero =>
        right
        obtain ⟨_, _, hlb, _, _⟩ := hΦ_prop (T / 4) ⟨by linarith [hT.1], by linarith [hT.1, hT.2]⟩
        have hlb' : c₁ * y (T / 4) ^ (2 * p) ≤ -returnDiff F (y (T / 4)) := hlb
        refine ⟨hs0 ▸ le_rfl, hs0 ▸ by linarith [hT.1], le_rfl, ?_⟩
        change s 0 + δ_step ≤ Φ (s 0)
        rw [hs0]; dsimp [Φ, δ_step]; linarith [hlb']
      | succ k ih =>
        rcases ih with ⟨j, hjk, hj⟩ | ⟨hk_lb, hk_ub, hgk, hstep_k⟩
        · exact Or.inl ⟨j, hjk.trans (Nat.le_succ k), hj⟩
        · by_cases hgt : T < s (k + 1)
          · exact Or.inl ⟨k + 1, le_rfl, hgt⟩
          · right
            have hk1_ub : s (k + 1) ≤ T := not_lt.mp hgt
            have hk1_lb : T / 4 ≤ s (k + 1) := by linarith [hstep_k, hδ_step]
            have hsk_mem : s k ∈ Ioo 0 r_t := ⟨by linarith [hT.1], hk_ub.trans_lt hT.2⟩
            have hk1_mem : s (k + 1) ∈ Ioo 0 r_t := ⟨by linarith [hT.1], hk1_ub.trans_lt hT.2⟩
            have hyk_le : y (s k) ≤ s k := (h_all_lt (s k) ⟨hk_lb, hk_ub⟩).le.trans
              (mul_le_of_le_one_left (by linarith [hT.1]) hm_le1)
            obtain ⟨_, _, hlb1, _, _⟩ := hΦ_prop (s (k + 1)) hk1_mem
            have hy_ge : y (T / 4) ≤ y (s (k + 1)) :=
              hy_mono.monotoneOn ⟨by linarith [hT.1], by linarith [hT.2, hr_t_δ₀, hδ₀_r₀]⟩
                ⟨hk1_mem.1.le, hk1_mem.2.trans_le (hr_t_δ₀.trans hδ₀_r₀)⟩ hk1_lb
            have h1 : δ_step ≤ c₁ * y (s (k + 1)) ^ (2 * p) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hy_pos (T / 4) hT4_r₀).le hy_ge _) hc₁.le
            exact ⟨hk1_lb, hk1_ub, hgk.trans (hg_step (s k) hsk_mem hyk_le),
              by change s (k + 1) + δ_step ≤ Φ (s (k + 1)); linarith [hlb1]⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (T / δ_step)
    have hK_gt : T < (K : ℝ) * δ_step := by rwa [div_lt_iff₀ hδ_step] at hK
    have hex_gt : ∃ j : ℕ, T < s j := Classical.byContradiction fun hnone ↦ by
      have hnone' : ∀ j : ℕ, s j ≤ T := fun j ↦ not_lt.mp fun h ↦ hnone ⟨j, h⟩
      have hlin : ∀ j : ℕ, T / 4 + (j : ℝ) * δ_step ≤ s j := fun j ↦ by
        induction j with | zero => simp [hs0] | succ j _ =>
          rcases hinv j with ⟨i, _, hi⟩ | ⟨_, _, _, hstep_j⟩
          · exact absurd hi (not_lt.mpr (hnone' i))
          · push_cast; linarith
      linarith [hlin K, hnone' K, hT.1]
    let inst : DecidablePred (fun j : ℕ ↦ T < s j) := Classical.decPred _
    let N := @Nat.find (fun j : ℕ ↦ T < s j) inst hex_gt
    have hN_gt : T < s N := @Nat.find_spec (fun j : ℕ ↦ T < s j) inst hex_gt
    have hN_pos : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · exfalso; rw [h0, hs0] at hN_gt; linarith [hT.1]
      · exact hpos
    let n := N - 1
    have hn_succ : n + 1 = N := Nat.sub_add_cancel hN_pos
    have h_all_le_n : ∀ j ≤ n, s j ≤ T := fun j hj ↦
      not_lt.mp (@Nat.find_min (fun j : ℕ ↦ T < s j) inst hex_gt _ (by omega : j < N))
    have hn_inv : T / 4 ≤ s n ∧ s n ≤ T ∧ g (s 0) ≤ g (s n) := by
      rcases hinv n with ⟨j, hjn, hj⟩ | ⟨hlb, hub, hg_le, _⟩
      · exact absurd hj (not_lt.mpr (h_all_le_n j hjn))
      · exact ⟨hlb, hub, hg_le⟩
    have hsn_mem : s n ∈ Ioo 0 r_t := ⟨by linarith [hT.1, hn_inv.1], hn_inv.2.1.trans_lt hT.2⟩
    have hyn_le : y (s n) ≤ s n :=
      (h_all_lt (s n) ⟨hn_inv.1, hn_inv.2.1⟩).le.trans
        (mul_le_of_le_one_left (by linarith [hT.1]) hm_le1)
    obtain ⟨_, _, _, hsn_ub, _⟩ := hΦ_prop (s n) hsn_mem
    have hsn_2 : s N ≤ 2 * s n := by
      have hyn_pos : 0 < y (s n) :=
        hy_pos (s n) ⟨hsn_mem.1, hsn_mem.2.trans_le (hr_t_δ₀.trans hδ₀_r₀)⟩
      have hpow_s : s n ^ (2 * p) ≤ s n ^ 2 :=
        pow_le_pow_of_le_one hsn_mem.1.le (hsn_mem.2.le.trans hr_t_1) (by omega : 2 ≤ 2 * p)
      have h2 : c₂ * y (s n) ^ (2 * p) ≤ c₂ * s n ^ 2 :=
        mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hyn_pos.le hyn_le _).trans hpow_s) hc₂.le
      have hcsn : c₂ * s n ≤ 1 := (mul_le_mul_of_nonneg_left hsn_mem.2.le hc₂.le).trans hr_t_c₂
      have hc2_sn : c₂ * s n ^ 2 ≤ s n := by nlinarith [hsn_mem.1]
      have h_phi : Φ (s n) ≤ 2 * s n := by change s n - returnDiff F (y (s n)) ≤ 2 * s n; linarith
      rw [← hn_succ]; exact h_phi
    have hyT_pow : y (s n) ^ (2 * p + 1) ≤ y T ^ (2 * p + 1) :=
      pow_le_pow_left₀ (hy_pos (s n) ⟨hsn_mem.1, hsn_mem.2.trans_le (hr_t_δ₀.trans hδ₀_r₀)⟩).le
        (hy_mono.monotoneOn
          ⟨hsn_mem.1.le, (hsn_mem.2.trans_le hr_t_δ₀).trans_le hδ₀_r₀⟩
          ⟨hT.1.le, hT.2.trans_le (hr_t_δ₀.trans hδ₀_r₀)⟩ hn_inv.2.1) _
    have hg_n : m ^ (2 * p + 1) * (T / 2) ^ (2 * p + 1) + g (T / 4) < y (s n) ^ (2 * p + 1) := by
      have hpow_sn := pow_lt_pow_left₀ (show T / 2 < s n by linarith) (by linarith [hT.1])
        (by omega : 2 * p + 1 ≠ 0)
      have h1 := mul_lt_mul_of_pos_left hpow_sn (pow_pos hm_pos (2 * p + 1))
      have hg_s0 : g (T / 4) ≤ g (s n) := hs0 ▸ hn_inv.2.2
      dsimp [g] at hg_s0; linarith
    have h_diff_pow : (T / 4) ^ (2 * p + 1) ≤ (T / 2) ^ (2 * p + 1) - (T / 4) ^ (2 * p + 1) := by
      have h2p : (2 : ℝ) ^ (2 * p + 1) ≥ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : (T / 2) ^ (2 * p + 1) = 2 ^ (2 * p + 1) * (T / 4) ^ (2 * p + 1) := by
        rw [← mul_pow]; congr 1; ring
      rw [h1]; nlinarith [pow_pos (by linarith [hT.1] : 0 < T / 4) (2 * p + 1)]
    have hyT4_pos : 0 < y (T / 4) ^ (2 * p + 1) := pow_pos (hy_pos (T / 4) hT4_r₀) _
    have hmul : ((m / 4) * T) ^ (2 * p + 1) = m ^ (2 * p + 1) * (T / 4) ^ (2 * p + 1) := by
      rw [← mul_pow]; congr 1; ring
    have h2 : m ^ (2 * p + 1) * (T / 4) ^ (2 * p + 1) ≤
        m ^ (2 * p + 1) * ((T / 2) ^ (2 * p + 1) - (T / 4) ^ (2 * p + 1)) :=
      mul_le_mul_of_nonneg_left h_diff_pow (pow_nonneg hm_pos.le _)
    have hg_eq : m ^ (2 * p + 1) * (T / 2) ^ (2 * p + 1) + g (T / 4) =
        m ^ (2 * p + 1) * ((T / 2) ^ (2 * p + 1) - (T / 4) ^ (2 * p + 1)) +
          y (T / 4) ^ (2 * p + 1) := by dsimp [g]; ring
    have h_pow_lt : y T ^ (2 * p + 1) < ((m / 4) * T) ^ (2 * p + 1) :=
      pow_lt_pow_left₀ hyT_lt (hy_pos T ⟨hT.1, hT.2.trans_le (hr_t_δ₀.trans hδ₀_r₀)⟩).le (by omega)
    linarith
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
    (hl_tend.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hr_t) hr_t))
  refine ⟨4 / m, div_pos (by norm_num) hm_pos, min r₁ r₀, lt_min hr₁ hr₀, fun x hx ↦ ?_⟩
  have hxb : x ∈ ball (0 : ℝ) r₁ := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2.trans_le (min_le_left _ _)
  have hxr₀ : x ∈ Ioo (-r₀) r₀ :=
    ⟨(neg_lt_zero.mpr hr₀).trans hx.1, hx.2.trans_le (min_le_right _ _)⟩
  have hwx_neg : lowerReturnMap F x < 0 := by
    have hm := (hsign x hxr₀ hx.1.ne').2; nlinarith [hx.1]
  have hlb := hy_lb (-lowerReturnMap F x) ⟨neg_pos.mpr hwx_neg, by linarith [(hr₁_sub hxb).1]⟩
  rw [show y (-lowerReturnMap F x) = x by dsimp [y]; rw [neg_neg, hl_inv x hxr₀]] at hlb
  have hmul : (4 / m) * ((m / 4) * (-lowerReturnMap F x)) ≤ (4 / m) * x :=
    mul_le_mul_of_nonneg_left hlb (div_nonneg (by norm_num) hm_pos.le)
  have hcancel : (4 / m) * ((m / 4) * -lowerReturnMap F x) = -lowerReturnMap F x := by
    field_simp [hm_pos.ne']
  linarith

/-- Time-orientation normalization aligning any `IsSewedFocus` with Eq. (3) (`P⁺(0,0) > 0`,
`P⁻(0,0) < 0`): returns `F` if `0 < F.pPlus (0, 0)` and `F.timeReverse` otherwise. -/
noncomputable def orientedField (F : PlanarSwitchedField) : PlanarSwitchedField := by
  classical
  exact if 0 < F.pPlus (0, 0) then F else F.timeReverse

/-- Explicit defining formula for `orientedField`. -/
theorem orientedField_def (F : PlanarSwitchedField) :
    orientedField F = @ite _ (0 < F.pPlus (0, 0)) (Classical.propDecidable _) F F.timeReverse :=
  rfl

/-- If `F` is already a forward sewed focus, `orientedField F = F`. -/
@[simp]
theorem orientedField_of_isForwardSewedFocus {F : PlanarSwitchedField}
    (hFf : IsForwardSewedFocus F) : orientedField F = F := by
  classical
  simp [orientedField, hFf.1]

/-- If `F.timeReverse` is a forward sewed focus, `orientedField F = F.timeReverse`. -/
@[simp]
theorem orientedField_of_isForwardSewedFocus_timeReverse {F : PlanarSwitchedField}
    (hFr : IsForwardSewedFocus F.timeReverse) : orientedField F = F.timeReverse := by
  classical
  have hneg : ¬ 0 < F.pPlus (0, 0) := by
    have h1 := hFr.1
    simp only [PlanarSwitchedField.timeReverse_pPlus] at h1
    linarith
  simp [orientedField, hneg]

/-- For every sewed focus `F`, `orientedField F` is a forward sewed focus. -/
theorem isForwardSewedFocus_orientedField {F : PlanarSwitchedField} (hFs : IsSewedFocus F) :
    IsForwardSewedFocus (orientedField F) := by
  rcases hFs with hFf | hFr
  · rwa [orientedField_of_isForwardSewedFocus hFf]
  · rwa [orientedField_of_isForwardSewedFocus_timeReverse hFr]

/-- `orientedField` preserves `IsCkStarNearOrigin`. -/
theorem isCkStarNearOrigin_orientedField {k : ℕ∞ω} {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin k F) : IsCkStarNearOrigin k (orientedField F) := by
  classical
  by_cases h : 0 < F.pPlus (0, 0)
  · simp [orientedField, h, hFm]
  · simp [orientedField, h, hFm.timeReverse]

/-- Forward-oriented version of Theorem `thm:strong`: if `F` is a `C^k_*` forward sewed focus
and for some `p ≥ 1` with `2p ≤ k` the return difference `χ = returnDiff F` is `C^{2p}` at `0`
with `χ^{(s)}(0) = 0` for `1 ≤ s < 2p` and `χ^{(2p)}(0) ≠ 0`, then local trajectories approach
`(0, 0)` in infinite forward time if `χ^{(2p)}(0) < 0` and in infinite backward time if
`χ^{(2p)}(0) > 0`. -/
theorem thm_strong_of_forward {F : PlanarSwitchedField} {k : ℕ∞ω} {p : ℕ}
    (hFm : IsCkStarNearOrigin k F) (hFf : IsForwardSewedFocus F)
    (hp : 1 ≤ p) (hpk : ((2 * p : ℕ) : ℕ∞ω) ≤ k)
    (hchi_c : ContDiffAt ℝ (2 * p : ℕ) (returnDiff F) 0)
    (hchi_van : ∀ s ∈ Ico 1 (2 * p), iteratedDeriv s (returnDiff F) 0 = 0)
    (hchi_ne : iteratedDeriv (2 * p) (returnDiff F) 0 ≠ 0) :
    (iteratedDeriv (2 * p) (returnDiff F) 0 < 0 ∧
      ∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∃ U ∈ 𝓝 (0 : ℝ × ℝ),
        ApproachesOriginInInfiniteTimeOn F U W) ∨
    (0 < iteratedDeriv (2 * p) (returnDiff F) 0 ∧
      ∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∃ U ∈ 𝓝 (0 : ℝ × ℝ),
        ApproachesOriginInInfiniteTimeOn F.timeReverse U W) := by
  have hk1 : (1 : ℕ∞ω) ≤ k :=
    le_trans (by exact_mod_cast (show 1 ≤ 2 * p by omega)) hpk
  have hFm1 : IsCkStarNearOrigin 1 F := hFm.of_le hk1
  obtain ⟨r, c₁, c₂, hr, hc₁, hc₁₂, hneg_bd, hpos_bd⟩ :=
    taylor_returnDiff_bounds hp hchi_c hchi_van hchi_ne
  let r' := min r 1
  have hr' : 0 < r' := lt_min hr zero_lt_one
  have hpow_le_sq : ∀ x ∈ Ioo (-r') r', x ^ (2 * p) ≤ x ^ 2 := fun x hx ↦ by
    have hax : |x| ≤ 1 := (abs_lt.mpr ⟨by linarith [hx.1, min_le_right r 1],
      by linarith [hx.2, min_le_right r 1]⟩).le
    have hsq1 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    have h1 : (x ^ 2) ^ p ≤ (x ^ 2) ^ 1 := pow_le_pow_of_le_one (sq_nonneg x) hsq1 hp
    rw [← pow_mul] at h1
    simpa [mul_comm] using h1
  rcases lt_or_gt_of_ne hchi_ne with hd_neg | hd_pos
  · left
    refine ⟨hd_neg, ?_⟩
    have h2s : ∀ x ∈ Ioo (-r') r', x ≠ 0 →
        -c₂ * x ^ (2 * p) ≤ returnDiff F x ∧ returnDiff F x ≤ -c₁ * x ^ (2 * p) := fun x hx hne ↦
      hneg_bd hd_neg x ⟨by linarith [hx.1, min_le_left r 1], hx.2.trans_le (min_le_left r 1)⟩ hne
    obtain ⟨L, _, r₁, hr₁, hL_bd⟩ :=
      linear_bound_lowerReturnMap_of_two_sided_bounds hFm1 hFf hp hr' hc₁ hc₁₂ h2s
    let r₂ := min r' r₁
    have hr₂ : 0 < r₂ := lt_min hr' hr₁
    have hquad : ∀ x ∈ Ioo (-r₂) r₂, x ≠ 0 →
        -c₂ * x ^ 2 ≤ returnDiff F x ∧ returnDiff F x < 0 := fun x hx hne ↦ by
      have hx' : x ∈ Ioo (-r') r' :=
        ⟨by linarith [hx.1, min_le_left r' r₁], hx.2.trans_le (min_le_left r' r₁)⟩
      have h1 := h2s x hx' hne
      have hxm_pos : 0 < x ^ (2 * p) := by rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hne) p
      have hc1_pos : -c₁ * x ^ (2 * p) < 0 := by nlinarith
      have hle_sq : -c₂ * x ^ 2 ≤ -c₂ * x ^ (2 * p) := by
        nlinarith [hc₁.trans_le hc₁₂, hpow_le_sq x hx']
      exact ⟨hle_sq.trans h1.1, h1.2.trans_lt hc1_pos⟩
    have hL' : ∀ x ∈ Ioo 0 r₂, -L * x ≤ lowerReturnMap F x := fun x hx ↦
      hL_bd x ⟨hx.1, hx.2.trans_le (min_le_right r' r₁)⟩
    exact approachesOriginInInfiniteTimeOn_of_returnDiff_bounds hFm1 hFf hr₂ hquad hL'
  · right
    refine ⟨hd_pos, ?_⟩
    have h2s_x_full : ∀ x ∈ Ioo (-r') r', x ≠ 0 →
        -c₂ * x ^ (2 * p) ≤ returnDiff F.xFlip x ∧ returnDiff F.xFlip x ≤ -c₁ * x ^ (2 * p) :=
      fun x hx hne ↦ by
        have hnx : -x ∈ Ioo (-r) r :=
          ⟨by linarith [hx.2, min_le_left r 1], by linarith [hx.1, min_le_left r 1]⟩
        have h1 := hpos_bd hd_pos (-x) hnx (neg_ne_zero.mpr hne)
        have heven : (-x) ^ (2 * p) = x ^ (2 * p) := by rw [pow_mul, neg_sq, ← pow_mul]
        rw [heven] at h1
        rw [returnDiff_xFlip]
        exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    obtain ⟨L, _, r₁, hr₁, hLx_bd⟩ := linear_bound_lowerReturnMap_of_two_sided_bounds
      hFm1.xFlip (isForwardSewedFocus_xFlip_iff.mpr hFf) hp hr' hc₁ hc₁₂ h2s_x_full
    let r₂ := min r' r₁
    have hr₂ : 0 < r₂ := lt_min hr' hr₁
    have hquad : ∀ x ∈ Ioo (-r₂) r₂, x ≠ 0 →
        0 < returnDiff F x ∧ returnDiff F x ≤ c₂ * x ^ 2 := fun x hx hne ↦ by
      have hx' : x ∈ Ioo (-r') r' :=
        ⟨by linarith [hx.1, min_le_left r' r₁], hx.2.trans_le (min_le_left r' r₁)⟩
      have h1 := hpos_bd hd_pos x
        ⟨by linarith [hx'.1, min_le_left r 1], hx'.2.trans_le (min_le_left r 1)⟩ hne
      have hxm_pos : 0 < x ^ (2 * p) := by rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hne) p
      exact ⟨by nlinarith [hc₁, h1.1],
        h1.2.trans (by nlinarith [hc₁.trans_le hc₁₂, hpow_le_sq x hx'])⟩
    have hL' : ∀ x ∈ Ioo (-r₂) 0, lowerReturnMap F x ≤ L * (-x) := fun x hx ↦ by
      have h1 := hLx_bd (-x) ⟨neg_pos.mpr hx.2, by linarith [hx.1, min_le_right r' r₁]⟩
      rw [lowerReturnMap_xFlip, neg_neg] at h1
      linarith
    exact approachesOriginInInfiniteTimeOn_timeReverse_of_returnDiff_bounds hFm1 hFf hr₂ hquad hL'

/-- **Theorem `thm:strong`**: if `(0, 0)` is a sewed focus of a `C^k_*` system `F` and for some
`p : ℕ` with `2 * p ≤ k` the return difference `χ = returnDiff (orientedField F)` (where
`orientedField F` is the Eq. (3)-oriented field, equal to `F` when `IsForwardSewedFocus F`
and `F.timeReverse` otherwise) is `C^{2p}` at `0` with `χ^{(s)}(0) = 0` for `1 ≤ s < 2p` and
`χ^{(2p)}(0) ≠ 0` (automatically forcing `1 ≤ p` since `χ(0) = 0`), then trajectories of
`orientedField F` near `(0, 0)` approach the origin in infinite forward time if `χ^{(2p)}(0) < 0`
and in infinite backward time (`(orientedField F).timeReverse`) if `χ^{(2p)}(0) > 0`. -/
theorem thm_strong {F : PlanarSwitchedField} {k : ℕ∞ω} {p : ℕ}
    (hFm : IsCkStarNearOrigin k F) (hFs : IsSewedFocus F)
    (hpk : ((2 * p : ℕ) : ℕ∞ω) ≤ k)
    (hchi_c : ContDiffAt ℝ (2 * p : ℕ) (returnDiff (orientedField F)) 0)
    (hchi_van : ∀ s ∈ Ico 1 (2 * p), iteratedDeriv s (returnDiff (orientedField F)) 0 = 0)
    (hchi_ne : iteratedDeriv (2 * p) (returnDiff (orientedField F)) 0 ≠ 0) :
    (iteratedDeriv (2 * p) (returnDiff (orientedField F)) 0 < 0 ∧
      ∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∃ U ∈ 𝓝 (0 : ℝ × ℝ),
        ApproachesOriginInInfiniteTimeOn (orientedField F) U W) ∨
    (0 < iteratedDeriv (2 * p) (returnDiff (orientedField F)) 0 ∧
      ∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∃ U ∈ 𝓝 (0 : ℝ × ℝ),
        ApproachesOriginInInfiniteTimeOn (orientedField F).timeReverse U W) := by
  have hp : 1 ≤ p := by
    by_contra h
    have hp0 : p = 0 := by omega
    subst hp0
    simp [returnDiff_zero] at hchi_ne
  exact thm_strong_of_forward (isCkStarNearOrigin_orientedField hFm)
    (isForwardSewedFocus_orientedField hFs) hp hpk hchi_c hchi_van hchi_ne

end Papers.arxiv_2306_09743
