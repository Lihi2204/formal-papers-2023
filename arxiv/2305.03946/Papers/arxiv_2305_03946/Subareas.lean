module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nonthaphat Wongwattanakij, Nattawut
   Phetmak, Chaiporn Jaikaeo, Jittat Fakcharoenphol, "An Improved PTAS for Covering Targets with
   Mobile Sensors", arXiv:2305.03946, https://arxiv.org/abs/2305.03946. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03946.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimal Subarea Count Bound and Appendix A Counterexample

This module formalizes two results from Wongwattanakij, Phetmak, Jaikaeo, and Fakcharoenphol
(`arXiv:2305.03946`):

1. **Lemma 3.1 (Gao et al., `main.tex:304-306`)**: the number of minimal subareas defined by
   intersections of $n$ detection cycles of radius $r > 0$ is $O(n^2)$ (specifically at most
   $28 n^2$).
2. **Appendix A Counterexample (`sect:counter`, `main.tex:319-321, 798-855`)**: refuting the
   $O(m^2)$ cell sensor bound of Gao et al. by constructing, for any $r > 0$, $m \ge 1$, and
   $k \ge 1$, a $k$-MMTC instance with all $k$ targets inside a single $2mr \times 2mr$ cell
   whose every optimal solution employs at least $k$ sensors.

## Main results

- `card_minimalSubareas_le`: `(minimalSubareas T r).card ≤ 28 * T.card ^ 2`.
- `counterexample_gao_sensor_bound`: Appendix A counterexample requiring at least $k$ sensors
  in every optimal solution inside a single $2mr \times 2mr$ cell.
-/

public section

namespace Papers.arxiv_2305_03946

section SubareaBound

/-- Right-limit membership predicate at a boundary point `y`: whether `t` is covered by
`y + (ε, 0)` for all sufficiently small `ε > 0`. -/
private def rightLimitMem (r : ℝ) (y t : Point2) : Prop :=
  dist y t < r ∨ (dist y t = r ∧ y 0 < t 0)

/-- The set of targets covered immediately to the right of `y`. -/
private noncomputable def rightLimitSet (T : Finset Point2) (r : ℝ) (y : Point2) :
    Finset Point2 := by
  classical
  exact T.filter (rightLimitMem r y)

private theorem mem_rightLimitSet_iff {T : Finset Point2} {r : ℝ} {y t : Point2} :
    t ∈ rightLimitSet T r y ↔ t ∈ T ∧ rightLimitMem r y t := by
  classical
  simp [rightLimitSet]

/-- Every nonempty realized covered-set is realized either directly at a point on some detection
cycle boundary, or as the right-limit set at a point on some detection cycle boundary. -/
private theorem exists_circle_witness_of_mem_minimalSubareas {T : Finset Point2} {r : ℝ}
    (hr : 0 < r) {A : Finset Point2} (hA : A ∈ minimalSubareas T r) :
    ∃ t₀ ∈ T, ∃ y : Point2, dist y t₀ = r ∧
      (coveredSet T r y = A ∨ rightLimitSet T r y = A) := by
  classical
  obtain ⟨_, hAne, x, hxA⟩ := mem_minimalSubareas_iff.mp hA
  by_cases hon : ∃ t₀ ∈ T, dist x t₀ = r
  · obtain ⟨t₀, ht₀, hdist⟩ := hon
    exact ⟨t₀, ht₀, x, hdist, Or.inl hxA⟩
  · push Not at hon
    let cand : Finset ℝ :=
      T.biUnion fun t ↦
        {(x 0 - t 0) + Real.sqrt (r ^ 2 - (x 1 - t 1) ^ 2),
         (x 0 - t 0) - Real.sqrt (r ^ 2 - (x 1 - t 1) ^ 2)}
    let E : Finset ℝ :=
      cand.filter (fun s ↦ 0 < s ∧ ∃ t ∈ T, dist (mkPoint (x 0 - s) (x 1)) t = r)
    have hE_ne : E.Nonempty := by
      obtain ⟨t₁, ht₁A⟩ := hAne
      rw [← hxA] at ht₁A
      obtain ⟨ht₁T, hle⟩ := mem_coveredSet_iff.mp ht₁A
      have hlt : dist x t₁ < r := lt_of_le_of_ne hle (hon t₁ ht₁T)
      have hsq : (x 0 - t₁ 0) ^ 2 + (x 1 - t₁ 1) ^ 2 < r ^ 2 :=
        (dist_lt_iff_sq_lt hr.le).mp hlt
      set d := Real.sqrt (r ^ 2 - (x 1 - t₁ 1) ^ 2) with hd_def
      have hd_sq : d ^ 2 = r ^ 2 - (x 1 - t₁ 1) ^ 2 := Real.sq_sqrt (by nlinarith)
      have hd_gt : |x 0 - t₁ 0| < d := by
        have h1 : (x 0 - t₁ 0) ^ 2 < d ^ 2 := by linarith
        have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
        rw [abs_lt]
        constructor <;> nlinarith
      let s₁ := (x 0 - t₁ 0) + d
      have hs₁_pos : 0 < s₁ := by
        have := (abs_lt.mp hd_gt).1
        linarith
      have hs₁_dist : dist (mkPoint (x 0 - s₁) (x 1)) t₁ = r := by
        have hsq' : dist (mkPoint (x 0 - s₁) (x 1)) t₁ ^ 2 = r ^ 2 := by
          rw [dist_sq_eq]
          simp only [mkPoint_zero, mkPoint_one, s₁]
          nlinarith
        nlinarith [dist_nonneg (x := mkPoint (x 0 - s₁) (x 1)) (y := t₁)]
      refine ⟨s₁, Finset.mem_filter.mpr ⟨?_, hs₁_pos, t₁, ht₁T, hs₁_dist⟩⟩
      exact Finset.mem_biUnion.mpr ⟨t₁, ht₁T, by simp [s₁, hd_def]⟩
    let sStar := E.min' hE_ne
    have hsStar_mem : sStar ∈ E := Finset.min'_mem E hE_ne
    have hsStar_pos : 0 < sStar := (Finset.mem_filter.mp hsStar_mem).2.1
    obtain ⟨t₀, ht₀T, ht₀_dist⟩ := (Finset.mem_filter.mp hsStar_mem).2.2
    let y := mkPoint (x 0 - sStar) (x 1)
    have hmin : ∀ s : ℝ, 0 < s → (∃ t ∈ T, dist (mkPoint (x 0 - s) (x 1)) t = r) →
        sStar ≤ s := by
      intro s hs ⟨t, htT, hdist⟩
      have hsq : (x 0 - s - t 0) ^ 2 + (x 1 - t 1) ^ 2 = r ^ 2 := by
        have := dist_sq_eq (mkPoint (x 0 - s) (x 1)) t
        rw [hdist] at this
        simpa using this.symm
      set d := Real.sqrt (r ^ 2 - (x 1 - t 1) ^ 2) with hd_def
      have hd_sq : d ^ 2 = r ^ 2 - (x 1 - t 1) ^ 2 := Real.sq_sqrt (by nlinarith)
      have hfactor : (x 0 - t 0 - s - d) * (x 0 - t 0 - s + d) = 0 := by nlinarith
      have hscand : s ∈ cand := by
        refine Finset.mem_biUnion.mpr ⟨t, htT, ?_⟩
        rcases mul_eq_zero.mp hfactor with h1 | h2
        · have : s = (x 0 - t 0) - d := by linarith
          simp [this, hd_def]
        · have : s = (x 0 - t 0) + d := by linarith
          simp [this, hd_def]
      exact Finset.min'_le E s (Finset.mem_filter.mpr ⟨hscand, hs, t, htT, hdist⟩)
    refine ⟨t₀, ht₀T, y, ht₀_dist, Or.inr ?_⟩
    rw [← hxA]
    ext t
    rw [mem_rightLimitSet_iff, mem_coveredSet_iff]
    constructor
    · rintro ⟨htT, hrl⟩
      refine ⟨htT, ?_⟩
      by_contra hgt
      push Not at hgt
      have hsq0 : r ^ 2 < (x 0 - t 0) ^ 2 + (x 1 - t 1) ^ 2 := by
        rw [← dist_sq_eq]
        nlinarith [dist_nonneg (x := x) (y := t)]
      by_cases hdisc : r ^ 2 - (x 1 - t 1) ^ 2 < 0
      · have hyt : r ^ 2 < dist y t ^ 2 := by
          rw [dist_sq_eq]; simp only [y, mkPoint_zero, mkPoint_one]; nlinarith
        have : r < dist y t := by nlinarith [dist_nonneg (x := y) (y := t)]
        rcases hrl with hlt | ⟨heq, _⟩ <;> linarith
      · push Not at hdisc
        set d := Real.sqrt (r ^ 2 - (x 1 - t 1) ^ 2) with hd_def
        have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
        have hd_sq : d ^ 2 = r ^ 2 - (x 1 - t 1) ^ 2 := Real.sq_sqrt hdisc
        have hgt_d : d ^ 2 < (x 0 - t 0) ^ 2 := by linarith
        have hcases : x 0 - t 0 < -d ∨ d < x 0 - t 0 := by
          by_contra hc
          push Not at hc
          nlinarith
        rcases hcases with hneg | hpos
        · have hyt : r ^ 2 < dist y t ^ 2 := by
            rw [dist_sq_eq]; simp only [y, mkPoint_zero, mkPoint_one]; nlinarith
          have : r < dist y t := by nlinarith [dist_nonneg (x := y) (y := t)]
          rcases hrl with hlt | ⟨heq, _⟩ <;> linarith
        · let s₂ := (x 0 - t 0) - d
          have hs₂_pos : 0 < s₂ := by linarith
          have hs₂_dist : dist (mkPoint (x 0 - s₂) (x 1)) t = r := by
            have hsq' : dist (mkPoint (x 0 - s₂) (x 1)) t ^ 2 = r ^ 2 := by
              rw [dist_sq_eq]; simp only [mkPoint_zero, mkPoint_one, s₂]; nlinarith
            nlinarith [dist_nonneg (x := mkPoint (x 0 - s₂) (x 1)) (y := t)]
          have hsle : sStar ≤ s₂ := hmin s₂ hs₂_pos ⟨t, htT, hs₂_dist⟩
          have hy0 : d ≤ y 0 - t 0 := by simp only [y, mkPoint_zero]; linarith
          have hyt_ge : r ≤ dist y t := by
            have hsq' : r ^ 2 ≤ dist y t ^ 2 := by
              rw [dist_sq_eq]; simp only [y, mkPoint_zero, mkPoint_one]; nlinarith
            nlinarith [dist_nonneg (x := y) (y := t)]
          rcases hrl with hlt | ⟨_, hy0lt⟩
          · linarith
          · linarith
    · rintro ⟨htT, hle⟩
      refine ⟨htT, ?_⟩
      have hlt : dist x t < r := lt_of_le_of_ne hle (hon t htT)
      have hsq0 : (x 0 - t 0) ^ 2 + (x 1 - t 1) ^ 2 < r ^ 2 :=
        (dist_lt_iff_sq_lt hr.le).mp hlt
      set d := Real.sqrt (r ^ 2 - (x 1 - t 1) ^ 2) with hd_def
      have hd_sq : d ^ 2 = r ^ 2 - (x 1 - t 1) ^ 2 := Real.sq_sqrt (by nlinarith)
      have hd_pos : 0 < d := by
        have : 0 < d ^ 2 := by nlinarith
        nlinarith [Real.sqrt_nonneg (r ^ 2 - (x 1 - t 1) ^ 2)]
      have hd_gt : |x 0 - t 0| < d := by
        rw [abs_lt]
        constructor <;> nlinarith
      let s₂ := (x 0 - t 0) + d
      have hs₂_pos : 0 < s₂ := by
        have := (abs_lt.mp hd_gt).1
        linarith
      have hs₂_dist : dist (mkPoint (x 0 - s₂) (x 1)) t = r := by
        have hsq' : dist (mkPoint (x 0 - s₂) (x 1)) t ^ 2 = r ^ 2 := by
          rw [dist_sq_eq]; simp only [mkPoint_zero, mkPoint_one, s₂]; nlinarith
        nlinarith [dist_nonneg (x := mkPoint (x 0 - s₂) (x 1)) (y := t)]
      have hsle : sStar ≤ s₂ := hmin s₂ hs₂_pos ⟨t, htT, hs₂_dist⟩
      rcases lt_or_eq_of_le hsle with hlt' | heq'
      · left
        have h1 : -d < x 0 - sStar - t 0 := by linarith
        have h2 : x 0 - sStar - t 0 < d := by
          have := (abs_lt.mp hd_gt).2
          linarith
        have hsq' : dist y t ^ 2 < r ^ 2 := by
          rw [dist_sq_eq]; simp only [y, mkPoint_zero, mkPoint_one]; nlinarith
        nlinarith [dist_nonneg (x := y) (y := t)]
      · right
        have hy0_eq : y 0 - t 0 = -d := by
          simp only [y, mkPoint_zero, heq', s₂]; ring
        have hdist_eq : dist y t = r := by
          have hsq' : dist y t ^ 2 = r ^ 2 := by
            rw [dist_sq_eq]; simp only [y, mkPoint_zero, mkPoint_one]
            have : x 0 - sStar - t 0 = -d := by simpa [y] using hy0_eq
            rw [this]
            linarith only [hd_sq]
          nlinarith only [hsq', hr, dist_nonneg (x := y) (y := t)]
        exact ⟨hdist_eq, by linarith⟩

/-- A function on a real interval that is constant on every subinterval avoiding a finite set `B`
of breakpoints takes at most `2 * B.card + 1` distinct values. -/
private theorem card_values_le_two_mul_card_add_one {α : Type*}
    {I : Set ℝ} (hI : I.OrdConnected) {B : Finset ℝ} {f : ℝ → α}
    (hconst : ∀ u₁ ∈ I, ∀ u₂ ∈ I, u₁ < u₂ → (∀ b ∈ B, ¬ (u₁ ≤ b ∧ b ≤ u₂)) → f u₁ = f u₂) :
    ∃ V : Finset α, V.card ≤ 2 * B.card + 1 ∧ ∀ u ∈ I, f u ∈ V := by
  classical
  induction hcard : B.card generalizing B I with
  | zero =>
    have hBempty : B = ∅ := Finset.card_eq_zero.mp hcard
    by_cases hne : I.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hne
      refine ⟨{f u₀}, by simp, fun u hu ↦ ?_⟩
      rw [Finset.mem_singleton]
      rcases lt_trichotomy u u₀ with hlt | rfl | hgt
      · exact hconst u hu u₀ hu₀ hlt (by simp [hBempty])
      · rfl
      · exact (hconst u₀ hu₀ u hu hgt (by simp [hBempty])).symm
    · refine ⟨∅, by simp, fun u hu ↦ (hne ⟨u, hu⟩).elim⟩
  | succ n ih =>
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    let m := B.max' hBne
    have hm : m ∈ B := Finset.max'_mem B hBne
    let B' := B.erase m
    have hB'card : B'.card = n := by
      rw [Finset.card_erase_of_mem hm, hcard]
      omega
    have hIlt : (I ∩ Set.Iio m).OrdConnected := hI.inter Set.ordConnected_Iio
    have hconst_lt : ∀ u₁ ∈ I ∩ Set.Iio m, ∀ u₂ ∈ I ∩ Set.Iio m, u₁ < u₂ →
        (∀ b ∈ B', ¬ (u₁ ≤ b ∧ b ≤ u₂)) → f u₁ = f u₂ := by
      intro u₁ ⟨hu₁I, hu₁m⟩ u₂ ⟨hu₂I, hu₂m⟩ hlt hno
      apply hconst u₁ hu₁I u₂ hu₂I hlt
      intro b hb ⟨h1, h2⟩
      have hbm : b ≠ m := by
        intro heq
        rw [heq] at h2
        exact not_lt_of_ge h2 hu₂m
      exact hno b (Finset.mem_erase.mpr ⟨hbm, hb⟩) ⟨h1, h2⟩
    obtain ⟨V₁, hV₁card, hV₁cov⟩ := ih hIlt hconst_lt hB'card
    by_cases hgt_ne : (I ∩ Set.Ioi m).Nonempty
    · obtain ⟨uPos, huPosI, huPosm⟩ := hgt_ne
      refine ⟨insert (f m) (insert (f uPos) V₁), ?_, fun u hu ↦ ?_⟩
      · calc (insert (f m) (insert (f uPos) V₁)).card
            ≤ (insert (f uPos) V₁).card + 1 := Finset.card_insert_le _ _
          _ ≤ (V₁.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ ≤ 2 * (n + 1) + 1 := by omega
      · rcases lt_trichotomy u m with hlt | rfl | hgt
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hV₁cov u ⟨hu, hlt⟩))
        · exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          have heq : f u = f uPos := by
            rcases lt_trichotomy u uPos with h1 | rfl | h2
            · apply hconst u hu uPos huPosI h1
              intro b hb ⟨hle, _⟩
              have hle_m : b ≤ m := Finset.le_max' B b hb
              exact not_lt_of_ge (hle.trans hle_m) hgt
            · rfl
            · symm
              apply hconst uPos huPosI u hu h2
              intro b hb ⟨hle, _⟩
              have hle_m : b ≤ m := Finset.le_max' B b hb
              exact not_lt_of_ge (hle.trans hle_m) huPosm
          rw [heq]
          exact Finset.mem_insert_self _ _
    · refine ⟨insert (f m) V₁, ?_, fun u hu ↦ ?_⟩
      · calc (insert (f m) V₁).card
            ≤ V₁.card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 * (n + 1) + 1 := by omega
      · rcases lt_trichotomy u m with hlt | rfl | hgt
        · exact Finset.mem_insert_of_mem (hV₁cov u ⟨hu, hlt⟩)
        · exact Finset.mem_insert_self _ _
        · exact (hgt_ne ⟨u, hu, hgt⟩).elim

/-- Parametrization of the upper (`σ = 1`) or lower (`σ = -1`) semicircle of radius `r` around
`t₀` by horizontal offset `u ∈ [-r, r]`. -/
private noncomputable def semiPt (t₀ : Point2) (r σ u : ℝ) : Point2 :=
  mkPoint (t₀ 0 + u) (t₀ 1 + σ * Real.sqrt (r ^ 2 - u ^ 2))

private theorem continuousOn_semiPt (t₀ : Point2) (r σ : ℝ) :
    ContinuousOn (semiPt t₀ r σ) (Set.Icc (-r) r) := by
  have h1 : ContinuousOn (fun u : ℝ ↦ t₀ 0 + u) (Set.Icc (-r) r) :=
    (continuous_const.add continuous_id).continuousOn
  have h2 : ContinuousOn (fun u : ℝ ↦ t₀ 1 + σ * Real.sqrt (r ^ 2 - u ^ 2)) (Set.Icc (-r) r) :=
    (continuous_const.add (continuous_const.mul
      ((continuous_const.sub (continuous_pow 2)).sqrt))).continuousOn
  have hpi : ContinuousOn (fun u : ℝ ↦ (![t₀ 0 + u, t₀ 1 + σ * Real.sqrt (r ^ 2 - u ^ 2)] :
      Fin 2 → ℝ)) (Set.Icc (-r) r) := by
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · exact h1
    · exact h2
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn hpi

/-- On a semicircle of radius `r` around `t₀`, each other circle of radius `r` centered at `t`
intersects the semicircle at most at 2 horizontal offsets, plus 1 offset for `x = t 0`. -/
private theorem exists_breakpoints_semicircle (T : Finset Point2) (t₀ : Point2) {r : ℝ}
    (hr : 0 < r) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ∃ B : Finset ℝ, B.card ≤ 3 * T.card ∧
      ∀ u₁ ∈ Set.Icc (-r) r, ∀ u₂ ∈ Set.Icc (-r) r, u₁ < u₂ →
        (∀ b ∈ B, ¬ (u₁ ≤ b ∧ b ≤ u₂)) →
        coveredSet T r (semiPt t₀ r σ u₁) = coveredSet T r (semiPt t₀ r σ u₂) ∧
        rightLimitSet T r (semiPt t₀ r σ u₁) = rightLimitSet T r (semiPt t₀ r σ u₂) := by
  classical
  let rootsFor (t : Point2) : Finset ℝ :=
    let dx := t₀ 0 - t 0
    let dy := t₀ 1 - t 1
    let c := dx ^ 2 + dy ^ 2
    let disc := dx ^ 2 - (c ^ 2 - 4 * dy ^ 2 * r ^ 2) / c
    {t 0 - t₀ 0, (-dx + Real.sqrt disc) / 2, (-dx - Real.sqrt disc) / 2}
  let B : Finset ℝ := T.biUnion rootsFor
  have hBcard : B.card ≤ 3 * T.card := by
    calc B.card
        ≤ ∑ t ∈ T, (rootsFor t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ T, 3 := by
          apply Finset.sum_le_sum
          intro t _
          exact (Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
      _ = 3 * T.card := by simp [mul_comm]
  refine ⟨B, hBcard, fun u₁ hu₁ u₂ hu₂ hlt hno ↦ ?_⟩
  have hsubIcc : Set.Icc u₁ u₂ ⊆ Set.Icc (-r) r :=
    Set.Icc_subset_Icc hu₁.1 hu₂.2
  have hno_dist_eq : ∀ t ∈ T, t ≠ t₀ → ∀ u ∈ Set.Icc u₁ u₂,
      dist (semiPt t₀ r σ u) t ≠ r := by
    intro t htT hne u hu heq
    have huI : u ∈ Set.Icc (-r) r := hsubIcc hu
    have hrad : 0 ≤ r ^ 2 - u ^ 2 := by nlinarith [huI.1, huI.2]
    have hsq : dist (semiPt t₀ r σ u) t ^ 2 = r ^ 2 := by rw [heq]
    rw [dist_sq_eq] at hsq
    simp only [semiPt, mkPoint_zero, mkPoint_one] at hsq
    set dx := t₀ 0 - t 0
    set dy := t₀ 1 - t 1
    set c := dx ^ 2 + dy ^ 2
    have hc_pos : 0 < c := by
      have : dx ≠ 0 ∨ dy ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hne (point2_ext (by linarith) (by linarith))
      rcases this with h | h <;> positivity
    set s := Real.sqrt (r ^ 2 - u ^ 2)
    have hs_sq : s ^ 2 = r ^ 2 - u ^ 2 := Real.sq_sqrt hrad
    have hlin : 2 * dx * u + c = -(2 * σ * dy * s) := by
      have h1 : (t₀ 0 + u - t 0) ^ 2 = (u + dx) ^ 2 := by ring
      have h2 : (t₀ 1 + σ * s - t 1) ^ 2 = (σ * s + dy) ^ 2 := by ring
      rw [h1, h2] at hsq
      have h3 : (σ * s) ^ 2 = r ^ 2 - u ^ 2 := by
        calc (σ * s) ^ 2 = σ ^ 2 * s ^ 2 := by ring
          _ = 1 * (r ^ 2 - u ^ 2) := by rw [hσ, hs_sq]
          _ = r ^ 2 - u ^ 2 := one_mul _
      nlinarith
    have hquad : 4 * c * u ^ 2 + 4 * dx * c * u + (c ^ 2 - 4 * dy ^ 2 * r ^ 2) = 0 := by
      have hsq2 : (2 * dx * u + c) ^ 2 = (-(2 * σ * dy * s)) ^ 2 := congrArg (· ^ 2) hlin
      have h3 : (-(2 * σ * dy * s)) ^ 2 = 4 * dy ^ 2 * (r ^ 2 - u ^ 2) := by
        calc (-(2 * σ * dy * s)) ^ 2 = 4 * σ ^ 2 * dy ^ 2 * s ^ 2 := by ring
          _ = 4 * 1 * dy ^ 2 * (r ^ 2 - u ^ 2) := by rw [hσ, hs_sq]
          _ = 4 * dy ^ 2 * (r ^ 2 - u ^ 2) := by ring
      rw [h3] at hsq2
      nlinarith
    set disc := dx ^ 2 - (c ^ 2 - 4 * dy ^ 2 * r ^ 2) / c
    have hdisc_eq : (2 * u + dx) ^ 2 = disc := by
      have hc0 : c ≠ 0 := hc_pos.ne'
      dsimp only [disc]
      field_simp
      linarith
    have hdisc_nn : 0 ≤ disc := by rw [← hdisc_eq]; positivity
    have hsqrt_sq : Real.sqrt disc ^ 2 = (2 * u + dx) ^ 2 := by
      rw [Real.sq_sqrt hdisc_nn, hdisc_eq]
    have hu_in : u ∈ rootsFor t := by
      have hfac : (2 * u + dx - Real.sqrt disc) * (2 * u + dx + Real.sqrt disc) = 0 := by
        nlinarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · have : u = (-dx + Real.sqrt disc) / 2 := by linarith
        simp [rootsFor, this, dx, dy, c, disc]
      · have : u = (-dx - Real.sqrt disc) / 2 := by linarith
        simp [rootsFor, this, dx, dy, c, disc]
    exact hno u (Finset.mem_biUnion.mpr ⟨t, htT, hu_in⟩) hu
  have hsame_lt : ∀ t ∈ T, t ≠ t₀ →
      (dist (semiPt t₀ r σ u₁) t < r ↔ dist (semiPt t₀ r σ u₂) t < r) := by
    intro t htT hne
    have hcont : ContinuousOn (fun u ↦ dist (semiPt t₀ r σ u) t) (Set.Icc u₁ u₂) :=
      continuous_dist.comp_continuousOn
        (((continuousOn_semiPt t₀ r σ).mono hsubIcc).prodMk continuousOn_const)
    constructor
    · intro h1
      by_contra hge
      push Not at hge
      have hmem : r ∈ Set.Icc (dist (semiPt t₀ r σ u₁) t) (dist (semiPt t₀ r σ u₂) t) :=
        ⟨h1.le, hge⟩
      obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc hlt.le hcont hmem
      exact hno_dist_eq t htT hne u hu hu_eq
    · intro h2
      by_contra hge
      push Not at hge
      have hmem : r ∈ Set.Icc (dist (semiPt t₀ r σ u₂) t) (dist (semiPt t₀ r σ u₁) t) :=
        ⟨h2.le, hge⟩
      obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc' hlt.le hcont hmem
      exact hno_dist_eq t htT hne u hu hu_eq
  have hsame_x : ∀ t ∈ T, (semiPt t₀ r σ u₁ 0 < t 0 ↔ semiPt t₀ r σ u₂ 0 < t 0) := by
    intro t htT
    simp only [semiPt, mkPoint_zero]
    have hnot : ¬ (u₁ ≤ t 0 - t₀ 0 ∧ t 0 - t₀ 0 ≤ u₂) := by
      apply hno (t 0 - t₀ 0)
      exact Finset.mem_biUnion.mpr ⟨t, htT, by simp [rootsFor]⟩
    constructor <;> intro h <;> by_contra h' <;> exact hnot ⟨by linarith, by linarith⟩
  have hdist_t0 : ∀ u ∈ Set.Icc (-r) r, dist (semiPt t₀ r σ u) t₀ = r := by
    intro u hu
    have hrad : 0 ≤ r ^ 2 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hsq : dist (semiPt t₀ r σ u) t₀ ^ 2 = r ^ 2 := by
      rw [dist_sq_eq]; simp only [semiPt, mkPoint_zero, mkPoint_one]
      have h1 : (t₀ 0 + u - t₀ 0) ^ 2 = u ^ 2 := by ring
      have h2 : (t₀ 1 + σ * Real.sqrt (r ^ 2 - u ^ 2) - t₀ 1) ^ 2 =
          σ ^ 2 * Real.sqrt (r ^ 2 - u ^ 2) ^ 2 := by ring
      rw [h1, h2, hσ, Real.sq_sqrt hrad]
      ring
    nlinarith [dist_nonneg (x := semiPt t₀ r σ u) (y := t₀)]
  constructor
  · ext t
    rw [mem_coveredSet_iff, mem_coveredSet_iff]
    constructor <;> rintro ⟨htT, hle⟩ <;> refine ⟨htT, ?_⟩
    · by_cases hteq : t = t₀
      · subst hteq; rw [hdist_t0 u₂ hu₂]
      · have hlt1 : dist (semiPt t₀ r σ u₁) t < r :=
          lt_of_le_of_ne hle (hno_dist_eq t htT hteq u₁ ⟨le_rfl, hlt.le⟩)
        exact ((hsame_lt t htT hteq).mp hlt1).le
    · by_cases hteq : t = t₀
      · subst hteq; rw [hdist_t0 u₁ hu₁]
      · have hlt2 : dist (semiPt t₀ r σ u₂) t < r :=
          lt_of_le_of_ne hle (hno_dist_eq t htT hteq u₂ ⟨hlt.le, le_rfl⟩)
        exact ((hsame_lt t htT hteq).mpr hlt2).le
  · ext t
    rw [mem_rightLimitSet_iff, mem_rightLimitSet_iff]
    constructor <;> rintro ⟨htT, hrl⟩ <;> refine ⟨htT, ?_⟩
    · by_cases hteq : t = t₀
      · rw [hteq] at hrl ⊢
        rcases hrl with hlt' | ⟨_, hxlt⟩
        · linarith [hdist_t0 u₁ hu₁]
        · exact Or.inr ⟨hdist_t0 u₂ hu₂, (hsame_x t₀ (hteq ▸ htT)).mp hxlt⟩
      · rcases hrl with hlt' | ⟨heq', _⟩
        · exact Or.inl ((hsame_lt t htT hteq).mp hlt')
        · exact (hno_dist_eq t htT hteq u₁ ⟨le_rfl, hlt.le⟩ heq').elim
    · by_cases hteq : t = t₀
      · rw [hteq] at hrl ⊢
        rcases hrl with hlt' | ⟨_, hxlt⟩
        · linarith [hdist_t0 u₂ hu₂]
        · exact Or.inr ⟨hdist_t0 u₁ hu₁, (hsame_x t₀ (hteq ▸ htT)).mpr hxlt⟩
      · rcases hrl with hlt' | ⟨heq', _⟩
        · exact Or.inl ((hsame_lt t htT hteq).mpr hlt')
        · exact (hno_dist_eq t htT hteq u₂ ⟨hlt.le, le_rfl⟩ heq').elim

/-- **Lemma 3.1 (Gao et al., `main.tex:304-306`)**: The number of minimal subareas defined by
intersections of all $n = |T|$ detection cycles of radius $r > 0$ is $O(n^2)$ (explicitly at most
$28 n^2$). -/
theorem card_minimalSubareas_le (T : Finset Point2) {r : ℝ} (hr : 0 < r) :
    (minimalSubareas T r).card ≤ 28 * T.card ^ 2 := by
  classical
  by_cases hT : T = ∅
  · subst hT
    have : minimalSubareas ∅ r = ∅ := by
      ext A
      simp only [mem_minimalSubareas_iff, Finset.notMem_empty, iff_false]
      rintro ⟨hsub, hne, _⟩
      exact hne.ne_empty (Finset.subset_empty.mp hsub)
    simp [this]
  have hTpos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)
  have hsemi : ∀ (t₀ : Point2) (σ : ℝ), σ ^ 2 = 1 →
      ∃ V : Finset (Finset Point2), V.card ≤ 12 * T.card + 2 ∧
        ∀ u ∈ Set.Icc (-r) r,
          coveredSet T r (semiPt t₀ r σ u) ∈ V ∧ rightLimitSet T r (semiPt t₀ r σ u) ∈ V := by
    intro t₀ σ hσ
    obtain ⟨B, hBcard, hBconst⟩ := exists_breakpoints_semicircle T t₀ hr σ hσ
    obtain ⟨V₁, hV₁card, hV₁cov⟩ := card_values_le_two_mul_card_add_one Set.ordConnected_Icc
      (fun u₁ hu₁ u₂ hu₂ hlt hno ↦ (hBconst u₁ hu₁ u₂ hu₂ hlt hno).1)
    obtain ⟨V₂, hV₂card, hV₂cov⟩ := card_values_le_two_mul_card_add_one Set.ordConnected_Icc
      (fun u₁ hu₁ u₂ hu₂ hlt hno ↦ (hBconst u₁ hu₁ u₂ hu₂ hlt hno).2)
    refine ⟨V₁ ∪ V₂, ?_, fun u hu ↦
      ⟨Finset.mem_union_left _ (hV₁cov u hu), Finset.mem_union_right _ (hV₂cov u hu)⟩⟩
    calc (V₁ ∪ V₂).card
        ≤ V₁.card + V₂.card := Finset.card_union_le _ _
      _ ≤ (2 * B.card + 1) + (2 * B.card + 1) := Nat.add_le_add hV₁card hV₂card
      _ ≤ 12 * T.card + 2 := by omega
  have hcircle : ∀ t₀ ∈ T, ∃ V : Finset (Finset Point2), V.card ≤ 24 * T.card + 4 ∧
      ∀ y : Point2, dist y t₀ = r → coveredSet T r y ∈ V ∧ rightLimitSet T r y ∈ V := by
    intro t₀ _
    obtain ⟨Vpos, hVpos_card, hVpos_cov⟩ := hsemi t₀ 1 (by norm_num)
    obtain ⟨Vneg, hVneg_card, hVneg_cov⟩ := hsemi t₀ (-1) (by norm_num)
    refine ⟨Vpos ∪ Vneg, ?_, fun y hy ↦ ?_⟩
    · calc (Vpos ∪ Vneg).card
          ≤ Vpos.card + Vneg.card := Finset.card_union_le _ _
        _ ≤ 24 * T.card + 4 := by omega
    · have hsq : (y 0 - t₀ 0) ^ 2 + (y 1 - t₀ 1) ^ 2 = r ^ 2 := by
        have := dist_sq_eq y t₀; rw [hy] at this; exact this.symm
      set u := y 0 - t₀ 0
      have hu : u ∈ Set.Icc (-r) r := by
        constructor <;> nlinarith
      have hysq : (y 1 - t₀ 1) ^ 2 = r ^ 2 - u ^ 2 := by linarith
      have hsqrt_eq : Real.sqrt (r ^ 2 - u ^ 2) = |y 1 - t₀ 1| := by
        rw [← hysq, Real.sqrt_sq_eq_abs]
      by_cases hy1 : t₀ 1 ≤ y 1
      · have habs : |y 1 - t₀ 1| = y 1 - t₀ 1 := abs_of_nonneg (by linarith)
        have hy_eq : y = semiPt t₀ r 1 u := by
          apply point2_ext
          · simp [semiPt, u]
          · simp only [semiPt, mkPoint_one, one_mul, hsqrt_eq, habs]
            ring
        rw [hy_eq]
        exact ⟨Finset.mem_union_left _ (hVpos_cov u hu).1,
          Finset.mem_union_left _ (hVpos_cov u hu).2⟩
      · push Not at hy1
        have habs : |y 1 - t₀ 1| = -(y 1 - t₀ 1) := abs_of_neg (by linarith)
        have hy_eq : y = semiPt t₀ r (-1) u := by
          apply point2_ext
          · simp [semiPt, u]
          · simp only [semiPt, mkPoint_one, neg_mul, one_mul, hsqrt_eq, habs]
            ring
        rw [hy_eq]
        exact ⟨Finset.mem_union_right _ (hVneg_cov u hu).1,
          Finset.mem_union_right _ (hVneg_cov u hu).2⟩
  choose V hVcard hVcov using hcircle
  let U : Finset (Finset Point2) := T.attach.biUnion (fun t₀ ↦ V t₀.1 t₀.2)
  have hsub : minimalSubareas T r ⊆ U := by
    intro A hA
    obtain ⟨t₀, ht₀T, y, hy, hAeq⟩ := exists_circle_witness_of_mem_minimalSubareas hr hA
    refine Finset.mem_biUnion.mpr ⟨⟨t₀, ht₀T⟩, Finset.mem_attach _ _, ?_⟩
    rcases hAeq with rfl | rfl
    · exact (hVcov t₀ ht₀T y hy).1
    · exact (hVcov t₀ ht₀T y hy).2
  calc (minimalSubareas T r).card
      ≤ U.card := Finset.card_le_card hsub
    _ ≤ ∑ t₀ ∈ T.attach, (V t₀.1 t₀.2).card := Finset.card_biUnion_le
    _ ≤ ∑ _t₀ ∈ T.attach, (24 * T.card + 4) := Finset.sum_le_sum (fun t₀ _ ↦ hVcard t₀.1 t₀.2)
    _ = T.card * (24 * T.card + 4) := by simp
    _ ≤ 28 * T.card ^ 2 := by nlinarith

end SubareaBound

section AppendixACounterexample

/-- Helper: distinct angles $2\pi i / k$ for $i \in \mathrm{Fin}\, k$ produce distinct unit
vectors on the circle. -/
private theorem unit_circle_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (fun i : Fin k ↦
      (Real.cos (2 * Real.pi * (i : ℝ) / (k : ℝ)),
       Real.sin (2 * Real.pi * (i : ℝ) / (k : ℝ)))) := by
  intro i j heq
  have hcos : Real.cos (2 * Real.pi * (i : ℝ) / k) = Real.cos (2 * Real.pi * (j : ℝ) / k) :=
    congrArg Prod.fst heq
  have hsin : Real.sin (2 * Real.pi * (i : ℝ) / k) = Real.sin (2 * Real.pi * (j : ℝ) / k) :=
    congrArg Prod.snd heq
  have hdiff : Real.cos (2 * Real.pi * (i : ℝ) / k - 2 * Real.pi * (j : ℝ) / k) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    simpa [sq] using Real.cos_sq_add_sin_sq (2 * Real.pi * (j : ℝ) / k)
  by_contra hne
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have habs_lt : |2 * Real.pi * (i : ℝ) / k - 2 * Real.pi * (j : ℝ) / k| < 2 * Real.pi := by
    have hi : (0 : ℝ) ≤ (i : ℝ) ∧ (i : ℝ) < (k : ℝ) := ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr i.2⟩
    have hj : (0 : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) < (k : ℝ) := ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr j.2⟩
    have hdiff_eq : 2 * Real.pi * (i : ℝ) / k - 2 * Real.pi * (j : ℝ) / k =
        2 * Real.pi * (((i : ℝ) - (j : ℝ)) / k) := by ring
    rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hfrac : |((i : ℝ) - (j : ℝ)) / k| < 1 := by
      rw [abs_div, abs_of_pos hkpos, div_lt_one hkpos, abs_lt]
      constructor <;> linarith
    nlinarith [Real.pi_pos]
  have habs_pos : 0 < |2 * Real.pi * (i : ℝ) / k - 2 * Real.pi * (j : ℝ) / k| := by
    apply abs_pos.mpr
    intro hz
    have : (i : ℝ) = (j : ℝ) := by
      have h1 : 2 * Real.pi * ((i : ℝ) - (j : ℝ)) / k = 0 := by rw [← hz]; ring
      have h2 : 2 * Real.pi * ((i : ℝ) - (j : ℝ)) = 0 :=
        (div_eq_zero_iff.mp h1).resolve_right hkpos.ne'
      have h3 : (i : ℝ) - (j : ℝ) = 0 := (mul_eq_zero.mp h2).resolve_left (by positivity)
      linarith
    exact hne (Fin.ext (Nat.cast_injective this))
  set δ := |2 * Real.pi * (i : ℝ) / k - 2 * Real.pi * (j : ℝ) / k|
  have hcos_δ : Real.cos δ = 1 := by
    rw [Real.cos_abs]
    exact hdiff
  by_cases hle : δ ≤ Real.pi
  · have hlt : Real.cos δ < Real.cos 0 := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
      ⟨habs_pos.le, hle⟩ habs_pos
    rw [Real.cos_zero] at hlt
    linarith
  · push Not at hle
    have hcos_neg : Real.cos (2 * Real.pi - δ) = 1 := by
      rw [Real.cos_two_pi_sub]
      exact hcos_δ
    have hlt : Real.cos (2 * Real.pi - δ) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rw [Real.cos_zero] at hlt
    linarith

/-- For distinct $i, \ell \in \mathrm{Fin}\, k$ ($k \ge 2$), the cosine of the angle between rays
$2\pi i / k$ and $2\pi \ell / k$ is at most $\cos(2\pi / k) < 1$. -/
private theorem cos_ray_diff_le {k : ℕ} (hk : 2 ≤ k) {i l : Fin k} (hne : i ≠ l) :
    Real.cos (2 * Real.pi * (i : ℝ) / (k : ℝ) - 2 * Real.pi * (l : ℝ) / (k : ℝ)) ≤
      Real.cos (2 * Real.pi / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set δ := |2 * Real.pi * (i : ℝ) / (k : ℝ) - 2 * Real.pi * (l : ℝ) / (k : ℝ)|
  have hcos_eq : Real.cos (2 * Real.pi * (i : ℝ) / (k : ℝ) - 2 * Real.pi * (l : ℝ) / (k : ℝ)) =
      Real.cos δ := (Real.cos_abs _).symm
  rw [hcos_eq]
  have hdiff_nat : (1 : ℝ) ≤ |(i : ℝ) - (l : ℝ)| := by
    have hne_nat : (i : ℕ) ≠ (l : ℕ) := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_nat with hlt | hgt
    · have : (i : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (l : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hdiff_upper : |(i : ℝ) - (l : ℝ)| ≤ (k : ℝ) - 1 := by
    have hi : (i : ℝ) ≤ (k : ℝ) - 1 := by
      have : (i : ℕ) + 1 ≤ k := i.2
      have : ((i : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hl : (l : ℝ) ≤ (k : ℝ) - 1 := by
      have : (l : ℕ) + 1 ≤ k := l.2
      have : ((l : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.1, Nat.cast_nonneg (α := ℝ) l.1]
  have hδ_eq : δ = 2 * Real.pi / k * |(i : ℝ) - (l : ℝ)| := by
    simp only [δ]
    have h1 : 2 * Real.pi * (i : ℝ) / k - 2 * Real.pi * (l : ℝ) / k =
        (2 * Real.pi / k) * ((i : ℝ) - (l : ℝ)) := by ring
    rw [h1, abs_mul, abs_of_pos (by positivity)]
  have h2pik_le : 2 * Real.pi / (k : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hkpos]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  have hδ_lo : 2 * Real.pi / (k : ℝ) ≤ δ := by
    rw [hδ_eq]
    nlinarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hkpos]
  have hδ_hi : δ ≤ 2 * Real.pi - 2 * Real.pi / (k : ℝ) := by
    rw [hδ_eq]
    have hmul : 2 * Real.pi / (k : ℝ) * |(i : ℝ) - (l : ℝ)| ≤
        2 * Real.pi / (k : ℝ) * ((k : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hdiff_upper (by positivity)
    have hring : 2 * Real.pi / (k : ℝ) * ((k : ℝ) - 1) =
        2 * Real.pi - 2 * Real.pi / (k : ℝ) := by
      field_simp
    linarith
  by_cases hle : δ ≤ Real.pi
  · exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, h2pik_le⟩ ⟨by positivity, hle⟩ hδ_lo
  · push Not at hle
    have h2pik_pos : 0 < 2 * Real.pi / (k : ℝ) := by positivity
    rw [← Real.cos_two_pi_sub δ]
    exact Real.strictAntiOn_cos.antitoneOn ⟨h2pik_pos.le, h2pik_le⟩
      ⟨by linarith, by linarith⟩ (by linarith)

/-- **Appendix A Counterexample (`sect:counter`, `main.tex:319-321, 798-855`)**:
Disproof of the $O(m^2)$ cell sensor bound of Gao et al. (`Theorem 5`). For any sensing radius
$r > 0$, cell parameter $m \ge 1$, and number of stations $k \ge 1$, there exists a $k$-MMTC
instance with $k$ stations and $k$ targets all inside the single $2mr \times 2mr$ cell
$[0, 2mr) \times [0, 2mr)$ such that every optimal solution uses at least $k$ sensors (and there
exists an optimal solution using exactly $k$ sensors). -/
theorem counterexample_gao_sensor_bound {r : ℝ} (hr : 0 < r) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ I : MMTCInstance,
      I.radius = r ∧
      I.stations.card = k ∧
      I.targets.card = k ∧
      (∀ t ∈ I.targets, t ∈ halfOpenSquare 0 0 (2 * (m : ℝ) * r)) ∧
      (∀ S : Finset Point2, IsOptimal I S → k ≤ S.card) := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    let c : Point2 := mkPoint ((m : ℝ) * r) ((m : ℝ) * r)
    let p : Point2 := mkPoint ((m : ℝ) * r + 2 * r) ((m : ℝ) * r)
    let I : MMTCInstance :=
      { targets := {c}
        stations := {p}
        stations_nonempty := Finset.singleton_nonempty p
        radius := r
        radius_pos := hr }
    refine ⟨I, rfl, Finset.card_singleton p, Finset.card_singleton c, ?_, ?_⟩
    · intro t ht
      rw [Finset.mem_singleton.mp ht, mem_halfOpenSquare_iff]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      simp only [c, mkPoint_zero, mkPoint_one]
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · intro S hopt
      obtain ⟨s, hs, _⟩ := (isFeasible_iff.mp hopt.feasible) c (Finset.mem_singleton_self c)
      exact Finset.card_pos.mpr ⟨s, hs⟩
  · have hk2 : 2 ≤ k := by omega
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    let cx : ℝ := (m : ℝ) * r
    let α : ℝ := r / 2
    have hα_pos : 0 < α := by positivity
    have hcx_ge : r ≤ cx := by dsimp only [cx]; nlinarith
    have hcos_lt : Real.cos (2 * Real.pi / (k : ℝ)) < 1 := by
      have hpos : 0 < 2 * Real.pi / (k : ℝ) := by positivity
      have hle : 2 * Real.pi / (k : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hkpos]
        have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        nlinarith [Real.pi_pos]
      have := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hpos.le, hle⟩ hpos
      simpa using this
    have h1m_pos : 0 < 1 - Real.cos (2 * Real.pi / (k : ℝ)) := by linarith
    have hrad_gt : r ^ 2 < r ^ 2 + 2 * α * r * (1 - Real.cos (2 * Real.pi / (k : ℝ))) := by
      have hterm : 0 < 2 * α * r * (1 - Real.cos (2 * Real.pi / (k : ℝ))) := by positivity
      linarith
    let Δ : ℝ := Real.sqrt (r ^ 2 + 2 * α * r * (1 - Real.cos (2 * Real.pi / (k : ℝ)))) - r
    have hΔ_pos : 0 < Δ := by
      have hlt : Real.sqrt (r ^ 2) <
          Real.sqrt (r ^ 2 + 2 * α * r * (1 - Real.cos (2 * Real.pi / (k : ℝ)))) :=
        Real.sqrt_lt_sqrt (sq_nonneg r) hrad_gt
      rw [Real.sqrt_sq hr.le] at hlt
      dsimp only [Δ]
      linarith
    let β : ℝ := Δ / (2 * (k : ℝ))
    have hβ_pos : 0 < β := by positivity
    let θ (i : Fin k) : ℝ := 2 * Real.pi * (i : ℝ) / (k : ℝ)
    let tgt (i : Fin k) : Point2 := mkPoint (cx + α * Real.cos (θ i)) (cx + α * Real.sin (θ i))
    let stn (i : Fin k) : Point2 :=
      mkPoint (cx + (r + α + β) * Real.cos (θ i)) (cx + (r + α + β) * Real.sin (θ i))
    let sns (i : Fin k) : Point2 :=
      mkPoint (cx + (r + α) * Real.cos (θ i)) (cx + (r + α) * Real.sin (θ i))
    have htgt_inj : Function.Injective tgt := by
      intro i j heq
      have h0 := congrArg (fun p : Point2 ↦ p 0) heq
      have h1 := congrArg (fun p : Point2 ↦ p 1) heq
      simp only [tgt, mkPoint_zero, mkPoint_one] at h0 h1
      have hc : Real.cos (θ i) = Real.cos (θ j) := by nlinarith
      have hs : Real.sin (θ i) = Real.sin (θ j) := by nlinarith
      exact unit_circle_injective (by omega : 0 < k) (Prod.ext hc hs)
    have hstn_inj : Function.Injective stn := by
      intro i j heq
      have h0 := congrArg (fun p : Point2 ↦ p 0) heq
      have h1 := congrArg (fun p : Point2 ↦ p 1) heq
      simp only [stn, mkPoint_zero, mkPoint_one] at h0 h1
      have hrad : 0 < r + α + β := by linarith
      have hc : Real.cos (θ i) = Real.cos (θ j) := by nlinarith
      have hs : Real.sin (θ i) = Real.sin (θ j) := by nlinarith
      exact unit_circle_injective (by omega : 0 < k) (Prod.ext hc hs)
    let T : Finset Point2 := Finset.univ.image tgt
    let P : Finset Point2 := Finset.univ.image stn
    have hPne : P.Nonempty := ⟨stn ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let I : MMTCInstance :=
      { targets := T
        stations := P
        stations_nonempty := hPne
        radius := r
        radius_pos := hr }
    have hPcard : P.card = k := by
      rw [Finset.card_image_of_injective _ hstn_inj, Finset.card_fin]
    have hTcard : T.card = k := by
      rw [Finset.card_image_of_injective _ htgt_inj, Finset.card_fin]
    refine ⟨I, rfl, hPcard, hTcard, ?_, ?_⟩
    · intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      rw [mem_halfOpenSquare_iff]
      simp only [tgt, mkPoint_zero, mkPoint_one]
      have hcb := Real.neg_one_le_cos (θ i)
      have hcu := Real.cos_le_one (θ i)
      have hsb := Real.neg_one_le_sin (θ i)
      have hsu := Real.sin_le_one (θ i)
      have hα_lt : α < cx := by dsimp only [α, cx]; nlinarith
      have hcx2 : cx + α < 2 * (m : ℝ) * r := by dsimp only [α, cx]; nlinarith
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · -- Good solution S₀ with cost ≤ k * β = Δ / 2
      let S₀ : Finset Point2 := Finset.univ.image sns
      have hS₀_feas : IsFeasible I S₀ := by
        rw [isFeasible_iff]
        intro t ht
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
        refine ⟨sns i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
        rw [dist_le_iff_sq_le hr.le]
        simp only [sns, tgt, mkPoint_zero, mkPoint_one]
        have h1 : (cx + (r + α) * Real.cos (θ i) - (cx + α * Real.cos (θ i))) ^ 2 +
            (cx + (r + α) * Real.sin (θ i) - (cx + α * Real.sin (θ i))) ^ 2 =
            r ^ 2 * (Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2) := by ring
        rw [h1, Real.cos_sq_add_sin_sq, mul_one]
      have hS₀_cost : totalCost I S₀ ≤ Δ / 2 := by
        have hdist_i : ∀ i : Fin k, stationDist I.stations I.stations_nonempty (sns i) ≤ β := by
          intro i
          refine (stationDist_le (Finset.mem_image_of_mem stn (Finset.mem_univ i))).trans ?_
          rw [dist_le_iff_sq_le hβ_pos.le]
          simp only [sns, stn, mkPoint_zero, mkPoint_one]
          have h1 : (cx + (r + α) * Real.cos (θ i) - (cx + (r + α + β) * Real.cos (θ i))) ^ 2 +
              (cx + (r + α) * Real.sin (θ i) - (cx + (r + α + β) * Real.sin (θ i))) ^ 2 =
              β ^ 2 * (Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2) := by ring
          rw [h1, Real.cos_sq_add_sin_sq, mul_one]
        calc totalCost I S₀
            = ∑ s ∈ Finset.univ.image sns,
                stationDist I.stations I.stations_nonempty s := totalCost_eq_sum I S₀
          _ ≤ ∑ i : Fin k, stationDist I.stations I.stations_nonempty (sns i) :=
              Finset.sum_image_le_of_nonneg (fun _ _ ↦ stationDist_nonneg _)
          _ ≤ ∑ _i : Fin k, β := Finset.sum_le_sum (fun i _ ↦ hdist_i i)
          _ = (k : ℝ) * β := by simp
          _ = Δ / 2 := by
              simp only [β]
              field_simp
      intro S hopt
      by_contra hlt
      push Not at hlt
      have hmaps : ∀ i : Fin k, ∃ s ∈ S, dist s (tgt i) ≤ r := fun i ↦
        (isFeasible_iff.mp hopt.feasible) (tgt i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      choose assign hassign_mem hassign_cov using hmaps
      have hcard_lt : S.card < (Finset.univ : Finset (Fin k)).card := by
        simpa using hlt
      obtain ⟨i, _, j, _, hij, heq_s⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        hcard_lt (fun i _ ↦ hassign_mem i)
      let s := assign i
      have hs_mem : s ∈ S := hassign_mem i
      have hs_i : dist s (tgt i) ≤ r := hassign_cov i
      have hs_j : dist s (tgt j) ≤ r := by
        have := hassign_cov j
        rwa [← heq_s] at this
      obtain ⟨p, hpP, hsd⟩ := exists_nearest_station I.stations I.stations_nonempty s
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hpP
      have hne_pair : ∃ u : Fin k, u ≠ l ∧ dist s (tgt u) ≤ r := by
        by_cases hil : i = l
        · exact ⟨j, fun hjl ↦ hij (hil.trans hjl.symm), hs_j⟩
        · exact ⟨i, hil, hs_i⟩
      obtain ⟨u, hul, hs_u⟩ := hne_pair
      have hcos_le : Real.cos (θ u - θ l) ≤ Real.cos (2 * Real.pi / (k : ℝ)) :=
        cos_ray_diff_le hk2 hul
      have hpt_sq : dist (stn l) (tgt u) ^ 2 =
          (r + β) ^ 2 + 2 * α * (r + α + β) * (1 - Real.cos (θ u - θ l)) := by
        rw [dist_sq_eq]
        simp only [stn, tgt, mkPoint_zero, mkPoint_one]
        have htrig : Real.cos (θ l) * Real.cos (θ u) + Real.sin (θ l) * Real.sin (θ u) =
            Real.cos (θ u - θ l) := by
          rw [Real.cos_sub]
          ring
        have hcs1 : Real.cos (θ l) ^ 2 + Real.sin (θ l) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
        have hcs2 : Real.cos (θ u) ^ 2 + Real.sin (θ u) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
        calc (cx + (r + α + β) * Real.cos (θ l) - (cx + α * Real.cos (θ u))) ^ 2 +
              (cx + (r + α + β) * Real.sin (θ l) - (cx + α * Real.sin (θ u))) ^ 2
            = (r + α + β) ^ 2 * (Real.cos (θ l) ^ 2 + Real.sin (θ l) ^ 2) +
              α ^ 2 * (Real.cos (θ u) ^ 2 + Real.sin (θ u) ^ 2) -
              2 * α * (r + α + β) *
                (Real.cos (θ l) * Real.cos (θ u) + Real.sin (θ l) * Real.sin (θ u)) := by ring
          _ = (r + α + β) ^ 2 * 1 + α ^ 2 * 1 -
              2 * α * (r + α + β) * Real.cos (θ u - θ l) := by rw [hcs1, hcs2, htrig]
          _ = (r + β) ^ 2 + 2 * α * (r + α + β) * (1 - Real.cos (θ u - θ l)) := by ring
      have hpt_gt : r + Δ < dist (stn l) (tgt u) := by
        have hsq_rad : (r + Δ) ^ 2 =
            r ^ 2 + 2 * α * r * (1 - Real.cos (2 * Real.pi / (k : ℝ))) := by
          have : r + Δ =
              Real.sqrt (r ^ 2 + 2 * α * r * (1 - Real.cos (2 * Real.pi / (k : ℝ)))) := by
            simp [Δ]
          rw [this, Real.sq_sqrt (by linarith only [hrad_gt, sq_nonneg r])]
        have hstrict : (r + Δ) ^ 2 < dist (stn l) (tgt u) ^ 2 := by
          rw [hpt_sq, hsq_rad]
          have h1 : r ^ 2 < (r + β) ^ 2 := by nlinarith only [hr, hβ_pos]
          have h2 : 2 * α * r * (1 - Real.cos (2 * Real.pi / (k : ℝ))) ≤
              2 * α * (r + α + β) * (1 - Real.cos (θ u - θ l)) := by
            have hb : 2 * α * r ≤ 2 * α * (r + α + β) := by nlinarith only [hα_pos, hβ_pos]
            have hc : 1 - Real.cos (2 * Real.pi / (k : ℝ)) ≤ 1 - Real.cos (θ u - θ l) := by
              linarith only [hcos_le]
            exact mul_le_mul hb hc h1m_pos.le (by positivity)
          linarith only [h1, h2]
        nlinarith only [hstrict, hr, hΔ_pos, dist_nonneg (x := stn l) (y := tgt u)]
      have hdist_s : Δ < stationDist I.stations I.stations_nonempty s := by
        rw [hsd]
        have htri : dist (stn l) (tgt u) ≤ dist (stn l) s + dist s (tgt u) :=
          dist_triangle _ _ _
        rw [dist_comm (stn l) s] at htri
        linarith only [hpt_gt, htri, hs_u]
      have hcost_gt : Δ < totalCost I S := by
        have hle_sum : stationDist I.stations I.stations_nonempty s ≤ totalCost I S := by
          rw [totalCost_eq_sum]
          exact Finset.single_le_sum (fun x _ ↦ stationDist_nonneg x) hs_mem
        linarith only [hdist_s, hle_sum]
      have hopt_le : totalCost I S ≤ totalCost I S₀ := hopt.cost_le hS₀_feas
      linarith only [hcost_gt, hopt_le, hS₀_cost, hΔ_pos]

end AppendixACounterexample

end Papers.arxiv_2305_03946
