module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhava Srivastava, Kwadwo Antwi-Fordjour,
   Rana D. Parshad, "Exploring unique dynamics in a predator-prey model with generalist predator
   and group defence in prey", arXiv:2306.13666 (v1), https://arxiv.org/abs/2306.13666. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13666.Defs
public import Papers.arxiv_2306_13666.DelayedComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Prey-Delayed and Predator-Delayed Predator–Prey Models (Section 3)

This module formalizes Sections 3.1 and 3.2 of Srivastava, Antwi-Fordjour, and Parshad
(`arXiv:2306.13666v1`) under standard Lean axioms:

- **Prey-delayed system (`\eqref{delay_model}`, Section 3.1)**:
  - `prey_delayed_predator_blowup_bound` (`Theorem 5`): finite-time blow-up time upper bound
    `T ≤ 1 / ((D - E / A) * Y 0)`, lower comparison bound, and unboundedness blow-up criterion
    when `D > E / A`.
  - `prey_delayed_not_global`: non-existence of global positive solutions when `D > E / A` and
    `Y 0 > 0`.
  - `prey_delayed_no_blowup_of_le_ratio` and `prey_delayed_no_blowup_of_lt_ratio`: absence of
    finite-time predator blow-up in the critical and subcritical regimes `D ≤ E / A` and
    `D < E / A`.
  - `prey_delayed_simultaneous_blowup_quench` (`Theorem 7`): simultaneous prey quenching when the
    predator blows up in finite time under `D > E / A` and `M < C * (D - E / A)`.
- **Predator-delayed system (`\eqref{delay_model1}`, Section 3.2)**:
  - `stepBound`, `stepBound_zero`, `stepBound_succ`, `stepBound_pos`, `stepBound_mono`, and
    `predator_delayed_step_bound`: Method-of-Steps inductive upper bound
    `M_{k+1} = M_k (1 + D τ M_k)` on intervals `[0, k τ]`.
  - `predator_delayed_no_finite_time_blowup` (`Theorem 6`): absence of finite-time blow-up for all
    positive parameters and continuous positive histories.
  - `predator_delayed_unbounded_as_tendsto_atTop`: unbounded exponential growth `Y n ≥ (9 / 8) ^ n`
    as `t → +∞` in the supercritical regime.
-/

@[expose] public section

namespace Papers.arxiv_2306_13666

open Filter Topology

noncomputable section

/-! ### Section 3.1: Prey-delayed model `\eqref{delay_model}` -/

/-- Supercritical blow-up time bound and unboundedness blow-up criterion for the prey-delayed
system. -/
theorem prey_delayed_predator_blowup_bound {M C D E A p τ T : ℝ} {X Y : ℝ → ℝ}
    (hE : 0 < E) (hA : 0 < A) (hT : 0 < T) (hratio : E / A < D)
    (hsol : IsPreyDelayedSolution M C D E A p τ T X Y) :
    T ≤ 1 / ((D - E / A) * Y 0) ∧
      (∀ t ∈ Set.Ico 0 T, 1 / (1 / Y 0 - (D - E / A) * t) ≤ Y t) ∧
      (¬ BddAbove (Y '' Set.Ico 0 T) → BlowsUpAt Y T) := by
  obtain ⟨_, _, _, hpos, hderiv⟩ := hsol
  refine riccati_supercritical_bound (sub_pos.mpr hratio) hT
    (fun t ht ↦ (hpos t ht).2) (fun t ht ↦ (hderiv t ht).2) ?_
  intro t ht
  rw [predatorRhs_def]
  have hXA : 0 < X t + A := add_pos (hpos t ht).1 hA
  have hdiv : E / (X t + A) ≤ E / A :=
    div_le_div_of_nonneg_left hE.le hA (by linarith [(hpos t ht).1])
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Non-existence of a global positive solution for the prey-delayed system `\eqref{delay_model}`
when `D > E / A` and `Y 0 > 0`: any positive trajectory must blow up before
`T* = 1 / ((D - E / A) * Y 0)`. -/
theorem prey_delayed_not_global {M C D E A p τ : ℝ} {X Y : ℝ → ℝ}
    (hE : 0 < E) (hA : 0 < A) (hratio : E / A < D) (hY₀ : 0 < Y 0) :
    ¬ ∀ T : ℝ, 0 < T → IsPreyDelayedSolution M C D E A p τ T X Y := by
  intro hglobal
  let T := 1 / ((D - E / A) * Y 0) + 1
  have hT_pos : 0 < T := by
    have : 0 < 1 / ((D - E / A) * Y 0) :=
      one_div_pos.mpr (mul_pos (sub_pos.mpr hratio) hY₀)
    dsimp [T]
    linarith
  have hT_le := (prey_delayed_predator_blowup_bound hE hA hT_pos hratio (hglobal T hT_pos)).1
  dsimp [T] at hT_le
  linarith

/-- Non-blow-up of the predator population in the prey-delayed system for all subcritical and
critical parameters `D ≤ E / A`, proved via the Lyapunov function
`H(t) = X(t) + (M A² / (E (Xmax^p + C))) ln Y(t)`. -/
theorem prey_delayed_no_blowup_of_le_ratio {M C D E A p τ T : ℝ} {X Y : ℝ → ℝ}
    (hM : 0 < M) (hC : 0 < C) (hE : 0 < E) (hA : 0 < A) (hp : 0 ≤ p)
    (hτ : 0 ≤ τ) (hratio : D ≤ E / A)
    (hsol : IsPreyDelayedSolution M C D E A p τ T X Y) :
    ¬ BlowsUpAt Y T := by
  intro ⟨hT, hYblow⟩
  obtain ⟨_, _, hhist, hpos, hderiv⟩ := hsol
  have hX_upper1 : ∀ t ∈ Set.Ico 0 T,
      X t * (1 - X (t - τ)) - M * X t * Y t / (X t ^ p + C) ≤ X t := by
    intro t ht
    have hXt := (hpos t ht).1
    have hYt := (hpos t ht).2
    have hXdel : 0 < X (t - τ) := by
      by_cases hle : t - τ ≤ 0
      · exact (hhist (t - τ) ⟨by linarith [ht.1], hle⟩).1
      · push Not at hle
        exact (hpos (t - τ) ⟨hle.le, by linarith [ht.2, hτ]⟩).1
    have hden : 0 < X t ^ p + C := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hXt.le p) hC
    have hterm : 0 < M * X t * Y t / (X t ^ p + C) :=
      div_pos (mul_pos (mul_pos hM hXt) hYt) hden
    nlinarith
  let Xmax := X 0 * Real.exp T
  have hXbdd : ∀ t ∈ Set.Ico 0 T, X t ≤ Xmax :=
    prey_exp_upper_bound hT (fun t ht ↦ (hpos t ht).1) (fun t ht ↦ (hderiv t ht).1) hX_upper1
  let Kden := Xmax ^ p + C
  have hXmax_pos : 0 < Xmax := mul_pos (hpos 0 ⟨le_rfl, hT⟩).1 (Real.exp_pos T)
  have hKden_pos : 0 < Kden := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hXmax_pos.le p) hC
  let c := M * A ^ 2 / (E * Kden)
  have hc_pos : 0 < c := by positivity
  let H : ℝ → ℝ := fun t ↦ X t + c * Real.log (Y t) - Xmax * t
  have hH_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt H
        ((X t * (1 - X (t - τ)) - M * X t * Y t / (X t ^ p + C)) +
          c * (predatorRhs D E A (X t) (Y t) / Y t) - Xmax)
        (Set.Ico 0 T) t := by
    intro t ht
    have h1 := (hderiv t ht).1
    have h2 := ((hderiv t ht).2.log (hpos t ht).2.ne').const_mul c
    have h3 : HasDerivWithinAt (fun s : ℝ ↦ Xmax * s) Xmax (Set.Ico 0 T) t := by
      simpa using (hasDerivWithinAt_id t (Set.Ico 0 T)).const_mul Xmax
    exact (h1.add h2).sub h3
  have hH_anti : AntitoneOn H (Set.Ico 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
      (fun t ht ↦ (hH_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hH_deriv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ ?_)
    have ht' := interior_subset ht
    have hXt := (hpos t ht').1
    have hYt := (hpos t ht').2
    have hXdel : 0 < X (t - τ) := by
      by_cases hle : t - τ ≤ 0
      · exact (hhist (t - τ) ⟨by linarith [ht'.1], hle⟩).1
      · push Not at hle
        exact (hpos (t - τ) ⟨hle.le, by linarith [ht'.2, hτ]⟩).1
    have hden_le : X t ^ p + C ≤ Kden :=
      add_le_add (Real.rpow_le_rpow hXt.le (hXbdd t ht') hp) le_rfl
    have hden_pos : 0 < X t ^ p + C := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hXt.le p) hC
    have hnum_nonneg : 0 ≤ M * X t * Y t := mul_nonneg (mul_nonneg hM.le hXt.le) hYt.le
    have hfrac1 : (M / Kden) * X t * Y t ≤ M * X t * Y t / (X t ^ p + C) := by
      calc (M / Kden) * X t * Y t = M * X t * Y t / Kden := by ring
        _ ≤ M * X t * Y t / (X t ^ p + C) :=
          div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
    have hX_piece : X t * (1 - X (t - τ)) - M * X t * Y t / (X t ^ p + C) ≤
        Xmax - (M / Kden) * X t * Y t := by
      have hXt_le : X t ≤ Xmax := hXbdd t ht'
      nlinarith
    have hXA : 0 < X t + A := add_pos hXt hA
    have hpred_div : predatorRhs D E A (X t) (Y t) / Y t = (D - E / (X t + A)) * Y t := by
      rw [predatorRhs_def]
      field_simp [hYt.ne']
    have hdiff_le : D - E / (X t + A) ≤ E * X t / A ^ 2 := by
      have h1 : E / A - E / (X t + A) = E * X t / (A * (X t + A)) := by
        field_simp [hA.ne', hXA.ne']
        ring
      have h2 : E * X t / (A * (X t + A)) ≤ E * X t / A ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg hE.le hXt.le) (sq_pos_of_pos hA) (by nlinarith)
      linarith
    have hc_eq : c * (E * X t / A ^ 2) * Y t = (M / Kden) * X t * Y t := by
      dsimp [c]
      field_simp [hE.ne', hKden_pos.ne', hA.ne']
    have hY_piece : c * (predatorRhs D E A (X t) (Y t) / Y t) ≤ (M / Kden) * X t * Y t := by
      rw [hpred_div]
      calc c * ((D - E / (X t + A)) * Y t)
        _ ≤ c * ((E * X t / A ^ 2) * Y t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff_le hYt.le) hc_pos.le
        _ = (M / Kden) * X t * Y t := by rw [← mul_assoc, hc_eq]
    linarith
  have hYtend : Tendsto Y (𝓝[<] T) atTop := by
    refine tendsto_atTop_mono' (𝓝[<] T) ?_ hYblow
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    rw [abs_of_pos (hpos t ⟨ht.1.le, ht.2⟩).2]
  let Ymax := Real.exp ((H 0 + Xmax * T) / c)
  have hY_bdd : ∀ t ∈ Set.Ico 0 T, Y t ≤ Ymax := by
    intro t ht
    have hHt_le : H t ≤ H 0 := hH_anti ⟨le_rfl, hT⟩ ht ht.1
    have hXt_pos : 0 < X t := (hpos t ht).1
    have hYt_pos : 0 < Y t := (hpos t ht).2
    have hlog_le : Real.log (Y t) ≤ (H 0 + Xmax * T) / c := by
      rw [le_div_iff₀ hc_pos]
      dsimp [H] at hHt_le
      have hXmaxT : Xmax * t ≤ Xmax * T := mul_le_mul_of_nonneg_left ht.2.le hXmax_pos.le
      linarith
    calc Y t = Real.exp (Real.log (Y t)) := (Real.exp_log hYt_pos).symm
      _ ≤ Real.exp ((H 0 + Xmax * T) / c) := Real.exp_le_exp.mpr hlog_le
  obtain ⟨t, ht_mem, ht_gt⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT hT) (Filter.tendsto_atTop.mp hYtend (Ymax + 1))).exists
  have ht_le : Y t ≤ Ymax := hY_bdd t ⟨ht_mem.1.le, ht_mem.2⟩
  linarith

/-- Non-blow-up of the predator population in the prey-delayed system when `D < E / A`. -/
theorem prey_delayed_no_blowup_of_lt_ratio {M C D E A p τ T : ℝ} {X Y : ℝ → ℝ}
    (hM : 0 < M) (hC : 0 < C) (hE : 0 < E) (hA : 0 < A) (hp : 0 ≤ p)
    (hτ : 0 ≤ τ) (hratio : D < E / A)
    (hsol : IsPreyDelayedSolution M C D E A p τ T X Y) :
    ¬ BlowsUpAt Y T :=
  prey_delayed_no_blowup_of_le_ratio hM hC hE hA hp hτ hratio.le hsol

/-- Simultaneous finite-time predator blow-up and prey quenching for the prey-delayed system. -/
theorem prey_delayed_simultaneous_blowup_quench {M C D E A p τ T : ℝ} {X Y : ℝ → ℝ}
    (hM : 0 < M) (hC : 0 < C) (hE : 0 < E) (hA : 0 < A) (hp : 0 ≤ p) (hτ : 0 < τ)
    (hratio : E / A < D) (hMC : M < C * (D - E / A))
    (hsol : IsPreyDelayedSolution M C D E A p τ T X Y)
    (hblow : BlowsUpAt Y T) :
    QuenchesAt X T := by
  obtain ⟨hT, hYblow⟩ := hblow
  obtain ⟨hXcont, _, hhist, hpos, hderiv⟩ := hsol
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hXcont
  have hYtend : Tendsto Y (𝓝[<] T) atTop := by
    refine tendsto_atTop_mono' (𝓝[<] T) ?_ hYblow
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    rw [abs_of_pos (hpos t ⟨ht.1.le, ht.2⟩).2]
  have hX_upper1 : ∀ t ∈ Set.Ico 0 T,
      X t * (1 - X (t - τ)) - M * X t * Y t / (X t ^ p + C) ≤ X t := by
    intro t ht
    have hXt := (hpos t ht).1
    have hYt := (hpos t ht).2
    have hXdel : 0 < X (t - τ) := by
      by_cases hle : t - τ ≤ 0
      · exact (hhist (t - τ) ⟨by linarith [ht.1], hle⟩).1
      · push Not at hle
        exact (hpos (t - τ) ⟨hle.le, by linarith [ht.2]⟩).1
    have hden : 0 < X t ^ p + C := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hXt.le p) hC
    have hterm : 0 < M * X t * Y t / (X t ^ p + C) :=
      div_pos (mul_pos (mul_pos hM hXt) hYt) hden
    nlinarith
  let MX := max 1 (max M₀ (X 0 * Real.exp T))
  have hMX_pos : 0 < MX := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hXbdd_ico : ∀ t ∈ Set.Ico 0 T, X t ≤ X 0 * Real.exp T :=
    prey_exp_upper_bound hT (fun t ht ↦ (hpos t ht).1) (fun t ht ↦ (hderiv t ht).1) hX_upper1
  have hXbdd_all : ∀ s ∈ Set.Ico (-τ) T, X s ≤ MX := by
    intro s hs
    by_cases hle : s ≤ 0
    · exact le_trans (hM₀ ⟨s, ⟨hs.1, hle⟩, rfl⟩)
        (le_trans (le_max_left _ _) (le_max_right _ _))
    · push Not at hle
      exact le_trans (hXbdd_ico s ⟨hle.le, hs.2⟩)
        (le_trans (le_max_right _ _) (le_max_right _ _))
  have hDEA : 0 < D - E / A := sub_pos.mpr hratio
  let β := (M / C) / (D - E / A)
  have hβ_pos : 0 < β := div_pos (div_pos hM hC) hDEA
  have hβ_lt : β < 1 := by
    rw [div_lt_one hDEA, div_lt_iff₀ hC]
    linarith [mul_comm C (D - E / A)]
  let φ : ℝ → ℝ := fun t ↦ Real.log (X t) + β * Real.log (Y t) + MX * t
  have hφ_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt φ ((X t * (1 - X (t - τ)) - M * X t * Y t / (X t ^ p + C)) / X t +
        β * (predatorRhs D E A (X t) (Y t) / Y t) + MX) (Set.Ico 0 T) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun s ↦ Real.log (X s))
        ((X t * (1 - X (t - τ)) - M * X t * Y t / (X t ^ p + C)) / X t) (Set.Ico 0 T) t :=
      (hderiv t ht).1.log (hpos t ht).1.ne'
    have h2 : HasDerivWithinAt (fun s ↦ β * Real.log (Y s))
        (β * (predatorRhs D E A (X t) (Y t) / Y t)) (Set.Ico 0 T) t :=
      ((hderiv t ht).2.log (hpos t ht).2.ne').const_mul β
    have h3 : HasDerivWithinAt (fun s : ℝ ↦ MX * s) MX (Set.Ico 0 T) t := by
      simpa using (hasDerivWithinAt_id t (Set.Ico 0 T)).const_mul MX
    exact (h1.add h2).add h3
  have hφ_mono : MonotoneOn φ (Set.Ico 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T)
      (fun t ht ↦ (hφ_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ ?_)
    have ht' := interior_subset ht
    have hXt := (hpos t ht').1
    have hYt := (hpos t ht').2
    have hXdel_le : X (t - τ) ≤ MX :=
      hXbdd_all (t - τ) ⟨by linarith [ht'.1], by linarith [ht'.2, hτ]⟩
    have hden_ge : C ≤ X t ^ p + C := le_add_of_nonneg_left (Real.rpow_nonneg hXt.le p)
    have hfrac_le : M * Y t / (X t ^ p + C) ≤ (M / C) * Y t := by
      calc M * Y t / (X t ^ p + C) ≤ M * Y t / C :=
            div_le_div_of_nonneg_left (mul_nonneg hM.le hYt.le) hC hden_ge
        _ = (M / C) * Y t := by ring
    have hXterm : 1 - MX - (M / C) * Y t ≤
        (X t * (1 - X (t - τ)) - M * X t * Y t / (X t ^ p + C)) / X t := by
      rw [le_div_iff₀ hXt]
      have h1 : M * X t * Y t / (X t ^ p + C) = (M * Y t / (X t ^ p + C)) * X t := by ring
      rw [h1]
      nlinarith
    have hXA : 0 < X t + A := add_pos hXt hA
    have hdiv_le : E / (X t + A) ≤ E / A :=
      div_le_div_of_nonneg_left hE.le hA (by linarith)
    have hYterm : (D - E / A) * Y t ≤ predatorRhs D E A (X t) (Y t) / Y t := by
      rw [predatorRhs_def]
      have hpr : (D - E / (X t + A)) * Y t ^ 2 / Y t = (D - E / (X t + A)) * Y t := by
        field_simp [hYt.ne']
      rw [hpr]
      exact mul_le_mul_of_nonneg_right (by linarith) hYt.le
    have hβid : β * (D - E / A) = M / C := div_mul_cancel₀ _ hDEA.ne'
    have hβprod : (M / C) * Y t ≤ β * (predatorRhs D E A (X t) (Y t) / Y t) := by
      calc (M / C) * Y t = β * ((D - E / A) * Y t) := by rw [← hβid]; ring
        _ ≤ β * (predatorRhs D E A (X t) (Y t) / Y t) :=
          mul_le_mul_of_nonneg_left hYterm hβ_pos.le
    linarith
  let c₀ := Real.exp (φ 0 - MX * T)
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hXY_prod : ∀ t ∈ Set.Ico 0 T, c₀ ≤ X t * Y t ^ β := by
    intro t ht
    have hle : φ 0 ≤ φ t := hφ_mono ⟨le_rfl, hT⟩ ht ht.1
    dsimp [φ] at hle
    have hlog : φ 0 - MX * T ≤ Real.log (X t * Y t ^ β) := by
      rw [Real.log_mul (hpos t ht).1.ne' (Real.rpow_pos_of_pos (hpos t ht).2 β).ne',
        Real.log_rpow (hpos t ht).2]
      dsimp [φ]
      nlinarith [ht.2.le]
    calc c₀ = Real.exp (φ 0 - MX * T) := rfl
      _ ≤ Real.exp (Real.log (X t * Y t ^ β)) := Real.exp_le_exp.mpr hlog
      _ = X t * Y t ^ β :=
        Real.exp_log (mul_pos (hpos t ht).1 (Real.rpow_pos_of_pos (hpos t ht).2 β))
  let Kden := MX ^ p + C
  have hKden_pos : 0 < Kden := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hMX_pos.le p) hC
  refine ⟨hT, ?_⟩
  have hpow_tend : Tendsto (fun t ↦ (M * c₀ / Kden) * Y t ^ (1 - β) - MX) (𝓝[<] T) atTop :=
    Tendsto.atTop_add
      (Tendsto.const_mul_atTop (div_pos (mul_pos hM hc₀_pos) hKden_pos)
        ((tendsto_rpow_atTop (sub_pos.mpr hβ_lt)).comp hYtend))
      tendsto_const_nhds
  refine tendsto_atTop_mono' (𝓝[<] T) ?_ hpow_tend
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  have ht_ico : t ∈ Set.Ico 0 T := ⟨ht.1.le, ht.2⟩
  have hXt := (hpos t ht_ico).1
  have hYt := (hpos t ht_ico).2
  have hXdel_pos : 0 < X (t - τ) := by
    by_cases hle : t - τ ≤ 0
    · exact (hhist (t - τ) ⟨by linarith [ht_ico.1], hle⟩).1
    · push Not at hle
      exact (hpos (t - τ) ⟨hle.le, by linarith [ht_ico.2]⟩).1
  rw [((hderiv t ht_ico).1.hasDerivAt (Ico_mem_nhds ht.1 ht.2)).deriv]
  have hden_le : X t ^ p + C ≤ Kden :=
    add_le_add
      (Real.rpow_le_rpow hXt.le (hXbdd_all t ⟨by linarith [ht_ico.1, hτ], ht_ico.2⟩) hp) le_rfl
  have hXY_ge : c₀ * Y t ^ (1 - β) ≤ X t * Y t := by
    calc c₀ * Y t ^ (1 - β) ≤ (X t * Y t ^ β) * Y t ^ (1 - β) :=
          mul_le_mul_of_nonneg_right (hXY_prod t ht_ico) (Real.rpow_nonneg hYt.le _)
      _ = X t * (Y t ^ β * Y t ^ (1 - β)) := by ring
      _ = X t * Y t := by
          rw [← Real.rpow_add hYt, add_sub_cancel, Real.rpow_one]
  have hfrac : (M * c₀ / Kden) * Y t ^ (1 - β) ≤ M * X t * Y t / (X t ^ p + C) := by
    have h1 : M * (c₀ * Y t ^ (1 - β)) / Kden ≤ M * (X t * Y t) / Kden :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hXY_ge hM.le) hKden_pos.le
    have h2 : M * (X t * Y t) / Kden ≤ M * (X t * Y t) / (X t ^ p + C) :=
      div_le_div_of_nonneg_left (mul_nonneg hM.le (mul_nonneg hXt.le hYt.le))
        (add_pos_of_nonneg_of_pos (Real.rpow_nonneg hXt.le p) hC) hden_le
    calc (M * c₀ / Kden) * Y t ^ (1 - β) = M * (c₀ * Y t ^ (1 - β)) / Kden := by ring
      _ ≤ M * (X t * Y t) / (X t ^ p + C) := le_trans h1 h2
      _ = M * X t * Y t / (X t ^ p + C) := by ring
  have hX_le_MX : X t ≤ MX := hXbdd_all t ⟨by linarith [ht_ico.1, hτ], ht_ico.2⟩
  have hneg_le : (M * c₀ / Kden) * Y t ^ (1 - β) - MX ≤
      -(X t * (1 - X (t - τ)) - M * X t * Y t / (X t ^ p + C)) := by
    nlinarith
  exact le_trans hneg_le (neg_le_abs _)

/-! ### Section 3.2: Predator-delayed model `\eqref{delay_model1}` -/

/-- Method-of-Steps upper bound sequence `M_{k+1} = M_k (1 + D τ M_k)` for the predator-delayed
system. -/
def stepBound (D τ M₀ : ℝ) : ℕ → ℝ
  | 0 => M₀
  | k + 1 => stepBound D τ M₀ k * (1 + D * τ * stepBound D τ M₀ k)

@[simp]
theorem stepBound_zero (D τ M₀ : ℝ) : stepBound D τ M₀ 0 = M₀ := rfl

@[simp]
theorem stepBound_succ (D τ M₀ : ℝ) (k : ℕ) :
    stepBound D τ M₀ (k + 1) = stepBound D τ M₀ k * (1 + D * τ * stepBound D τ M₀ k) := rfl

theorem stepBound_pos {D τ M₀ : ℝ} (hD : 0 ≤ D) (hτ : 0 ≤ τ) (hM₀ : 0 < M₀) (k : ℕ) :
    0 < stepBound D τ M₀ k := by
  induction k with
  | zero => exact hM₀
  | succ k ih =>
    rw [stepBound_succ]
    have hprod : 0 ≤ D * τ * stepBound D τ M₀ k :=
      mul_nonneg (mul_nonneg hD hτ) ih.le
    exact mul_pos ih (by linarith)

theorem stepBound_mono {D τ M₀ : ℝ} (hD : 0 ≤ D) (hτ : 0 ≤ τ) (hM₀ : 0 < M₀) :
    Monotone (stepBound D τ M₀) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [stepBound_succ]
  have hk := (stepBound_pos hD hτ hM₀ k).le
  have hprod : 0 ≤ D * τ * stepBound D τ M₀ k ^ 2 :=
    mul_nonneg (mul_nonneg hD hτ) (sq_nonneg _)
  calc stepBound D τ M₀ k ≤ stepBound D τ M₀ k + D * τ * stepBound D τ M₀ k ^ 2 := by linarith
    _ = stepBound D τ M₀ k * (1 + D * τ * stepBound D τ M₀ k) := by ring

/-- Method-of-Steps inductive upper bound for the predator-delayed system: for every `k : ℕ` and
`t ∈ [0, T)` with `t ≤ k * τ`, `Y t ≤ stepBound D τ M₀ k`. -/
theorem predator_delayed_step_bound {M C D E A p τ T M₀ : ℝ} {X Y : ℝ → ℝ}
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A) (hτ : 0 < τ) (hM₀ : 0 < M₀)
    (hhist_le : ∀ θ ∈ Set.Icc (-τ) 0, Y θ ≤ M₀)
    (hsol : IsPredatorDelayedSolution M C D E A p τ T X Y) :
    ∀ (k : ℕ), ∀ t ∈ Set.Ico 0 T, t ≤ (k : ℝ) * τ → Y t ≤ stepBound D τ M₀ k := by
  obtain ⟨_, _, hhist, hpos, hderiv⟩ := hsol
  intro k
  induction k with
  | zero =>
    intro t ht hle
    simp only [Nat.cast_zero, zero_mul] at hle
    have ht0 : t = 0 := le_antisymm hle ht.1
    rw [ht0, stepBound_zero]
    exact hhist_le 0 ⟨by linarith, le_rfl⟩
  | succ k ih =>
    intro t ht hle
    by_cases htk : t ≤ (k : ℝ) * τ
    · exact le_trans (ih t ht htk) (stepBound_mono hD.le hτ.le hM₀ (Nat.le_succ k))
    · push Not at htk
      let Mk := stepBound D τ M₀ k
      have hMk_pos : 0 < Mk := stepBound_pos hD.le hτ.le hM₀ k
      let B := D * Mk ^ 2
      have hB_nonneg : 0 ≤ B := mul_nonneg hD.le (sq_nonneg _)
      let g : ℝ → ℝ := fun s ↦ Y s - B * s
      have hkτ_nonneg : 0 ≤ (k : ℝ) * τ := mul_nonneg (Nat.cast_nonneg k) hτ.le
      have hkτ_lt_T : (k : ℝ) * τ < T := lt_trans htk ht.2
      have hsub_ico : Set.Icc ((k : ℝ) * τ) t ⊆ Set.Ico 0 T := fun s hs ↦
        ⟨le_trans hkτ_nonneg hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      have hg_deriv : ∀ s ∈ Set.Icc ((k : ℝ) * τ) t,
          HasDerivWithinAt g (D * Y (s - τ) ^ 2 - E / (X s + A) * Y s ^ 2 - B)
            (Set.Icc ((k : ℝ) * τ) t) s := by
        intro s hs
        have hlin : HasDerivWithinAt (fun u : ℝ ↦ B * u) B (Set.Icc ((k : ℝ) * τ) t) s := by
          simpa using (hasDerivWithinAt_id s (Set.Icc ((k : ℝ) * τ) t)).const_mul B
        exact ((hderiv s (hsub_ico hs)).2.mono hsub_ico).sub hlin
      have hg_anti : AntitoneOn g (Set.Icc ((k : ℝ) * τ) t) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
          (fun s hs ↦ (hg_deriv s hs).continuousWithinAt)
          (fun s hs ↦ (hg_deriv s (interior_subset hs)).mono interior_subset)
          (fun s hs ↦ ?_)
        have hs' := interior_subset hs
        have hs_ico : s ∈ Set.Ico 0 T := hsub_ico hs'
        have hsτ_le : s - τ ≤ (k : ℝ) * τ := by
          have h1 : (k + 1 : ℕ) * τ = (k : ℝ) * τ + τ := by push_cast; ring
          linarith [hs'.2, hle, h1]
        have hYdel_bounds : 0 ≤ Y (s - τ) ∧ Y (s - τ) ≤ Mk := by
          by_cases hnonpos : s - τ ≤ 0
          · have hmem : s - τ ∈ Set.Icc (-τ) 0 := ⟨by linarith [hs_ico.1], hnonpos⟩
            exact ⟨(hhist (s - τ) hmem).2.le,
              le_trans (hhist_le (s - τ) hmem) (stepBound_mono hD.le hτ.le hM₀ (Nat.zero_le k))⟩
          · push Not at hnonpos
            have hmem : s - τ ∈ Set.Ico 0 T := ⟨hnonpos.le, by linarith [hs_ico.2, hτ]⟩
            exact ⟨(hpos (s - τ) hmem).2.le, ih (s - τ) hmem hsτ_le⟩
        have hsq : Y (s - τ) ^ 2 ≤ Mk ^ 2 :=
          sq_le_sq.mpr
            (by rw [abs_of_nonneg hYdel_bounds.1, abs_of_pos hMk_pos]; exact hYdel_bounds.2)
        have hXA : 0 < X s + A := add_pos (hpos s hs_ico).1 hA
        have hloss : 0 ≤ E / (X s + A) * Y s ^ 2 :=
          mul_nonneg (div_nonneg hE.le hXA.le) (sq_nonneg _)
        dsimp [B]
        nlinarith
      have hgt : g t ≤ g ((k : ℝ) * τ) := hg_anti ⟨le_rfl, htk.le⟩ ⟨htk.le, le_rfl⟩ htk.le
      dsimp [g] at hgt
      have hYk : Y ((k : ℝ) * τ) ≤ Mk := ih ((k : ℝ) * τ) ⟨hkτ_nonneg, hkτ_lt_T⟩ le_rfl
      have hdiff : t - (k : ℝ) * τ ≤ τ := by
        have h1 : (k + 1 : ℕ) * τ = (k : ℝ) * τ + τ := by push_cast; ring
        linarith
      rw [stepBound_succ]
      calc Y t ≤ Y ((k : ℝ) * τ) + B * (t - (k : ℝ) * τ) := by linarith
        _ ≤ Mk + B * τ := add_le_add hYk (mul_le_mul_of_nonneg_left hdiff hB_nonneg)
        _ = Mk * (1 + D * τ * Mk) := by dsimp [B]; ring

/-- No solution of the predator-delayed system with continuous positive initial history can blow up
in finite time. -/
theorem predator_delayed_no_finite_time_blowup {M C D E A p τ T : ℝ} {X Y : ℝ → ℝ}
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A) (hτ : 0 < τ) (hT : 0 < T)
    (hsol : IsPredatorDelayedSolution M C D E A p τ T X Y) :
    ¬ BlowsUpAt Y T := by
  intro ⟨_, hYblow⟩
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hsol.2.1
  let M₀ := max 1 M₁
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hhist_le : ∀ θ ∈ Set.Icc (-τ) 0, Y θ ≤ M₀ := fun θ hθ ↦
    le_trans (hM₁ ⟨θ, hθ, rfl⟩) (le_max_right _ _)
  obtain ⟨k, hk⟩ := exists_nat_gt (T / τ)
  have hTk : T ≤ (k : ℝ) * τ := by
    rw [div_lt_iff₀ hτ] at hk
    exact hk.le
  let B := stepBound D τ M₀ k
  rw [tendsto_atTop] at hYblow
  obtain ⟨a, haT, ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hYblow (B + 1))
  change a < T at haT
  let a₀ := max a 0
  have ha₀T : a₀ < T := max_lt haT hT
  have ha₀_nonneg : 0 ≤ a₀ := le_max_right a 0
  have ha_le_a₀ : a ≤ a₀ := le_max_left a 0
  let t := (a₀ + T) / 2
  have ht_lt : t < T := by dsimp [t]; linarith
  have ht_ico : t ∈ Set.Ico 0 T := ⟨by dsimp [t]; linarith, ht_lt⟩
  have ht_ioo : t ∈ Set.Ioo a T := ⟨by dsimp [t]; linarith, ht_lt⟩
  have h1 : B + 1 ≤ |Y t| := ha ht_ioo
  have h2 : Y t ≤ B :=
    predator_delayed_step_bound hD hE hA hτ hM₀_pos hhist_le hsol k t ht_ico (le_trans ht_lt.le hTk)
  rw [abs_of_pos (hsol.2.2.2.1 t ht_ico).2] at h1
  linarith

/-- Unbounded growth as `t → +∞` in the supercritical predator-delayed system (`D = 2 > 1 = E / A`,
`τ = 1`, unit history): any global solution satisfies `Y n ≥ (9 / 8) ^ n`, so `Y` is not
uniformly bounded on `[0, ∞)`. -/
theorem predator_delayed_unbounded_as_tendsto_atTop {X Y : ℝ → ℝ}
    (hhist : ∀ θ ∈ Set.Icc (-1 : ℝ) 0, X θ = 1 ∧ Y θ = 1)
    (hglobal : ∀ T > 0, IsPredatorDelayedSolution 1 1 2 1 1 2 1 T X Y) :
    (∀ n : ℕ, (9 / 8 : ℝ) ^ n ≤ Y (n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ Y (n : ℝ)) atTop atTop ∧
      ¬ BddAbove (Y '' Set.Ici 0) := by
  have hstep : ∀ n : ℕ,
      (∀ t ∈ Set.Icc ((n : ℝ) - 1) (n : ℝ), (9 / 8 : ℝ) ^ (n - 1) ≤ Y t) ∧
        (9 / 8 : ℝ) ^ n ≤ Y (n : ℝ) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_sub, Nat.zero_sub, pow_zero]
      refine ⟨fun t ht ↦ by rw [(hhist t ht).2], by rw [(hhist 0 ⟨by norm_num, le_rfl⟩).2]⟩
    | succ n ih =>
      obtain ⟨ih_int, ih_pt⟩ := ih
      let B := (9 / 8 : ℝ) ^ (n - 1)
      have hB_ge1 : 1 ≤ B := one_le_pow₀ (by norm_num)
      have hYn_ge : (9 / 8 : ℝ) ^ n ≤ Y (n : ℝ) := ih_pt
      have hsol_big := hglobal ((n : ℝ) + 2) (by positivity)
      obtain ⟨_, _, _, hpos_big, hderiv_big⟩ := hsol_big
      have hstep_int : ∀ t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1), (9 / 8 : ℝ) ^ n ≤ Y t := by
        have hsub_ico : Set.Icc (n : ℝ) ((n : ℝ) + 1) ⊆ Set.Ico 0 ((n : ℝ) + 2) := fun s hs ↦
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
        refine barrier_lower_bound hYn_ge
          (fun s hs ↦ (hderiv_big s (hsub_ico hs)).2.continuousWithinAt.mono hsub_ico)
          (fun s hs ↦ (HasDerivWithinAt.Ioi_iff_Ioo (by linarith [hs.2] : s < (n : ℝ) + 2)).mp
            ((hderiv_big s (hsub_ico ⟨hs.1, hs.2.le⟩)).2.mono
              (fun u hu ↦ ⟨by linarith [hs.1, hu.1], hu.2⟩)))
          ?_
        intro s hs hYs_eq
        have hs_ico : s ∈ Set.Ico 0 ((n : ℝ) + 2) := hsub_ico ⟨hs.1, hs.2.le⟩
        have hYdel : B ≤ Y (s - 1) :=
          ih_int (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hXs : 0 < X s := (hpos_big s hs_ico).1
        have hdiv : 1 / (X s + 1) * Y s ^ 2 ≤ Y s ^ 2 := by
          have h1 : 1 / (X s + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          nlinarith [sq_nonneg (Y s)]
        have hpow_rel : (9 / 8 : ℝ) ^ n ≤ (9 / 8 : ℝ) * B := by
          cases n with
          | zero => norm_num [B]
          | succ m =>
            rw [show B = (9 / 8 : ℝ) ^ m by dsimp [B], pow_succ']
        rw [hYs_eq] at hdiv ⊢
        have hYs_sq : ((9 / 8 : ℝ) ^ n) ^ 2 ≤ ((9 / 8 : ℝ) * B) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (pow_nonneg (by norm_num) _),
            abs_of_nonneg (mul_nonneg (by norm_num) (by linarith))]; exact hpow_rel)
        nlinarith [sq_nonneg B]
      have hstep_pt : (9 / 8 : ℝ) ^ (n + 1) ≤ Y ((n + 1 : ℕ) : ℝ) := by
        push_cast
        by_cases hex : ∃ t₀ ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1), (9 / 8 : ℝ) ^ (n + 1) ≤ Y t₀
        · obtain ⟨t₀, ht₀, hYt₀⟩ := hex
          have hsub_ico : Set.Icc t₀ ((n : ℝ) + 1) ⊆ Set.Ico 0 ((n : ℝ) + 2) := fun s hs ↦
            ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
          refine barrier_lower_bound hYt₀
            (fun s hs ↦ (hderiv_big s (hsub_ico hs)).2.continuousWithinAt.mono hsub_ico)
            (fun s hs ↦ (HasDerivWithinAt.Ioi_iff_Ioo (by linarith [hs.2] : s < (n : ℝ) + 2)).mp
              ((hderiv_big s (hsub_ico ⟨hs.1, hs.2.le⟩)).2.mono
                (fun u hu ↦ ⟨by linarith [ht₀.1, hs.1, hu.1], hu.2⟩)))
            ?_ ((n : ℝ) + 1) ⟨ht₀.2, le_rfl⟩
          intro s hs hYs_eq
          have hs_ico : s ∈ Set.Ico 0 ((n : ℝ) + 2) := hsub_ico ⟨hs.1, hs.2.le⟩
          have hYdel : B ≤ Y (s - 1) :=
            ih_int (s - 1) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
          have hXs : 0 < X s := (hpos_big s hs_ico).1
          have hdiv : 1 / (X s + 1) * Y s ^ 2 ≤ Y s ^ 2 := by
            have h1 : 1 / (X s + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            nlinarith [sq_nonneg (Y s)]
          have hpow_rel : (9 / 8 : ℝ) ^ (n + 1) ≤ (9 / 8 : ℝ) ^ 2 * B := by
            cases n with
            | zero => norm_num [B]
            | succ m =>
              rw [show B = (9 / 8 : ℝ) ^ m by dsimp [B], pow_succ', pow_succ']
              ring_nf
              exact le_rfl
          rw [hYs_eq] at hdiv ⊢
          have hYs_sq : ((9 / 8 : ℝ) ^ (n + 1)) ^ 2 ≤ ((9 / 8 : ℝ) ^ 2 * B) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg (pow_nonneg (by norm_num) _),
              abs_of_nonneg (mul_nonneg (by norm_num) (by linarith))]; exact hpow_rel)
          nlinarith [sq_nonneg B]
        · push Not at hex
          let c := (1631 / 4096 : ℝ) * B ^ 2
          let g : ℝ → ℝ := fun s ↦ Y s - c * s
          have hsub_ico : Set.Icc (n : ℝ) ((n : ℝ) + 1) ⊆ Set.Ico 0 ((n : ℝ) + 2) := fun s hs ↦
            ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hg_deriv : ∀ s ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
              HasDerivWithinAt g (2 * Y (s - 1) ^ 2 - 1 / (X s + 1) * Y s ^ 2 - c)
                (Set.Icc (n : ℝ) ((n : ℝ) + 1)) s := by
            intro s hs
            have h1 := (hderiv_big s (hsub_ico hs)).2.mono hsub_ico
            have h2 : HasDerivWithinAt (fun u : ℝ ↦ c * u) c (Set.Icc (n : ℝ) ((n : ℝ) + 1)) s := by
              simpa using (hasDerivWithinAt_id s (Set.Icc (n : ℝ) ((n : ℝ) + 1))).const_mul c
            exact h1.sub h2
          have hg_mono : MonotoneOn g (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
            refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
              (fun s hs ↦ (hg_deriv s hs).continuousWithinAt)
              (fun s hs ↦ (hg_deriv s (interior_subset hs)).mono interior_subset)
              (fun s hs ↦ ?_)
            rw [interior_Icc] at hs
            have hs_ico : s ∈ Set.Ico 0 ((n : ℝ) + 2) :=
              ⟨by linarith [hs.1], by linarith [hs.2]⟩
            have hYdel : B ≤ Y (s - 1) :=
              ih_int (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
            have hYs_lt : Y s < (9 / 8 : ℝ) ^ (n + 1) :=
              hex s ⟨hs.1.le, hs.2.le⟩
            have hXs : 0 < X s := (hpos_big s hs_ico).1
            have hYs_pos : 0 < Y s := (hpos_big s hs_ico).2
            have hdiv : 1 / (X s + 1) * Y s ^ 2 ≤ Y s ^ 2 := by
              have h3 : 1 / (X s + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
              nlinarith [sq_nonneg (Y s)]
            have hpow_rel : (9 / 8 : ℝ) ^ (n + 1) ≤ (9 / 8 : ℝ) ^ 2 * B := by
              cases n with
              | zero => norm_num [B]
              | succ m =>
                rw [show B = (9 / 8 : ℝ) ^ m by dsimp [B], pow_succ', pow_succ']
                ring_nf
                exact le_rfl
            have hYs_sq : Y s ^ 2 ≤ ((9 / 8 : ℝ) ^ 2 * B) ^ 2 := by
              refine sq_le_sq.mpr ?_
              rw [abs_of_pos hYs_pos, abs_of_nonneg (mul_nonneg (by norm_num) (by linarith))]
              exact le_trans hYs_lt.le hpow_rel
            dsimp [c]
            nlinarith [sq_nonneg B]
          have hle := hg_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
            (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
          dsimp [g, c] at hle
          have hBn : (9 / 8 : ℝ) ^ n ≤ (9 / 8 : ℝ) * B := by
            cases n with
            | zero => norm_num [B]
            | succ m =>
              rw [show B = (9 / 8 : ℝ) ^ m by dsimp [B], pow_succ']
          have hBn1 : (9 / 8 : ℝ) ^ (n + 1) = (9 / 8 : ℝ) * (9 / 8 : ℝ) ^ n := pow_succ' _ _
          nlinarith [sq_nonneg B]
      refine ⟨?_, hstep_pt⟩
      intro t ht
      rw [Nat.add_sub_cancel]
      push_cast at ht
      exact hstep_int t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hYn : ∀ n : ℕ, (9 / 8 : ℝ) ^ n ≤ Y (n : ℝ) := fun n ↦ (hstep n).2
  have htend : Tendsto (fun n : ℕ ↦ Y (n : ℝ)) atTop atTop :=
    tendsto_atTop_mono hYn (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine ⟨hYn, htend, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp htend (M + 1)
  have h1 : M + 1 ≤ Y (N : ℝ) := hN N le_rfl
  have h2 : Y (N : ℝ) ≤ M := hM ⟨(N : ℝ), Nat.cast_nonneg N, rfl⟩
  linarith

end

end Papers.arxiv_2306_13666
