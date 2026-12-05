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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Analytical Comparison Lemmas for Delayed and Feedback Predator–Prey Trajectories

This module provides differential inequality and barrier comparison lemmas supporting the blow-up
and global-existence proofs for the ordinary and delay differential equation models in Sections 3
and 4 of Srivastava, Antwi-Fordjour, and Parshad (`arXiv:2306.13666v1`):

- `riccati_supercritical_bound`: lower comparison and finite-time blow-up criterion for
  supercritical Riccati inequalities `Y' ≥ c * Y ^ 2` (`c > 0`).
- `prey_feedback_exp_upper_bound` and `prey_exp_upper_bound`: exponential upper bounds on prey
  trajectories satisfying `X' ≤ X + K` and `X' ≤ X`.
- `subcritical_no_blowup_aux`: absence of finite-time predator blow-up in the subcritical regime
  `D < E / A`.
- `barrier_lower_bound`: right-hand derivative barrier principle on compact intervals `[a, b]`.
- `subcritical_feedback_no_blowup_aux`: absence of finite-time predator blow-up under linear
  feedback control when `D < E / A`.
-/

@[expose] public section

namespace Papers.arxiv_2306_13666

open Filter Topology

noncomputable section

/-! ### Analytical comparison lemmas -/

/-- Riccati lower-comparison bound: if `Y > 0` and `Y' ≥ c * Y ^ 2` on `[0, T)` with `c > 0`,
then `T ≤ 1 / (c * Y 0)` and `Y t ≥ 1 / (1 / Y 0 - c * t)` on `[0, T)`. -/
lemma riccati_supercritical_bound {c T : ℝ} {Y Y' : ℝ → ℝ}
    (hc : 0 < c) (hT : 0 < T)
    (hYpos : ∀ t ∈ Set.Ico 0 T, 0 < Y t)
    (hYderiv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt Y (Y' t) (Set.Ico 0 T) t)
    (hYineq : ∀ t ∈ Set.Ico 0 T, c * (Y t) ^ 2 ≤ Y' t) :
    T ≤ 1 / (c * Y 0) ∧
      (∀ t ∈ Set.Ico 0 T, 1 / (1 / Y 0 - c * t) ≤ Y t) ∧
      (¬ BddAbove (Y '' Set.Ico 0 T) → BlowsUpAt Y T) := by
  have hY0 : 0 < Y 0 := hYpos 0 ⟨le_rfl, hT⟩
  let φ : ℝ → ℝ := fun t ↦ 1 / Y 0 - c * t - 1 / Y t
  have hφ_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt φ (Y' t / (Y t) ^ 2 - c) (Set.Ico 0 T) t := by
    intro t ht
    have hYt_ne : Y t ≠ 0 := (hYpos t ht).ne'
    have h1 : HasDerivWithinAt (fun s : ℝ ↦ 1 / Y 0 - c * s) (-c) (Set.Ico 0 T) t := by
      simpa using ((hasDerivWithinAt_id t (Set.Ico 0 T)).const_mul c).const_sub (1 / Y 0)
    have h2 : HasDerivWithinAt (fun s ↦ 1 / Y s) (-(Y' t) / (Y t) ^ 2) (Set.Ico 0 T) t := by
      simpa [one_div, Pi.inv_def] using (hYderiv t ht).inv hYt_ne
    convert h1.sub h2 using 1
    ring
  have hφ_mono : MonotoneOn φ (Set.Ico 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T)
      (fun t ht ↦ (hφ_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ ?_)
    have ht' := interior_subset ht
    have hYt2 : 0 < (Y t) ^ 2 := sq_pos_of_pos (hYpos t ht')
    rw [sub_nonneg, le_div_iff₀ hYt2]
    exact hYineq t ht'
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_nonneg : ∀ t ∈ Set.Ico 0 T, 0 ≤ φ t := by
    intro t ht
    rw [← hφ0]
    exact hφ_mono ⟨le_rfl, hT⟩ ht ht.1
  have hgap : ∀ t ∈ Set.Ico 0 T, 1 / Y t ≤ 1 / Y 0 - c * t := by
    intro t ht
    have h := hφ_nonneg t ht
    dsimp [φ] at h
    linarith
  have ht_lt : ∀ t ∈ Set.Ico 0 T, t < 1 / (c * Y 0) := by
    intro t ht
    have h1 : 0 < 1 / Y t := one_div_pos.mpr (hYpos t ht)
    have h2 : c * t < 1 / Y 0 := by linarith [hgap t ht]
    rw [lt_div_iff₀ (mul_pos hc hY0)]
    calc t * (c * Y 0) = (c * t) * Y 0 := by ring
      _ < (1 / Y 0) * Y 0 := mul_lt_mul_of_pos_right h2 hY0
      _ = 1 := one_div_mul_cancel hY0.ne'
  have hT_le : T ≤ 1 / (c * Y 0) := by
    by_contra hlt
    push Not at hlt
    have hbnd_pos : 0 < 1 / (c * Y 0) := one_div_pos.mpr (mul_pos hc hY0)
    exact lt_irrefl _ (ht_lt (1 / (c * Y 0)) ⟨hbnd_pos.le, hlt⟩)
  have hY_lower : ∀ t ∈ Set.Ico 0 T, 1 / (1 / Y 0 - c * t) ≤ Y t := by
    intro t ht
    have h1 : 0 < 1 / Y t := one_div_pos.mpr (hYpos t ht)
    have h2 : 0 < 1 / Y 0 - c * t := lt_of_lt_of_le h1 (hgap t ht)
    rw [div_le_iff₀ h2, mul_comm]
    have h3 := mul_le_mul_of_nonneg_right (hgap t ht) (hYpos t ht).le
    rwa [one_div_mul_cancel (hYpos t ht).ne'] at h3
  refine ⟨hT_le, hY_lower, ?_⟩
  intro hunbdd
  refine ⟨hT, ?_⟩
  have hY_mono : MonotoneOn Y (Set.Ico 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T)
      (fun t ht ↦ (hYderiv t ht).continuousWithinAt)
      (fun t ht ↦ (hYderiv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ ?_)
    have ht' := interior_subset ht
    exact le_trans (mul_nonneg hc.le (sq_nonneg _)) (hYineq t ht')
  rw [tendsto_atTop]
  intro B
  have hnot_ub : ¬ ∀ y ∈ Y '' Set.Ico 0 T, y ≤ max B 0 := fun h ↦ hunbdd ⟨max B 0, h⟩
  push Not at hnot_ub
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hYt₀⟩ := hnot_ub
  filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
  have ht_ico : t ∈ Set.Ico 0 T := ⟨le_trans ht₀.1 ht.1.le, ht.2⟩
  have hle : Y t₀ ≤ Y t := hY_mono ht₀ ht_ico ht.1.le
  have hpos := hYpos t ht_ico
  rw [abs_of_pos hpos]
  exact le_trans (le_max_left B 0) (le_trans hYt₀.le hle)

/-- Exponential upper bound on prey when `X' t ≤ X t + K` on `[0, T)` with `0 ≤ K`. -/
lemma prey_feedback_exp_upper_bound {T K : ℝ} {X X' : ℝ → ℝ}
    (hT : 0 < T) (hK : 0 ≤ K)
    (hXpos : ∀ t ∈ Set.Ico 0 T, 0 < X t)
    (hXderiv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt X (X' t) (Set.Ico 0 T) t)
    (hXineq : ∀ t ∈ Set.Ico 0 T, X' t ≤ X t + K) :
    ∀ t ∈ Set.Ico 0 T, X t ≤ (X 0 + K) * Real.exp T := by
  let g : ℝ → ℝ := fun t ↦ (X t + K) * Real.exp (-t)
  have hg_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt g ((X' t - (X t + K)) * Real.exp (-t)) (Set.Ico 0 T) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun s ↦ X s + K) (X' t) (Set.Ico 0 T) t :=
      (hXderiv t ht).add_const K
    have h2 : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1))
        (Set.Ico 0 T) t :=
      (hasDerivWithinAt_id t (Set.Ico 0 T)).neg.exp
    convert h1.mul h2 using 1
    ring
  have hg_anti : AntitoneOn g (Set.Ico 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
      (fun t ht ↦ (hg_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ ?_)
    have ht' := interior_subset ht
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hXineq t ht')) (Real.exp_pos _).le
  intro t ht
  have h0 : g t ≤ g 0 := hg_anti ⟨le_rfl, hT⟩ ht ht.1
  dsimp [g] at h0
  simp only [neg_zero, Real.exp_zero, mul_one] at h0
  have hXt : X t + K ≤ (X 0 + K) * Real.exp t := by
    have := mul_le_mul_of_nonneg_right h0 (Real.exp_pos t).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  have hXK_nonneg : 0 ≤ X 0 + K := add_nonneg (hXpos 0 ⟨le_rfl, hT⟩).le hK
  calc X t ≤ X t + K := le_add_of_nonneg_right hK
    _ ≤ (X 0 + K) * Real.exp t := hXt
    _ ≤ (X 0 + K) * Real.exp T :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2.le) hXK_nonneg

/-- Exponential upper bound on prey when `X' t ≤ X t` on `[0, T)`. -/
lemma prey_exp_upper_bound {T : ℝ} {X X' : ℝ → ℝ} (hT : 0 < T)
    (hXpos : ∀ t ∈ Set.Ico 0 T, 0 < X t)
    (hXderiv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt X (X' t) (Set.Ico 0 T) t)
    (hXineq : ∀ t ∈ Set.Ico 0 T, X' t ≤ X t) :
    ∀ t ∈ Set.Ico 0 T, X t ≤ X 0 * Real.exp T := by
  simpa using prey_feedback_exp_upper_bound hT le_rfl hXpos hXderiv
    (fun t ht ↦ by simpa using hXineq t ht)

/-- General subcritical non-blow-up lemma: if `D < E / A` and `X' t ≤ X t - c₁ * X t * Y t`
with `c₁ > 0`, no positive trajectory can blow up in finite time. -/
lemma subcritical_no_blowup_aux {D E A c₁ T : ℝ} {X X' Y : ℝ → ℝ}
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A) (hc₁ : 0 < c₁) (hT : 0 < T)
    (hratio : D < E / A)
    (hpos : ∀ t ∈ Set.Ico 0 T, 0 < X t ∧ 0 < Y t)
    (hXderiv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt X (X' t) (Set.Ico 0 T) t)
    (hYderiv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt Y (predatorRhs D E A (X t) (Y t))
      (Set.Ico 0 T) t)
    (hXineq : ∀ t ∈ Set.Ico 0 T, X' t ≤ X t - c₁ * X t * Y t) :
    ¬ BlowsUpAt Y T := by
  intro ⟨_, hYblow⟩
  have hYtend : Tendsto Y (𝓝[<] T) atTop := by
    refine tendsto_atTop_mono' (𝓝[<] T) ?_ hYblow
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    rw [abs_of_pos (hpos t ⟨ht.1.le, ht.2⟩).2]
  let g : ℝ → ℝ := fun t ↦ 1 / Y t + D * t
  have hg_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt g (D - predatorRhs D E A (X t) (Y t) / (Y t) ^ 2) (Set.Ico 0 T) t := by
    intro t ht
    have hYt_ne : Y t ≠ 0 := (hpos t ht).2.ne'
    have h1 : HasDerivWithinAt (fun s ↦ 1 / Y s)
        (-(predatorRhs D E A (X t) (Y t)) / (Y t) ^ 2) (Set.Ico 0 T) t := by
      simpa [one_div, Pi.inv_def] using (hYderiv t ht).inv hYt_ne
    have h2 : HasDerivWithinAt (fun s : ℝ ↦ D * s) D (Set.Ico 0 T) t := by
      simpa using (hasDerivWithinAt_id t (Set.Ico 0 T)).const_mul D
    convert h1.add h2 using 1
    ring
  have hg_mono : MonotoneOn g (Set.Ico 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T)
      (fun t ht ↦ (hg_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ ?_)
    have ht' := interior_subset ht
    have hYt_ne : Y t ≠ 0 := (hpos t ht').2.ne'
    have hXA : 0 < X t + A := add_pos (hpos t ht').1 hA
    have hpr : predatorRhs D E A (X t) (Y t) / (Y t) ^ 2 = D - E / (X t + A) := by
      rw [predatorRhs_def]
      field_simp [hYt_ne]
    rw [hpr]
    linarith [div_pos hE hXA]
  have hY_lower : ∀ t ∈ Set.Ico 0 T, 1 / (D * (T - t)) ≤ Y t := by
    intro t ht
    have hg_tend : Tendsto g (𝓝[<] T) (𝓝 (D * T)) := by
      have hinv : Tendsto (fun s ↦ 1 / Y s) (𝓝[<] T) (𝓝 0) :=
        tendsto_const_nhds.div_atTop hYtend
      have hlin : Tendsto (fun s : ℝ ↦ D * s) (𝓝[<] T) (𝓝 (D * T)) :=
        (continuous_const.mul continuous_id).continuousWithinAt
      simpa [g] using hinv.add hlin
    have hgt_le : g t ≤ D * T := by
      refine ge_of_tendsto hg_tend ?_
      filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
      exact hg_mono ht ⟨le_trans ht.1 hs.1.le, hs.2⟩ hs.1.le
    have h1 : 1 / Y t ≤ D * (T - t) := by
      dsimp [g] at hgt_le
      linarith
    have hDT : 0 < D * (T - t) := mul_pos hD (sub_pos.mpr ht.2)
    rw [div_le_iff₀ hDT, mul_comm]
    have h2 := mul_le_mul_of_nonneg_right h1 (hpos t ht).2.le
    rwa [one_div_mul_cancel (hpos t ht).2.ne'] at h2
  let h : ℝ → ℝ := fun t ↦ Real.log (X t) - t - (c₁ / D) * Real.log (T - t)
  have hh_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt h (X' t / X t - 1 + (c₁ / D) / (T - t)) (Set.Ico 0 T) t := by
    intro t ht
    have hXt_ne : X t ≠ 0 := (hpos t ht).1.ne'
    have hTt_ne : T - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have h1 : HasDerivWithinAt (fun s ↦ Real.log (X s)) (X' t / X t) (Set.Ico 0 T) t :=
      (hXderiv t ht).log hXt_ne
    have h2 : HasDerivWithinAt (fun s : ℝ ↦ T - s) (-1) (Set.Ico 0 T) t := by
      simpa using (hasDerivWithinAt_id t (Set.Ico 0 T)).const_sub T
    have h3 : HasDerivWithinAt (fun s ↦ (c₁ / D) * Real.log (T - s))
        ((c₁ / D) * (-1 / (T - t))) (Set.Ico 0 T) t :=
      (h2.log hTt_ne).const_mul (c₁ / D)
    have hcomb : HasDerivWithinAt h (X' t / X t - 1 - (c₁ / D) * (-1 / (T - t)))
        (Set.Ico 0 T) t :=
      (h1.sub (hasDerivWithinAt_id t (Set.Ico 0 T))).sub h3
    convert hcomb using 1
    ring
  have hh_anti : AntitoneOn h (Set.Ico 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
      (fun t ht ↦ (hh_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hh_deriv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ ?_)
    have ht' := interior_subset ht
    have hXt_pos : 0 < X t := (hpos t ht').1
    have hdiv : X' t / X t ≤ 1 - c₁ * Y t := by
      rw [div_le_iff₀ hXt_pos]
      calc X' t ≤ X t - c₁ * X t * Y t := hXineq t ht'
        _ = (1 - c₁ * Y t) * X t := by ring
    have hYc : (c₁ / D) / (T - t) ≤ c₁ * Y t := by
      have h1 := mul_le_mul_of_nonneg_left (hY_lower t ht') hc₁.le
      convert h1 using 1
      field_simp [hD.ne', (sub_pos.mpr ht'.2).ne']
    linarith
  have hX_tend : Tendsto X (𝓝[<] T) (𝓝 0) := by
    have hlog_tend : Tendsto (fun t ↦ Real.log (X t)) (𝓝[<] T) atBot := by
      have hsub : Tendsto (fun t ↦ T - t) (𝓝[<] T) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have : Tendsto (fun t : ℝ ↦ T - t) (𝓝[<] T) (𝓝 (T - T)) :=
            (continuous_const.sub continuous_id).continuousWithinAt
          simpa using this
        · filter_upwards [self_mem_nhdsWithin] with t (ht : t < T)
          exact sub_pos.mpr ht
      have hlogTt : Tendsto (fun t ↦ (c₁ / D) * Real.log (T - t) + (h 0 + T)) (𝓝[<] T) atBot :=
        Tendsto.atBot_add
          (Tendsto.const_mul_atBot (div_pos hc₁ hD) (Real.tendsto_log_nhdsGT_zero.comp hsub))
          tendsto_const_nhds
      refine tendsto_atBot_mono' (𝓝[<] T) ?_ hlogTt
      filter_upwards [Ioo_mem_nhdsLT hT] with t ht
      have hle : h t ≤ h 0 := hh_anti ⟨le_rfl, hT⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
      dsimp [h] at hle
      linarith [ht.2.le]
    have hexp_tend := Real.tendsto_exp_atBot.comp hlog_tend
    refine Tendsto.congr' ?_ hexp_tend
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact Real.exp_log (hpos t ⟨ht.1.le, ht.2⟩).1
  have hcoeff_tend : Tendsto (fun t ↦ D - E / (X t + A)) (𝓝[<] T) (𝓝 (D - E / A)) := by
    have h1 : Tendsto (fun t ↦ X t + A) (𝓝[<] T) (𝓝 (0 + A)) :=
      hX_tend.add tendsto_const_nhds
    rw [zero_add] at h1
    exact tendsto_const_nhds.sub (tendsto_const_nhds.div h1 hA.ne')
  have hev_neg : ∀ᶠ t in 𝓝[<] T, D - E / (X t + A) < 0 :=
    hcoeff_tend.eventually (Iio_mem_nhds (sub_neg.mpr hratio))
  rw [Filter.eventually_iff_exists_mem] at hev_neg
  obtain ⟨U, hU_mem, hU⟩ := hev_neg
  rw [mem_nhdsLT_iff_exists_Ioo_subset] at hU_mem
  obtain ⟨a, haT, haU⟩ := hU_mem
  change a < T at haT
  let t₁ := max a 0
  have ht₁T : t₁ < T := max_lt haT hT
  have hsub : Set.Ico t₁ T ⊆ Set.Ico 0 T := Set.Ico_subset_Ico_left (le_max_right a 0)
  have hY_anti : AntitoneOn Y (Set.Ico t₁ T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico t₁ T)
      (fun t ht ↦ (hYderiv t (hsub ht)).continuousWithinAt.mono hsub)
      (fun t ht ↦ (hYderiv t (hsub (interior_subset ht))).mono (interior_subset.trans hsub))
      (fun t ht ↦ ?_)
    rw [interior_Ico] at ht
    have ht_ioo : t ∈ Set.Ioo a T := ⟨lt_of_le_of_lt (le_max_left a 0) ht.1, ht.2⟩
    have hneg := hU t (haU ht_ioo)
    rw [predatorRhs_def]
    exact mul_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _)
  rw [tendsto_atTop] at hYtend
  obtain ⟨b, hbT, hb⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hYtend (Y t₁ + 1))
  change b < T at hbT
  let t₂ := max t₁ ((b + T) / 2)
  have ht₂_lt : t₂ < T := max_lt ht₁T (by linarith)
  have ht₂_ioo : t₂ ∈ Set.Ioo b T := ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), ht₂_lt⟩
  have h1 : Y t₁ + 1 ≤ Y t₂ := hb ht₂_ioo
  have h2 : Y t₂ ≤ Y t₁ := hY_anti ⟨le_rfl, ht₁T⟩ ⟨le_max_left _ _, ht₂_lt⟩ (le_max_left _ _)
  linarith

/-- Lower barrier lemma: if `Y` is continuous on `[a, b]` and has right-hand derivative `Y' s`
on `[a, b)` with `B ≤ Y a` and `0 < Y' s` whenever `s ∈ [a, b)` and `Y s = B`, then `B ≤ Y t`
on `[a, b]`. -/
lemma barrier_lower_bound {a b B : ℝ} {Y Y' : ℝ → ℝ}
    (hYa : B ≤ Y a)
    (hcont : ContinuousOn Y (Set.Icc a b))
    (hderiv : ∀ s ∈ Set.Ico a b, HasDerivWithinAt Y (Y' s) (Set.Ioi s) s)
    (hderiv_pos : ∀ s ∈ Set.Ico a b, Y s = B → 0 < Y' s) :
    ∀ t ∈ Set.Icc a b, B ≤ Y t := by
  intro t ht
  by_contra hlt
  push Not at hlt
  let S := Set.Icc a t ∩ Y ⁻¹' Set.Ici B
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, ht.1⟩, hYa⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    (hcont.mono (Set.Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hs₀_mem : sSup S ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  let s₀ := sSup S
  have hs₀_ge_B : B ≤ Y s₀ := hs₀_mem.2
  have hs₀_lt_t : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 (fun heq ↦ by rw [heq] at hs₀_ge_B; linarith)
  have hsub : ∀ u ∈ Set.Ioo s₀ t, Y u < B := by
    intro u hu
    by_contra hge
    push Not at hge
    have hu_mem : u ∈ S := ⟨⟨le_trans hs₀_mem.1.1 hu.1.le, hu.2.le⟩, hge⟩
    exact not_lt_of_ge (le_csSup hS_bdd hu_mem) hu.1
  have hs₀_ge_a : a ≤ s₀ := hs₀_mem.1.1
  have hs₀_lt_b : s₀ < b := lt_of_lt_of_le hs₀_lt_t ht.2
  have hYs₀_le : Y s₀ ≤ B := by
    have htend : Tendsto Y (𝓝[>] s₀) (𝓝 (Y s₀)) :=
      (hcont s₀ ⟨hs₀_ge_a, hs₀_lt_b.le⟩).mono_left
        (nhdsWithin_le_of_mem (by
          filter_upwards [Ioo_mem_nhdsGT hs₀_lt_b] with x hx
          exact ⟨le_trans hs₀_ge_a hx.1.le, hx.2.le⟩))
    have hev : ∀ᶠ u in 𝓝[>] s₀, Y u ≤ B := by
      filter_upwards [Ioo_mem_nhdsGT hs₀_lt_t] with u hu
      exact (hsub u hu).le
    exact le_of_tendsto htend hev
  have hYs₀_eq : Y s₀ = B := le_antisymm hYs₀_le hs₀_ge_B
  have hd_pos : 0 < Y' s₀ := hderiv_pos s₀ ⟨hs₀_ge_a, hs₀_lt_b⟩ hYs₀_eq
  have hslope : Tendsto (slope Y s₀) (𝓝[>] s₀) (𝓝 (Y' s₀)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s₀)).mp (hderiv s₀ ⟨hs₀_ge_a, hs₀_lt_b⟩)
  have hev_pos : ∀ᶠ u in 𝓝[>] s₀, 0 < slope Y s₀ u :=
    hslope.eventually (Ioi_mem_nhds hd_pos)
  have hev_lt : ∀ᶠ u in 𝓝[>] s₀, u ∈ Set.Ioo s₀ t :=
    Ioo_mem_nhdsGT hs₀_lt_t
  obtain ⟨u, hu_pos, hu_mem⟩ := (hev_pos.and hev_lt).exists
  rw [slope_def_field] at hu_pos
  have hdiff_pos : 0 < Y u - Y s₀ := by
    by_contra hle
    push Not at hle
    have := div_nonpos_of_nonpos_of_nonneg hle (sub_pos.mpr hu_mem.1).le
    linarith
  have hlt_B := hsub u hu_mem
  linarith

/-- General subcritical non-blow-up lemma for linear feedback control systems: when `D < E / A`
and `0 ≤ u, Xstar, Ystar`, no positive trajectory can blow up in finite time. -/
lemma subcritical_feedback_no_blowup_aux {D E A c₁ u Xstar Ystar T : ℝ}
    {X X' Y Y' : ℝ → ℝ}
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A) (hc₁ : 0 < c₁)
    (hu : 0 ≤ u) (hXstar : 0 ≤ Xstar) (hYstar : 0 ≤ Ystar) (hratio : D < E / A)
    (hpos : ∀ t ∈ Set.Ico 0 T, 0 < X t ∧ 0 < Y t)
    (hXderiv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt X (X' t) (Set.Ico 0 T) t)
    (hYderiv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt Y (Y' t) (Set.Ico 0 T) t)
    (hXineq : ∀ t ∈ Set.Ico 0 T, X' t ≤ X t - c₁ * X t * Y t - u * (X t - Xstar))
    (hYeq : ∀ t ∈ Set.Ico 0 T, Y' t = (D - E / (X t + A)) * Y t ^ 2 - u * (Y t - Ystar)) :
    ¬ BlowsUpAt Y T := by
  intro ⟨hT, hYblow⟩
  have hYtend : Tendsto Y (𝓝[<] T) atTop := by
    refine tendsto_atTop_mono' (𝓝[<] T) ?_ hYblow
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    rw [abs_of_pos (hpos t ⟨ht.1.le, ht.2⟩).2]
  have hX_upper1 : ∀ t ∈ Set.Ico 0 T, X' t ≤ X t + u * Xstar := by
    intro t ht
    have hXt := (hpos t ht).1
    have hYt := (hpos t ht).2
    have h1 : X' t ≤ X t - c₁ * X t * Y t - u * (X t - Xstar) := hXineq t ht
    have h2 : 0 ≤ c₁ * X t * Y t := mul_nonneg (mul_nonneg hc₁.le hXt.le) hYt.le
    have h3 : 0 ≤ u * X t := mul_nonneg hu hXt.le
    linarith
  let B := (X 0 + u * Xstar) * Real.exp T
  have hXbdd : ∀ t ∈ Set.Ico 0 T, X t ≤ B :=
    prey_feedback_exp_upper_bound hT (mul_nonneg hu hXstar)
      (fun t ht ↦ (hpos t ht).1) hXderiv hX_upper1
  let CX := B + u * Xstar
  have hX_upper2 : ∀ t ∈ Set.Ico 0 T, X' t ≤ CX - c₁ * X t * Y t := by
    intro t ht
    have hXt := (hpos t ht).1
    have h1 : X' t ≤ X t - c₁ * X t * Y t - u * (X t - Xstar) := hXineq t ht
    have h2 : X t ≤ B := hXbdd t ht
    have h3 : 0 ≤ u * X t := mul_nonneg hu hXt.le
    dsimp [CX]
    linarith
  let M₁ := u * Ystar + 1
  obtain ⟨a₁, ha₁T, ha₁⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (Filter.tendsto_atTop.mp hYtend M₁)
  change a₁ < T at ha₁T
  let t₁ := max ((a₁ + T) / 2) 0
  have ht₁_nonneg : 0 ≤ t₁ := le_max_right _ _
  have ht₁T : t₁ < T := max_lt (by linarith) hT
  have hY_large1 : ∀ s ∈ Set.Ico t₁ T, M₁ ≤ Y s := by
    intro s hs
    refine ha₁ ⟨?_, hs.2⟩
    exact lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hs.1)
  have hY_riccati : ∀ s ∈ Set.Ico t₁ T, Y' s ≤ (D + 1) * Y s ^ 2 := by
    intro s hs
    have hs_ico : s ∈ Set.Ico 0 T := ⟨le_trans ht₁_nonneg hs.1, hs.2⟩
    have hXs := (hpos s hs_ico).1
    have hYs := (hpos s hs_ico).2
    rw [hYeq s hs_ico]
    have hdiv_pos : 0 < E / (X s + A) := div_pos hE (add_pos hXs hA)
    have huY : 0 ≤ u * Y s := mul_nonneg hu hYs.le
    have hYs_ge : M₁ ≤ Y s := hY_large1 s hs
    have h1_le : 1 ≤ Y s := by dsimp [M₁] at hYs_ge; linarith [mul_nonneg hu hYstar]
    have huYstar_le : u * Ystar ≤ Y s ^ 2 := by
      have hM₁_le : u * Ystar ≤ Y s := by dsimp [M₁] at hYs_ge; linarith
      nlinarith
    nlinarith [sq_nonneg (Y s)]
  let g : ℝ → ℝ := fun s ↦ 1 / Y s + (D + 1) * s
  have hsub₁ : Set.Ico t₁ T ⊆ Set.Ico 0 T := Set.Ico_subset_Ico_left ht₁_nonneg
  have hg_deriv : ∀ s ∈ Set.Ico t₁ T,
      HasDerivWithinAt g ((D + 1) - Y' s / Y s ^ 2) (Set.Ico t₁ T) s := by
    intro s hs
    have hs_ico := hsub₁ hs
    have hYs_ne : Y s ≠ 0 := (hpos s hs_ico).2.ne'
    have h1 : HasDerivWithinAt (fun v ↦ 1 / Y v) (-(Y' s) / Y s ^ 2) (Set.Ico t₁ T) s := by
      simpa [one_div, Pi.inv_def] using ((hYderiv s hs_ico).mono hsub₁).inv hYs_ne
    have h2 : HasDerivWithinAt (fun v : ℝ ↦ (D + 1) * v) (D + 1) (Set.Ico t₁ T) s := by
      simpa using (hasDerivWithinAt_id s (Set.Ico t₁ T)).const_mul (D + 1)
    convert h1.add h2 using 1
    ring
  have hg_mono : MonotoneOn g (Set.Ico t₁ T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico t₁ T)
      (fun s hs ↦ (hg_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ ?_)
    have hs' := interior_subset hs
    have hYs2 : 0 < Y s ^ 2 := sq_pos_of_pos (hpos s (hsub₁ hs')).2
    rw [sub_nonneg, div_le_iff₀ hYs2]
    exact hY_riccati s hs'
  have hY_lower : ∀ s ∈ Set.Ico t₁ T, 1 / ((D + 1) * (T - s)) ≤ Y s := by
    intro s hs
    have hg_tend : Tendsto g (𝓝[<] T) (𝓝 ((D + 1) * T)) := by
      have hinv : Tendsto (fun v ↦ 1 / Y v) (𝓝[<] T) (𝓝 0) :=
        tendsto_const_nhds.div_atTop hYtend
      have hlin : Tendsto (fun v : ℝ ↦ (D + 1) * v) (𝓝[<] T) (𝓝 ((D + 1) * T)) :=
        (continuous_const.mul continuous_id).continuousWithinAt
      simpa [g] using hinv.add hlin
    have hgs_le : g s ≤ (D + 1) * T := by
      refine ge_of_tendsto hg_tend ?_
      filter_upwards [Ioo_mem_nhdsLT hs.2] with v hv
      exact hg_mono hs ⟨le_trans hs.1 hv.1.le, hv.2⟩ hv.1.le
    have h1 : 1 / Y s ≤ (D + 1) * (T - s) := by dsimp [g] at hgs_le; linarith
    have hDT : 0 < (D + 1) * (T - s) := mul_pos (by linarith) (sub_pos.mpr hs.2)
    rw [div_le_iff₀ hDT, mul_comm]
    have h2 := mul_le_mul_of_nonneg_right h1 (hpos s (hsub₁ hs)).2.le
    rwa [one_div_mul_cancel (hpos s (hsub₁ hs)).2.ne'] at h2
  let ε := (E / D - A) / 2
  have hε_pos : 0 < ε := by
    have hDA : D * A < E := (lt_div_iff₀ hA).mp hratio
    have h1 : A < E / D := (lt_div_iff₀ hD).mpr (by linarith)
    dsimp [ε]
    linarith
  have hεA_pos : 0 < ε + A := add_pos hε_pos hA
  have hεA_lt : ε + A < E / D := by
    have hDA : D * A < E := (lt_div_iff₀ hA).mp hratio
    have h1 : A < E / D := (lt_div_iff₀ hD).mpr (by linarith)
    dsimp [ε]
    linarith
  let δ := E / (ε + A) - D
  have hδ_pos : 0 < δ := by
    have h1 : D < E / (ε + A) := (lt_div_iff₀ hεA_pos).mpr (by
      calc D * (ε + A) < D * (E / D) := mul_lt_mul_of_pos_left hεA_lt hD
        _ = E := mul_div_cancel₀ E hD.ne')
    dsimp [δ]
    linarith
  let M₂ := max (2 * CX / (c₁ * ε) + 1) (u * Ystar / δ + 1)
  obtain ⟨a₂, ha₂T, ha₂⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (Filter.tendsto_atTop.mp hYtend M₂)
  change a₂ < T at ha₂T
  let t₂ := max t₁ ((a₂ + T) / 2)
  have ht₁_le_t₂ : t₁ ≤ t₂ := le_max_left _ _
  have ht₂T : t₂ < T := max_lt ht₁T (by linarith)
  have hY_large2 : ∀ s ∈ Set.Ico t₂ T, M₂ ≤ Y s := by
    intro s hs
    refine ha₂ ⟨?_, hs.2⟩
    exact lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hs.1)
  have hX_drop_of_ge : ∀ s ∈ Set.Ico t₂ T, ε ≤ X s → X' s ≤ -(c₁ * ε / 2) * Y s := by
    intro s hs hXs_ge
    have hs_ico : s ∈ Set.Ico 0 T := ⟨le_trans ht₁_nonneg (le_trans ht₁_le_t₂ hs.1), hs.2⟩
    have hYs_pos : 0 < Y s := (hpos s hs_ico).2
    have h1 : X' s ≤ CX - c₁ * X s * Y s := hX_upper2 s hs_ico
    have h2 : c₁ * ε * Y s ≤ c₁ * X s * Y s := by
      have := mul_le_mul_of_nonneg_left hXs_ge hc₁.le
      exact mul_le_mul_of_nonneg_right this hYs_pos.le
    have hYs_M₂ : 2 * CX / (c₁ * ε) + 1 ≤ Y s :=
      le_trans (le_max_left _ _) (hY_large2 s hs)
    have hc₁ε : 0 < c₁ * ε := mul_pos hc₁ hε_pos
    have hCX_le : CX ≤ (c₁ * ε / 2) * Y s := by
      have hdiv : 2 * CX / (c₁ * ε) ≤ Y s := by linarith
      rw [div_le_iff₀ hc₁ε] at hdiv
      linarith
    linarith
  have hex_lt : ∃ t₃ ∈ Set.Ico t₂ T, X t₃ < ε := by
    by_contra hno
    push Not at hno
    let k := (c₁ * ε / 2) / (D + 1)
    have hk_pos : 0 < k := div_pos (half_pos (mul_pos hc₁ hε_pos)) (by linarith)
    let h : ℝ → ℝ := fun s ↦ X s - k * Real.log (T - s)
    have hsub₂ : Set.Ico t₂ T ⊆ Set.Ico 0 T :=
      Set.Ico_subset_Ico_left (le_trans ht₁_nonneg ht₁_le_t₂)
    have hh_deriv : ∀ s ∈ Set.Ico t₂ T,
        HasDerivWithinAt h (X' s + k / (T - s)) (Set.Ico t₂ T) s := by
      intro s hs
      have hs_ico := hsub₂ hs
      have hTt_ne : T - s ≠ 0 := (sub_pos.mpr hs.2).ne'
      have h1 : HasDerivWithinAt (fun v : ℝ ↦ T - v) (-1) (Set.Ico t₂ T) s := by
        simpa using (hasDerivWithinAt_id s (Set.Ico t₂ T)).const_sub T
      have h2 : HasDerivWithinAt (fun v ↦ k * Real.log (T - v)) (k * (-1 / (T - s)))
          (Set.Ico t₂ T) s :=
        (h1.log hTt_ne).const_mul k
      convert ((hXderiv s hs_ico).mono hsub₂).sub h2 using 1
      ring
    have hh_anti : AntitoneOn h (Set.Ico t₂ T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico t₂ T)
        (fun s hs ↦ (hh_deriv s hs).continuousWithinAt)
        (fun s hs ↦ (hh_deriv s (interior_subset hs)).mono interior_subset)
        (fun s hs ↦ ?_)
      have hs' := interior_subset hs
      have hs₁ : s ∈ Set.Ico t₁ T := ⟨le_trans ht₁_le_t₂ hs'.1, hs'.2⟩
      have hX'_le : X' s ≤ -(c₁ * ε / 2) * Y s := hX_drop_of_ge s hs' (hno s hs')
      have hY_lb : 1 / ((D + 1) * (T - s)) ≤ Y s := hY_lower s hs₁
      have hk_le : k / (T - s) ≤ (c₁ * ε / 2) * Y s := by
        have h1 := mul_le_mul_of_nonneg_left hY_lb (half_pos (mul_pos hc₁ hε_pos)).le
        convert h1 using 1
        dsimp [k]
        field_simp [(by linarith : D + 1 ≠ 0), (sub_pos.mpr hs'.2).ne']
      linarith
    have hsub_tend : Tendsto (fun s ↦ T - s) (𝓝[<] T) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ ↦ T - s) (𝓝[<] T) (𝓝 (T - T)) :=
          (continuous_const.sub continuous_id).continuousWithinAt
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s < T)
        exact sub_pos.mpr hs
    have hupper_tend : Tendsto (fun s ↦ h t₂ + k * Real.log (T - s)) (𝓝[<] T) atBot :=
      Tendsto.add_atBot tendsto_const_nhds
        (Tendsto.const_mul_atBot hk_pos (Real.tendsto_log_nhdsGT_zero.comp hsub_tend))
    have hev_neg : ∀ᶠ s in 𝓝[<] T, h t₂ + k * Real.log (T - s) < 0 :=
      hupper_tend.eventually (Filter.eventually_lt_atBot (0 : ℝ))
    obtain ⟨s, hs_mem, hs_neg⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT ht₂T) hev_neg).exists
    have hs_ico₂ : s ∈ Set.Ico t₂ T := ⟨hs_mem.1.le, hs_mem.2⟩
    have hs_ico₀ : s ∈ Set.Ico 0 T := hsub₂ hs_ico₂
    have hle : h s ≤ h t₂ := hh_anti ⟨le_rfl, ht₂T⟩ hs_ico₂ hs_mem.1.le
    dsimp [h] at hle
    have hXs_pos : 0 < X s := (hpos s hs_ico₀).1
    linarith
  obtain ⟨t₃, ht₃, hXt₃_lt⟩ := hex_lt
  have ht₂_le_t₃ : t₂ ≤ t₃ := ht₃.1
  have ht₃T : t₃ < T := ht₃.2
  have hX_stay : ∀ s ∈ Set.Ico t₃ T, X s ≤ ε := by
    intro s hs
    have hsub_ico : Set.Icc t₃ s ⊆ Set.Ico 0 T := fun v hv ↦
      ⟨le_trans ht₁_nonneg (le_trans ht₁_le_t₂ (le_trans ht₂_le_t₃ hv.1)), lt_of_le_of_lt hv.2 hs.2⟩
    have hbar : -ε ≤ -X s := by
      refine barrier_lower_bound (Y := fun v ↦ -X v) (Y' := fun v ↦ -X' v) (B := -ε)
        (by linarith) ?_ ?_ ?_ s ⟨hs.1, le_rfl⟩
      · intro v hv
        exact (hXderiv v (hsub_ico hv)).continuousWithinAt.neg.mono hsub_ico
      · intro v hv
        have hv_lt : v < T := lt_trans hv.2 hs.2
        have hsub_oo : Set.Ioo v T ⊆ Set.Ico 0 T := fun w hw ↦
          ⟨le_trans ht₁_nonneg (le_trans ht₁_le_t₂ (le_trans ht₂_le_t₃ (le_trans hv.1 hw.1.le))),
            hw.2⟩
        exact (HasDerivWithinAt.Ioi_iff_Ioo hv_lt).mp
          ((hXderiv v (hsub_ico ⟨hv.1, hv.2.le⟩)).neg.mono hsub_oo)
      · intro v hv hXv_eq
        have hv_ico₂ : v ∈ Set.Ico t₂ T :=
          ⟨le_trans ht₂_le_t₃ hv.1, lt_trans hv.2 hs.2⟩
        have hXv_ge : ε ≤ X v := by linarith
        have hX'_le := hX_drop_of_ge v hv_ico₂ hXv_ge
        have hYv_pos : 0 < Y v := (hpos v (hsub_ico ⟨hv.1, hv.2.le⟩)).2
        have hprod_pos : 0 < (c₁ * ε / 2) * Y v :=
          mul_pos (half_pos (mul_pos hc₁ hε_pos)) hYv_pos
        linarith
    linarith
  have hsub₃ : Set.Ico t₃ T ⊆ Set.Ico 0 T :=
    Set.Ico_subset_Ico_left (le_trans ht₁_nonneg (le_trans ht₁_le_t₂ ht₂_le_t₃))
  have hY_anti : AntitoneOn Y (Set.Ico t₃ T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico t₃ T)
      (fun s hs ↦ (hYderiv s (hsub₃ hs)).continuousWithinAt.mono hsub₃)
      (fun s hs ↦ (hYderiv s (hsub₃ (interior_subset hs))).mono (interior_subset.trans hsub₃))
      (fun s hs ↦ ?_)
    have hs' := interior_subset hs
    have hs_ico₀ := hsub₃ hs'
    have hs_ico₂ : s ∈ Set.Ico t₂ T := ⟨le_trans ht₂_le_t₃ hs'.1, hs'.2⟩
    have hXs_pos : 0 < X s := (hpos s hs_ico₀).1
    have hYs_pos : 0 < Y s := (hpos s hs_ico₀).2
    have hXs_le : X s ≤ ε := hX_stay s hs'
    rw [hYeq s hs_ico₀]
    have hdiv_le : E / (ε + A) ≤ E / (X s + A) :=
      div_le_div_of_nonneg_left hE.le (add_pos hXs_pos hA) (by linarith)
    have hcoeff_le : D - E / (X s + A) ≤ -δ := by dsimp [δ]; linarith
    have hquad_le : (D - E / (X s + A)) * Y s ^ 2 ≤ -δ * Y s ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)
    have hYs_M₂ : u * Ystar / δ + 1 ≤ Y s :=
      le_trans (le_max_right _ _) (hY_large2 s hs_ico₂)
    have hnonneg_div : 0 ≤ u * Ystar / δ := div_nonneg (mul_nonneg hu hYstar) hδ_pos.le
    have h1_le : 1 ≤ Y s := by linarith
    have huYstar_le : u * Ystar ≤ δ * Y s ^ 2 := by
      have hdiv_lt : u * Ystar / δ ≤ Y s := by linarith
      have hmul : u * Ystar ≤ δ * Y s := by
        calc u * Ystar = δ * (u * Ystar / δ) := (mul_div_cancel₀ _ hδ_pos.ne').symm
          _ ≤ δ * Y s := mul_le_mul_of_nonneg_left hdiv_lt hδ_pos.le
      have hsq : Y s ≤ Y s ^ 2 := by nlinarith
      nlinarith
    have huY : 0 ≤ u * Y s := mul_nonneg hu hYs_pos.le
    linarith
  obtain ⟨s, hs_mem, hs_gt⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT ht₃T) (Filter.tendsto_atTop.mp hYtend (Y t₃ + 1))).exists
  have hs_le : Y s ≤ Y t₃ := hY_anti ⟨le_rfl, ht₃T⟩ ⟨hs_mem.1.le, hs_mem.2⟩ hs_mem.1.le
  linarith

end

end Papers.arxiv_2306_13666
