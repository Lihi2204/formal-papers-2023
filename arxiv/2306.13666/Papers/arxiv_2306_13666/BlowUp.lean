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

public import Papers.arxiv_2306_13666.LocalExistence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Time Blow-Up and Quenching for the Non-Delayed Predator–Prey Model

This file formalizes Section 2 of Srivastava, Antwi-Fordjour, and Parshad (`arXiv:2306.13666v1`),
analyzing the non-delayed (`τ = 0`) generalist predator–prey system `\eqref{model}` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on the local well-posedness and
blow-up alternative (`Proposition 2`) in `Papers.arxiv_2306_13666.LocalExistence`.

## Main declarations

- `proposition1_dichotomy`: full global existence vs. finite-time blow-up dichotomy
  (`Proposition 2`, `prop.exis.blow.2.2`) for arbitrary positive parameters and initial data.
- `predator_lower_bound_of_blowup`, `prey_tendsto_zero_of_predator_blowup`:
  asymptotic blow-up profile `1 / (D (T - t)) ≤ Y t` and `X t → 0` as `t ↗ T`.
- `no_predator_blowup_of_lt_ratio`, `exists_global_positive_solution_of_lt_ratio`,
  `remark1_satisfies_patra_cond`, `remark1_no_blowup_counterexample`,
  `remark1_global_positive_solution`:
  absence of finite-time blow-up and global positive existence in the subcritical regime
  `D < E / A`, refuting the numerical blow-up claim in `Remark 1` while verifying Patra et al.'s
  condition `\eqref{res}`.
- `predator_inv_bounds_of_gt_ratio`, `blowup_time_bounds_of_maximal`,
  `exists_maximal_positive_solution_of_gt_ratio`, `predator_finite_time_blowup`,
  `positive_quadrant_not_globally_invariant`, `predator_finite_time_blowup_witness`:
  unconditional finite-time predator blow-up in the supercritical regime `E / A < D` (`Theorem 3`),
  sharp blow-up time bounds `1 / (D Y₀) < T* ≤ 1 / ((D - E / A) Y₀)` (`Remark 3`), and
  non-invariance of the positive quadrant (`Corollary 1`).
- `blowup_at_of_quenches_at`, `quenching_time_le_blowup_time`,
  `simultaneous_blowup_and_quenching`, `simultaneous_blowup_and_quenching_witness`,
  `tendsto_deriv_prey_zero_of_gt_crit`, `no_quenching_counterexample`:
  quenching-time comparison (`Lemma 3`), simultaneous predator blow-up and prey quenching when
  `M < C (D - E / A)` (`Lemma 2` and `Theorem 4`), and non-quenching when `M > C (D - E / A)`.

## Source correspondence

- `sn-article.tex`, Section 2: `Proposition 2` (`prop.exis.blow.2.2`, lines 152–167),
  `Theorem 3` (`thm:thm2`, lines 209–226), `Corollary 1` (`cor:bdd_patra11`, lines 276–279),
  `Remark 1` (lines 282–289), `Remark 3` (lines 299–306), `Lemma 2` (`lem:quench11`, lines
  341–364), `Lemma 3` (`lem:quench12`, lines 368–384), and `Theorem 4` (`conj:quench1`, lines
  330–337).
-/

@[expose] public section

namespace Papers.arxiv_2306_13666

open Filter Topology Set Metric

noncomputable section

/-! ### Proposition 2: Global existence vs. finite-time blow-up dichotomy -/

private lemma glued_positive_solution {R K M C D E A p X₀ Y₀ : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hX₀ : 0 < X₀) (hY₀ : 0 < Y₀) :
    ∃ (Xmax Ymax : ℝ → ℝ), Xmax 0 = X₀ ∧ Ymax 0 = Y₀ ∧
      (BddAbove {T : ℝ | 0 < T ∧ ∃ X Y : ℝ → ℝ,
          X 0 = X₀ ∧ Y 0 = Y₀ ∧ IsPositiveSolution R K M C D E A p T X Y} →
        0 < sSup {T : ℝ | 0 < T ∧ ∃ X Y : ℝ → ℝ,
          X 0 = X₀ ∧ Y 0 = Y₀ ∧ IsPositiveSolution R K M C D E A p T X Y} ∧
        IsMaximalPositiveSolution R K M C D E A p
          (sSup {T : ℝ | 0 < T ∧ ∃ X Y : ℝ → ℝ,
            X 0 = X₀ ∧ Y 0 = Y₀ ∧ IsPositiveSolution R K M C D E A p T X Y}) Xmax Ymax) ∧
      (¬ BddAbove {T : ℝ | 0 < T ∧ ∃ X Y : ℝ → ℝ,
          X 0 = X₀ ∧ Y 0 = Y₀ ∧ IsPositiveSolution R K M C D E A p T X Y} →
        ∀ T : ℝ, 0 < T → IsPositiveSolution R K M C D E A p T Xmax Ymax) := by
  classical
  let S : Set ℝ := {T : ℝ | 0 < T ∧ ∃ X Y : ℝ → ℝ,
    X 0 = X₀ ∧ Y 0 = Y₀ ∧ IsPositiveSolution R K M C D E A p T X Y}
  have hS_ne : S.Nonempty := by
    obtain ⟨T, X, Y, hT, hX0, hY0, hsol⟩ :=
      exists_local_positive_solution (R := R) (K := K) (M := M) (D := D) (E := E) (p := p)
        hC hA hX₀ hY₀
    exact ⟨T, hT, X, Y, hX0, hY0, hsol⟩
  obtain ⟨T₀, hT₀⟩ := hS_ne
  let solX : ∀ T ∈ S, ℝ → ℝ := fun _ hT ↦ Classical.choose hT.2
  let solY : ∀ T ∈ S, ℝ → ℝ := fun _ hT ↦ Classical.choose (Classical.choose_spec hT.2)
  have hsol_spec : ∀ (T : ℝ) (hT : T ∈ S),
      solX T hT 0 = X₀ ∧ solY T hT 0 = Y₀ ∧
      IsPositiveSolution R K M C D E A p T (solX T hT) (solY T hT) :=
    fun _ hT ↦ Classical.choose_spec (Classical.choose_spec hT.2)
  let Xmax : ℝ → ℝ := fun t ↦ if t < 0 then solX T₀ hT₀ t
    else if h : ∃ T ∈ S, t < T then solX (Classical.choose h) (Classical.choose_spec h).1 t else X₀
  let Ymax : ℝ → ℝ := fun t ↦ if t < 0 then solY T₀ hT₀ t
    else if h : ∃ T ∈ S, t < T then solY (Classical.choose h) (Classical.choose_spec h).1 t else Y₀
  have hagree : ∀ (T : ℝ) (hT : T ∈ S) (s : ℝ), s ∈ Ico 0 T →
      Xmax s = solX T hT s ∧ Ymax s = solY T hT s := by
    intro T hT s hs
    have hnot : ¬ s < 0 := not_lt.mpr hs.1
    have hex : ∃ T' ∈ S, s < T' := ⟨T, hT, hs.2⟩
    simp only [Xmax, Ymax, hnot, ↓reduceIte, hex, ↓reduceDIte]
    set T' := Classical.choose hex
    have hT' : T' ∈ S := (Classical.choose_spec hex).1
    have hsol1 : IsPositiveSolution R K M C D E A p (min T' T) (solX T' hT') (solY T' hT') :=
      ⟨fun u hu ↦ (hsol_spec T' hT').2.2.1 u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩,
       fun u hu ↦ (hsol_spec T' hT').2.2.2 u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩⟩
    have hsol2 : IsPositiveSolution R K M C D E A p (min T' T) (solX T hT) (solY T hT) :=
      ⟨fun u hu ↦ (hsol_spec T hT).2.2.1 u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩,
       fun u hu ↦ (hsol_spec T hT).2.2.2 u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩⟩
    exact positive_solution_unique hC hA hsol1 hsol2
      ((hsol_spec T' hT').1.trans (hsol_spec T hT).1.symm)
      ((hsol_spec T' hT').2.1.trans (hsol_spec T hT).2.1.symm)
      ⟨hs.1, lt_min (Classical.choose_spec hex).2 hs.2⟩
  have hXmax0 : Xmax 0 = X₀ := by rw [(hagree T₀ hT₀ 0 ⟨le_rfl, hT₀.1⟩).1, (hsol_spec T₀ hT₀).1]
  have hYmax0 : Ymax 0 = Y₀ := by rw [(hagree T₀ hT₀ 0 ⟨le_rfl, hT₀.1⟩).2, (hsol_spec T₀ hT₀).2.1]
  have hsol_on : ∀ T_lim : ℝ, (∀ t ∈ Ico 0 T_lim, ∃ T ∈ S, t < T) →
      IsPositiveSolution R K M C D E A p T_lim Xmax Ymax := by
    intro T_lim hcov
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [(hagree T₀ hT₀ 0 ⟨le_rfl, hT₀.1⟩).1, (hagree T₀ hT₀ 0 ⟨le_rfl, hT₀.1⟩).2]
        exact ⟨((hsol_spec T₀ hT₀).2.2.1 0 ⟨le_rfl, hT₀.1⟩).1.congr_of_eventuallyEq
            (eventuallyEq_of_mem (Iio_mem_nhds hT₀.1) fun s hs ↦ by
              by_cases hs0 : s < 0
              · simp [Xmax, hs0]
              · exact (hagree T₀ hT₀ s ⟨not_lt.mp hs0, hs⟩).1),
          ((hsol_spec T₀ hT₀).2.2.1 0 ⟨le_rfl, hT₀.1⟩).2.congr_of_eventuallyEq
            (eventuallyEq_of_mem (Iio_mem_nhds hT₀.1) fun s hs ↦ by
              by_cases hs0 : s < 0
              · simp [Ymax, hs0]
              · exact (hagree T₀ hT₀ s ⟨not_lt.mp hs0, hs⟩).2)⟩
      · obtain ⟨T, hT, ht_lt⟩ := hcov t ht
        rw [(hagree T hT t ⟨ht.1, ht_lt⟩).1, (hagree T hT t ⟨ht.1, ht_lt⟩).2]
        exact ⟨((hsol_spec T hT).2.2.1 t ⟨ht.1, ht_lt⟩).1.congr_of_eventuallyEq
            (eventuallyEq_of_mem (Ioo_mem_nhds ht_pos ht_lt) fun s hs ↦
              (hagree T hT s ⟨hs.1.le, hs.2⟩).1),
          ((hsol_spec T hT).2.2.1 t ⟨ht.1, ht_lt⟩).2.congr_of_eventuallyEq
            (eventuallyEq_of_mem (Ioo_mem_nhds ht_pos ht_lt) fun s hs ↦
              (hagree T hT s ⟨hs.1.le, hs.2⟩).2)⟩
    · obtain ⟨T, hT, ht_lt⟩ := hcov t ht
      rw [(hagree T hT t ⟨ht.1, ht_lt⟩).1, (hagree T hT t ⟨ht.1, ht_lt⟩).2]
      exact (hsol_spec T hT).2.2.2 t ⟨ht.1, ht_lt⟩
  refine ⟨Xmax, Ymax, hXmax0, hYmax0, fun hS_bdd ↦ ?_, fun hS_unbdd T _ ↦ ?_⟩
  · have hTmax_pos : 0 < sSup S := lt_of_lt_of_le hT₀.1 (le_csSup hS_bdd hT₀)
    refine ⟨hTmax_pos, hTmax_pos, hsol_on (sSup S)
      (fun t ht ↦ exists_lt_of_lt_csSup ⟨T₀, hT₀⟩ ht.2), ?_⟩
    intro T' X' Y' hT_gt hsol' hX'0 hY'0
    exact not_lt_of_ge (le_csSup hS_bdd ⟨lt_trans hTmax_pos hT_gt, X', Y',
      hX'0.trans hXmax0, hY'0.trans hYmax0, hsol'⟩) hT_gt
  · refine hsol_on T fun t _ ↦ ?_
    obtain ⟨T', hT', ht'⟩ := not_bddAbove_iff.mp hS_unbdd t
    exact ⟨T', hT', ht'⟩

/-- Full dichotomy (`Proposition 2`, `prop.exis.blow.2.2`, `sn-article.tex`, lines 152–167):
for any positive parameters and positive initial data `(X₀, Y₀)`, either there exists a global
positive solution on `[0, ∞)`, or there exists a finite maximal existence time `T > 0` at which
the predator blows up and `|X t| + |Y t| → +∞` as `t ↗ T`. -/
theorem proposition1_dichotomy {R K M C D E A p X₀ Y₀ : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A) (hX₀ : 0 < X₀) (hY₀ : 0 < Y₀) :
    (∃ (X Y : ℝ → ℝ), X 0 = X₀ ∧ Y 0 = Y₀ ∧
        ∀ T : ℝ, 0 < T → IsPositiveSolution R K M C D E A p T X Y) ∨
    (∃ (T : ℝ) (X Y : ℝ → ℝ), 0 < T ∧ X 0 = X₀ ∧ Y 0 = Y₀ ∧
        IsMaximalPositiveSolution R K M C D E A p T X Y ∧
        BlowsUpAt Y T ∧
        Tendsto (fun t ↦ |X t| + |Y t|) (𝓝[<] T) atTop) := by
  obtain ⟨Xmax, Ymax, hX0, hY0, hbdd_case, hunbdd_case⟩ :=
    glued_positive_solution (R := R) (K := K) (M := M) (D := D) (E := E) (p := p) hC hA hX₀ hY₀
  by_cases hbdd : BddAbove {T : ℝ | 0 < T ∧ ∃ X Y : ℝ → ℝ,
      X 0 = X₀ ∧ Y 0 = Y₀ ∧ IsPositiveSolution R K M C D E A p T X Y}
  · obtain ⟨hTpos, hmax⟩ := hbdd_case hbdd
    obtain ⟨hblow, hnorm⟩ := blowup_alternative hR hK hM hC hD hE hA hmax
    exact Or.inr ⟨_, Xmax, Ymax, hTpos, hX0, hY0, hmax, hblow, hnorm⟩
  · exact Or.inl ⟨Xmax, Ymax, hX0, hY0, hunbdd_case hbdd⟩

/-! ### Asymptotic blow-up bounds, subcritical non-blow-up, and Remark 1 -/

private lemma predator_lower_bound_of_upper_rate {R K M C D E A p T t₀ U : ℝ} {X Y : ℝ → ℝ}
    (hA : 0 < A) (hU : 0 < U)
    (hsol : IsPositiveSolution R K M C D E A p T X Y) (hblow : BlowsUpAt Y T)
    (ht₀ : t₀ ∈ Ico 0 T) (hrate : ∀ u ∈ Ico t₀ T, D - E / (X u + A) ≤ U)
    {s : ℝ} (hs : s ∈ Ico t₀ T) :
    1 / (U * (T - s)) ≤ Y s := by
  have hs_ico : s ∈ Ico 0 T := ⟨le_trans ht₀.1 hs.1, hs.2⟩
  have h_le_all : ∀ b ∈ Ioo s T, 1 / Y s ≤ 1 / Y b + U * (b - s) := by
    intro b hb
    have hsub : Icc s b ⊆ Ico 0 T := fun u hu ↦ ⟨le_trans hs_ico.1 hu.1, lt_of_le_of_lt hu.2 hb.2⟩
    obtain ⟨hcont, hftc⟩ := inv_predator_integral_eq hA hb.1.le hsol hsub
    have hmono := intervalIntegral.integral_mono_on hb.1.le (intervalIntegrable_const (c := -U))
      (intervalIntegrable_of_continuousOn_Icc hb.1.le hcont) fun u hu ↦ ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hmono; linarith
    · rw [neg_predatorRhs_div_sq (ne_of_gt (hsol.2 u (hsub hu)).2)]
      linarith [hrate u ⟨le_trans hs.1 hu.1, lt_of_le_of_lt hu.2 hb.2⟩]
  have hinv_le : 1 / Y s ≤ U * (T - s) := by
    rw [← zero_add (U * (T - s))]
    refine ge_of_tendsto ((tendsto_inv_predator_nhdsLT_zero hsol hblow).add
      (tendsto_const_nhds.mul
        ((tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds))) ?_
    filter_upwards [Ioo_mem_nhdsLT hs.2] with b hb
    exact h_le_all b hb
  exact (one_div_le (hsol.2 s hs_ico).2 (mul_pos hU (sub_pos.mpr hs.2))).mp hinv_le

/-- Asymptotic predator lower bound near blow-up: if `BlowsUpAt Y T` on a positive solution,
then `1 / (D * (T - t)) ≤ Y t` for all `t ∈ [0, T)`. -/
theorem predator_lower_bound_of_blowup {R K M C D E A p T : ℝ} {X Y : ℝ → ℝ}
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A)
    (hsol : IsPositiveSolution R K M C D E A p T X Y) (hblow : BlowsUpAt Y T)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    1 / (D * (T - t)) ≤ Y t :=
  predator_lower_bound_of_upper_rate hA hD hsol hblow ⟨le_rfl, hblow.1⟩
    (fun u hu ↦ by have := div_pos hE (predator_denom_pos hA (hsol.2 u hu).1); linarith) ht

private lemma predator_upper_bound_of_gt_ratio_blowup {R K M C D E A p T : ℝ} {X Y : ℝ → ℝ}
    (hE : 0 < E) (hA : 0 < A) (hratio : E / A < D)
    (hsol : IsPositiveSolution R K M C D E A p T X Y) (hblow : BlowsUpAt Y T)
    {s : ℝ} (hs : s ∈ Ico 0 T) :
    Y s ≤ 1 / ((D - E / A) * (T - s)) := by
  set δ := D - E / A
  have hδ : 0 < δ := sub_pos.mpr hratio
  have h_le_all : ∀ t ∈ Ioo s T, 1 / Y t - 1 / Y s ≤ -δ * (t - s) := by
    intro t ht
    have hsub : Icc s t ⊆ Ico 0 T := fun u hu ↦ ⟨le_trans hs.1 hu.1, lt_of_le_of_lt hu.2 ht.2⟩
    obtain ⟨hcont, hftc⟩ := inv_predator_integral_eq hA ht.1.le hsol hsub
    have hub := intervalIntegral.integral_mono_on ht.1.le
      (intervalIntegrable_of_continuousOn_Icc ht.1.le hcont)
      (intervalIntegrable_const (c := -δ)) fun u hu ↦ ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hub; linarith
    · rw [neg_predatorRhs_div_sq (ne_of_gt (hsol.2 u (hsub hu)).2), show δ = D - E / A from rfl]
      have hdiv_le : E / (X u + A) ≤ E / A :=
        div_le_div_of_nonneg_left hE.le hA (by linarith [(hsol.2 u (hsub hu)).1])
      linarith
  have hlim_ineq : 0 - 1 / Y s ≤ -δ * (T - s) := by
    refine le_of_tendsto_of_tendsto
      ((tendsto_inv_predator_nhdsLT_zero hsol hblow).sub tendsto_const_nhds)
      (tendsto_const_nhds.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds)) ?_
    filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
    exact h_le_all t ht
  exact (le_one_div (mul_pos hδ (sub_pos.mpr hs.2)) (hsol.2 s hs).2).mp (by linarith)

/-- Vanishing of the prey population at predator blow-up: whenever `BlowsUpAt Y T` on a positive
solution, `X t → 0` as `t ↗ T`. -/
theorem prey_tendsto_zero_of_predator_blowup {R K M C D E A p T : ℝ} {X Y : ℝ → ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A) (hp : 1 ≤ p)
    (hsol : IsPositiveSolution R K M C D E A p T X Y) (hblow : BlowsUpAt Y T) :
    Tendsto X (𝓝[<] T) (𝓝 0) := by
  set B := max (X 0) K
  have hB : 0 < B := lt_of_lt_of_le hK (le_max_right _ _)
  set α := M / ((B ^ p + C) * D)
  have hα : 0 < α := div_pos hM (mul_pos (prey_denom_pos hC hB) hD)
  have hrhs_bound : ∀ s ∈ Ico 0 T, α / (T - s) ≤ M * Y s / (X s ^ p + C) := fun s hs ↦
    alpha_div_le_predation hM hC hD (zero_le_one.trans hp) (hsol.2 s hs).1
      (prey_le_max_init_capacity hR hK hM hC hsol hs) (sub_pos.mpr hs.2)
      (predator_lower_bound_of_blowup hD hE hA hsol hblow hs)
  set C₀ := X 0 * Real.exp (R * (T - 0)) / (T - 0) ^ α
  have hlim_rhs : Tendsto (fun t ↦ C₀ * (T - t) ^ α) (𝓝[<] T) (𝓝 0) := by
    have hrpow_t : Tendsto (fun t ↦ (T - t) ^ α) (𝓝[<] T) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp
        (tendsto_sub_nhdsLT_zero T)
      rwa [Real.zero_rpow (ne_of_gt hα)] at hc
    simpa using hrpow_t.const_mul C₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (by filter_upwards [Ioo_mem_nhdsLT hblow.1] with t ht; exact (hsol.2 t ⟨ht.1.le, ht.2⟩).1.le) ?_
  filter_upwards [Ioo_mem_nhdsLT hblow.1] with t ht
  exact prey_rpow_upper_bound_of_blowup hR hK hC hsol ⟨le_rfl, hblow.1⟩ hrhs_bound ht

/-- Absence of finite-time blow-up in the subcritical regime `D < E / A`: no positive solution
of `\eqref{model}` can blow up in finite time when `D < E / A`. -/
theorem no_predator_blowup_of_lt_ratio {R K M C D E A p T : ℝ} {X Y : ℝ → ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A) (hp : 1 ≤ p)
    (hratio : D < E / A) (hsol : IsPositiveSolution R K M C D E A p T X Y) :
    ¬ BlowsUpAt Y T := by
  intro hblow
  have hX0 := prey_tendsto_zero_of_predator_blowup hR hK hM hC hD hE hA hp hsol hblow
  have hcont_g : ContinuousAt (fun x ↦ D - E / (x + A)) 0 :=
    continuousAt_const.sub (continuousAt_const.div (continuousAt_id.add continuousAt_const)
      (by linarith))
  have hev_neg : ∀ᶠ t in 𝓝[<] T, D - E / (X t + A) < 0 :=
    (hcont_g.tendsto.comp hX0).eventually (gt_mem_nhds (by simp [hratio]))
  obtain ⟨δ, hδ, hsub_neg⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_neg)
  set t₀ := max (T - δ / 2) 0
  have ht₀_lt : t₀ < T := max_lt (by linarith) hblow.1
  have hanti : AntitoneOn Y (Ico t₀ T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s ↦ predatorRhs D E A (X s) (Y s)) (convex_Ico t₀ T)
      ((continuousOn_predator_of_pos hsol).mono (Ico_subset_Ico_left (le_max_right _ 0)))
      (fun s hs ↦ (hsol.1 s ⟨le_trans (le_max_right _ 0) (interior_subset hs).1,
        (interior_subset hs).2⟩).2.hasDerivWithinAt) (fun s hs ↦ ?_)
    have hs' : s ∈ Ico t₀ T := interior_subset hs
    have hs_dist : dist s T < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs'.2)]
      linarith [le_trans (le_max_left (T - δ / 2) 0) hs'.1]
    rw [predatorRhs_def]
    exact mul_nonpos_of_nonpos_of_nonneg (hsub_neg hs_dist hs'.2).le (sq_nonneg _)
  have hbdd_ev : ∀ᶠ t in 𝓝[<] T, |Y t| ≤ Y t₀ := by
    filter_upwards [Ioo_mem_nhdsLT ht₀_lt] with t ht
    rw [abs_of_pos (hsol.2 t ⟨le_trans (le_max_right _ 0) ht.1.le, ht.2⟩).2]
    exact hanti ⟨le_rfl, ht₀_lt⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
  obtain ⟨t, ht_le, ht_gt⟩ := (hbdd_ev.and (Filter.tendsto_atTop.mp hblow.2 (Y t₀ + 1))).exists
  linarith

/-- Counterexample to the finite-time blow-up claim in `Remark 1` (`sn-article.tex`, lines
282–289): for the exact parameters `R = 1, K = 1, M = 1.2, p = 2, D = 0.5, E = 0.2, A = 0.2,
C = 0.3`, we have `D = 0.5 < 1 = E / A`, so no positive solution can blow up in finite time. -/
theorem remark1_no_blowup_counterexample {T : ℝ} {X Y : ℝ → ℝ}
    (hsol : IsPositiveSolution 1 1 (6 / 5) (3 / 10) (1 / 2) (1 / 5) (1 / 5) 2 T X Y) :
    ¬ BlowsUpAt Y T :=
  no_predator_blowup_of_lt_ratio (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsol

/-- Global existence and absence of finite-time blow-up in the subcritical regime `D < E / A`:
for any positive parameters with `1 ≤ p` and `D < E / A` and any positive initial state `(X₀, Y₀)`,
there exists a global positive solution `(X, Y)` on `[0, ∞)` that never blows up in finite time. -/
theorem exists_global_positive_solution_of_lt_ratio {R K M C D E A p X₀ Y₀ : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A) (hp : 1 ≤ p)
    (hratio : D < E / A) (hX₀ : 0 < X₀) (hY₀ : 0 < Y₀) :
    ∃ (X Y : ℝ → ℝ), X 0 = X₀ ∧ Y 0 = Y₀ ∧
      (∀ T : ℝ, 0 < T → IsPositiveSolution R K M C D E A p T X Y) ∧
      (∀ T : ℝ, 0 < T → ¬ BlowsUpAt Y T) := by
  rcases proposition1_dichotomy (p := p) hR hK hM hC hD hE hA hX₀ hY₀ with
    ⟨X, Y, hX0, hY0, hglob⟩ | ⟨_, _, _, _, _, _, hmax, hblow, _⟩
  · exact ⟨X, Y, hX0, hY0, hglob,
      fun T hT ↦ no_predator_blowup_of_lt_ratio hR hK hM hC hD hE hA hp hratio (hglob T hT)⟩
  · exact False.elim
      (no_predator_blowup_of_lt_ratio hR hK hM hC hD hE hA hp hratio hmax.2.1 hblow)

/-- Verification of Patra et al.'s boundedness condition `\eqref{res}` for the parameter values of
`Remark 1` (`sn-article.tex`, lines 282–289): `R = 1, K = 1, M = 6 / 5, C = 3 / 10, D = 1 / 2,
E = 1 / 5, A = 1 / 5, p = 2`. -/
theorem remark1_satisfies_patra_cond :
    SatisfiesPatraBoundednessCond 1 1 (6 / 5) (3 / 10) (1 / 2) (1 / 5) (1 / 5) 2 := by
  rw [SatisfiesPatraBoundednessCond_def]
  simp only [interiorPredatorEq_def, interiorPreyEq_def, Real.rpow_two]
  norm_num

/-- Unconditional global existence and non-blow-up witness for `Remark 1` (`sn-article.tex`, lines
282–289): for `R = 1, K = 1, M = 6 / 5, C = 3 / 10, D = 1 / 2, E = 1 / 5, A = 1 / 5, p = 2` and
initial state `(X₀, Y₀) = (78, 30)`, Patra et al.'s condition `\eqref{res}` holds and there exists
a global positive solution `(X, Y)` on `[0, ∞)` that never blows up in finite time. -/
theorem remark1_global_positive_solution :
    SatisfiesPatraBoundednessCond 1 1 (6 / 5) (3 / 10) (1 / 2) (1 / 5) (1 / 5) 2 ∧
    ∃ (X Y : ℝ → ℝ), X 0 = 78 ∧ Y 0 = 30 ∧
      (∀ T : ℝ, 0 < T →
        IsPositiveSolution 1 1 (6 / 5) (3 / 10) (1 / 2) (1 / 5) (1 / 5) 2 T X Y) ∧
      (∀ T : ℝ, 0 < T → ¬ BlowsUpAt Y T) :=
  ⟨remark1_satisfies_patra_cond,
    exists_global_positive_solution_of_lt_ratio (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

/-! ### Theorem 3, Remark 3, and Corollary 1: Supercritical blow-up and time bounds -/

/-- Comparison bounds on `1 / Y t` in the supercritical regime `E / A < D`: for any positive
solution on `[0, T)` (`0 < T`), `1 / Y 0 - D * t ≤ 1 / Y t ≤ 1 / Y 0 - (D - E / A) * t`, and in
particular `T ≤ 1 / ((D - E / A) * Y 0)`. -/
theorem predator_inv_bounds_of_gt_ratio {R K M C D E A p T : ℝ} {X Y : ℝ → ℝ}
    (hE : 0 < E) (hA : 0 < A) (hratio : E / A < D) (hT : 0 < T)
    (hsol : IsPositiveSolution R K M C D E A p T X Y) :
    (∀ t ∈ Ico 0 T, 1 / Y 0 - D * t ≤ 1 / Y t ∧ 1 / Y t ≤ 1 / Y 0 - (D - E / A) * t) ∧
    T ≤ 1 / ((D - E / A) * Y 0) := by
  have hδ : 0 < D - E / A := sub_pos.mpr hratio
  have hbounds : ∀ t ∈ Ico 0 T,
      1 / Y 0 - D * t ≤ 1 / Y t ∧ 1 / Y t ≤ 1 / Y 0 - (D - E / A) * t := fun t ht ↦ by
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    obtain ⟨hcont, hftc⟩ := inv_predator_integral_eq hA ht.1 hsol hsub
    have hlb := intervalIntegral.integral_mono_on ht.1 (intervalIntegrable_const (c := -D))
      (intervalIntegrable_of_continuousOn_Icc ht.1 hcont) fun s hs ↦ ?_
    · have hub := intervalIntegral.integral_mono_on ht.1
        (intervalIntegrable_of_continuousOn_Icc ht.1 hcont)
        (intervalIntegrable_const (c := -(D - E / A))) fun s hs ↦ ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hftc] at hlb hub
        exact ⟨by linarith, by linarith⟩
      · rw [neg_predatorRhs_div_sq (ne_of_gt (hsol.2 s (hsub hs)).2)]
        have hdiv_le : E / (X s + A) ≤ E / A :=
          div_le_div_of_nonneg_left hE.le hA (by linarith [(hsol.2 s (hsub hs)).1])
        linarith
    · rw [neg_predatorRhs_div_sq (ne_of_gt (hsol.2 s (hsub hs)).2)]
      have hdiv_pos : 0 < E / (X s + A) := div_pos hE (predator_denom_pos hA (hsol.2 s (hsub hs)).1)
      linarith
  refine ⟨hbounds, ?_⟩
  have hY0_pos := (hsol.2 0 ⟨le_rfl, hT⟩).2
  refine le_of_forall_lt fun t ht ↦ ?_
  by_cases ht0 : t ≤ 0
  · exact ht0.trans_lt (by positivity)
  · push Not at ht0
    have h1 := (hbounds t ⟨ht0.le, ht⟩).2
    have h2 : 0 < 1 / Y 0 - (D - E / A) * t :=
      lt_of_lt_of_le (one_div_pos.mpr (hsol.2 t ⟨ht0.le, ht⟩).2) h1
    have h3 : (D - E / A) * Y 0 * t < 1 := by
      have := mul_lt_mul_of_pos_right (show (D - E / A) * t < 1 / Y 0 by linarith) hY0_pos
      rw [one_div_mul_cancel (ne_of_gt hY0_pos)] at this; linarith
    exact (lt_div_iff₀' (mul_pos hδ hY0_pos)).mpr h3

/-- Sharp blow-up time bounds (`Remark 3`, lines 299–306): if `E / A < D` and `BlowsUpAt Y T`
on a positive solution, then `1 / (D * Y 0) < T ≤ 1 / ((D - E / A) * Y 0)`. -/
theorem blowup_time_bounds_of_maximal {R K M C D E A p T : ℝ} {X Y : ℝ → ℝ}
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A) (hratio : E / A < D)
    (hsol : IsPositiveSolution R K M C D E A p T X Y) (hblow : BlowsUpAt Y T) :
    1 / (D * Y 0) < T ∧ T ≤ 1 / ((D - E / A) * Y 0) := by
  refine ⟨?_, (predator_inv_bounds_of_gt_ratio hE hA hratio hblow.1 hsol).2⟩
  have hY0_pos := (hsol.2 0 ⟨le_rfl, hblow.1⟩).2
  set T₂ := T / 2
  have hT₂_pos : 0 < T₂ := half_pos hblow.1
  have hT₂_lt : T₂ < T := half_lt_self hblow.1
  have hf_cont : ContinuousOn (fun s ↦ E / (X s + A)) (Ico 0 T) := fun s hs ↦
    continuousWithinAt_const.div ((continuousOn_prey_of_pos hsol s hs).add continuousWithinAt_const)
      (ne_of_gt (predator_denom_pos hA (hsol.2 s hs).1))
  have hsub_half : Icc 0 T₂ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hT₂_lt⟩
  set η := ∫ s in (0 : ℝ)..T₂, E / (X s + A)
  have hη : 0 < η := intervalIntegral.integral_pos hT₂_pos (hf_cont.mono hsub_half)
    (fun s hs ↦ (div_pos hE (predator_denom_pos hA
      (hsol.2 s (hsub_half (Ioc_subset_Icc_self hs))).1)).le)
    ⟨0, left_mem_Icc.mpr hT₂_pos.le,
      div_pos hE (predator_denom_pos hA (hsol.2 0 ⟨le_rfl, hblow.1⟩).1)⟩
  have h_ge : ∀ t ∈ Ioo T₂ T, 1 / Y 0 + η ≤ 1 / Y t + D * t := by
    intro t ht
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hsub_tail : Icc T₂ t ⊆ Ico 0 T := fun s hs ↦
      ⟨le_trans hT₂_pos.le hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hderiv : ∀ s ∈ uIcc 0 t,
        HasDerivAt (fun u ↦ 1 / Y u + D * u) (E / (X s + A)) s := by
      intro s hs
      rw [uIcc_of_le (le_trans hT₂_pos.le ht.1.le)] at hs
      have hXpos := (hsol.2 s (hsub hs)).1
      have hYpos := (hsol.2 s (hsub hs)).2
      rw [show (fun u ↦ 1 / Y u + D * u) = Y⁻¹ + fun u ↦ D * u by ext u; simp [one_div]]
      convert ((hsol.1 s (hsub hs)).2.inv (ne_of_gt hYpos)).add
        (by simpa using (hasDerivAt_id s).const_mul D : HasDerivAt (fun u ↦ D * u) D s) using 1
      rw [predatorRhs_def]
      field_simp [ne_of_gt hYpos, ne_of_gt (predator_denom_pos hA hXpos)]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (intervalIntegrable_of_continuousOn_Icc (le_trans hT₂_pos.le ht.1.le) (hf_cont.mono hsub))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_continuousOn_Icc hT₂_pos.le (hf_cont.mono hsub_half))
      (intervalIntegrable_of_continuousOn_Icc ht.1.le (hf_cont.mono hsub_tail))
    have htail : 0 ≤ ∫ s in T₂..t, E / (X s + A) := intervalIntegral.integral_nonneg ht.1.le
      fun s hs ↦ div_nonneg hE.le (predator_denom_pos hA (hsol.2 s (hsub_tail hs)).1).le
    linarith
  have hle_lim : 1 / Y 0 + η ≤ D * T := by
    rw [← zero_add (D * T)]
    refine ge_of_tendsto ((tendsto_inv_predator_nhdsLT_zero hsol hblow).add
      (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds))) ?_
    filter_upwards [Ioo_mem_nhdsLT hT₂_lt] with t ht
    exact h_ge t ht
  have h1 : 1 < D * Y 0 * T := by
    have := mul_lt_mul_of_pos_right (show 1 / Y 0 < D * T by linarith) hY0_pos
    rw [one_div_mul_cancel (ne_of_gt hY0_pos)] at this; linarith
  exact (div_lt_iff₀' (mul_pos hD hY0_pos)).mpr h1

/-- Existence of a maximal positive solution in the supercritical regime `E / A < D` for any
positive initial state `(X₀, Y₀)`. -/
theorem exists_maximal_positive_solution_of_gt_ratio {R K M C D E A p X₀ Y₀ : ℝ}
    (hC : 0 < C) (hE : 0 < E) (hA : 0 < A)
    (hratio : E / A < D) (hX₀ : 0 < X₀) (hY₀ : 0 < Y₀) :
    ∃ (T : ℝ) (X Y : ℝ → ℝ),
      0 < T ∧ X 0 = X₀ ∧ Y 0 = Y₀ ∧
      IsMaximalPositiveSolution R K M C D E A p T X Y := by
  obtain ⟨Xmax, Ymax, hX0, hY0, hbdd_case, _⟩ :=
    glued_positive_solution (R := R) (K := K) (M := M) (D := D) (E := E) (p := p) hC hA hX₀ hY₀
  have hS_bdd : BddAbove {T : ℝ | 0 < T ∧ ∃ X Y : ℝ → ℝ,
      X 0 = X₀ ∧ Y 0 = Y₀ ∧ IsPositiveSolution R K M C D E A p T X Y} := by
    refine ⟨1 / ((D - E / A) * Y₀), fun T hT ↦ ?_⟩
    obtain ⟨X, Y, _, hY0', hsol⟩ := hT.2
    rw [← hY0']
    exact (predator_inv_bounds_of_gt_ratio hE hA hratio hT.1 hsol).2
  obtain ⟨hTpos, hmax⟩ := hbdd_case hS_bdd
  exact ⟨_, Xmax, Ymax, hTpos, hX0, hY0, hmax⟩

/-- Finite-time predator blow-up (`Theorem 3`, `thm:thm2`, and `Remark 3`): whenever `E / A < D`,
for any positive initial data `(X₀, Y₀)`, there exists a maximal positive solution `(X, Y)` on
`[0, T)` starting at `(X₀, Y₀)` such that `Y` blows up at `T` (`BlowsUpAt Y T`) and
`1 / (D * Y₀) < T ≤ 1 / ((D - E / A) * Y₀)`. -/
theorem predator_finite_time_blowup {R K M C D E A p X₀ Y₀ : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A)
    (hratio : E / A < D) (hX₀ : 0 < X₀) (hY₀ : 0 < Y₀) :
    ∃ (T : ℝ) (X Y : ℝ → ℝ),
      0 < T ∧ X 0 = X₀ ∧ Y 0 = Y₀ ∧
      IsMaximalPositiveSolution R K M C D E A p T X Y ∧
      BlowsUpAt Y T ∧
      1 / (D * Y₀) < T ∧ T ≤ 1 / ((D - E / A) * Y₀) := by
  obtain ⟨T, X, Y, hT, hX0, hY0, hmax⟩ :=
    exists_maximal_positive_solution_of_gt_ratio (R := R) (K := K) (M := M) (p := p)
      hC hE hA hratio hX₀ hY₀
  have hblow := (blowup_alternative hR hK hM hC hD hE hA hmax).1
  have hbounds := blowup_time_bounds_of_maximal hD hE hA hratio hmax.2.1 hblow
  rw [hY0] at hbounds
  exact ⟨T, X, Y, hT, hX0, hY0, hmax, hblow, hbounds.1, hbounds.2⟩

/-- Non-invariance of the positive quadrant (`Corollary 1`, `cor:bdd_patra11`, lines 276–279):
when `E / A < D`, no positive solution starting in `(0, ∞)²` can exist globally on `[0, ∞)`. -/
theorem positive_quadrant_not_globally_invariant {R K M C D E A p : ℝ} {X Y : ℝ → ℝ}
    (hE : 0 < E) (hA : 0 < A) (hratio : E / A < D) (hY₀ : 0 < Y 0) :
    ¬ ∀ T : ℝ, 0 < T → IsPositiveSolution R K M C D E A p T X Y := by
  intro hglob
  have hδ : 0 < D - E / A := sub_pos.mpr hratio
  have hT₀ : 0 < 1 / ((D - E / A) * Y 0) + 1 := by positivity
  have hle := (predator_inv_bounds_of_gt_ratio hE hA hratio hT₀ (hglob _ hT₀)).2
  linarith

/-- Unconditional concrete witness for `Theorem 3`, `Remark 3`, and `Corollary 1`: for
`R = K = M = C = E = A = 1, D = 2, p = 2` and initial state `(X₀, Y₀) = (1, 1)`, there exists a
maximal positive solution on `[0, T)` with `1 / 2 < T ≤ 1` that blows up in `Y` at `T` and cannot
be extended globally on `[0, ∞)`. -/
theorem predator_finite_time_blowup_witness :
    ∃ (T : ℝ) (X Y : ℝ → ℝ),
      0 < T ∧ X 0 = 1 ∧ Y 0 = 1 ∧
      IsMaximalPositiveSolution 1 1 1 1 2 1 1 2 T X Y ∧
      BlowsUpAt Y T ∧ 1 / 2 < T ∧ T ≤ 1 ∧
      ¬ ∀ T' : ℝ, 0 < T' → IsPositiveSolution 1 1 1 1 2 1 1 2 T' X Y := by
  obtain ⟨T, X, Y, hT, hX0, hY0, hmax, hblow, hlb, hub⟩ := predator_finite_time_blowup
    (R := 1) (K := 1) (M := 1) (C := 1) (D := 2) (E := 1) (A := 1) (p := 2) (X₀ := 1) (Y₀ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hlb hub
  exact ⟨T, X, Y, hT, hX0, hY0, hmax, hblow, hlb, hub,
    positive_quadrant_not_globally_invariant (by norm_num) (by norm_num) (by norm_num)
      (by linarith)⟩

/-! ### Lemma 2, Lemma 3, Theorem 4, and supercritical non-quenching counterexample -/

/-- Any positive solution on `[0, T)` that quenches in `X` at `T` (`QuenchesAt X T`) must also
blow up in `Y` at `T` (`BlowsUpAt Y T`). -/
theorem blowup_at_of_quenches_at {R K M C D E A p T : ℝ} {X Y : ℝ → ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hsol : IsPositiveSolution R K M C D E A p T X Y) (hquench : QuenchesAt X T) :
    BlowsUpAt Y T := by
  refine ⟨hquench.1, Filter.tendsto_atTop.mpr fun M₀ ↦ ?_⟩
  set B := max (X 0) K
  have hB : 0 < B := lt_of_lt_of_le hK (le_max_right _ _)
  set B₁ := R * B * (1 + B / K)
  set B₂ := M * B / C
  have hB₂ : 0 < B₂ := by positivity
  filter_upwards [Ioo_mem_nhdsLT hquench.1,
    Filter.tendsto_atTop.mp hquench.2 (B₁ + B₂ * max M₀ 0)] with t ht hq
  have ht_ico : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  have hle : |deriv X t| ≤ B₁ + B₂ * |Y t| := by
    rw [(hsol.1 t ht_ico).1.deriv, abs_of_pos (hsol.2 t ht_ico).2]
    exact abs_preyRhs_le (p := p) hR hK hM hC (hsol.2 t ht_ico).1
      (prey_le_max_init_capacity hR hK hM hC hsol ht_ico) (hsol.2 t ht_ico).2
  exact (le_max_left M₀ 0).trans (le_of_mul_le_mul_left (by linarith) hB₂)

/-- Quenching-time comparison (`Lemma 3`, `lem:quench12`, lines 368–384): if `(X, Y)` is a
positive solution on `[0, T)` and `X` quenches at `T' ≤ T` (`QuenchesAt X T'`), then `T' = T`. -/
theorem quenching_time_le_blowup_time {R K M C D E A p T T' : ℝ} {X Y : ℝ → ℝ}
    (hC : 0 < C) (hsol : IsPositiveSolution R K M C D E A p T X Y)
    (hT'_le : T' ≤ T) (hquench : QuenchesAt X T') :
    T' = T := by
  by_contra hne
  have hT'_lt : T' < T := lt_of_le_of_ne hT'_le hne
  have hcont_deriv : ContinuousAt (fun t ↦ preyRhs R K M C p (X t) (Y t)) T' := by
    have hXpos := (hsol.2 T' ⟨hquench.1.le, hT'_lt⟩).1
    have hdX := (hsol.1 T' ⟨hquench.1.le, hT'_lt⟩).1.continuousAt
    have hdY := (hsol.1 T' ⟨hquench.1.le, hT'_lt⟩).2.continuousAt
    simp only [preyRhs_def]
    exact ((continuousAt_const.mul hdX).mul (continuousAt_const.sub (hdX.div_const K))).sub
      (((continuousAt_const.mul hdX).mul hdY).div
        ((hdX.rpow_const (Or.inl (ne_of_gt hXpos))).add continuousAt_const)
        (ne_of_gt (prey_denom_pos hC hXpos)))
  have hbdd_ev : ∀ᶠ t in 𝓝[<] T', |deriv X t| ≤ |preyRhs R K M C p (X T') (Y T')| + 1 := by
    filter_upwards [Ioo_mem_nhdsLT hquench.1,
      (hcont_deriv.abs.tendsto.eventually (gt_mem_nhds (lt_add_one _))).filter_mono
        nhdsWithin_le_nhds] with t ht hlt
    rw [(hsol.1 t ⟨ht.1.le, lt_trans ht.2 hT'_lt⟩).1.deriv]; exact hlt.le
  obtain ⟨t, ht_le, ht_gt⟩ := (hbdd_ev.and
    (Filter.tendsto_atTop.mp hquench.2 (|preyRhs R K M C p (X T') (Y T')| + 2))).exists
  linarith

/-- Simultaneous predator blow-up and prey quenching (`Lemma 2`, `lem:quench11`, and
`Theorem 4`, `conj:quench1`, lines 330–364): in the supercritical regime `E / A < D` with
`M < C * (D - E / A)`, every maximal positive solution `(X, Y)` on `[0, T)` blows up in `Y` at `T`
and quenches in `X` at the exact same finite time `T`. -/
theorem simultaneous_blowup_and_quenching {R K M C D E A p T : ℝ} {X Y : ℝ → ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A) (hp : 1 ≤ p)
    (hratio : E / A < D) (hcrit : M < C * (D - E / A))
    (hmax : IsMaximalPositiveSolution R K M C D E A p T X Y) :
    BlowsUpAt Y T ∧ QuenchesAt X T := by
  have hblow := (blowup_alternative hR hK hM hC hD hE hA hmax).1
  refine ⟨hblow, hmax.1, ?_⟩
  set δ := D - E / A
  have hδ : 0 < δ := sub_pos.mpr hratio
  set γ := M / (C * δ)
  have hγ_pos : 0 < γ := div_pos hM (mul_pos hC hδ)
  have hγ_lt : γ < 1 := (div_lt_one (mul_pos hC hδ)).mpr hcrit
  set B := max (X 0) K
  have hB : 0 < B := lt_of_lt_of_le hK (le_max_right _ _)
  set c₀ := R * (1 - B / K)
  have hX_lb : ∀ t ∈ Ioo 0 T, X 0 * Real.exp (-|c₀| * T) / T ^ γ * (T - t) ^ γ ≤ X t := by
    intro t ht
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    obtain ⟨hcont_log, hftc1⟩ := prey_log_integral_eq hC hmax.2.1 ⟨le_rfl, hblow.1⟩ ht
    obtain ⟨hcont_anti, hftc2⟩ := anti_log_integral_eq (c := c₀) (α := γ) ht
    have hmono := intervalIntegral.integral_mono_on ht.1.le
      (intervalIntegrable_of_continuousOn_Icc ht.1.le hcont_anti)
      (intervalIntegrable_of_continuousOn_Icc ht.1.le hcont_log) fun s hs ↦ ?_
    · rw [hftc1, hftc2] at hmono
      simp only [mul_zero, sub_zero, zero_add] at hmono
      have hc₀t : -|c₀| * T ≤ c₀ * t :=
        (mul_le_mul_of_nonpos_left ht.2.le (neg_nonpos.mpr (abs_nonneg c₀))).trans
          (mul_le_mul_of_nonneg_right (neg_abs_le c₀) ht.1.le)
      have hexp_ge := Real.exp_le_exp.mpr (show Real.log (X 0) + -|c₀| * T -
        γ * Real.log T + γ * Real.log (T - t) ≤ Real.log (X t) by linarith)
      rwa [Real.exp_log (hmax.2.1.2 t ⟨ht.1.le, ht.2⟩).1,
        exp_log_rpow_formula (hmax.2.1.2 0 ⟨le_rfl, hblow.1⟩).1 hblow.1 (sub_pos.mpr ht.2)]
        at hexp_ge
    · have hXpos := (hmax.2.1.2 s (hsub hs)).1
      have hden_ge : C ≤ X s ^ p + C := le_add_of_nonneg_left (Real.rpow_nonneg hXpos.le p)
      have hTs_pos : 0 < T - s := sub_pos.mpr (lt_of_le_of_lt hs.2 ht.2)
      rw [preyRhs_div_self (ne_of_gt hXpos)]
      have h1 : c₀ ≤ R * (1 - X s / K) := by
        have : X s / K ≤ B / K := div_le_div_of_nonneg_right
          (prey_le_max_init_capacity hR hK hM hC hmax.2.1 (hsub hs)) hK.le
        dsimp [c₀]; nlinarith
      have h2 : M * Y s / (X s ^ p + C) ≤ γ / (T - s) := by
        calc M * Y s / (X s ^ p + C)
          _ = (M / (X s ^ p + C)) * Y s := by ring
          _ ≤ (M / C) * (1 / (δ * (T - s))) :=
            mul_le_mul (div_le_div_of_nonneg_left hM.le hC hden_ge)
              (predator_upper_bound_of_gt_ratio_blowup hE hA hratio hmax.2.1 hblow (hsub hs))
              (hmax.2.1.2 s (hsub hs)).2.le (by positivity)
          _ = γ / (T - s) := by
            dsimp [γ]; field_simp [ne_of_gt hC, ne_of_gt hδ, ne_of_gt hTs_pos]
      linarith
  set c₁ := X 0 * Real.exp (-|c₀| * T) / T ^ γ
  have hc₁ : 0 < c₁ := div_pos (mul_pos (hmax.2.1.2 0 ⟨le_rfl, hblow.1⟩).1 (Real.exp_pos _))
    (Real.rpow_pos_of_pos hblow.1 γ)
  have hXY_atTop : Tendsto (fun t ↦ X t * Y t) (𝓝[<] T) atTop := by
    have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ_lt
    have hrpow_pos_t : Tendsto (fun t ↦ (T - t) ^ (1 - γ)) (𝓝[<] T) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc := (Real.continuousAt_rpow_const 0 (1 - γ) (Or.inr h1mγ.le)).tendsto.comp
          (tendsto_sub_nhdsLT_zero T)
        rwa [Real.zero_rpow (ne_of_gt h1mγ)] at hc
      · filter_upwards [Ioo_mem_nhdsLT hblow.1] with t ht
        exact Real.rpow_pos_of_pos (sub_pos.mpr ht.2) (1 - γ)
    have hinv_rpow : Tendsto (fun t ↦ (T - t) ^ (γ - 1)) (𝓝[<] T) atTop := by
      refine hrpow_pos_t.inv_tendsto_nhdsGT_zero.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hblow.1] with t ht
      simp only [Pi.inv_apply]
      rw [← Real.rpow_neg (sub_pos.mpr ht.2).le, show -(1 - γ) = γ - 1 by ring]
    refine tendsto_atTop_mono' (𝓝[<] T) ?_ (hinv_rpow.const_mul_atTop (div_pos hc₁ hD))
    filter_upwards [Ioo_mem_nhdsLT hblow.1] with t ht
    have hTt_pos : 0 < T - t := sub_pos.mpr ht.2
    have h_pow : (T - t) ^ γ * (T - t)⁻¹ = (T - t) ^ (γ - 1) := by
      rw [← div_eq_mul_inv, ← Real.rpow_sub_one hTt_pos.ne']
    calc (c₁ / D) * (T - t) ^ (γ - 1)
      _ = (c₁ * (T - t) ^ γ) * (1 / (D * (T - t))) := by
        rw [← h_pow]; field_simp [ne_of_gt hD, ne_of_gt hTt_pos]
      _ ≤ X t * Y t := mul_le_mul (hX_lb t ht)
        (predator_lower_bound_of_blowup hD hE hA hmax.2.1 hblow ⟨ht.1.le, ht.2⟩)
        (by positivity) (hmax.2.1.2 t ⟨ht.1.le, ht.2⟩).1.le
  have hderiv_lb : Tendsto (fun t ↦ (M / (B ^ p + C)) * (X t * Y t) + (-R * B)) (𝓝[<] T) atTop :=
    (hXY_atTop.const_mul_atTop (div_pos hM (prey_denom_pos (p := p) hC hB))).atTop_add
      tendsto_const_nhds
  refine tendsto_atTop_mono' (𝓝[<] T) ?_ hderiv_lb
  filter_upwards [Ioo_mem_nhdsLT hblow.1] with t ht
  have ht_ico : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  rw [(hmax.2.1.1 t ht_ico).1.deriv, preyRhs_def]
  have hXpos := (hmax.2.1.2 t ht_ico).1
  have hYpos := (hmax.2.1.2 t ht_ico).2
  have hden_le : X t ^ p + C ≤ B ^ p + C := add_le_add_left (Real.rpow_le_rpow hXpos.le
    (prey_le_max_init_capacity hR hK hM hC hmax.2.1 ht_ico) (zero_le_one.trans hp)) C
  have h1 : R * X t * (1 - X t / K) ≤ R * B := by
    nlinarith [div_nonneg hXpos.le hK.le, mul_nonneg hR.le hXpos.le,
      prey_le_max_init_capacity hR hK hM hC hmax.2.1 ht_ico]
  have h2 : (M / (B ^ p + C)) * (X t * Y t) ≤ M * X t * Y t / (X t ^ p + C) := by
    calc (M / (B ^ p + C)) * (X t * Y t)
      _ ≤ (M / (X t ^ p + C)) * (X t * Y t) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hM.le (prey_denom_pos (p := p) hC hXpos) hden_le)
        (mul_nonneg hXpos.le hYpos.le)
      _ = M * X t * Y t / (X t ^ p + C) := by ring
  exact (show (M / (B ^ p + C)) * (X t * Y t) + (-R * B) ≤
    -(R * X t * (1 - X t / K) - M * X t * Y t / (X t ^ p + C)) by linarith).trans (neg_le_abs _)

/-- Unconditional concrete witness for `Theorem 4` and `Lemma 2`: for
`R = K = M = C = E = A = 1, D = 3, p = 2` (so `M = 1 < 2 = C * (D - E / A)`) and initial state
`(X₀, Y₀) = (1, 1)`, there exists a maximal positive solution on `[0, T)` that simultaneously
blows up in `Y` and quenches in `X` at the same finite time `T`. -/
theorem simultaneous_blowup_and_quenching_witness :
    ∃ (T : ℝ) (X Y : ℝ → ℝ),
      0 < T ∧ X 0 = 1 ∧ Y 0 = 1 ∧
      IsMaximalPositiveSolution 1 1 1 1 3 1 1 2 T X Y ∧
      BlowsUpAt Y T ∧ QuenchesAt X T := by
  obtain ⟨T, X, Y, hT, hX0, hY0, hmax, _, _, _⟩ := predator_finite_time_blowup
    (R := 1) (K := 1) (M := 1) (C := 1) (D := 3) (E := 1) (A := 1) (p := 2) (X₀ := 1) (Y₀ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hblow, hquench⟩ := simultaneous_blowup_and_quenching (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hmax
  exact ⟨T, X, Y, hT, hX0, hY0, hmax, hblow, hquench⟩

/-- Absence of prey quenching in the supercritical regime `E / A < D` when `C * (D - E / A) < M`:
although `Y` blows up at `T`, `deriv X t → 0` as `t ↗ T`, so `¬ QuenchesAt X T`. -/
theorem tendsto_deriv_prey_zero_of_gt_crit {R K M C D E A p T : ℝ} {X Y : ℝ → ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A) (hp : 1 ≤ p)
    (hratio : E / A < D) (hcrit : C * (D - E / A) < M)
    (hsol : IsPositiveSolution R K M C D E A p T X Y)
    (hblow : BlowsUpAt Y T) :
    Tendsto (deriv X) (𝓝[<] T) (𝓝 0) ∧ ¬ QuenchesAt X T := by
  set δ := D - E / A
  have hδ : 0 < δ := sub_pos.mpr hratio
  set η := (M - C * δ) / (4 * C)
  have hη : 0 < η := div_pos (sub_pos.mpr hcrit) (by positivity)
  have hδη : 0 < δ + η := add_pos hδ hη
  have hC_δη : C * (δ + η) < M := by
    have h1 : C * (δ + η) = C * δ + (M - C * δ) / 4 := by
      dsimp [η]; field_simp [ne_of_gt hC]
    linarith
  have hgap : 0 < (M / (δ + η) - C) / 2 :=
    half_pos (sub_pos.mpr ((lt_div_iff₀ hδη).mpr hC_δη))
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  set ε := min 1 ((M / (δ + η) - C) / 2)
  have hε : 0 < ε := lt_min zero_lt_one hgap
  have hεp : ε ^ p ≤ (M / (δ + η) - C) / 2 := by
    calc ε ^ p
      _ ≤ ε ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε (min_le_left _ _) hp
      _ = ε := Real.rpow_one ε
      _ ≤ (M / (δ + η) - C) / 2 := min_le_right _ _
  set α := M / ((ε ^ p + C) * (δ + η))
  have hα_gt : 1 < α := by
    rw [one_lt_div (mul_pos (prey_denom_pos hC hε) hδη)]
    exact (lt_div_iff₀ hδη).mp (by linarith)
  have hX0 := prey_tendsto_zero_of_predator_blowup hR hK hM hC hD hE hA hp hsol hblow
  have hcont_g : ContinuousAt (fun x ↦ D - E / (x + A)) 0 :=
    continuousAt_const.sub (continuousAt_const.div (continuousAt_id.add continuousAt_const)
      (by linarith))
  have hev_g : ∀ᶠ t in 𝓝[<] T, D - E / (X t + A) < δ + η := by
    refine (hcont_g.tendsto.comp hX0).eventually (gt_mem_nhds ?_)
    simp only [zero_add]
    linarith
  obtain ⟨d₀, hd₀, hsub_ev⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((hX0.eventually (gt_mem_nhds hε)).and hev_g))
  set t₀ := max (T - d₀ / 2) 0
  have ht₀_lt : t₀ < T := max_lt (by linarith) hblow.1
  have ht₀_ico : t₀ ∈ Ico 0 T := ⟨le_max_right _ 0, ht₀_lt⟩
  have hdist_lt : ∀ s ∈ Ico t₀ T, dist s T < d₀ := fun s hs ↦ by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
    linarith [le_trans (le_max_left (T - d₀ / 2) 0) hs.1]
  have hrhs_bound : ∀ s ∈ Ico t₀ T, α / (T - s) ≤ M * Y s / (X s ^ p + C) := fun s hs ↦
    alpha_div_le_predation hM hC hδη hp_pos.le (hsol.2 s ⟨le_trans ht₀_ico.1 hs.1, hs.2⟩).1
      (hsub_ev (hdist_lt s hs) hs.2).1.le (sub_pos.mpr hs.2)
      (predator_lower_bound_of_upper_rate hA hδη hsol hblow ht₀_ico
        (fun u hu ↦ (hsub_ev (hdist_lt u hu) hu.2).2.le) hs)
  set C₂ := X t₀ * Real.exp (R * (T - t₀)) / (T - t₀) ^ α
  have hC₂ : 0 < C₂ := div_pos (mul_pos (hsol.2 t₀ ht₀_ico).1 (Real.exp_pos _))
    (Real.rpow_pos_of_pos (sub_pos.mpr ht₀_lt) α)
  have hpred_term0 : Tendsto (fun t ↦ M * X t * Y t / (X t ^ p + C)) (𝓝[<] T) (𝓝 0) := by
    have hαm1 : 0 < α - 1 := sub_pos.mpr hα_gt
    have hrpow_t : Tendsto (fun t ↦ (T - t) ^ (α - 1)) (𝓝[<] T) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 (α - 1) (Or.inr hαm1.le)).tendsto.comp
        (tendsto_sub_nhdsLT_zero T)
      rwa [Real.zero_rpow (ne_of_gt hαm1)] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hrpow_t.const_mul (M * C₂ / (C * δ))) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT hblow.1] with t ht
      have hXpos := (hsol.2 t ⟨ht.1.le, ht.2⟩).1
      exact div_nonneg (mul_nonneg (mul_nonneg hM.le hXpos.le) (hsol.2 t ⟨ht.1.le, ht.2⟩).2.le)
        (prey_denom_pos (p := p) hC hXpos).le
    · filter_upwards [Ioo_mem_nhdsLT ht₀_lt] with t ht
      have ht_ico : t ∈ Ico 0 T := ⟨le_trans ht₀_ico.1 ht.1.le, ht.2⟩
      have hXpos := (hsol.2 t ht_ico).1
      have hTt_pos : 0 < T - t := sub_pos.mpr ht.2
      have h_pow : (T - t) ^ α * (T - t)⁻¹ = (T - t) ^ (α - 1) := by
        rw [← div_eq_mul_inv, ← Real.rpow_sub_one hTt_pos.ne']
      calc M * X t * Y t / (X t ^ p + C)
        _ ≤ M * (C₂ * (T - t) ^ α) * (1 / (δ * (T - t))) / C := div_le_div₀ (by positivity)
          (mul_le_mul (mul_le_mul_of_nonneg_left
            (prey_rpow_upper_bound_of_blowup hR hK hC hsol ht₀_ico hrhs_bound ht) hM.le)
            (predator_upper_bound_of_gt_ratio_blowup hE hA hratio hsol hblow ht_ico)
            (hsol.2 t ht_ico).2.le (by positivity))
          hC (le_add_of_nonneg_left (Real.rpow_nonneg hXpos.le p))
        _ = (M * C₂ / (C * δ)) * (T - t) ^ (α - 1) := by
          rw [← h_pow]; field_simp [ne_of_gt hC, ne_of_gt hδ, ne_of_gt hTt_pos]
  have hderiv0 : Tendsto (deriv X) (𝓝[<] T) (𝓝 0) := by
    have hlog0 : Tendsto (fun t ↦ R * X t * (1 - X t / K)) (𝓝[<] T) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := R)).mul hX0).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hX0.div_const K))
    refine (by simpa using hlog0.sub hpred_term0 :
      Tendsto (fun t ↦ R * X t * (1 - X t / K) - M * X t * Y t / (X t ^ p + C))
        (𝓝[<] T) (𝓝 0)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hblow.1] with t ht
    rw [(hsol.1 t ⟨ht.1.le, ht.2⟩).1.deriv, preyRhs_def]
  refine ⟨hderiv0, fun hquench ↦ ?_⟩
  obtain ⟨t, ht_lt, ht_gt⟩ := (((by simpa using hderiv0.abs : Tendsto (fun t ↦ |deriv X t|)
    (𝓝[<] T) (𝓝 0)).eventually (gt_mem_nhds zero_lt_one)).and
    (Filter.tendsto_atTop.mp hquench.2 2)).exists
  linarith

/-- Explicit counterexample showing that finite-time predator blow-up does not imply prey
quenching when `M > C * (D - E / A)`: for `R = 1, K = 1, M = 3, C = 1, D = 2, E = 1, A = 1, p = 2`
and initial state `(X₀, Y₀) = (1, 1)`, the maximal positive solution blows up in `Y` at `T < ∞`
while `deriv X t → 0` as `t ↗ T`, so `¬ QuenchesAt X T`. -/
theorem no_quenching_counterexample :
    ∃ (T : ℝ) (X Y : ℝ → ℝ),
      0 < T ∧ X 0 = 1 ∧ Y 0 = 1 ∧
      IsMaximalPositiveSolution 1 1 3 1 2 1 1 2 T X Y ∧
      BlowsUpAt Y T ∧ Tendsto (deriv X) (𝓝[<] T) (𝓝 0) ∧ ¬ QuenchesAt X T := by
  obtain ⟨T, X, Y, hT, hX0, hY0, hmax, hblow, _, _⟩ := predator_finite_time_blowup
    (R := 1) (K := 1) (M := 3) (C := 1) (D := 2) (E := 1) (A := 1) (p := 2) (X₀ := 1) (Y₀ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hderiv0, hnotq⟩ := tendsto_deriv_prey_zero_of_gt_crit (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hmax.2.1 hblow
  exact ⟨T, X, Y, hT, hX0, hY0, hmax, hblow, hderiv0, hnotq⟩

end

end Papers.arxiv_2306_13666
