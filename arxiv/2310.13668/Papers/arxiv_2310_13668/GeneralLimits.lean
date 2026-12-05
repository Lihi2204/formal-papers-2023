module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v1),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.Transformations
public import Papers.arxiv_2310_13668.GeneralMetric
public import Mathlib.Topology.MetricSpace.Bounded
import Papers.arxiv_2310_13668.TransformationAsymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Asymptotic Variance Functional Bounds in General Metric Spaces

Formalization of the asymptotic results in Section 3 (`sec_varineq_general.tex`,
`thm:varineq:general`) of Christof Schötz, *Variance Inequalities for Transformed Fréchet Means in
Hadamard Spaces*, `arXiv:2310.13668v1`:

* `id_div_tau_tendsto_zero_of_not_bddAbove`, `tendsto_varFunctional_div_tau_atTop_dist`,
  `varFunctional_div_tau_liminf_eq_one`, `varFunctional_div_tau_limsup_eq_one`.
* `eventually_varFunctional_div_dist_le`, `varFunctional_div_dist_limsup_le`.
-/

public section

namespace Papers.arxiv_2310_13668

open Filter MeasureTheory Set
open scoped Topology ENNReal

noncomputable section

/-! ### Asymptotic bounds at infinity and near accumulation points (`thm:varineq:general`) -/

private lemma measurable_dist_const {Q : Type*} [PseudoMetricSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] (q : Q) :
    Measurable (fun y : Q ↦ dist y q) :=
  (continuous_id.dist continuous_const).measurable

private lemma tendsto_probReal_iInter_empty {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} (hanti : Antitone E) (hm : ∀ n, MeasurableSet (E n))
    (hempty : (⋂ n, E n) = ∅) :
    Tendsto (fun n ↦ P.real (E n)) atTop (𝓝 0) := by
  have htend : Tendsto (fun n ↦ P (E n)) atTop (𝓝 (P (⋂ n, E n))) :=
    tendsto_measure_iInter_atTop (fun n ↦ (hm n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top P (E 0)⟩
  rw [hempty, measure_empty] at htend
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  simpa only [Function.comp_def, Measure.real_def, ENNReal.toReal_zero] using hreal

section AsymptoticBounds

/-- When $\tau'$ is unbounded on $[0, \infty)$ for $\tau \in \mathcal{S}_0^+$,
$x / \tau(x) \to 0$ as $x \to \infty$. -/
theorem id_div_tau_tendsto_zero_of_not_bddAbove {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ)
    (hunb : ¬ BddAbove (tauDeriv τ '' Ici 0)) :
    Tendsto (fun x ↦ x / τ x) atTop (𝓝 0) := by
  have htend_deriv : Tendsto (tauDeriv τ) atTop atTop := by
    refine tendsto_atTop.2 fun B ↦ ?_
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_gt⟩ := not_bddAbove_iff.1 hunb B
    filter_upwards [eventually_ge_atTop x₀] with x hx
    exact hx₀_gt.le.trans (tauDeriv_monotoneOn hτ.toIsClassS hx₀ (hx₀.trans hx) hx)
  have htend_rhs : Tendsto (fun x ↦ (2 : ℝ) / tauDeriv τ x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htend_deriv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg hx.le (pos_of_isClassS0Plus hτ hx).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hτx : 0 < τ x := pos_of_isClassS0Plus hτ hx
    have hdx : 0 < tauDeriv τ x := hτ.deriv_pos x hx
    have hmul := mul_tauDeriv_le_two_mul_tau_sub_zero hτ.toIsClassS hx.le
    rw [hτ.map_zero, sub_zero] at hmul
    rw [div_le_div_iff₀ hτx hdx]
    linarith

/-- In an unbounded pseudo-metric space, the complement of every ball is nonempty. -/
theorem nonempty_compl_ball_of_not_isBounded {Q : Type*} [PseudoMetricSpace Q]
    (hunb : ¬ Bornology.IsBounded (univ : Set Q)) (o : Q) (r : ℝ) :
    (Metric.ball o r)ᶜ.Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
  exact hunb ((Metric.isBounded_ball (x := o) (r := r)).subset (hempty ▸ Subset.rfl))

/-- In an unbounded pseudo-metric space, the filter `atTop.comap (fun q ↦ dist q o)` is
nontrivial (`NeBot`). -/
theorem neBot_comap_dist_atTop_of_not_isBounded {Q : Type*} [PseudoMetricSpace Q]
    (hunb : ¬ Bornology.IsBounded (univ : Set Q)) (o : Q) :
    (atTop.comap (fun q : Q ↦ dist q o)).NeBot := by
  rw [comap_neBot_iff]
  intro s hs
  obtain ⟨r, hr⟩ := mem_atTop_sets.1 hs
  obtain ⟨q, hq⟩ := nonempty_compl_ball_of_not_isBounded hunb o r
  exact ⟨q, hr (dist q o) (by simpa only [mem_compl_iff, Metric.mem_ball, not_lt] using hq)⟩

private lemma exists_nonneg_probReal_ge_le {Ω Q : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → Q}
    (hY : Measurable Y) (p : Q) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℝ, 0 ≤ s ∧ P.real {ω | s ≤ dist (Y ω) p} ≤ η := by
  let E : ℕ → Set Ω := fun n ↦ {ω | (n : ℝ) ≤ dist (Y ω) p}
  have hanti : Antitone E := fun m n hmn ω hω ↦
    show (m : ℝ) ≤ dist (Y ω) p from (Nat.cast_le.2 hmn).trans hω
  have hm : ∀ n, MeasurableSet (E n) := fun n ↦
    measurableSet_le measurable_const ((measurable_dist_const p).comp hY)
  have hempty : (⋂ n, E n) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, E]
    obtain ⟨n, hn⟩ := exists_nat_gt (dist (Y ω) p)
    exact ⟨n, hn.not_ge⟩
  have htend := tendsto_probReal_iInter_empty P hanti hm hempty
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hη)).exists
  exact ⟨(n : ℝ), Nat.cast_nonneg n, hn.le⟩

variable {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} {τ : ℝ → ℝ} {o : Q}

private lemma varFunctional_div_tau_abs_sub_one_le_bdd (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P)
    (hbdd : BddAbove (tauDeriv τ '' Ici 0)) (p : Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, ∀ q : Q, r ≤ dist q o →
      |varFunctional τ P Y p q / τ (dist q p) - 1| ≤ ε := by
  set T : ℝ := sSup (tauDeriv τ '' Ici 0)
  have hT : 0 < T := sSup_tauDeriv_pos hτ hbdd
  have hle_T : ∀ x : ℝ, 0 ≤ x → tauDeriv τ x ≤ T := fun x hx ↦
    le_csSup hbdd (mem_image_of_mem _ hx)
  set δ : ℝ := min (1 / 4 : ℝ) (ε / (2 * (1 / T + 6)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_lt_half : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_bound : δ * (1 / T + 6) ≤ ε / 2 := by
    have hmul : δ * (1 / T + 6) ≤ ε / (2 * (1 / T + 6)) * (1 / T + 6) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    have hcancel : ε / (2 * (1 / T + 6)) * (1 / T + 6) = ε / 2 := by field_simp
    linarith
  obtain ⟨s, hs0, hs_prob⟩ := exists_nonneg_probReal_ge_le P hY p
    (lt_min hδ_pos (div_pos hδ_pos hT))
  have hs_le_δ : P.real {ω | s ≤ dist (Y ω) p} ≤ δ := hs_prob.trans (min_le_left _ _)
  have hs_mul_T : T * P.real {ω | s ≤ dist (Y ω) p} ≤ δ := by
    have h1 := mul_le_mul_of_nonneg_left (hs_prob.trans (min_le_right _ _)) hT.le
    rwa [mul_div_cancel₀ _ hT.ne'] at h1
  let U : ℝ → ℝ := fun x ↦ δ * (1 * x / τ x) + τ ((1 + δ) * x) / τ x
  let L : ℝ → ℝ := fun x ↦
    (1 - δ) * (τ ((1 - δ) * x) / τ x) - 2 * T * δ * (1 * x / τ x) - τ (δ * x) / τ x
  have htU : Tendsto U atTop (𝓝 (δ * (1 / T) + (1 + δ))) :=
    ((mul_div_tau_tendsto_of_bddAbove hτ hbdd one_pos).const_mul δ).add
      (tau_mul_div_tau_tendsto_of_bddAbove hτ hbdd (by positivity))
  have htL : Tendsto L atTop (𝓝 ((1 - δ) * (1 - δ) - 2 * T * δ * (1 / T) - δ)) :=
    (((tau_mul_div_tau_tendsto_of_bddAbove hτ hbdd (by linarith)).const_mul (1 - δ)).sub
      ((mul_div_tau_tendsto_of_bddAbove hτ hbdd one_pos).const_mul (2 * T * δ))).sub
      (tau_mul_div_tau_tendsto_of_bddAbove hτ hbdd hδ_pos)
  have hU_lim : δ * (1 / T) + (1 + δ) < 1 + ε := by
    have h1 : δ * (1 / T + 1) ≤ δ * (1 / T + 6) :=
      mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
    linarith
  have hL_lim : 1 - ε < (1 - δ) * (1 - δ) - 2 * T * δ * (1 / T) - δ := by
    have h1 : (1 - δ) * (1 - δ) - 2 * T * δ * (1 / T) - δ = 1 - 5 * δ + δ ^ 2 := by
      field_simp [hT.ne']; ring
    have h2 : 5 * δ ≤ δ * (1 / T + 6) := by nlinarith [div_nonneg zero_le_one hT.le]
    nlinarith [sq_nonneg δ]
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (htU.eventually (gt_mem_nhds hU_lim))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 (htL.eventually (lt_mem_nhds hL_lim))
  refine ⟨max (max 1 (s / δ)) (max R₁ R₂) + dist p o, fun q hq ↦ ?_⟩
  set x : ℝ := dist q p
  have hx_eq : dist q p = x := rfl
  have hx_ge : max (max 1 (s / δ)) (max R₁ R₂) ≤ x := by
    linarith [dist_triangle q p o, dist_comm q o, dist_comm p o]
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans
    ((le_max_left _ _).trans hx_ge))
  have hsx_δ : s ≤ δ * x := by
    linarith [(div_le_iff₀ hδ_pos).1 (((le_max_right _ _).trans (le_max_left _ _)).trans hx_ge)]
  have hsx : s ≤ x := hsx_δ.trans (mul_le_of_le_one_left hx_pos.le (by linarith))
  have hτx_pos : 0 < τ x := pos_of_isClassS0Plus hτ hx_pos
  have hU_x : U x ≤ 1 + ε := (hR₁ x ((le_max_left _ _).trans ((le_max_right _ _).trans hx_ge))).le
  have hL_x : 1 - ε ≤ L x := (hR₂ x ((le_max_right _ _).trans ((le_max_right _ _).trans hx_ge))).le
  have hup := varFunctional_le_upper hY hτ hint q p hs0
  have hS₁ : MeasurableSet {ω | s ≤ dist (Y ω) p} :=
    measurableSet_le measurable_const ((measurable_dist_const p).comp hY)
  have hint_up : (∫ ω in {ω | s ≤ dist (Y ω) p}, tauDeriv τ (x / 2 + dist (Y ω) p) ∂P) ≤
      T * P.real {ω | s ≤ dist (Y ω) p} := by
    have hm := setIntegral_mono_on
      (integrable_tauDeriv_add_const hY hτ.toIsClassS hint
        (div_nonneg hx_pos.le zero_le_two) p).integrableOn
      (integrable_const T).integrableOn hS₁
      fun ω _ ↦ hle_T _ (add_nonneg (div_nonneg hx_pos.le zero_le_two) dist_nonneg)
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at hm
  have hup_div : varFunctional τ P Y p q / τ x ≤ U x := by
    have hτ_mono : τ (dist p q + s) ≤ τ ((1 + δ) * x) := by
      rw [dist_comm p q]
      exact hτ.mono (mem_Ici.2 (add_nonneg hx_pos.le hs0))
        (mem_Ici.2 (by positivity)) (by linarith)
    have h1 : varFunctional τ P Y p q ≤ δ * (1 * x) + τ ((1 + δ) * x) := by
      have hm1 : x * (∫ ω in {ω | s ≤ dist (Y ω) p}, tauDeriv τ (x / 2 + dist (Y ω) p) ∂P) ≤
          δ * (1 * x) := by
        nlinarith [mul_le_mul_of_nonneg_left (hint_up.trans hs_mul_T) hx_pos.le]
      have hm2 : τ (dist p q + s) * P.real {ω | dist (Y ω) p < s} ≤ τ ((1 + δ) * x) :=
        (mul_le_of_le_one_right (tau_nonneg hτ (add_nonneg dist_nonneg hs0))
          measureReal_le_one).trans hτ_mono
      linarith
    have hdiv := div_le_div_of_nonneg_right h1 hτx_pos.le
    simpa [U, add_div, mul_div_assoc] using hdiv
  have hlo := varFunctional_ge_lower hY hτ hint q p hs0 hsx
  have hlo_div : L x ≤ varFunctional τ P Y p q / τ x := by
    have hint_p := (integrable_tauDeriv_iff hY hτ.toIsClassS o).1 hint p
    have hm_int : (τ x - 2 * x * T) * P.real {ω | s ≤ dist (Y ω) p} ≤
        ∫ ω in {ω | s ≤ dist (Y ω) p}, (τ x - 2 * x * tauDeriv τ (dist (Y ω) p)) ∂P := by
      have hm := setIntegral_mono_on (integrable_const (τ x - 2 * x * T)).integrableOn
        ((integrable_const (τ x)).sub (hint_p.const_mul (2 * x))).integrableOn hS₁
        fun ω _ ↦ by
          have h1 := hle_T (dist (Y ω) p) dist_nonneg
          simp only [Pi.sub_apply]; nlinarith
      simp only [Pi.sub_apply] at hm
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at hm
    have hfirst : -2 * T * δ * (1 * x) ≤ (τ x - 2 * x * T) * P.real {ω | s ≤ dist (Y ω) p} := by
      have hτ_prob : 0 ≤ τ x * P.real {ω | s ≤ dist (Y ω) p} :=
        mul_nonneg hτx_pos.le measureReal_nonneg
      have hT_prob : 2 * x * T * P.real {ω | s ≤ dist (Y ω) p} ≤ 2 * T * δ * (1 * x) := by
        have h1 := mul_le_mul_of_nonneg_left hs_le_δ (by positivity : 0 ≤ 2 * x * T)
        linarith
      linarith
    have hcompl_set : {ω | dist (Y ω) p < s} = {ω | s ≤ dist (Y ω) p}ᶜ := by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
    have hcompl_prob : 1 - δ ≤ P.real {ω | dist (Y ω) p < s} := by
      rw [hcompl_set, probReal_compl_eq_one_sub hS₁]; linarith
    have hsub_nonneg : 0 ≤ τ (x - s) - τ s := sub_nonneg.2
      (hτ.mono (mem_Ici.2 hs0) (mem_Ici.2 (sub_nonneg.2 hsx)) (by nlinarith))
    have hτ_lo := hτ.mono (mem_Ici.2 (by nlinarith)) (mem_Ici.2 (sub_nonneg.2 hsx))
      (by nlinarith : (1 - δ) * x ≤ x - s)
    have hτ_hi := hτ.mono (mem_Ici.2 hs0) (mem_Ici.2 (by positivity)) hsx_δ
    have hτ_δ_nonneg : 0 ≤ τ (δ * x) := tau_nonneg hτ (by positivity)
    have hsecond : (1 - δ) * τ ((1 - δ) * x) - τ (δ * x) ≤
        (τ (x - s) - τ s) * P.real {ω | dist (Y ω) p < s} := by
      have h1 := mul_le_mul_of_nonneg_left hcompl_prob hsub_nonneg
      have h2 := mul_le_mul_of_nonneg_right (sub_le_sub hτ_lo hτ_hi) (by linarith : 0 ≤ 1 - δ)
      have h3 := mul_le_of_le_one_left hτ_δ_nonneg (by linarith : 1 - δ ≤ 1)
      linarith
    have hcomb : (1 - δ) * τ ((1 - δ) * x) - 2 * T * δ * (1 * x) - τ (δ * x) ≤
        varFunctional τ P Y p q := by
      simp only [hx_eq] at hlo; linarith
    have hdiv := div_le_div_of_nonneg_right hcomb hτx_pos.le
    simpa [L, sub_div, mul_div_assoc] using hdiv
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

private lemma varFunctional_div_tau_abs_sub_one_le_unb (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P)
    (hunb : ¬ BddAbove (tauDeriv τ '' Ici 0)) (p : Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, ∀ q : Q, r ≤ dist q o →
      |varFunctional τ P Y p q / τ (dist q p) - 1| ≤ ε := by
  obtain ⟨s, hs0, hs_prob⟩ := exists_nonneg_probReal_ge_le P hY p (by positivity : 0 < ε / 12)
  set Iₚ : ℝ := ∫ ω, tauDeriv τ (dist (Y ω) p) ∂P
  have hint_p := (integrable_tauDeriv_iff hY hτ.toIsClassS o).1 hint p
  have ht_id := id_div_tau_tendsto_zero_of_not_bddAbove hτ hunb
  have ht_add := tau_add_div_tau_tendsto_one hτ.toIsClassS
    ⟨1, zero_le_one, (pos_of_isClassS0Plus hτ zero_lt_one).ne'⟩ hs0
  let U : ℝ → ℝ := fun x ↦ ε / 3 + Iₚ * (x / τ x) + τ (x + s) / τ x
  let L : ℝ → ℝ := fun x ↦ 1 - 2 * Iₚ * (x / τ x)
  have htU : Tendsto U atTop (𝓝 (ε / 3 + 0 + 1)) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds (x := ε / 3)).add (ht_id.const_mul Iₚ)).add ht_add
  have htL : Tendsto L atTop (𝓝 (1 - 0)) := by
    have h0 : Tendsto (fun x ↦ 2 * Iₚ * (x / τ x)) atTop (𝓝 0) := by
      simpa using ht_id.const_mul (2 * Iₚ)
    exact tendsto_const_nhds.sub h0
  rw [add_zero] at htU; rw [sub_zero] at htL
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1
    (htU.eventually (gt_mem_nhds (by linarith : ε / 3 + 1 < 1 + ε)))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 (htL.eventually (lt_mem_nhds (by linarith : 1 - ε < 1)))
  refine ⟨max (max 1 s) (max R₁ R₂) + dist p o, fun q hq ↦ ?_⟩
  set x : ℝ := dist q p
  have hx_eq : dist q p = x := rfl
  have hx_ge : max (max 1 s) (max R₁ R₂) ≤ x := by
    linarith [dist_triangle q p o, dist_comm q o, dist_comm p o]
  have hx_pos : 0 < x :=
    lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ((le_max_left _ _).trans hx_ge))
  have hτx_pos : 0 < τ x := pos_of_isClassS0Plus hτ hx_pos
  have hU_x : U x ≤ 1 + ε := (hR₁ x ((le_max_left _ _).trans ((le_max_right _ _).trans hx_ge))).le
  have hL_x : 1 - ε ≤ L x := (hR₂ x ((le_max_right _ _).trans ((le_max_right _ _).trans hx_ge))).le
  have hup := varFunctional_le_upper hY hτ hint q p hs0
  have hS₁ : MeasurableSet {ω | s ≤ dist (Y ω) p} :=
    measurableSet_le measurable_const ((measurable_dist_const p).comp hY)
  have hint_up : (∫ ω in {ω | s ≤ dist (Y ω) p}, tauDeriv τ (x / 2 + dist (Y ω) p) ∂P) ≤
      P.real {ω | s ≤ dist (Y ω) p} * tauDeriv τ (x / 2) + Iₚ := by
    have hm1 := setIntegral_mono_on
      (integrable_tauDeriv_add_const hY hτ.toIsClassS hint
        (div_nonneg hx_pos.le zero_le_two) p).integrableOn
      ((integrable_const (tauDeriv τ (x / 2))).add hint_p).integrableOn hS₁
      fun ω _ ↦ tauDeriv_add_le hτ.toIsClassS (div_nonneg hx_pos.le zero_le_two) dist_nonneg
    simp only [Pi.add_apply] at hm1
    rw [integral_add (integrable_const _).integrableOn hint_p.integrableOn,
      setIntegral_const, smul_eq_mul] at hm1
    have hm2 : (∫ ω in {ω | s ≤ dist (Y ω) p}, tauDeriv τ (dist (Y ω) p) ∂P) ≤ Iₚ :=
      setIntegral_le_integral hint_p
        (ae_of_all P fun ω ↦ tauDeriv_nonneg hτ.toIsClassS (dist (Y ω) p) (mem_Ici.2 dist_nonneg))
    linarith
  have hfour : x * tauDeriv τ (x / 2) ≤ 4 * τ x := by
    have hmul := mul_tauDeriv_le_two_mul_tau_sub_zero hτ.toIsClassS
      (div_nonneg hx_pos.le zero_le_two)
    have hmono := hτ.mono (mem_Ici.2 (div_nonneg hx_pos.le zero_le_two))
      (mem_Ici.2 hx_pos.le) (by linarith)
    rw [hτ.map_zero, sub_zero] at hmul; linarith
  have hup_div : varFunctional τ P Y p q / τ x ≤ U x := by
    have hprob1 : P.real {ω | s ≤ dist (Y ω) p} * (x * tauDeriv τ (x / 2)) ≤
        (ε / 12) * (4 * τ x) :=
      mul_le_mul hs_prob hfour (mul_nonneg hx_pos.le
        (tauDeriv_nonneg hτ.toIsClassS _ (mem_Ici.2 (div_nonneg hx_pos.le zero_le_two))))
        (by positivity)
    have hterm2 : τ (dist p q + s) * P.real {ω | dist (Y ω) p < s} ≤ τ (x + s) := by
      rw [dist_comm p q, hx_eq]
      exact mul_le_of_le_one_right (tau_nonneg hτ (add_nonneg hx_pos.le hs0)) measureReal_le_one
    have h1 : varFunctional τ P Y p q ≤ (ε / 3) * τ x + Iₚ * x + τ (x + s) := by
      have hxmul : x * (∫ ω in {ω | s ≤ dist (Y ω) p}, tauDeriv τ (x / 2 + dist (Y ω) p) ∂P) ≤
          P.real {ω | s ≤ dist (Y ω) p} * (x * tauDeriv τ (x / 2)) + x * Iₚ := by
        nlinarith [mul_le_mul_of_nonneg_left hint_up hx_pos.le]
      simp only [hx_eq] at hup; linarith
    have hdiv := div_le_div_of_nonneg_right h1 hτx_pos.le
    simpa [U, add_div, mul_div_assoc, div_self hτx_pos.ne'] using hdiv
  have hlo := varFunctional_ge_lower hY hτ hint q p le_rfl dist_nonneg
  have hS0_univ : {ω | (0 : ℝ) ≤ dist (Y ω) p} = univ := by ext ω; simp [dist_nonneg]
  have hS0_empty : {ω | dist (Y ω) p < 0} = ∅ := by ext ω; simp [not_lt_of_ge dist_nonneg]
  simp only [hx_eq] at hlo
  rw [hS0_univ, hS0_empty, Measure.restrict_univ, measureReal_empty, mul_zero, add_zero,
    integral_sub (integrable_const (τ x)) (hint_p.const_mul (2 * x)),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hlo
  have hlo_div : L x ≤ varFunctional τ P Y p q / τ x := by
    have hdiv := div_le_div_of_nonneg_right hlo hτx_pos.le
    dsimp only [L, Iₚ]
    rw [sub_div, div_self hτx_pos.ne'] at hdiv
    linarith [show 2 * (∫ ω, tauDeriv τ (dist (Y ω) p) ∂P) * (x / τ x) =
      2 * x * (∫ ω, tauDeriv τ (dist (Y ω) p) ∂P) / τ x by ring]
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- Uniform asymptotic closeness of `varFunctional τ P Y p q / τ (dist q p)` to `1` as
`dist q o → ∞`. -/
theorem varFunctional_div_tau_abs_sub_one_le (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) (p : Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, ∀ q : Q, r ≤ dist q o →
      |varFunctional τ P Y p q / τ (dist q p) - 1| ≤ ε := by
  by_cases hbdd : BddAbove (tauDeriv τ '' Ici 0)
  · exact varFunctional_div_tau_abs_sub_one_le_bdd hY hτ hint hbdd p hε
  · exact varFunctional_div_tau_abs_sub_one_le_unb hY hτ hint hbdd p hε

/-- Theorem `thm:varineq:general` (i), filter limit form:
`varFunctional τ P Y p q / τ (dist q p) → 1` along `atTop.comap (fun q ↦ dist q o)`. -/
theorem tendsto_varFunctional_div_tau_atTop_dist (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) (p : Q) :
    Tendsto (fun q ↦ varFunctional τ P Y p q / τ (dist q p))
      (atTop.comap (fun q ↦ dist q o)) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr⟩ := varFunctional_div_tau_abs_sub_one_le hY hτ hint p (half_pos hε)
  refine eventually_comap.2 ?_
  filter_upwards [eventually_ge_atTop r] with d hd q hqd
  rw [Real.dist_eq]
  exact (hr q (hd.trans_eq hqd.symm)).trans_lt (half_lt_self hε)

private lemma tendsto_sInf_and_sSup_varFunctional_div_tau (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P)
    (hunb : ¬ Bornology.IsBounded (univ : Set Q)) (p : Q) :
    Tendsto (fun r ↦ sInf ((fun q ↦ varFunctional τ P Y p q / τ (dist q p)) ''
        (Metric.ball o r)ᶜ)) atTop (𝓝 1) ∧
      Tendsto (fun r ↦ sSup ((fun q ↦ varFunctional τ P Y p q / τ (dist q p)) ''
        (Metric.ball o r)ᶜ)) atTop (𝓝 1) := by
  let f : Q → ℝ := fun q ↦ varFunctional τ P Y p q / τ (dist q p)
  have ht : ∀ ε > 0, ∀ᶠ r : ℝ in atTop,
      |sInf (f '' (Metric.ball o r)ᶜ) - 1| < ε ∧
      |sSup (f '' (Metric.ball o r)ᶜ) - 1| < ε := by
    intro ε hε
    obtain ⟨r₀, hr₀⟩ := varFunctional_div_tau_abs_sub_one_le hY hτ hint p (half_pos hε)
    filter_upwards [eventually_ge_atTop r₀] with r hr
    have hne : (f '' (Metric.ball o r)ᶜ).Nonempty :=
      (nonempty_compl_ball_of_not_isBounded hunb o r).image f
    have hmem : ∀ y ∈ f '' (Metric.ball o r)ᶜ, 1 - ε / 2 ≤ y ∧ y ≤ 1 + ε / 2 := by
      rintro y ⟨q, hq, rfl⟩
      have hqr : r ≤ dist q o := by simpa [Metric.mem_ball] using hq
      have habs := abs_sub_le_iff.1 (hr₀ q (hr.trans hqr))
      dsimp only [f]
      exact ⟨by linarith, by linarith⟩
    have hbdd_lo : BddBelow (f '' (Metric.ball o r)ᶜ) := ⟨1 - ε / 2, fun y hy ↦ (hmem y hy).1⟩
    have hbdd_hi : BddAbove (f '' (Metric.ball o r)ᶜ) := ⟨1 + ε / 2, fun y hy ↦ (hmem y hy).2⟩
    have hlo_inf : 1 - ε / 2 ≤ sInf (f '' (Metric.ball o r)ᶜ) :=
      le_csInf hne fun y hy ↦ (hmem y hy).1
    have hhi_sup : sSup (f '' (Metric.ball o r)ᶜ) ≤ 1 + ε / 2 :=
      csSup_le hne fun y hy ↦ (hmem y hy).2
    have hinf_sup : sInf (f '' (Metric.ball o r)ᶜ) ≤ sSup (f '' (Metric.ball o r)ᶜ) :=
      csInf_le_csSup hne hbdd_lo hbdd_hi
    exact ⟨abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩,
      abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨Metric.tendsto_nhds.2 fun ε hε ↦ ?_, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  · filter_upwards [ht ε hε] with r hr; simpa only [Real.dist_eq] using hr.1
  · filter_upwards [ht ε hε] with r hr; simpa only [Real.dist_eq] using hr.2

/-- Theorem `thm:varineq:general` (i), $\liminf_{r \to \infty} \inf_{q \notin B(o, r)}$ form. -/
theorem varFunctional_div_tau_liminf_eq_one (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P)
    (hunb : ¬ Bornology.IsBounded (univ : Set Q)) (p : Q) :
    Filter.liminf (fun r ↦ sInf ((fun q ↦ varFunctional τ P Y p q / τ (dist q p)) ''
        (Metric.ball o r)ᶜ)) atTop = 1 :=
  (tendsto_sInf_and_sSup_varFunctional_div_tau hY hτ hint hunb p).1.liminf_eq

/-- Theorem `thm:varineq:general` (i), $\limsup_{r \to \infty} \sup_{q \notin B(o, r)}$ form. -/
theorem varFunctional_div_tau_limsup_eq_one (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P)
    (hunb : ¬ Bornology.IsBounded (univ : Set Q)) (p : Q) :
    Filter.limsup (fun r ↦ sSup ((fun q ↦ varFunctional τ P Y p q / τ (dist q p)) ''
        (Metric.ball o r)ᶜ)) atTop = 1 :=
  (tendsto_sInf_and_sSup_varFunctional_div_tau hY hτ hint hunb p).2.limsup_eq

/-- Theorem `thm:varineq:general` (ii), explicit $\varepsilon$-$\delta$ upper bound near $p$. -/
theorem eventually_varFunctional_div_dist_le (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) (p : Q) :
    ∀ ε > 0, ∃ δ > 0, ∀ q ∈ Metric.ball p δ \ {p},
      varFunctional τ P Y p q / dist q p ≤ (∫ ω, tauDeriv τ (dist (Y ω) p) ∂P) + ε := by
  intro ε hε
  have hint_p := (integrable_tauDeriv_iff hY hτ.toIsClassS o).1 hint p
  set Iₚ : ℝ := ∫ ω, tauDeriv τ (dist (Y ω) p) ∂P
  set M : ℝ := 1 + (3 / 2 : ℝ) * tauDeriv τ 1 + Iₚ
  have hIₚ_nonneg : 0 ≤ Iₚ :=
    integral_nonneg fun ω ↦ tauDeriv_nonneg hτ.toIsClassS _ (mem_Ici.2 dist_nonneg)
  have ht1 : 0 ≤ tauDeriv τ 1 := tauDeriv_nonneg hτ.toIsClassS 1 (mem_Ici.2 zero_le_one)
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  set η : ℝ := min (1 / 2 : ℝ) (ε / M)
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε hM_pos)
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hηM : η * M ≤ ε :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le).trans
      (by rw [div_mul_cancel₀ _ hM_pos.ne'])
  let E : ℕ → Set Ω := fun n ↦ {ω | dist (Y ω) p ∈ Ioo 0 (1 / (n + 1 : ℝ))}
  have hanti : Antitone E := fun m n hmn ω hω ↦ ⟨hω.1, hω.2.trans_le
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))⟩
  have hm : ∀ n, MeasurableSet (E n) := fun n ↦
    ((measurable_dist_const p).comp hY) measurableSet_Ioo
  have hempty : (⋂ n, E n) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    rcases eq_or_lt_of_le (dist_nonneg (x := Y ω) (y := p)) with h0 | hpos
    · exact ⟨0, fun hmem ↦ by linarith [hmem.1]⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ⟨n, fun hmem ↦ hn.not_gt hmem.2⟩
  obtain ⟨n, hn⟩ := ((tendsto_probReal_iInter_empty P hanti hm hempty).eventually
    (gt_mem_nhds hη_pos)).exists
  set s : ℝ := 1 / (n + 1 : ℝ)
  have hs_pos : 0 < s := by positivity
  have hs_le_one : s ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_left 1 n) (by positivity)
  have hslope : Tendsto (slope τ 0) (𝓝[>] 0) (𝓝 (tauDeriv τ 0)) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.1
      (hasRightDerivAt_iff.1 (hasRightDerivAt_zero_of_isClassS hτ.toIsClassS))
    simpa only [mem_Ioi, lt_self_iff_false, not_false_eq_true, sdiff_singleton_eq_self] using hs
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.1 hslope η hη_pos
  refine ⟨min δ₁ (2 * η * s), lt_min hδ₁_pos (by positivity), fun q hq ↦ ?_⟩
  have hq_ball : dist q p < min δ₁ (2 * η * s) := Metric.mem_ball.1 hq.1
  have hqp_pos : 0 < dist q p := dist_pos.2 hq.2
  have hqp_le_s : dist q p ≤ s := (hq_ball.trans_le (min_le_right _ _)).le.trans (by nlinarith)
  have hnear := varFunctional_le_upper_near hY hτ hint hqp_le_s hs_pos
  have hslope_bound : τ (dist q p) / dist q p ≤ tauDeriv τ 0 + η := by
    have hs0 := hδ₁ (mem_Ioi.2 hqp_pos)
      (by simpa [Real.dist_eq, abs_of_pos hqp_pos] using hq_ball.trans_le (min_le_left _ _))
    rw [Real.dist_eq, slope_def_field, sub_zero, hτ.map_zero, sub_zero] at hs0
    linarith [(abs_lt.1 hs0).2]
  have hA₀ : MeasurableSet {ω | Y ω = p} := hY (measurableSet_singleton p)
  have hterm₁ : P.real {ω | Y ω = p} * (τ (dist q p) / dist q p) ≤
      (∫ ω in {ω | Y ω = p}, tauDeriv τ (dist (Y ω) p) ∂P) + η := by
    have hcon : EqOn (fun ω ↦ tauDeriv τ (dist (Y ω) p)) (fun _ ↦ tauDeriv τ 0) {ω | Y ω = p} :=
      fun ω (hω : Y ω = p) ↦ by dsimp only; rw [hω, dist_self]
    rw [setIntegral_congr_fun hA₀ hcon, setIntegral_const, smul_eq_mul]
    have h1 : P.real {ω | Y ω = p} * (τ (dist q p) / dist q p) ≤
        P.real {ω | Y ω = p} * (tauDeriv τ 0 + η) :=
      mul_le_mul_of_nonneg_left hslope_bound measureReal_nonneg
    have h2 : P.real {ω | Y ω = p} * η ≤ η := mul_le_of_le_one_left hη_pos.le measureReal_le_one
    linarith
  have hterm₂ : (3 / 2 : ℝ) * tauDeriv τ s * P.real {ω | dist (Y ω) p ∈ Ioo 0 s} ≤
      η * ((3 / 2 : ℝ) * tauDeriv τ 1) := by
    have hmono := tauDeriv_monotoneOn hτ.toIsClassS (mem_Ici.2 hs_pos.le)
      (mem_Ici.2 zero_le_one) hs_le_one
    have h1 := mul_le_mul (by linarith : (3 / 2 : ℝ) * tauDeriv τ s ≤ (3 / 2 : ℝ) * tauDeriv τ 1)
      hn.le measureReal_nonneg (by positivity)
    linarith
  have hterm₃ : (dist q p / (2 * s) + 1) *
      (∫ ω in {ω | s ≤ dist (Y ω) p}, tauDeriv τ (dist (Y ω) p) ∂P) ≤
      (∫ ω in {ω | Y ω ≠ p}, tauDeriv τ (dist (Y ω) p) ∂P) + η * Iₚ := by
    have hsub : {ω | s ≤ dist (Y ω) p} ⊆ {ω | Y ω ≠ p} := fun ω hω hYp ↦ by
      have h0 : dist (Y ω) p = 0 := dist_eq_zero.2 hYp; linarith [show s ≤ dist (Y ω) p from hω]
    have hae_nn : ∀ ω, 0 ≤ tauDeriv τ (dist (Y ω) p) := fun ω ↦
      tauDeriv_nonneg hτ.toIsClassS (dist (Y ω) p) (mem_Ici.2 dist_nonneg)
    have hint_ne := setIntegral_mono_set hint_p.integrableOn
      (ae_restrict_of_ae (ae_of_all P hae_nn)) hsub.eventuallySubset
    have hint_all :=
      setIntegral_le_integral (s := {ω | s ≤ dist (Y ω) p}) hint_p (ae_of_all P hae_nn)
    have hint_nonneg : 0 ≤ ∫ ω in {ω | s ≤ dist (Y ω) p}, tauDeriv τ (dist (Y ω) p) ∂P :=
      integral_nonneg fun _ ↦ hae_nn _
    have hdiv_le : dist q p / (2 * s) ≤ η :=
      (div_le_iff₀ (by positivity)).2 (by linarith [(hq_ball.trans_le (min_le_right _ _)).le])
    nlinarith
  have hsum_int : (∫ ω in {ω | Y ω = p}, tauDeriv τ (dist (Y ω) p) ∂P) +
      (∫ ω in {ω | Y ω ≠ p}, tauDeriv τ (dist (Y ω) p) ∂P) = Iₚ := by
    rw [show {ω | Y ω ≠ p} = {ω | Y ω = p}ᶜ from rfl, integral_add_compl hA₀ hint_p]
  have hdiv_near := div_le_div_of_nonneg_right hnear hqp_pos.le
  have hdiv_eq : (P.real {ω | Y ω = p} * τ (dist q p) +
      (3 / 2 : ℝ) * dist q p * tauDeriv τ s * P.real {ω | dist (Y ω) p ∈ Ioo 0 s} +
      dist q p * (dist q p / (2 * s) + 1) *
        (∫ ω in {ω | s ≤ dist (Y ω) p}, tauDeriv τ (dist (Y ω) p) ∂P)) / dist q p =
      P.real {ω | Y ω = p} * (τ (dist q p) / dist q p) +
      (3 / 2 : ℝ) * tauDeriv τ s * P.real {ω | dist (Y ω) p ∈ Ioo 0 s} +
      (dist q p / (2 * s) + 1) *
        (∫ ω in {ω | s ≤ dist (Y ω) p}, tauDeriv τ (dist (Y ω) p) ∂P) := by
    field_simp [hqp_pos.ne']
  rw [hdiv_eq] at hdiv_near
  have hη_total : η + η * ((3 / 2 : ℝ) * tauDeriv τ 1) + η * Iₚ = η * M := by dsimp [M]; ring
  linarith

/-- Theorem `thm:varineq:general` (ii),
$\limsup_{r \searrow 0} \sup_{q \in B(p, r) \setminus \{p\}}$ form at an accumulation point $p$. -/
theorem varFunctional_div_dist_limsup_le (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) {p : Q}
    (hp : ClusterPt p (𝓟 ({p}ᶜ))) :
    Filter.limsup (fun r ↦ sSup ((fun q ↦ varFunctional τ P Y p q / dist q p) ''
        (Metric.ball p r \ {p}))) (𝓝[>] 0) ≤
      ∫ ω, tauDeriv τ (dist (Y ω) p) ∂P := by
  let g : Q → ℝ := fun q ↦ varFunctional τ P Y p q / dist q p
  set Iₚ : ℝ := ∫ ω, tauDeriv τ (dist (Y ω) p) ∂P
  have hne_ball : ∀ r : ℝ, 0 < r → (Metric.ball p r \ {p}).Nonempty := fun r hr ↦ by
    simpa only [sdiff_eq] using clusterPt_principal_iff.1 hp _ (Metric.ball_mem_nhds p hr)
  set C₀ : ℝ := (∫ ω, tauDeriv τ (dist (Y ω) o) ∂P) + tauDeriv τ (1 + dist p o)
  have hC₀_bound : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Metric.ball p r \ {p}, -C₀ ≤ g q := by
    intro r hr q hq
    have hq_pos : 0 < dist q p := dist_pos.2 hq.2
    have hball_o : q ∈ Metric.ball o (1 + dist p o) := by
      rw [Metric.mem_ball]
      linarith [dist_triangle q p o, Metric.mem_ball.1 hq.1, hr.2]
    have hp_o : p ∈ Metric.ball o (1 + dist p o) := by
      rw [Metric.mem_ball]; linarith
    have h1 : |varFunctional τ P Y p q| ≤ C₀ * dist q p :=
      (abs_varFunctional_le_varAbsDist τ P Y p q).trans
        (varAbsDist_le_ball hY hτ.toIsClassS hint (by positivity) q hball_o p hp_o)
    have h2 : -C₀ * dist q p ≤ varFunctional τ P Y p q := by linarith [(abs_le.1 h1).1]
    exact (le_div_iff₀ hq_pos).2 h2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := eventually_varFunctional_div_dist_le hY hτ hint p ε hε
  have hcobdd : (𝓝[>] (0 : ℝ)).IsCoboundedUnder (· ≤ ·)
      (fun r ↦ sSup (g '' (Metric.ball p r \ {p}))) := by
    refine isCoboundedUnder_le_of_eventually_le (𝓝[>] (0 : ℝ)) (x := -C₀) ?_
    have hmem : Ioo (0 : ℝ) (min 1 δ) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (lt_min one_pos hδ_pos)
    filter_upwards [hmem] with r hr
    obtain ⟨q, hq⟩ := hne_ball r hr.1
    have hbdd_r : BddAbove (g '' (Metric.ball p r \ {p})) := ⟨Iₚ + ε, by
      rintro _ ⟨q', hq', rfl⟩
      exact hδ q' ⟨(Metric.mem_ball.1 hq'.1).trans (hr.2.trans_le (min_le_right _ _)), hq'.2⟩⟩
    have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    exact (hC₀_bound r hr1 q hq).trans (le_csSup hbdd_r (mem_image_of_mem g hq))
  refine limsup_le_of_le hcobdd ?_
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r hr
  refine csSup_le ((hne_ball r hr.1).image g) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact hδ q ⟨(Metric.mem_ball.1 hq.1).trans hr.2, hq.2⟩

end AsymptoticBounds

end

end Papers.arxiv_2310_13668
