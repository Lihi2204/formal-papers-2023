module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v4),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.GeometryDefs
public import Papers.arxiv_2310_13668.Transformations
public import Papers.arxiv_2310_13668.GeneralMetric
public import Papers.arxiv_2310_13668.HadamardMeans
public import Papers.arxiv_2310_13668.HadamardVariance
import Papers.arxiv_2310_13668.GeneralLimits
import Papers.arxiv_2310_13668.GConvexity
import Papers.arxiv_2310_13668.GConvexityCharacterization
import Papers.arxiv_2310_13668.StrongConvexity
import Papers.arxiv_2310_13668.GConvexSecondDeriv
import Papers.arxiv_2310_13668.SemiTaylor

/-!
# Uniqueness, Growth Rates, and Point-Mass Improvement in Hadamard Spaces

Formalization of the corollaries and point-mass improvement in Section 5
(`sec_varineq_hadamard.tex`) of Christof Schötz, *Variance Inequalities for Transformed Fréchet
Means in Hadamard Spaces*, `arXiv:2310.13668v4`:

* Uniqueness under $\mathbb{P}(d(Y, m) < x_0) > 0$ (`cor:nonuniquetran`) and when
  $\tau'^\oplus > 0$ on $(0, \infty)$ (`cor:uniquetran`).
* Near-mean polynomial lower / linear upper growth bounds and far-from-mean linear-in-$\tau$
  two-sided bounds (`cor:varinequ`).
* Point-mass variance inequality improvement (`thm:point:convex`).

## Source correspondence

* `cor:nonuniquetran` ↔ `unique_transformedFrechetMean_of_lt_tauFlatThreshold`.
* `cor:uniquetran` ↔ `unique_transformedFrechetMean_of_tauRightSecondDeriv_pos`.
* `cor:varinequ` ↔ `varFunctional_bounds_near_and_far`.
* `thm:point:convex` ↔ `varFunctional_ge_tau_mul_prob_eq_mean`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2310_13668

noncomputable section

/-! ### Uniqueness, growth rates, and point-mass improvement (`cor:nonuniquetran`, `cor:uniquetran`,
`cor:varinequ`, `thm:point:convex`) -/

section UniquenessRatesAndPointMass

variable {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q] [CompleteSpace Q]
  [TauCeti.IsCATZeroSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} {τ : ℝ → ℝ} {o m : Q}

omit [CompleteSpace Q] [TauCeti.IsCATZeroSpace Q] in
private lemma measurable_dist_pair_growth (q : Q) : Measurable fun y : Q ↦ dist y q :=
  (continuous_id.dist continuous_const).measurable

private lemma tauRightSecondDeriv_pos_of_lt_threshold {x : ℝ} (hx_pos : 0 < x)
    (hx : ENNReal.ofReal x < tauFlatThreshold τ) :
    tauRightSecondDeriv τ x ≠ 0 := by
  intro hz
  have hmem : ENNReal.ofReal x ∈
      {r : ℝ≥0∞ | ∃ y : ℝ, 0 < y ∧ ENNReal.ofReal y = r ∧ tauRightSecondDeriv τ y = 0} :=
    ⟨x, hx_pos, rfl, hz⟩
  rw [tauFlatThreshold_def] at hx
  exact not_le_of_gt hx (sInf_le hmem)

omit [CompleteSpace Q] in
/-- Corollary `cor:nonuniquetran`: if $\mathbb{P}(d(Y, m) < x_0) > 0$ where
$x_0 = \inf \{x > 0 \mid \tau'^\oplus(x) = 0\}$, then $m$ is the unique $\tau$-Fréchet mean of $Y$.
-/
theorem unique_transformedFrechetMean_of_lt_tauFlatThreshold (hY : Measurable Y)
    (hτ : IsClassS0Plus τ) (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P)
    (hm : IsTransformedFrechetMean τ P Y o m)
    (hpos : 0 < P.real {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ}) :
    (transformedFrechetMeans τ P Y o).Subsingleton ∧
      ∃! q : Q, IsTransformedFrechetMean τ P Y o q := by
  have hsub : (transformedFrechetMeans τ P Y o).Subsingleton := by
    intro p₁ hp₁ p₂ hp₂
    by_contra hp12
    have hm_mem : m ∈ transformedFrechetMeans τ P Y o := mem_transformedFrechetMeans_iff.2 hm
    have hp_neq_m : ∃ p ∈ transformedFrechetMeans τ P Y o, p ≠ m := by
      by_cases h1 : p₁ = m
      · exact ⟨p₂, hp₂, fun h ↦ hp12 (h1.trans h.symm)⟩
      · exact ⟨p₁, hp₁, h1⟩
    obtain ⟨p, hp_mem, hpm⟩ := hp_neq_m
    have hM_conv : IsGeodesicallyConvexSet (transformedFrechetMeans τ P Y o) :=
      isGeodesicallyConvexSet_transformedFrechetMeans hY hτ hint
    have hL_pos : 0 < dist m p := dist_pos.2 hpm.symm
    let E : ℕ → Set Ω :=
      fun n ↦ {ω | ENNReal.ofReal (dist (Y ω) m + 1 / (n + 1 : ℝ)) < tauFlatThreshold τ}
    have hE_mono : Monotone E := fun j k hjk ω hω ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by
      gcongr)) hω
    have hE_union : (⋃ n, E n) = {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ} := by
      ext ω
      simp only [mem_iUnion, mem_ofPred_eq, E]
      constructor
      · rintro ⟨n, hn⟩
        have h1n : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hn
      · intro hω
        rcases eq_top_or_lt_top (tauFlatThreshold τ) with htop | hfin
        · exact ⟨0, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
        · have hdiff : 0 < (tauFlatThreshold τ).toReal - dist (Y ω) m := by
            have := (ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg hfin.ne).1 hω
            linarith
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hdiff
          refine ⟨n, (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin.ne).2 ?_⟩
          linarith
    have hE_meas (n : ℕ) : MeasurableSet (E n) := by
      have hm_d : Measurable (fun ω ↦ ENNReal.ofReal (dist (Y ω) m + 1 / (n + 1 : ℝ))) :=
        ENNReal.continuous_ofReal.measurable.comp
          (((measurable_dist_pair_growth m).comp hY).add measurable_const)
      exact hm_d measurableSet_Iio
    have htend : Tendsto (fun n ↦ P.real (E n)) atTop
        (𝓝 (P.real {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ})) := by
      rw [← hE_union]
      have ht := tendsto_measure_iUnion_atTop (μ := P) hE_mono
      have hreal := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht
      simpa [Function.comp_def, Measure.real_def] using hreal
    obtain ⟨N, hN⟩ := ((htend.eventually (lt_mem_nhds hpos)).and
      (eventually_ge_atTop (Nat.ceil (1 / dist m p) + 1))).exists
    set t : ℝ := min (dist m p) (1 / (N + 1 : ℝ))
    have ht_pos : 0 < t := lt_min hL_pos (by positivity)
    have ht_le : t ≤ dist m p := min_le_left _ _
    set q := catZeroUnitGeodesic m p t
    have hqm : q ≠ m := by
      intro hqm
      have hd := (isUnitSpeedGeodesicOn_iff.1 (isUnitSpeedGeodesicOn_catZeroUnitGeodesic m p)).2
        t ⟨ht_pos.le, ht_le⟩ 0 (left_mem_Icc.2 hL_pos.le)
      rw [show catZeroUnitGeodesic m p t = q from rfl, hqm, catZeroUnitGeodesic_zero,
        dist_self, sub_zero, abs_of_pos ht_pos] at hd
      linarith
    have hq_mem : q ∈ transformedFrechetMeans τ P Y o :=
      (isGeodesicallyConvexSet_iff.1 hM_conv) m hm_mem p hp_mem hpm.symm t ⟨ht_pos.le, ht_le⟩
    have hint_z (z : Q) : Integrable (fun ω ↦ τ (dist (Y ω) z) - τ (dist (Y ω) o)) P :=
      integrable_tau_dist_sub hY hτ.toIsClassS hint z o
    have hzero_vq : varFunctional τ P Y m q ≤ 0 := by
      have hmq : varFunctional τ P Y o q ≤ varFunctional τ P Y o m :=
        (isTransformedFrechetMean_iff.1 (mem_transformedFrechetMeans_iff.1 hq_mem)).2 m
      have hsub := varFunctional_sub_eq (hint_z q) (hint_z m)
      linarith
    have hvi := varFunctional_ge_half_dist_sq_integral_tauRightSecondDeriv hY hτ hint hm q
    have h2d_int :
        Integrable (fun ω ↦ tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q))) P :=
      integrable_tauRightSecondDeriv_max_dist hY hτ.toIsClassS hqm
    have h2d_nonneg : ∀ ω, 0 ≤ tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q)) :=
      fun ω ↦ by
        have hpos_m : 0 < max (dist (Y ω) m) (dist (Y ω) q) := by
          have ht := dist_triangle m (Y ω) q
          rw [dist_comm m (Y ω)] at ht
          have hd : 0 < dist m q := dist_pos.2 hqm.symm
          linarith [le_max_left (dist (Y ω) m) (dist (Y ω) q),
            le_max_right (dist (Y ω) m) (dist (Y ω) q)]
        exact tauRightSecondDeriv_nonneg hτ.toIsClassS hpos_m
    have hint_zero : ∫ ω, tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q)) ∂P = 0 := by
      have hle0 : (1 / 2 : ℝ) * dist q m ^ 2 *
          (∫ ω, tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q)) ∂P) ≤ 0 :=
        hvi.trans hzero_vq
      have hge0 : 0 ≤ ∫ ω, tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q)) ∂P :=
        integral_nonneg h2d_nonneg
      have hqmsq : 0 < (1 / 2 : ℝ) * dist q m ^ 2 :=
        mul_pos (by norm_num) (sq_pos_of_pos (dist_pos.2 hqm))
      exact le_antisymm (nonpos_of_mul_nonpos_right hle0 hqmsq) hge0
    have hae_zero : ∀ᵐ ω ∂P,
        tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q)) = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ h2d_nonneg ω) h2d_int).1 hint_zero
    have hpos_E :
        (E N ∩ {ω | tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q)) = 0}).Nonempty := by
      let Z : Set Ω := {ω | tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q)) = 0}
      have hnull : P Zᶜ = 0 := ae_iff.1 hae_zero
      have hPE_pos : 0 < P (E N) := by
        rw [Measure.real_def] at hN
        exact (ENNReal.toReal_pos_iff.1 hN.1).1
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hsub_compl : E N ⊆ Zᶜ :=
        fun ω hω h0 ↦ (Set.eq_empty_iff_forall_notMem.1 hempty ω) ⟨hω, h0⟩
      exact hPE_pos.ne' (measure_mono_null hsub_compl hnull)
    obtain ⟨ω, hωE, hω0⟩ := hpos_E
    have hmax_pos : 0 < max (dist (Y ω) m) (dist (Y ω) q) := by
      have ht := dist_triangle m (Y ω) q
      rw [dist_comm m (Y ω)] at ht
      have hd : 0 < dist m q := dist_pos.2 hqm.symm
      linarith [le_max_left (dist (Y ω) m) (dist (Y ω) q),
        le_max_right (dist (Y ω) m) (dist (Y ω) q)]
    have hmax_le : max (dist (Y ω) m) (dist (Y ω) q) ≤ dist (Y ω) m + 1 / (N + 1 : ℝ) := by
      have hdmq : dist m q = t := by
        have hd := (isUnitSpeedGeodesicOn_iff.1 (isUnitSpeedGeodesicOn_catZeroUnitGeodesic m p)).2
          0 (left_mem_Icc.2 hL_pos.le) t ⟨ht_pos.le, ht_le⟩
        simpa [q, catZeroUnitGeodesic_zero, zero_sub, abs_neg, abs_of_pos ht_pos] using hd
      have htri := dist_triangle (Y ω) m q
      rw [hdmq] at htri
      exact max_le (by linarith [show (0 : ℝ) < 1 / (N + 1 : ℝ) by positivity])
        (by linarith [min_le_right (dist m p) (1 / (N + 1 : ℝ))])
    have hlt_thr : ENNReal.ofReal (max (dist (Y ω) m) (dist (Y ω) q)) < tauFlatThreshold τ :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hmax_le) hωE
    exact tauRightSecondDeriv_pos_of_lt_threshold hmax_pos hlt_thr hω0
  exact ⟨hsub, ⟨m, hm, fun q hq ↦
    hsub (mem_transformedFrechetMeans_iff.2 hq) (mem_transformedFrechetMeans_iff.2 hm)⟩⟩

/-- Corollary `cor:uniquetran`: if $\tau'^\oplus(x) > 0$ for all $x > 0$, then the $\tau$-Fréchet
mean is unique. -/
theorem unique_transformedFrechetMean_of_tauRightSecondDeriv_pos (hY : Measurable Y)
    (hτ : IsClassS0Plus τ) (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P)
    (h2d_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < tauRightSecondDeriv τ x) :
    (transformedFrechetMeans τ P Y o).Subsingleton ∧
      ∃! q : Q, IsTransformedFrechetMean τ P Y o q := by
  obtain ⟨m, hm⟩ := nonempty_transformedFrechetMeans hY hτ hint
  have htop : tauFlatThreshold τ = ⊤ := by
    rw [tauFlatThreshold_def]
    have hempty : {r : ℝ≥0∞ | ∃ x : ℝ, 0 < x ∧ ENNReal.ofReal x = r ∧
        tauRightSecondDeriv τ x = 0} = ∅ := by
      ext r
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx _ hz
      exact (h2d_pos x hx).ne' hz
    rw [hempty, sInf_empty]
  have hpos : 0 < P.real {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ} := by
    have huniv : {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ} = univ := by
      ext ω; simp [htop]
    rw [huniv, probReal_univ]; norm_num
  exact unique_transformedFrechetMean_of_lt_tauFlatThreshold hY hτ hint
    (mem_transformedFrechetMeans_iff.1 hm) hpos

omit [CompleteSpace Q] in
/-- Corollary `cor:varinequ`: near-mean polynomial lower / linear upper growth rates and
far-from-mean linear-in-$\tau$ two-sided bounds under $\mathbb{P}(d(Y, m) < x_0) > 0$. -/
theorem varFunctional_bounds_near_and_far (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P)
    (hm : IsTransformedFrechetMean τ P Y o m)
    (hpos : 0 < P.real {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ})
    {β : ℝ} (hβ_mem : β ∈ Ico (0 : ℝ) 1)
    (hβ : β = 0 ∨
      0 < Filter.liminf (fun x : ℝ ↦
        ENNReal.ofReal (tauRightSecondDeriv τ (2 * x) *
          P.real {ω | dist (Y ω) m ≤ x} / x ^ (-β))) (𝓝[>] 0)) :
    ∃ c₁ c₂ c₃ c₄ δ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < δ ∧
      (∀ q ∈ Metric.ball m δ,
        c₂ * dist q m ^ (2 - β) ≤ varFunctional τ P Y m q ∧
          varFunctional τ P Y m q ≤ c₁ * dist q m) ∧
      (∀ q ∈ (Metric.ball m δ)ᶜ,
        c₄ * τ (dist q m) ≤ varFunctional τ P Y m q ∧
          varFunctional τ P Y m q ≤ c₃ * τ (dist q m)) := by
  have hinner_low : ∃ δ₀ c₀ : ℝ, 0 < δ₀ ∧ 0 < c₀ ∧
      ∀ q ∈ Metric.ball m δ₀, c₀ * dist q m ^ (2 - β) ≤ varFunctional τ P Y m q := by
    rcases hβ with rfl | hlim
    · let E : ℕ → Set Ω :=
        fun n ↦ {ω | ENNReal.ofReal (dist (Y ω) m + 1 / (n + 1 : ℝ)) < tauFlatThreshold τ}
      have hE_mono : Monotone E := fun j k hjk ω hω ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by
        gcongr)) hω
      have hE_union : (⋃ n, E n) = {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ} := by
        ext ω
        simp only [mem_iUnion, mem_ofPred_eq, E]
        constructor
        · rintro ⟨n, hn⟩
          have h1n : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
          exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hn
        · intro hω
          rcases eq_top_or_lt_top (tauFlatThreshold τ) with htop | hfin
          · exact ⟨0, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
          · have hdiff : 0 < (tauFlatThreshold τ).toReal - dist (Y ω) m := by
              have := (ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg hfin.ne).1 hω
              linarith
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt hdiff
            refine ⟨n, (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin.ne).2 ?_⟩
            linarith
      have htend_E : Tendsto (fun n ↦ P.real (E n)) atTop
          (𝓝 (P.real {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ})) := by
        rw [← hE_union]
        have ht := tendsto_measure_iUnion_atTop (μ := P) hE_mono
        simpa [Function.comp_def, Measure.real_def] using
          (ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht
      obtain ⟨N, hN_pos⟩ := (htend_E.eventually (lt_mem_nhds hpos)).exists
      set η : ℝ := 1 / (N + 1 : ℝ)
      have hη_pos : 0 < η := by positivity
      set δ₀ : ℝ := η / 2
      have hδ₀_pos : 0 < δ₀ := half_pos hη_pos
      have hm_E : MeasurableSet (E N) :=
        (ENNReal.continuous_ofReal.measurable.comp
          (((measurable_dist_pair_growth m).comp hY).add measurable_const)) measurableSet_Iio
      obtain ⟨S, B, hS_meas, hS_pos, hB_pos, hthr_lt, hS_bound⟩ :
          ∃ (S : Set Ω) (B : ℝ), MeasurableSet S ∧ 0 < P.real S ∧ 0 < B ∧
            ENNReal.ofReal B < tauFlatThreshold τ ∧
            ∀ ω ∈ S, dist (Y ω) m + δ₀ ≤ B := by
        rcases eq_or_ne (tauFlatThreshold τ) ⊤ with htop | hne
        · let F : ℕ → Set Ω := fun k ↦ E N ∩ {ω | dist (Y ω) m ≤ (k : ℝ)}
          have hF_mono : Monotone F := fun i j hij ω hω ↦ by
            simp only [F, mem_inter_iff, mem_ofPred_eq] at hω ⊢
            exact ⟨hω.1, hω.2.trans (Nat.cast_le.2 hij)⟩
          have hF_union : (⋃ k, F k) = E N := by
            ext ω; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, F]
            refine ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ?_⟩
            obtain ⟨k, hk⟩ := exists_nat_ge (dist (Y ω) m)
            exact ⟨k, h, hk⟩
          have htend_F : Tendsto (fun k ↦ P.real (F k)) atTop (𝓝 (P.real (E N))) := by
            rw [← hF_union]
            have ht := tendsto_measure_iUnion_atTop (μ := P) hF_mono
            simpa [Function.comp_def, Measure.real_def] using
              (ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht
          obtain ⟨K', hK'_pos⟩ := (htend_F.eventually (lt_mem_nhds (half_lt_self hN_pos))).exists
          have hFK_pos : 0 < P.real (F K') := (half_pos hN_pos).trans hK'_pos
          have hm_K : MeasurableSet {ω | dist (Y ω) m ≤ (K' : ℝ)} :=
            measurableSet_le ((measurable_dist_pair_growth m).comp hY) measurable_const
          refine ⟨F K', (K' : ℝ) + η, hm_E.inter hm_K, hFK_pos, by positivity, ?_, fun ω hω ↦ ?_⟩
          · rw [htop]; exact ENNReal.ofReal_lt_top
          · have hωK : dist (Y ω) m ≤ (K' : ℝ) := hω.2
            dsimp [δ₀]; linarith
        · have hE_ne : (E N).Nonempty := by
            by_contra hne_e
            rw [not_nonempty_iff_eq_empty] at hne_e
            simp [hne_e] at hN_pos
          obtain ⟨ω₀, hω₀⟩ := hE_ne
          have hlt₀ : dist (Y ω₀) m + η < (tauFlatThreshold τ).toReal :=
            (ENNReal.ofReal_lt_iff_lt_toReal (add_nonneg dist_nonneg hη_pos.le) hne).1 hω₀
          have hη_lt : η < (tauFlatThreshold τ).toReal := by
            linarith [dist_nonneg (x := Y ω₀) (y := m)]
          set B := (tauFlatThreshold τ).toReal - η / 2
          have hB_pos : 0 < B := by dsimp [B]; linarith
          refine ⟨E N, B, hm_E, hN_pos, hB_pos, ?_, fun ω hω ↦ ?_⟩
          · rw [ENNReal.ofReal_lt_iff_lt_toReal hB_pos.le hne]
            dsimp [B]; linarith
          · have hltω : dist (Y ω) m + η < (tauFlatThreshold τ).toReal :=
              (ENNReal.ofReal_lt_iff_lt_toReal (add_nonneg dist_nonneg hη_pos.le) hne).1 hω
            dsimp [B, δ₀]; linarith
      have h2d_pos : 0 < tauRightSecondDeriv τ B := by
        have hne0 := tauRightSecondDeriv_pos_of_lt_threshold hB_pos hthr_lt
        exact lt_of_le_of_ne (tauRightSecondDeriv_nonneg hτ.toIsClassS hB_pos) (Ne.symm hne0)
      refine ⟨δ₀, (1 / 2 : ℝ) * tauRightSecondDeriv τ B * P.real S,
        hδ₀_pos, by positivity, fun q hq ↦ ?_⟩
      by_cases hqm : q = m
      · subst hqm; simp [varFunctional_def]
      have hvi := varFunctional_ge_half_dist_sq_integral_tauRightSecondDeriv hY hτ hint hm q
      have h2d_int :
          Integrable (fun ω ↦ tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q))) P :=
        integrable_tauRightSecondDeriv_max_dist hY hτ.toIsClassS hqm
      have h2d_nn : ∀ ω, 0 ≤ tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q)) :=
        fun ω ↦ by
          have hpos_m : 0 < max (dist (Y ω) m) (dist (Y ω) q) := by
            have ht := dist_triangle m (Y ω) q; rw [dist_comm m (Y ω), dist_comm m q] at ht
            have hd : 0 < dist q m := dist_pos.2 hqm
            linarith [le_max_left (dist (Y ω) m) (dist (Y ω) q),
              le_max_right (dist (Y ω) m) (dist (Y ω) q)]
          exact tauRightSecondDeriv_nonneg hτ.toIsClassS hpos_m
      have hset_ge : P.real S * tauRightSecondDeriv τ B ≤
          ∫ ω, tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q)) ∂P := by
        have h1 : P.real S * tauRightSecondDeriv τ B =
            ∫ _ in S, tauRightSecondDeriv τ B ∂P := by
          rw [setIntegral_const, smul_eq_mul]
        have h2 : (∫ _ in S, tauRightSecondDeriv τ B ∂P) ≤
            ∫ ω in S, tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q)) ∂P := by
          refine setIntegral_mono_on (integrable_const _).integrableOn h2d_int.integrableOn
            hS_meas fun ω hω ↦ ?_
          have hmax_pos : 0 < max (dist (Y ω) m) (dist (Y ω) q) := by
            have ht := dist_triangle m (Y ω) q; rw [dist_comm m (Y ω), dist_comm m q] at ht
            have hd : 0 < dist q m := dist_pos.2 hqm
            linarith [le_max_left (dist (Y ω) m) (dist (Y ω) q),
              le_max_right (dist (Y ω) m) (dist (Y ω) q)]
          have hmax_le : max (dist (Y ω) m) (dist (Y ω) q) ≤ B := by
            have hq_ball : dist q m < δ₀ := Metric.mem_ball.1 hq
            have hYm : dist (Y ω) m + δ₀ ≤ B := hS_bound ω hω
            have htri := dist_triangle (Y ω) m q
            rw [dist_comm m q] at htri
            exact max_le (by linarith [hδ₀_pos]) (by linarith)
          exact tauRightSecondDeriv_antitoneOn hτ.toIsClassS (mem_Ioi.2 hmax_pos)
            (mem_Ioi.2 hB_pos) hmax_le
        have h3 := setIntegral_le_integral (s := S) h2d_int (ae_of_all P h2d_nn)
        linarith
      simp only [sub_zero, Real.rpow_two]
      have hhalf_nn : 0 ≤ (1 / 2 : ℝ) * dist q m ^ 2 := by positivity
      have hle_mul := mul_le_mul_of_nonneg_left hset_ge hhalf_nn
      nlinarith
    · set L := Filter.liminf (fun x : ℝ ↦
        ENNReal.ofReal (tauRightSecondDeriv τ (2 * x) *
          P.real {ω | dist (Y ω) m ≤ x} / x ^ (-β))) (𝓝[>] 0)
      obtain ⟨c, hc_pos, hc_lt⟩ : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c < L := by
        rcases eq_top_or_lt_top L with htop | hfin
        · exact ⟨1, one_pos, htop ▸ ENNReal.ofReal_lt_top⟩
        · have hL_pos : 0 < L.toReal := (ENNReal.toReal_pos_iff.2 ⟨hlim, hfin⟩)
          refine ⟨L.toReal / 2, half_pos hL_pos, ?_⟩
          exact (ENNReal.ofReal_lt_iff_lt_toReal (half_pos hL_pos).le hfin.ne).2 (by linarith)
      have hev := Filter.eventually_lt_of_lt_liminf hc_lt
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hev
      refine ⟨δ₀, c / 2, hδ₀_pos, half_pos hc_pos, fun q hq ↦ ?_⟩
      by_cases hqm : q = m
      · subst hqm; rw [dist_self, Real.zero_rpow (by linarith [hβ_mem.2]), mul_zero]
        simp [varFunctional_def]
      have hqm_pos : 0 < dist q m := dist_pos.2 hqm
      have hq_ball : dist q m < δ₀ := Metric.mem_ball.1 hq
      have hq_ev := hδ₀ (by simpa [Real.dist_eq, abs_of_pos hqm_pos] using hq_ball) hqm_pos
      have hc_le : c ≤ tauRightSecondDeriv τ (2 * dist q m) *
          P.real {ω | dist (Y ω) m ≤ dist q m} / dist q m ^ (-β) :=
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc_pos.le).1 hq_ev).le
      have hpow_pos : 0 < dist q m ^ (-β) := Real.rpow_pos_of_pos hqm_pos (-β)
      have hmul : c * dist q m ^ (-β) ≤ tauRightSecondDeriv τ (2 * dist q m) *
          P.real {ω | dist (Y ω) m ≤ dist q m} := (le_div_iff₀ hpow_pos).1 hc_le
      have hvi := varFunctional_ge_half_dist_sq_integral_tauRightSecondDeriv hY hτ hint hm q
      have h2d_int :
          Integrable (fun ω ↦ tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q))) P :=
        integrable_tauRightSecondDeriv_max_dist hY hτ.toIsClassS hqm
      have h2d_nn : ∀ ω, 0 ≤ tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q)) :=
        fun ω ↦ by
          have hpos_m : 0 < max (dist (Y ω) m) (dist (Y ω) q) := by
            have ht := dist_triangle m (Y ω) q
            rw [dist_comm m (Y ω), dist_comm m q] at ht
            linarith [hqm_pos, le_max_left (dist (Y ω) m) (dist (Y ω) q),
              le_max_right (dist (Y ω) m) (dist (Y ω) q)]
          exact tauRightSecondDeriv_nonneg hτ.toIsClassS hpos_m
      have hS_meas : MeasurableSet {ω | dist (Y ω) m ≤ dist q m} :=
        measurableSet_le ((measurable_dist_pair_growth m).comp hY) measurable_const
      have hset_ge : P.real {ω | dist (Y ω) m ≤ dist q m} * tauRightSecondDeriv τ (2 * dist q m) ≤
          ∫ ω, tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q)) ∂P := by
        have h1 : P.real {ω | dist (Y ω) m ≤ dist q m} * tauRightSecondDeriv τ (2 * dist q m) =
            ∫ _ in {ω | dist (Y ω) m ≤ dist q m}, tauRightSecondDeriv τ (2 * dist q m) ∂P := by
          rw [setIntegral_const, smul_eq_mul]
        have h2 : (∫ _ in {ω | dist (Y ω) m ≤ dist q m}, tauRightSecondDeriv τ (2 * dist q m) ∂P) ≤
            ∫ ω in {ω | dist (Y ω) m ≤ dist q m},
              tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q)) ∂P := by
          refine setIntegral_mono_on (integrable_const _).integrableOn h2d_int.integrableOn
            hS_meas fun ω hω ↦ ?_
          have hmax_pos : 0 < max (dist (Y ω) m) (dist (Y ω) q) := by
            have ht := dist_triangle m (Y ω) q
            rw [dist_comm m (Y ω), dist_comm m q] at ht
            linarith [hqm_pos, le_max_left (dist (Y ω) m) (dist (Y ω) q),
              le_max_right (dist (Y ω) m) (dist (Y ω) q)]
          have hω' : dist (Y ω) m ≤ dist q m := hω
          have hmax_le : max (dist (Y ω) m) (dist (Y ω) q) ≤ 2 * dist q m := by
            have htri := dist_triangle (Y ω) m q
            rw [dist_comm m q] at htri
            exact max_le (by linarith [hqm_pos]) (by linarith)
          exact tauRightSecondDeriv_antitoneOn hτ.toIsClassS (mem_Ioi.2 hmax_pos)
            (mem_Ioi.2 (by positivity)) hmax_le
        have h3 := setIntegral_le_integral (s := {ω | dist (Y ω) m ≤ dist q m}) h2d_int
          (ae_of_all P h2d_nn)
        linarith
      have hrpow_eq : dist q m ^ 2 * dist q m ^ (-β) = dist q m ^ (2 - β) := by
        rw [← Real.rpow_two (dist q m), ← Real.rpow_add hqm_pos, sub_eq_add_neg]
      calc c / 2 * dist q m ^ (2 - β)
          = (1 / 2 : ℝ) * dist q m ^ 2 * (c * dist q m ^ (-β)) := by rw [← hrpow_eq]; ring
        _ ≤ (1 / 2 : ℝ) * dist q m ^ 2 * (P.real {ω | dist (Y ω) m ≤ dist q m} *
              tauRightSecondDeriv τ (2 * dist q m)) :=
            mul_le_mul_of_nonneg_left (hmul.trans (mul_comm _ _).le) (by positivity)
        _ ≤ (1 / 2 : ℝ) * dist q m ^ 2 *
              (∫ ω, tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q)) ∂P) := by
            gcongr
        _ ≤ varFunctional τ P Y m q := hvi
  have hint_m' : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) m)) P :=
    (integrable_tauDeriv_iff hY hτ.toIsClassS o).1 hint m
  obtain ⟨δ₀, c₀, hδ₀_pos, hc₀_pos, hc₀⟩ := hinner_low
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    eventually_varFunctional_div_dist_le hY hτ hint m 1 one_pos
  obtain ⟨δ₂, hδ₂⟩ :=
    varFunctional_div_tau_abs_sub_one_le hY hτ hint_m' m (by norm_num : (0 : ℝ) < 1 / 2)
  set δ := min δ₀ δ₁
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
  set R := max δ δ₂
  have hR_pos : 0 < R := lt_of_lt_of_le hδ_pos (le_max_left δ δ₂)
  set Iₘ := ∫ ω, tauDeriv τ (dist (Y ω) m) ∂P
  have hIₘ_nn : 0 ≤ Iₘ :=
    integral_nonneg fun ω ↦ tauDeriv_nonneg hτ.toIsClassS _ (mem_Ici.2 dist_nonneg)
  set c₁ := Iₘ + 1
  have hc₁_pos : 0 < c₁ := by linarith
  set c₂ := c₀
  have hc₂_pos : 0 < c₂ := hc₀_pos
  have hτδ_pos : 0 < τ δ := pos_of_isClassS0Plus hτ hδ_pos
  have hτR_pos : 0 < τ R := pos_of_isClassS0Plus hτ hR_pos
  set c₃ := max 2 (R * (Iₘ + tauDeriv τ (R / 2)) / τ δ)
  have hc₃_pos : 0 < c₃ := by positivity
  set c₄ := min (1 / 2) (2 * (c₀ * (δ / 2) ^ (2 - β)) / τ R)
  have hgap_c₄ : 0 < c₀ * (δ / 2) ^ (2 - β) :=
    mul_pos hc₀_pos (Real.rpow_pos_of_pos (half_pos hδ_pos) _)
  have hc₄_pos : 0 < c₄ := lt_min (by norm_num) (by positivity)
  refine ⟨c₁, c₂, c₃, c₄, δ, hc₁_pos, hc₂_pos, hc₃_pos, hc₄_pos, hδ_pos, ?_, ?_⟩
  · intro q hq
    refine ⟨hc₀ q (Metric.ball_subset_ball (min_le_left _ _) hq), ?_⟩
    by_cases hqm : q = m
    · subst hqm; simp [varFunctional_def]
    have hq_δ1 : q ∈ Metric.ball m δ₁ \ {m} :=
      ⟨Metric.ball_subset_ball (min_le_right _ _) hq, hqm⟩
    have hdiv := hδ₁ q hq_δ1
    exact (div_le_iff₀ (dist_pos.2 hqm)).1 hdiv
  · intro q hq
    have hq_ge : δ ≤ dist q m := by simpa [Metric.mem_ball] using hq
    have hq_pos : 0 < dist q m := hδ_pos.trans_le hq_ge
    have hτq_pos : 0 < τ (dist q m) := pos_of_isClassS0Plus hτ hq_pos
    rcases le_or_gt R (dist q m) with hR_le | hR_gt
    · have hδ₂_le : δ₂ ≤ dist q m := (le_max_right δ δ₂).trans hR_le
      have habs := abs_le.1 (hδ₂ q hδ₂_le)
      have hlo : (1 / 2 : ℝ) * τ (dist q m) ≤ varFunctional τ P Y m q :=
        (le_div_iff₀ hτq_pos).1 (by linarith [habs.1])
      have hhi : varFunctional τ P Y m q ≤ 2 * τ (dist q m) := by
        have h32 : varFunctional τ P Y m q ≤ (3 / 2 : ℝ) * τ (dist q m) :=
          (div_le_iff₀ hτq_pos).1 (by linarith [habs.2])
        linarith
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hτq_pos.le).trans hlo,
        hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hτq_pos.le)⟩
    · have hτq_ge : τ δ ≤ τ (dist q m) :=
        hτ.mono (mem_Ici.2 hδ_pos.le) (mem_Ici.2 hq_pos.le) hq_ge
      have hτq_le : τ (dist q m) ≤ τ R :=
        hτ.mono (mem_Ici.2 hq_pos.le) (mem_Ici.2 hR_pos.le) hR_gt.le
      have hup_abs : varFunctional τ P Y m q ≤ R * (Iₘ + tauDeriv τ (R / 2)) := by
        have h1 := (abs_varFunctional_le_varAbsDist τ P Y m q).trans
          (varAbsDist_le hY hτ.toIsClassS hint_m' q m)
        rw [dist_self, add_zero] at h1
        have h2 : tauDeriv τ (dist q m / 2) ≤ tauDeriv τ (R / 2) :=
          tauDeriv_monotoneOn hτ.toIsClassS (mem_Ici.2 (div_nonneg hq_pos.le zero_le_two))
            (mem_Ici.2 (div_nonneg hR_pos.le zero_le_two)) (by linarith)
        have hIm_add : 0 ≤ Iₘ + tauDeriv τ (dist q m / 2) :=
          add_nonneg hIₘ_nn (tauDeriv_nonneg hτ.toIsClassS _
            (mem_Ici.2 (div_nonneg hq_pos.le zero_le_two)))
        have h3 : dist q m * (Iₘ + tauDeriv τ (dist q m / 2)) ≤ R * (Iₘ + tauDeriv τ (R / 2)) :=
          mul_le_mul hR_gt.le (by linarith) hIm_add hR_pos.le
        exact (le_abs_self _).trans (h1.trans h3)
      have hup_mul : varFunctional τ P Y m q ≤ c₃ * τ (dist q m) := by
        have h1 : R * (Iₘ + tauDeriv τ (R / 2)) ≤
            (R * (Iₘ + tauDeriv τ (R / 2)) / τ δ) * τ (dist q m) := by
          rw [mul_comm (_ / τ δ), ← mul_div_assoc, le_div_iff₀ hτδ_pos]
          have hImR : 0 ≤ R * (Iₘ + tauDeriv τ (R / 2)) :=
            mul_nonneg hR_pos.le (add_nonneg hIₘ_nn (tauDeriv_nonneg hτ.toIsClassS _
              (mem_Ici.2 (div_nonneg hR_pos.le zero_le_two))))
          nlinarith
        exact hup_abs.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hτq_pos.le))
      have hqm_ne : q ≠ m := (dist_pos.1 hq_pos)
      set γ := catZeroUnitGeodesic m q
      set p := γ (δ / 2)
      have hdmq_ge : δ / 2 ≤ dist m q := by rw [dist_comm m q]; linarith
      have hp_dist : dist p m = δ / 2 := by
        have hd := (isUnitSpeedGeodesicOn_iff.1
          (isUnitSpeedGeodesicOn_catZeroUnitGeodesic m q)).2 (δ / 2)
          ⟨(half_pos hδ_pos).le, hdmq_ge⟩ 0 (left_mem_Icc.2 dist_nonneg)
        simpa [γ, p, catZeroUnitGeodesic_zero, sub_zero, abs_of_pos (half_pos hδ_pos)] using hd
      have hp_ball : p ∈ Metric.ball m δ := by
        rw [Metric.mem_ball, hp_dist]
        linarith
      have hp_lo := hc₀ p (Metric.ball_subset_ball (min_le_left _ _) hp_ball)
      rw [hp_dist] at hp_lo
      have hv_conv := (isGeodesicallyConvexFun_iff.1
        (varFunctional_isGeodesicallyConvexFun hY hτ hint)) m q hqm_ne.symm
      set θ : ℝ := (δ / 2) / dist q m
      have hθ0 : 0 ≤ θ := div_nonneg (half_pos hδ_pos).le hq_pos.le
      have hθ1 : 0 ≤ 1 - θ := sub_nonneg.2 ((div_le_one hq_pos).2 (by linarith))
      have hconv := hv_conv.2 (left_mem_Icc.2 (by rw [dist_comm]; exact hq_pos.le))
        (right_mem_Icc.2 (by rw [dist_comm]; exact hq_pos.le)) hθ1 hθ0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add] at hconv
      have hθL : θ * dist m q = δ / 2 := by
        dsimp [θ]; rw [dist_comm m q, div_mul_cancel₀ _ hq_pos.ne']
      rw [hθL, catZeroUnitGeodesic_zero, catZeroUnitGeodesic_dist] at hconv
      change varFunctional τ P Y o p ≤
        (1 - θ) * varFunctional τ P Y o m + θ * varFunctional τ P Y o q at hconv
      have hint_all (z : Q) : Integrable (fun ω ↦ τ (dist (Y ω) z) - τ (dist (Y ω) o)) P :=
        integrable_tau_dist_sub hY hτ.toIsClassS hint z o
      have hconv' : varFunctional τ P Y m p ≤ θ * varFunctional τ P Y m q := by
        have hp_eq := varFunctional_sub_eq (hint_all p) (hint_all m)
        have hq_eq := varFunctional_sub_eq (hint_all q) (hint_all m)
        have halg : (1 - θ) * varFunctional τ P Y o m + θ * varFunctional τ P Y o q =
            varFunctional τ P Y o m + θ * (varFunctional τ P Y o q - varFunctional τ P Y o m) :=
          by ring
        rw [halg, ← hq_eq] at hconv
        linarith
      have hlo_q : (dist q m / (δ / 2)) * (c₀ * (δ / 2) ^ (2 - β)) ≤ varFunctional τ P Y m q := by
        have hθ_pos : 0 < θ := div_pos (half_pos hδ_pos) hq_pos
        have hle1 : c₀ * (δ / 2) ^ (2 - β) ≤ θ * varFunctional τ P Y m q := hp_lo.trans hconv'
        have hle2 := (div_le_iff₀' hθ_pos).2 hle1
        have hdiv_eq : (c₀ * (δ / 2) ^ (2 - β)) / θ =
            (dist q m / (δ / 2)) * (c₀ * (δ / 2) ^ (2 - β)) := by
          dsimp [θ]; field_simp [(half_pos hδ_pos).ne', hq_pos.ne']
        linarith
      have h_ge_2 : (2 : ℝ) * (c₀ * (δ / 2) ^ (2 - β)) ≤ varFunctional τ P Y m q := by
        have hratio : 2 ≤ dist q m / (δ / 2) := by
          rw [le_div_iff₀ (half_pos hδ_pos)]; linarith
        exact (mul_le_mul_of_nonneg_right hratio hgap_c₄.le).trans hlo_q
      have h_ge_c₄ : c₄ * τ (dist q m) ≤ varFunctional τ P Y m q := by
        have h1 : c₄ ≤ 2 * (c₀ * (δ / 2) ^ (2 - β)) / τ R := min_le_right _ _
        have h2 : c₄ * τ (dist q m) ≤
            (2 * (c₀ * (δ / 2) ^ (2 - β)) / τ R) * τ R :=
          mul_le_mul h1 hτq_le hτq_pos.le (by positivity)
        rw [div_mul_cancel₀ _ hτR_pos.ne'] at h2
        exact h2.trans h_ge_2
      exact ⟨h_ge_c₄, hup_mul⟩

omit [CompleteSpace Q] in
/-- Theorem `thm:point:convex`: if $\tau \in \mathcal{S}_0^+$ has $\tau'(0) = 0$ and
$\mathbb{E}[\tau'(d(Y, o))] < \infty$, then for every $\tau$-Fréchet mean $m$ and every $q \in
\mathcal{Q}$,
$$\mathbb{E}[\tau(d(Y, q)) - \tau(d(Y, m))] \ge \tau(d(q, m)) \mathbb{P}(Y = m).$$ -/
theorem varFunctional_ge_tau_mul_prob_eq_mean (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hderiv0 : tauDeriv τ 0 = 0) (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P)
    (hm : IsTransformedFrechetMean τ P Y o m) (q : Q) :
    τ (dist q m) * P.real {ω | Y ω = m} ≤ varFunctional τ P Y m q := by
  by_cases hqm : q = m
  · subst hqm; simp [varFunctional_def, hτ.map_zero]
  set L := dist q m
  have hL_pos : 0 < L := dist_pos.2 hqm
  set γ := catZeroUnitGeodesic m q
  have hγ_geod : IsUnitSpeedGeodesicOn γ (Icc 0 (dist m q)) :=
    isUnitSpeedGeodesicOn_catZeroUnitGeodesic m q
  let A : Set Ω := {ω | Y ω = m}
  have hA : MeasurableSet A := hY (measurableSet_singleton m)
  let f₁ : ℝ → ℝ := fun t ↦ τ t * P.real A
  let f₂ : ℝ → ℝ := fun t ↦
    ∫ ω in Aᶜ, (τ (dist (Y ω) (γ t)) - τ (dist (Y ω) m)) ∂P
  have hint_z (z : Q) : Integrable (fun ω ↦ τ (dist (Y ω) z) - τ (dist (Y ω) o)) P :=
    integrable_tau_dist_sub hY hτ.toIsClassS hint z o
  have hint_m (z : Q) : Integrable (fun ω ↦ τ (dist (Y ω) z) - τ (dist (Y ω) m)) P :=
    ((hint_z z).sub (hint_z m)).congr (ae_of_all P fun ω ↦ by dsimp; ring)
  have hsplit (t : ℝ) (ht : t ∈ Icc 0 L) :
      varFunctional τ P Y m (γ t) = f₁ t + f₂ t := by
    rw [varFunctional_def, ← integral_add_compl hA (hint_m (γ t))]
    have hcon : EqOn (fun ω ↦ τ (dist (Y ω) (γ t)) - τ (dist (Y ω) m)) (fun _ ↦ τ t) A := by
      intro ω (hω : Y ω = m)
      dsimp only
      have hd : dist m (γ t) = t := by
        have hd' := (isUnitSpeedGeodesicOn_iff.1 hγ_geod).2 0 (left_mem_Icc.2 dist_nonneg) t
          (by rw [dist_comm]; exact ht)
        simpa [γ, catZeroUnitGeodesic_zero, zero_sub, abs_neg, abs_of_nonneg ht.1] using hd'
      rw [hω, dist_self, hτ.map_zero, sub_zero, hd]
    rw [setIntegral_congr_fun hA hcon, setIntegral_const, smul_eq_mul, mul_comm (P.real A)]
  have hf₂_conv : ConvexOn ℝ (Icc 0 L) f₂ := by
    refine ⟨convex_Icc 0 L, fun s hs t ht a b ha hb hab ↦ ?_⟩
    have hpt : ∀ ω, τ (dist (Y ω) (γ (a • s + b • t))) - τ (dist (Y ω) m) ≤
        a * (τ (dist (Y ω) (γ s)) - τ (dist (Y ω) m)) +
          b * (τ (dist (Y ω) (γ t)) - τ (dist (Y ω) m)) := fun ω ↦ by
      have hgc := isGConvexOn_dist_geodesic hγ_geod (Y ω)
      have hconv := convexOn_comp_of_isClassS hτ.toIsClassS (convex_Icc 0 (dist m q))
        (convexOn_of_isGConvexOn (convex_Icc 0 (dist m q)) hgc) (nonneg_of_isGConvexOn hgc)
      have hcs : s ∈ Icc 0 (dist m q) := by rw [dist_comm]; exact hs
      have hct : t ∈ Icc 0 (dist m q) := by rw [dist_comm]; exact ht
      have hc := hconv.2 hcs hct ha hb hab
      simp only [Function.comp_apply, smul_eq_mul] at hc ⊢
      have h1 : (a + b) * τ (dist (Y ω) m) = τ (dist (Y ω) m) := by
        rw [show a + b = 1 from hab, one_mul]
      linarith
    have hm_set := setIntegral_mono_on (hint_m (γ (a • s + b • t))).integrableOn
      (((hint_m (γ s)).const_mul a).add ((hint_m (γ t)).const_mul b)).integrableOn hA.compl
      fun ω _ ↦ hpt ω
    simp only [Pi.add_apply] at hm_set
    rw [integral_add ((hint_m (γ s)).const_mul a).integrableOn
      ((hint_m (γ t)).const_mul b).integrableOn,
      integral_const_mul, integral_const_mul] at hm_set
    exact hm_set
  have hf₂_zero : f₂ 0 = 0 := by simp [f₂, γ, catZeroUnitGeodesic_zero]
  have hf₁_lim : Tendsto (fun t : ℝ ↦ f₁ t / t) (𝓝[>] 0) (𝓝 0) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.1
      (hasRightDerivAt_iff.1 (hasRightDerivAt_zero_of_isClassS hτ.toIsClassS))
    rw [sdiff_singleton_eq_self self_notMem_Ioi, hderiv0] at hs
    have hsl : Tendsto (fun t : ℝ ↦ (τ t / t) * P.real A) (𝓝[>] 0) (𝓝 (0 * P.real A)) :=
      (hs.congr (fun t ↦ by simp [slope_def_field, hτ.map_zero])).mul_const (P.real A)
    rw [zero_mul] at hsl
    exact hsl.congr fun t ↦ by dsimp [f₁]; ring
  have hf₂_nn : 0 ≤ f₂ L := by
    by_contra! hf₂_neg
    have hneg_lt : f₂ L / L < 0 := div_neg_of_neg_of_pos hf₂_neg hL_pos
    have hslope_le : ∀ t ∈ Ioo 0 L, f₂ t / t ≤ f₂ L / L := fun t ht ↦ by
      have hc := hf₂_conv.2 (left_mem_Icc.2 hL_pos.le) (right_mem_Icc.2 hL_pos.le)
        (sub_nonneg.2 ((div_le_one hL_pos).2 ht.2.le)) (div_nonneg ht.1.le hL_pos.le) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hL_pos.ne',
        hf₂_zero] at hc
      have hdiv : (t / L * f₂ L) / t = f₂ L / L := by field_simp [ht.1.ne', hL_pos.ne']
      rw [← hdiv]
      exact div_le_div_of_nonneg_right hc ht.1.le
    have hsum_nn : ∀ t ∈ Ioo 0 L, 0 ≤ f₁ t / t + f₂ t / t := fun t ht ↦ by
      have h0 := (isTransformedFrechetMean_iff_zero_le hint_z).1 hm (γ t)
      rw [hsplit t ⟨ht.1.le, ht.2.le⟩] at h0
      rw [← add_div]
      exact div_nonneg h0 ht.1.le
    have hf₁_neg_ev : ∀ᶠ t in 𝓝[>] 0, f₂ L / L / 2 < -(f₁ t / t) := by
      have hlim := hf₁_lim.neg
      rw [neg_zero] at hlim
      exact hlim.eventually (lt_mem_nhds (by linarith))
    obtain ⟨t, h1, h2⟩ := (hf₁_neg_ev.and (Ioo_mem_nhdsGT hL_pos)).exists
    have h3 := hslope_le t h2
    have h4 := hsum_nn t h2
    linarith
  have hL_eq : γ L = q := by
    dsimp [γ, L]; rw [dist_comm q m]; exact catZeroUnitGeodesic_dist m q
  have hsp := hsplit L ⟨hL_pos.le, le_rfl⟩
  rw [hL_eq] at hsp
  dsimp [f₁, L] at hsp hf₂_nn
  linarith

end UniquenessRatesAndPointMass

end

end Papers.arxiv_2310_13668
