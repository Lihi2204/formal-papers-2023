/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Danlin Li, "Some
   primal-dual theory for subgradient methods for strongly convex optimization",
   arXiv:2305.17323, https://arxiv.org/abs/2305.17323, DOI:
   https://doi.org/10.1007/s10107-025-02201-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17323.DualInduction

/-!
# Primal–Dual Convergence Guarantees (`prop:slater-ratio` & `thm:super-rate`) (`arXiv:2305.17323`)

Formalizes the main primal–dual convergence theorems from Section 3.1–3.2 of Grimmer–Li
(*Some Primal-Dual Theory for Subgradient Methods for Strongly Convex Optimization*):

1. **Cutoff finiteness & relaxed-objective lower boundedness**:
   `bddAbove_cutoff_of_tendsto_zero`, `bddBelow_relaxedObj`, `sInf_range_relaxedObj_le_self`,
   and `integrable_feasibleDualWeight`.
2. **Expected feasible dual-weight ratio (`prop:slater-ratio`, `super-results.tex:315–319`)**:
   `expect_feasibleDualWeight_ge`, `expect_feasibleDualWeight_div_totalDualWeight_ge`, and
   deterministic positivity `feasibleDualWeight_pos_of_det`.
3. **Main primal–dual convergence guarantee (`thm:super-rate`, `super-results.tex:322–328`)**:
   - unconditional unnormalized residual bound `unnorm_primalDual_rate`,
   - weighted gap convergence `primalDual_rate_of_feasibleDualWeight_pos` (plus corollaries
     `primalDual_rate_of_x0_feasible` and `primalDual_rate_unconstrained`),
   - deterministic constrained rate `primalDual_rate_deterministic_of_slater`.
4. **Asymptotic primal–dual convergence (`super-results.tex:348–353`, Remark 5)**:
   `tendsto_totalDualWeight_atTop_of_ratio`, `tendsto_primalDualGap_and_distSq_zero`.
5. **`[Nontrivial H]` witness (`exists_slater_and_primalDual_rate_witness`)**:
   strictly constrained `m = 1` instance with infeasible start `s x₀ ≠ 0`, `0 < C₀`,
   `feasibleDualWeight / totalDualWeight = 1 / 2`, and `0 < dualGap`.

## Source correspondence
Section 3.1 (`prop:slater-ratio`, `thm:super-rate`), Section 3.1 Remark 5, and Section 3.2
(`523–554`) of `super-results.tex`.

## Implementation notes
* In the proof of `prop:slater-ratio` (`super-results.tex:528–531`), splitting
  `(L₁ α_k - 2) E[δ_k] = (L₁ α_k - 1) E[δ_k] - E[max δ_k 0] - E[min δ_k 0]` establishes
  `prop:slater-ratio` directly under `(eq:C0)`.
* Following `super-results.tex:312, 321` (which requires positive feasible dual weight for
  `primalGap` and `dualGap`), we provide both the unconditional unnormalized bound
  `unnorm_primalDual_rate` and the feasibility-guarded `primalDual_rate_of_feasibleDualWeight_pos`
  with its feasible-start and unconstrained corollaries.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2305_17323

open Optimization

/-! ### 1. Cutoff finiteness, relaxed-objective bounds, and measurable weights -/

section Helpers

/-- Any stepsize sequence converging to `0` makes `{k | 1 < L₁ * α k}` bounded above (`T₀ < ∞`). -/
theorem bddAbove_cutoff_of_tendsto_zero {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 0)) (L₁ : ℝ) :
    BddAbove {k : ℕ | 1 < L₁ * α k} := by
  have hlim : Tendsto (fun k ↦ L₁ * α k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := L₁)).mul hα
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds one_pos))
  exact ⟨N, fun k hk ↦ by by_contra hgt; exact (hN k (Nat.lt_of_not_ge hgt).le).not_ge hk.le⟩

/-- Automatic boundedness below of `relaxedObj f₀ r y n_y` under `0 < μ`, strong convexity of
`f₀`, and a reference subgradient `g_y ∈ ∂f₀(y)` (used for `inf h_{xSL}`). -/
theorem bddBelow_relaxedObj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f₀ : H → ℝ} {r : H → EReal} {μ : ℝ} (hμ : 0 < μ) (hf0 : StrongConvexOn Set.univ μ f₀)
    {y n_y g_y : H}
    (hg : g_y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f₀ z : EReal)) y) :
    BddBelow (Set.range (relaxedObj f₀ r y n_y)) := by
  refine ⟨relaxedObj f₀ r y n_y y - ‖g_y + n_y‖ ^ 2 / (2 * μ), ?_⟩
  rintro _ ⟨z, rfl⟩
  have hsc := strongConvexOn_add_inner_add_sq_le_of_mem_subdifferential hf0 hg z
  have hcs : -⟪g_y + n_y, z - y⟫_ℝ ≤ ‖g_y + n_y‖ * ‖z - y‖ := by
    rw [← inner_neg_left, ← norm_neg (g_y + n_y)]; exact real_inner_le_norm _ _
  have hsq : 0 ≤ μ / 2 * (‖z - y‖ - ‖g_y + n_y‖ / μ) ^ 2 := by positivity
  have hexp : μ / 2 * (‖z - y‖ - ‖g_y + n_y‖ / μ) ^ 2 = μ / 2 * ‖z - y‖ ^ 2 -
      ‖g_y + n_y‖ * ‖z - y‖ + ‖g_y + n_y‖ ^ 2 / (2 * μ) := by field_simp [hμ.ne']; ring
  have hin : ⟪g_y, z - y⟫_ℝ + ⟪n_y, z - y⟫_ℝ = ⟪g_y + n_y, z - y⟫_ℝ := (inner_add_left _ _ _).symm
  rw [relaxedObj_self, relaxedObj_def]; linarith

/-- Evaluating `sInf (Set.range (relaxedObj f₀ r y n_y))` never exceeds its value at `y`. -/
theorem sInf_range_relaxedObj_le_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f₀ : H → ℝ} {r : H → EReal} {μ : ℝ} (hμ : 0 < μ) (hf0 : StrongConvexOn Set.univ μ f₀)
    {y n_y g_y : H}
    (hg : g_y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f₀ z : EReal)) y) :
    sInf (Set.range (relaxedObj f₀ r y n_y)) ≤ relaxedObj f₀ r y n_y y :=
  csInf_le (bddBelow_relaxedObj hμ hf0 hg) ⟨y, rfl⟩

/-- Integrability of `ω ↦ feasibleDualWeight s lam (primalIter r g s α x₀ ω) T` over
`Measure.infinitePi (fun _ : ℕ ↦ μ₀)`. -/
theorem integrable_feasibleDualWeight {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [MeasurableSpace Ω] {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {α lam : ℕ → ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hs_meas : Measurable s)
    (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 ≤ lam t) (x₀ : H) (T : ℕ) :
    Integrable (fun ω ↦ feasibleDualWeight s lam (primalIter r g s α x₀ ω) T)
      (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) := by
  have hmeas : Measurable (fun ω : ℕ → Ω ↦ feasibleDualWeight s lam (primalIter r g s α x₀ ω) T) :=
    by
    simp_rw [feasibleDualWeight_def]
    exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite
      ((hs_meas.comp (measurable_primalIter hr hconv hlsc hg_meas hs_meas hα x₀ i))
        (MeasurableSet.singleton 0)) measurable_const measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable (totalDualWeight lam T)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (feasibleDualWeight_nonneg fun i _ ↦ hlam i)]
  exact feasibleDualWeight_le_totalDualWeight fun i _ ↦ hlam i

private lemma slater_switchGap_split_le {m : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : Fin (m + 1) → H → ℝ} {r : H → EReal}
    {s : H → Fin (m + 1)} {μ : ℝ} {xSL nSL g0 : H} (hμ : 0 < μ)
    (hf0 : StrongConvexOn Set.univ μ (f 0)) (hs : IsSwitchingMap f s)
    (hSL : IsSlaterPoint f r xSL)
    (hg0 : g0 ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f 0 z : EReal)) xSL)
    {lam_k : ℝ} (hlam : 0 ≤ lam_k) (x : H) :
    let τSL := slaterMargin f xSL
    let gapSL := relaxedObj (f 0) r xSL nSL xSL -
      sInf (Set.range (relaxedObj (f 0) r xSL nSL))
    let δ := switchGap f r xSL nSL (s x) x
    (-lam_k) * max δ 0 - 2 * lam_k * min δ 0 ≤
      (2 * gapSL + τSL) * (if s x = 0 then lam_k else 0) - τSL * lam_k := by
  dsimp only
  have hτSL_pos : 0 < slaterMargin f xSL := slaterMargin_pos_of_isSlaterPoint hSL
  have hgap_nn : 0 ≤ relaxedObj (f 0) r xSL nSL xSL -
      sInf (Set.range (relaxedObj (f 0) r xSL nSL)) :=
    sub_nonneg.2 (sInf_range_relaxedObj_le_self hμ hf0 hg0)
  by_cases hsk : s x = 0
  · simp only [hsk, ↓reduceIte]
    have hinf := csInf_le (bddBelow_relaxedObj (r := r) (n_y := nSL) hμ hf0 hg0) ⟨x, rfl⟩
    have hδ_low : -(relaxedObj (f 0) r xSL nSL xSL -
        sInf (Set.range (relaxedObj (f 0) r xSL nSL))) ≤ switchGap f r xSL nSL (s x) x := by
      rw [hsk, switchGap_zero]; linarith
    have hmin_ge := le_min hδ_low (neg_nonpos.2 hgap_nn)
    have h1 : -lam_k * max (switchGap f r xSL nSL (s x) x) 0 ≤ 0 :=
      neg_nonneg.1 (by nlinarith [le_max_right (switchGap f r xSL nSL (s x) x) 0])
    have h2 : -2 * lam_k * min (switchGap f r xSL nSL (s x) x) 0 ≤
        2 * lam_k * (relaxedObj (f 0) r xSL nSL xSL -
          sInf (Set.range (relaxedObj (f 0) r xSL nSL))) := by nlinarith
    rw [hsk] at h1 h2; linarith
  · simp only [hsk, ↓reduceIte, mul_zero, zero_sub]
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hsk
    have hf_pos : 0 < f (s x) x := hs.apply_pos_of_ne_zero hsk
    have hf_SL : f (s x) xSL ≤ -slaterMargin f xSL := hj ▸ apply_succ_le_neg_slaterMargin f xSL j
    have hδ_ge : slaterMargin f xSL ≤ switchGap f r xSL nSL (s x) x := by
      rw [switchGap_of_ne_zero _ _ _ _ hsk]; linarith
    have hmax_ge : slaterMargin f xSL ≤ max (switchGap f r xSL nSL (s x) x) 0 :=
      hδ_ge.trans (le_max_left _ _)
    rw [min_eq_right (hτSL_pos.le.trans hδ_ge), mul_zero, sub_zero]
    nlinarith

end Helpers

/-! ### 2. Slater feasible-weight ratio (`prop:slater-ratio`) -/

section SlaterRatio

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace Ω]

/-- Unnormalized expected feasible dual weight lower bound preceding `prop:slater-ratio`. -/
theorem expect_feasibleDualWeight_ge {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ xOpt nOpt xSL nSL : H} {L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ) (hf : IsUniformlyStronglyConvex f μ)
    (hs : IsSwitchingMap f s) (hs_meas : Measurable s)
    (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2)) (hg_int : ∀ i x,
      Integrable (g i x) μ₀)
    (hg_sub : ∀ i x, (∫ ξ, g i x ξ ∂μ₀) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t) (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hSL : IsSlaterPoint f r xSL) (hnSL : nSL ∈ TauCeti.subdifferential (innerₗ H) r xSL)
    (hC_SL : HasSubgradQuadGrowth μ₀ f g r s xSL nSL L₀ L₁ α x₀)
    (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k}) (T : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀); let τSL := slaterMargin f xSL
    let gapSL := relaxedObj (f 0) r xSL nSL xSL - sInf (Set.range (relaxedObj (f 0) r xSL nSL))
    let C₀ := blowupConst P f g r s α lam x₀ xOpt nOpt xSL nSL L₁
    (τSL * totalDualWeight lam T - L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) - C₀) /
        (2 * gapSL + τSL) ≤ ∫ ω, feasibleDualWeight s lam (primalIter r g s α x₀ ω) T ∂P := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀); let τSL := slaterMargin f xSL
  let gapSL := relaxedObj (f 0) r xSL nSL xSL - sInf (Set.range (relaxedObj (f 0) r xSL nSL))
  let C₀ := blowupConst P f g r s α lam x₀ xOpt nOpt xSL nSL L₁
  let X : ℕ → (ℕ → Ω) → H := fun k ω ↦ primalIter r g s α x₀ ω k
  let δ : ℕ → (ℕ → Ω) → ℝ := fun k ω ↦ switchGap f r xSL nSL (s (X k ω)) (X k ω)
  have hτSL_pos : 0 < τSL := slaterMargin_pos_of_isSlaterPoint hSL
  have hgap_nn : 0 ≤ gapSL := sub_nonneg.2 (sInf_range_relaxedObj_le_self hμ (hf 0) (hg_sub 0 xSL))
  have hdenom_pos : 0 < 2 * gapSL + τSL := by linarith
  have hL₁ : 0 ≤ L₁ := (hC_SL.at_iter 0 (fun _ ↦ (nonempty_of_isProbabilityMeasure μ₀).some)).nonneg
  have htel : unnormDistSq P r g s α lam μ x₀ xSL T - unnormDistSq P r g s α lam μ x₀ xSL 0 ≤
      ∑ k ∈ Finset.range T, (lam k / 2) * ((L₁ * α k - 2) * (∫ ω, δ k ω ∂P) + L₀ ^ 2 * α k) := by
    induction T with
    | zero => simp
    | succ k ih =>
      have hk := primalInductionStep hr hconv hlsc hμ hf hs_meas hg_meas hg_int hg_sub hα
        (fun t ↦ (hlam t).le) hstep hnSL hC_SL k
      dsimp only at hk; rw [Finset.sum_range_succ]
      change unnormDistSq P r g s α lam μ x₀ xSL (k + 1) -
          unnormDistSq P r g s α lam μ x₀ xSL 0 ≤ _; linarith
  have hR0 : unnormDistSq P r g s α lam μ x₀ xSL 0 = 0 := unnormDistSq_zero _ _ _ _ _ _ _ _ _
  have hRT : 0 ≤ unnormDistSq P r g s α lam μ x₀ xSL T :=
    unnormDistSq_nonneg _ _ _ _ _ hμ.le (fun i _ ↦ (hlam i).le) x₀ xSL
  have hsum_nn : 0 ≤ (∑ k ∈ Finset.range T, lam k * (L₁ * α k - 2) * (∫ ω, δ k ω ∂P)) +
      L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) := by
    have h2 : 0 ≤ 2 * ∑ k ∈ Finset.range T,
        (lam k / 2) * ((L₁ * α k - 2) * (∫ ω, δ k ω ∂P) + L₀ ^ 2 * α k) := by linarith
    have hrhs : 2 * ∑ k ∈ Finset.range T, (lam k / 2) * ((L₁ * α k - 2) * (∫ ω, δ k ω ∂P) +
        L₀ ^ 2 * α k) = (∑ k ∈ Finset.range T, lam k * (L₁ * α k - 2) * (∫ ω, δ k ω ∂P)) +
        L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hδ_int : ∀ k, Integrable (δ k) P := fun k ↦ integrable_switchGap_primalIter hr hconv hlsc
    hμ hf hs_meas hg_meas hg_int hg_sub hα hnSL hC_SL k
  have hpos_int : ∀ k, Integrable (fun ω ↦ max (δ k ω) 0) P := fun k ↦
    (((hδ_int k).add (hδ_int k).abs).div_const 2).congr (Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.add_apply]
      rcases le_total 0 (δ k ω) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring)
  have hneg_int : ∀ k, Integrable (fun ω ↦ min (δ k ω) 0) P := fun k ↦
    (((hδ_int k).sub (hδ_int k).abs).div_const 2).congr (Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.sub_apply]
      rcases le_total 0 (δ k ω) with h | h
      · rw [min_eq_right h, abs_of_nonneg h]; ring
      · rw [min_eq_left h, abs_of_nonpos h]; ring)
  have hite_int : ∀ k, Integrable (fun ω ↦ if s (X k ω) = 0 then lam k else 0) P := fun k ↦
    ((integrable_const (lam k)).indicator ((hs_meas.comp (measurable_primalIter hr hconv hlsc
      hg_meas hs_meas hα x₀ k)) (MeasurableSet.singleton 0))).congr (Eventually.of_forall
        fun ω ↦ by dsimp only [X]; by_cases hsk : s (X k ω) = 0 <;> simp [Set.indicator])
  have hterm_ub : ∀ k, lam k * (L₁ * α k - 2) * (∫ ω, δ k ω ∂P) ≤
      blowupTerm P f g r s α lam x₀ xOpt nOpt xSL nSL L₁ k +
        ∫ ω, (-lam k * max (δ k ω) 0 - 2 * lam k * min (δ k ω) 0) ∂P := fun k ↦ by
    have hE_split : ∫ ω, δ k ω ∂P = (∫ ω, max (δ k ω) 0 ∂P) + ∫ ω, min (δ k ω) 0 ∂P := by
      conv_lhs =>
        rw [show δ k = fun ω ↦ max (δ k ω) 0 + min (δ k ω) 0 from
          funext fun ω ↦ by linarith [max_add_min (δ k ω) 0]]
        exact integral_add (hpos_int k) (hneg_int k)
    have hE_pos_nn : 0 ≤ ∫ ω, max (δ k ω) 0 ∂P := integral_nonneg fun _ ↦ le_max_right _ _
    have hE_neg_np : ∫ ω, min (δ k ω) 0 ∂P ≤ 0 := integral_nonpos fun _ ↦ min_le_right _ _
    rw [integral_sub ((hpos_int k).const_mul _) ((hneg_int k).const_mul _),
      integral_const_mul, integral_const_mul]
    by_cases hcut : L₁ * α k ≤ 1
    · have ha := mul_le_mul_of_nonneg_right
        (by nlinarith [(hlam k).le] : lam k * (L₁ * α k - 2) ≤ -lam k) hE_pos_nn
      have hb := mul_le_mul_of_nonpos_right (by nlinarith [(hlam k).le, mul_nonneg hL₁ (hα k).le] :
        -2 * lam k ≤ lam k * (L₁ * α k - 2)) hE_neg_np
      rw [blowupTerm_eq_zero_of_mul_le_one P f g r s α lam x₀ xOpt nOpt xSL nSL hcut, hE_split,
        mul_add]; linarith
    · push Not at hcut
      have hbl_ge : lam k * (L₁ * α k - 1) * (∫ ω, δ k ω ∂P) ≤
          blowupTerm P f g r s α lam x₀ xOpt nOpt xSL nSL L₁ k := by
        rw [blowupTerm_def, max_eq_left (sub_pos.2 hcut).le]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _)
          (mul_nonneg (hlam k).le (sub_pos.2 hcut).le)
      have hneg_ge : -lam k * (∫ ω, min (δ k ω) 0 ∂P) ≤ -2 * lam k * (∫ ω, min (δ k ω) 0 ∂P) := by
        nlinarith [(hlam k).le, hE_neg_np]
      have halg : lam k * (L₁ * α k - 2) * (∫ ω, δ k ω ∂P) =
          lam k * (L₁ * α k - 1) * (∫ ω, δ k ω ∂P) - lam k * (∫ ω, max (δ k ω) 0 ∂P) -
            lam k * (∫ ω, min (δ k ω) 0 ∂P) := by rw [hE_split]; ring
      linarith
  have hterm_slater : ∀ k, lam k * (L₁ * α k - 2) * (∫ ω, δ k ω ∂P) ≤
      blowupTerm P f g r s α lam x₀ xOpt nOpt xSL nSL L₁ k +
        ∫ ω, ((2 * gapSL + τSL) * (if s (X k ω) = 0 then lam k else 0) - τSL * lam k) ∂P :=
    fun k ↦ (hterm_ub k).trans (add_le_add le_rfl (integral_mono
      (((hpos_int k).const_mul (-lam k)).sub ((hneg_int k).const_mul (2 * lam k)))
      (((hite_int k).const_mul _).sub (integrable_const _))
      (fun ω ↦ slater_switchGap_split_le hμ (hf 0) hs hSL (hg_sub 0 xSL) (hlam k).le (X k ω))))
  have h1 := Finset.sum_le_sum (s := Finset.range T) fun k _ ↦ hterm_slater k
  rw [Finset.sum_add_distrib] at h1
  have hbl_le := sum_range_blowupTerm_le_blowupConst (P := P) (g := g) (x₀ := x₀) (ySL := xSL)
    (nSL := nSL) hbdd hopt hnOpt hs (fun t ↦ (hlam t).le) T
  have hsum_int : ∑ k ∈ Finset.range T,
      ∫ ω, ((2 * gapSL + τSL) * (if s (X k ω) = 0 then lam k else 0) - τSL * lam k) ∂P =
      (2 * gapSL + τSL) * (∫ ω, feasibleDualWeight s lam (primalIter r g s α x₀ ω) T ∂P) -
        τSL * totalDualWeight lam T := by
    have hsub : ∀ k ∈ Finset.range T,
        (∫ ω, ((2 * gapSL + τSL) * (if s (X k ω) = 0 then lam k else 0) - τSL * lam k) ∂P) =
        (2 * gapSL + τSL) * (∫ ω, (if s (X k ω) = 0 then lam k else 0) ∂P) - τSL * lam k :=
      fun k _ ↦ by
        rw [integral_sub ((hite_int k).const_mul _) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
    rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← integral_finsetSum _ fun k _ ↦ hite_int k, totalDualWeight_def]; rfl
  rw [hsum_int] at h1
  dsimp only [P, τSL, gapSL, C₀] at h1 hbl_le hsum_nn hdenom_pos ⊢
  exact (div_le_iff₀ hdenom_pos).2 (by linarith)

/-- **Proposition `prop:slater-ratio` (`super-results.tex:315–319`)**:
`E[feasibleDualWeight / totalDualWeight] ≥ (τSL / (2 * (h_xSL(xSL) - inf h_xSL) + τSL)) *
  (1 - (L₀² ∑_{k<T} λ_k α_k + C₀) / (τSL ∑_{k<T} λ_k))`. -/
theorem expect_feasibleDualWeight_div_totalDualWeight_ge {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ xOpt nOpt xSL nSL : H} {L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ) (hf : IsUniformlyStronglyConvex f μ)
    (hs : IsSwitchingMap f s) (hs_meas : Measurable s)
    (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2)) (hg_int : ∀ i x,
      Integrable (g i x) μ₀)
    (hg_sub : ∀ i x, (∫ ξ, g i x ξ ∂μ₀) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t) (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hSL : IsSlaterPoint f r xSL) (hnSL : nSL ∈ TauCeti.subdifferential (innerₗ H) r xSL)
    (hC_SL : HasSubgradQuadGrowth μ₀ f g r s xSL nSL L₀ L₁ α x₀)
    (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k}) {T : ℕ} (hT : 0 < T) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀); let τSL := slaterMargin f xSL
    let gapSL := relaxedObj (f 0) r xSL nSL xSL - sInf (Set.range (relaxedObj (f 0) r xSL nSL))
    let C₀ := blowupConst P f g r s α lam x₀ xOpt nOpt xSL nSL L₁
    (τSL / (2 * gapSL + τSL)) * (1 - (L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) + C₀) /
        (τSL * totalDualWeight lam T)) ≤
      ∫ ω, feasibleDualWeight s lam (primalIter r g s α x₀ ω) T / totalDualWeight lam T ∂P := by
  dsimp only
  have hΛ : 0 < totalDualWeight lam T := totalDualWeight_pos hT fun i _ ↦ hlam i
  have hτSL : 0 < slaterMargin f xSL := slaterMargin_pos_of_isSlaterPoint hSL
  have hbase := expect_feasibleDualWeight_ge hr hconv hlsc hμ hf hs hs_meas hg_meas hg_int
    hg_sub hα hlam hstep hopt hnOpt hSL hnSL hC_SL hbdd T
  dsimp only at hbase
  have hdiv := div_le_div_of_nonneg_right hbase hΛ.le
  rw [integral_div]; refine hdiv.trans_eq' ?_; field_simp [hΛ.ne', hτSL.ne']; ring

end SlaterRatio

/-! ### 3. Main primal–dual rate guarantees (`thm:super-rate`) -/

section MainRate

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace Ω]

private lemma integrable_feasibleSwitchGap_sum {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ L₀ L₁ : ℝ} {x₀ xOpt nOpt : H}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : ∀ i : Fin (m + 1), StrongConvexOn Set.univ μ (f i)) (hs_meas : Measurable s)
    (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2)) (hg_int : ∀ i x,
      Integrable (g i x) μ₀)
    (hg_sub : ∀ i x, (∫ ξ, g i x ξ ∂μ₀) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hnOpt : nOpt ∈ TauCeti.subdifferential (innerₗ H) r xOpt)
    (hC_Opt : HasSubgradQuadGrowth μ₀ f g r s xOpt nOpt L₀ L₁ α x₀) (T : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    Integrable (fun ω ↦ ∑ k ∈ Finset.range T, if s (primalIter r g s α x₀ ω k) = 0 then
      lam k * switchGap f r xOpt nOpt 0 (primalIter r g s α x₀ ω k) else 0) P := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  refine integrable_finsetSum _ fun k _ ↦ ?_
  have hδ := integrable_switchGap_primalIter hr hconv hlsc hμ hf hs_meas hg_meas hg_int hg_sub
    hα hnOpt hC_Opt k
  have hX := measurable_primalIter hr hconv hlsc hg_meas hs_meas hα x₀ k
  have hset : MeasurableSet {ω : ℕ → Ω | s (primalIter r g s α x₀ ω k) = 0} :=
    (hs_meas.comp hX) (MeasurableSet.singleton 0)
  refine ((hδ.const_mul (lam k)).indicator hset).congr (Eventually.of_forall fun ω ↦ ?_)
  by_cases hsk : s (primalIter r g s α x₀ ω k) = 0 <;> simp [Set.indicator, hsk]

/-- **Unconditional unnormalized primal–dual bound (`super-results.tex:548–552`)**:
for any switching trajectory (without assuming `x₀` feasible or `0 < feasibleDualWeight`),
`R_T(xOpt) + D_T + ∫ ω, ∑_{k<T:s(x_k ω)=0} λ_k δ_k(xOpt)(ω) ∂P ≤ L₀² ∑_{k<T} λ_k α_k + C₀`. -/
theorem unnorm_primalDual_rate {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ xOpt nOpt xSL nSL : H} {L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ) (hf : IsUniformlyStronglyConvex f μ)
    (hs : IsSwitchingMap f s) (hs_meas : Measurable s)
    (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2)) (hg_int : ∀ i x,
      Integrable (g i x) μ₀)
    (hg_sub : ∀ i x, (∫ ξ, g i x ξ ∂μ₀) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t) (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hC_Opt : HasSubgradQuadGrowth μ₀ f g r s xOpt nOpt L₀ L₁ α x₀)
    (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k}) (T : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    unnormDistSq P r g s α lam μ x₀ xOpt T + unnormDualResidual P f g r s α lam μ x₀ xOpt T +
        ∫ ω, (unnormPrimalVal (f 0) r s lam (primalIter r g s α x₀ ω) xOpt nOpt T -
          feasibleDualWeight s lam (primalIter r g s α x₀ ω) T * (f 0 xOpt + (r xOpt).toReal)) ∂P ≤
      L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) +
        blowupConst P f g r s α lam x₀ xOpt nOpt xSL nSL L₁ := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let X : ℕ → (ℕ → Ω) → H := fun k ω ↦ primalIter r g s α x₀ ω k
  let δ : ℕ → (ℕ → Ω) → ℝ := fun k ω ↦ switchGap f r xOpt nOpt (s (X k ω)) (X k ω)
  let Φ_feas : ℕ → (ℕ → Ω) → ℝ := fun k ω ↦
    if s (X k ω) = 0 then lam k * switchGap f r xOpt nOpt 0 (X k ω) else 0
  let pen : ℕ → (ℕ → Ω) → ℝ := fun k ω ↦ if s (X k ω) = 0 then 0 else f (s (X k ω)) xOpt
  have hδ_int : ∀ k, Integrable (δ k) P := fun k ↦
    integrable_switchGap_primalIter hr hconv hlsc hμ hf hs_meas hg_meas hg_int hg_sub hα
      hnOpt.mem_subdifferential hC_Opt k
  have hΦ_int : ∀ k, Integrable (Φ_feas k) P := fun k ↦ by
    have hset : MeasurableSet {ω : ℕ → Ω | s (X k ω) = 0} := (hs_meas.comp
      (measurable_primalIter hr hconv hlsc hg_meas hs_meas hα x₀ k)) (MeasurableSet.singleton 0)
    exact ((hδ_int k).const_mul (lam k)).indicator hset |>.congr (Eventually.of_forall fun ω ↦ by
      by_cases hsk : s (X k ω) = 0 <;> simp [Φ_feas, δ, Set.indicator, hsk])
  have hpen_int : ∀ k, Integrable (pen k) P := fun k ↦ by
    have hX := measurable_primalIter hr hconv hlsc hg_meas hs_meas hα x₀ k
    refine (integrable_finsetSum Finset.univ fun idx _ ↦
      ((integrable_const (if idx = 0 then (0 : ℝ) else f idx xOpt)).indicator
        ((hs_meas.comp hX) (MeasurableSet.singleton idx)))).congr
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Finset.sum_apply, pen, X]
    rw [Finset.sum_eq_single (s (primalIter r g s α x₀ ω k))
      (fun j _ hj ↦ Set.indicator_of_notMem (mt Eq.symm hj) _)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    exact Set.indicator_of_mem (rfl : ω ∈ {ω | s (X k ω) = s (primalIter r g s α x₀ ω k)}) _
  have hstep_comb : ∀ k, unnormDistSq P r g s α lam μ x₀ xOpt (k + 1) + unnormDualResidual P f g r s
        α lam μ x₀ xOpt (k + 1) + ∫ ω, Φ_feas k ω ∂P ≤ unnormDistSq P r g s α lam μ x₀ xOpt k +
        unnormDualResidual P f g r s α lam μ x₀ xOpt k + L₀ ^ 2 * (lam k * α k) +
        blowupTerm P f g r s α lam x₀ xOpt nOpt xSL nSL L₁ k := fun k ↦ by
    have hpr := primalInductionStep hr hconv hlsc hμ hf hs_meas hg_meas hg_int hg_sub hα
      (fun t ↦ (hlam t).le) hstep hnOpt.mem_subdifferential hC_Opt k
    have hdu := unnormDualResidual_succ_le hr hconv hlsc hμ hf hs_meas hg_meas hg_int hg_sub hα
      hlam hstep hnOpt.mem_subdifferential hC_Opt k
    dsimp only at hpr hdu
    have hE_δ_nn : 0 ≤ ∫ ω, δ k ω ∂P := integral_nonneg fun ω ↦
      switchGap_nonneg_of_isOptSubgradient hopt hnOpt (fun h0 ↦ (hs.eq_zero_iff _).1 h0)
        (fun hne ↦ hs.apply_pos_of_ne_zero hne)
    have hΦ_le : ∫ ω, Φ_feas k ω ∂P ≤ lam k * ((∫ ω, δ k ω ∂P) + ∫ ω, pen k ω ∂P) := by
      have hpw : ∀ ω, Φ_feas k ω ≤ lam k * (δ k ω + pen k ω) := fun ω ↦ by
        by_cases hsk : s (X k ω) = 0
        · simp [Φ_feas, δ, pen, hsk]
        · simp only [Φ_feas, δ, pen, hsk, ↓reduceIte, switchGap_of_ne_zero _ _ _ _ hsk,
          sub_add_cancel]
          exact mul_nonneg (hlam k).le (hs.apply_pos_of_ne_zero hsk).le
      have hmono := integral_mono (hΦ_int k) (((hδ_int k).add (hpen_int k)).const_mul (lam k)) hpw
      dsimp only [Pi.add_apply] at hmono
      rwa [integral_const_mul, integral_add (hδ_int k) (hpen_int k)] at hmono
    have hbl_ge : lam k * (L₁ * α k - 1) * (∫ ω, δ k ω ∂P) ≤
        blowupTerm P f g r s α lam x₀ xOpt nOpt xSL nSL L₁ k := by
      rw [blowupTerm_def]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _)
        (hlam k).le) hE_δ_nn).trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
        (mul_nonneg (hlam k).le (le_max_right _ _)))
    have halg : (lam k / 2) * ((2 - L₁ * α k) * (∫ ω, δ k ω ∂P) - L₀ ^ 2 * α k) +
          (lam k / 2) * ((2 - L₁ * α k) * (∫ ω, δ k ω ∂P) + 2 * (∫ ω, pen k ω ∂P) - L₀ ^ 2 * α k) =
        lam k * ((∫ ω, δ k ω ∂P) + ∫ ω, pen k ω ∂P) - L₀ ^ 2 * (lam k * α k) -
          lam k * (L₁ * α k - 1) * (∫ ω, δ k ω ∂P) := by ring
    change unnormDistSq P r g s α lam μ x₀ xOpt (k + 1) ≤ _ at hpr
    change unnormDualResidual P f g r s α lam μ x₀ xOpt (k + 1) ≤ _ at hdu; linarith
  have htel : unnormDistSq P r g s α lam μ x₀ xOpt T +
        unnormDualResidual P f g r s α lam μ x₀ xOpt T +
          (∑ k ∈ Finset.range T, ∫ ω, Φ_feas k ω ∂P) ≤
      L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) +
        ∑ k ∈ Finset.range T, blowupTerm P f g r s α lam x₀ xOpt nOpt xSL nSL L₁ k := by
    induction T with
    | zero => simp
    | succ k ih =>
      have hk := hstep_comb k
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]; linarith
  have hbl_le := sum_range_blowupTerm_le_blowupConst (P := P) (g := g) (x₀ := x₀) (ySL := xSL)
    (nSL := nSL) hbdd hopt hnOpt hs (fun t ↦ (hlam t).le) T
  have hsum_eq : (∑ k ∈ Finset.range T, ∫ ω, Φ_feas k ω ∂P) =
      ∫ ω, (unnormPrimalVal (f 0) r s lam (primalIter r g s α x₀ ω) xOpt nOpt T -
        feasibleDualWeight s lam (primalIter r g s α x₀ ω) T * (f 0 xOpt +
          (r xOpt).toReal)) ∂P := by
    rw [← integral_finsetSum _ fun k _ ↦ hΦ_int k]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦
      (unnormPrimalVal_sub_eq_sum_switchGap f r s lam (primalIter r g s α x₀ ω) xOpt nOpt T).symm)
  rw [← hsum_eq]; linarith

/-- **Main Primal–Dual Rate Theorem (`thm:super-rate`, `super-results.tex:322–328`)**:
whenever `0 < feasibleDualWeight s lam (x ω) T` for `P`-almost every sample path (e.g.
`s x₀ = 0`, `m = 0`, or deterministic paths past the Slater feasibility threshold),
`E[(feasibleDualWeight / Λ_T) * (primalGap + dualGap) + (μ / 2) * ‖x_T - xOpt‖²] ≤
  (L₀² ∑_{k<T} λ_k α_k + C₀) / Λ_T`. -/
theorem primalDual_rate_of_feasibleDualWeight_pos {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ xOpt nOpt xSL nSL : H} {L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ) (hf : IsUniformlyStronglyConvex f μ)
    (hs : IsSwitchingMap f s) (hs_meas : Measurable s)
    (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2)) (hg_int : ∀ i x,
      Integrable (g i x) μ₀)
    (hg_sub : ∀ i x, (∫ ξ, g i x ξ ∂μ₀) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t) (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hC_Opt : HasSubgradQuadGrowth μ₀ f g r s xOpt nOpt L₀ L₁ α x₀)
    (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k}) {T : ℕ} (hT : 0 < T)
    (hfeas : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ μ₀),
      0 < feasibleDualWeight s lam (primalIter r g s α x₀ ω) T) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀); let Λ := totalDualWeight lam T
    ∫ ω, ((feasibleDualWeight s lam (primalIter r g s α x₀ ω) T / Λ) *
        (primalGap (f 0) r s lam (primalIter r g s α x₀ ω) xOpt nOpt T + dualGap f g r s lam μ
          (primalIter r g s α x₀ ω) (primalRegSubgrad r g s α x₀ ω) ω xOpt T) +
        (μ / 2) * ‖primalIter r g s α x₀ ω T - xOpt‖ ^ 2) ∂P ≤
      (L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) +
        blowupConst P f g r s α lam x₀ xOpt nOpt xSL nSL L₁) / Λ := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀); let Λ := totalDualWeight lam T
  have hΛ : 0 < Λ := totalDualWeight_pos hT fun i _ ↦ hlam i
  have h_unnorm := unnorm_primalDual_rate (xSL := xSL) (nSL := nSL) hr hconv hlsc hμ hf hs hs_meas
    hg_meas hg_int hg_sub hα hlam hstep hopt hnOpt hC_Opt hbdd T
  dsimp only at h_unnorm
  have hdiv := div_le_div_of_nonneg_right h_unnorm hΛ.le
  have h_dist_eq : unnormDistSq P r g s α lam μ x₀ xOpt T / Λ =
      ∫ ω, (μ / 2) * ‖primalIter r g s α x₀ ω T - xOpt‖ ^ 2 ∂P := by
    rw [unnormDistSq_def, totalCurv_def, integral_const_mul]
    dsimp only [Λ] at hΛ ⊢; field_simp [hΛ.ne']
  have hInt1 := integrable_feasibleSwitchGap_sum (lam := lam) hr hconv hlsc hμ hf hs_meas hg_meas
    hg_int hg_sub hα hnOpt.mem_subdifferential hC_Opt T
  have hInt1' : Integrable (fun ω ↦ unnormPrimalVal (f 0) r s lam (primalIter r g s α x₀ ω)
      xOpt nOpt T - feasibleDualWeight s lam (primalIter r g s α x₀ ω) T *
      (f 0 xOpt + (r xOpt).toReal)) P := hInt1.congr (Eventually.of_forall fun ω ↦
    (unnormPrimalVal_sub_eq_sum_switchGap f r s lam (primalIter r g s α x₀ ω) xOpt nOpt T).symm)
  have hInt2 := integrable_unnormDualResidual_integrand hr hconv hlsc hμ hf hs_meas hg_meas hg_int
    hg_sub hα hlam hstep hnOpt.mem_subdifferential hC_Opt T
  have hInt3 := (integrable_primalIter_sub_norm_sq hr hconv hlsc hμ.le hf hs_meas hg_meas hg_int
    hg_sub hα hnOpt.mem_subdifferential hC_Opt T).const_mul (μ / 2)
  have hInt12 : Integrable (fun ω ↦ (μ / 2) * ‖primalIter r g s α x₀ ω T - xOpt‖ ^ 2 +
      (feasibleDualWeight s lam (primalIter r g s α x₀ ω) T * (f 0 xOpt + (r xOpt).toReal) -
        sInf (Set.range (dualQuadModel f g r s lam μ (primalIter r g s α x₀ ω)
          (primalRegSubgrad r g s α x₀ ω) ω T))) / Λ) P := hInt3.add (hInt2.div_const Λ)
  rw [add_div, add_div, h_dist_eq, unnormDualResidual_def, ← integral_div, ← integral_div,
    ← integral_add hInt3 (hInt2.div_const Λ), ← integral_add hInt12 (hInt1'.div_const Λ)] at hdiv
  refine hdiv.trans_eq' (integral_congr_ae (hfeas.mono fun ω hfeas_ω ↦ ?_))
  have hp := feasibleDualWeight_mul_primalGap (f 0) r s lam
    (primalIter r g s α x₀ ω) xOpt nOpt hfeas_ω.ne'
  have hd := feasibleDualWeight_mul_dualGap f g r s lam μ
    (primalIter r g s α x₀ ω) (primalRegSubgrad r g s α x₀ ω) ω xOpt hfeas_ω.ne'
  dsimp only [Pi.add_apply]
  rw [show (feasibleDualWeight s lam (primalIter r g s α x₀ ω) T / Λ) * (primalGap (f 0) r s lam
        (primalIter r g s α x₀ ω) xOpt nOpt T + dualGap f g r s lam μ (primalIter r g s α x₀ ω)
        (primalRegSubgrad r g s α x₀ ω) ω xOpt T) = (feasibleDualWeight s lam (primalIter r g s α
        x₀ ω) T * primalGap (f 0) r s lam (primalIter r g s α x₀ ω) xOpt nOpt T +
      feasibleDualWeight s lam (primalIter r g s α x₀ ω) T * dualGap f g r s lam μ
        (primalIter r g s α x₀ ω) (primalRegSubgrad r g s α x₀ ω) ω xOpt T) / Λ by ring, hp, hd]
  ring

/-- Corollary of `thm:super-rate` when the initial iterate `x₀` is feasible (`s x₀ = 0`). -/
theorem primalDual_rate_of_x0_feasible {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ xOpt nOpt xSL nSL : H} {L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ) (hf : IsUniformlyStronglyConvex f μ)
    (hs : IsSwitchingMap f s) (hs_meas : Measurable s)
    (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2)) (hg_int : ∀ i x,
      Integrable (g i x) μ₀)
    (hg_sub : ∀ i x, (∫ ξ, g i x ξ ∂μ₀) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t) (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hC_Opt : HasSubgradQuadGrowth μ₀ f g r s xOpt nOpt L₀ L₁ α x₀)
    (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k}) (hs0 : s x₀ = 0) {T : ℕ} (hT : 0 < T) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀); let Λ := totalDualWeight lam T
    ∫ ω, ((feasibleDualWeight s lam (primalIter r g s α x₀ ω) T / Λ) *
        (primalGap (f 0) r s lam (primalIter r g s α x₀ ω) xOpt nOpt T + dualGap f g r s lam μ
          (primalIter r g s α x₀ ω) (primalRegSubgrad r g s α x₀ ω) ω xOpt T) +
        (μ / 2) * ‖primalIter r g s α x₀ ω T - xOpt‖ ^ 2) ∂P ≤
      (L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) +
        blowupConst P f g r s α lam x₀ xOpt nOpt xSL nSL L₁) / Λ := by
  refine primalDual_rate_of_feasibleDualWeight_pos hr hconv hlsc hμ hf hs hs_meas hg_meas hg_int
    hg_sub hα hlam hstep hopt hnOpt hC_Opt hbdd hT (Eventually.of_forall fun ω ↦ ?_)
  rw [feasibleDualWeight_def]
  have hsingle : (if s (primalIter r g s α x₀ ω 0) = 0 then lam 0 else 0) = lam 0 := by
    simp [primalIter_zero, hs0]
  have hle := Finset.single_le_sum (f := fun k ↦ if s (primalIter r g s α x₀ ω k) = 0 then
      lam k else 0) (fun k _ ↦ by split_ifs <;> [exact (hlam k).le; exact le_rfl])
    (Finset.mem_range.2 hT)
  linarith [hlam 0]

/-- Unconstrained (`m = 0`) `thm:super-rate`: `feasibleDualWeight / Λ_T = 1`, giving the full
expected `primalGap + dualGap + (μ / 2) * ‖x_T - xOpt‖²` bound. -/
theorem primalDual_rate_unconstrained {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {f : Fin 1 → H → ℝ} {g : Fin 1 → H → Ω → H} {r : H → EReal}
    {s : H → Fin 1} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ xOpt nOpt xSL nSL : H} {L₀ L₁ : ℝ}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (hμ : 0 < μ) (hf : IsUniformlyStronglyConvex f μ)
    (hs : IsSwitchingMap f s) (hs_meas : Measurable s)
    (hg_meas : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2)) (hg_int : ∀ i x,
      Integrable (g i x) μ₀)
    (hg_sub : ∀ i x, (∫ ξ, g i x ξ ∂μ₀) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t) (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hC_Opt : HasSubgradQuadGrowth μ₀ f g r s xOpt nOpt L₀ L₁ α x₀)
    (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k}) {T : ℕ} (hT : 0 < T) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀); let Λ := totalDualWeight lam T
    ∫ ω, (primalGap (f 0) r s lam (primalIter r g s α x₀ ω) xOpt nOpt T + dualGap f g r s lam μ
        (primalIter r g s α x₀ ω) (primalRegSubgrad r g s α x₀ ω) ω xOpt T +
        (μ / 2) * ‖primalIter r g s α x₀ ω T - xOpt‖ ^ 2) ∂P ≤
      (L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) +
        blowupConst P f g r s α lam x₀ xOpt nOpt xSL nSL L₁) / Λ := by
  have hΛ : 0 < totalDualWeight lam T := totalDualWeight_pos hT fun i _ ↦ hlam i
  have hrate := primalDual_rate_of_x0_feasible (xSL := xSL) (nSL := nSL) hr hconv hlsc hμ hf hs
    hs_meas hg_meas hg_int hg_sub hα hlam hstep hopt hnOpt hC_Opt hbdd (Fin.eq_zero (s x₀)) hT
  dsimp only at hrate ⊢
  have hcongr : ∀ ω : ℕ → Ω,
      feasibleDualWeight s lam (primalIter r g s α x₀ ω) T = totalDualWeight lam T := fun ω ↦ by
    simp [feasibleDualWeight_def, totalDualWeight_def, Fin.eq_zero]
  simp_rw [hcongr, div_self hΛ.ne', one_mul] at hrate; exact hrate

end MainRate

/-! ### 4. Asymptotic primal–dual convergence (`super-results.tex:348–353`, Remark 5) -/

section Asymptotic

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace Ω]

/-- If `α_k, λ_k > 0` and `(∑_{k<T} λ_k α_k) / (∑_{k<T} λ_k) → 0`, then necessarily
`∑_{k<T} λ_k → ∞` (`super-results.tex:351`). -/
theorem tendsto_totalDualWeight_atTop_of_ratio {α lam : ℕ → ℝ} (hα : ∀ t, 0 < α t)
    (hlam : ∀ t, 0 < lam t)
    (hratio : Tendsto (fun T ↦ (∑ k ∈ Finset.range T, lam k * α k) / totalDualWeight lam T)
      atTop (𝓝 0)) : Tendsto (totalDualWeight lam) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro B
  let B' := max B 1; have hB'_pos : 0 < B' := zero_lt_one.trans_le (le_max_right B 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hratio.eventually (Iio_mem_nhds (div_pos (mul_pos (hlam 0) (hα 0)) hB'_pos)))
  refine ⟨max N 1, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := zero_lt_one.trans_le ((le_max_right N 1).trans hT)
  have hΛ : 0 < totalDualWeight lam T := totalDualWeight_pos hT_pos fun i _ ↦ hlam i
  have hnum_ge : lam 0 * α 0 ≤ ∑ k ∈ Finset.range T, lam k * α k := Finset.single_le_sum
    (fun k _ ↦ mul_nonneg (hlam k).le (hα k).le) (Finset.mem_range.2 hT_pos)
  have hc_lt : lam 0 * α 0 / totalDualWeight lam T < lam 0 * α 0 / B' :=
    (div_le_div_of_nonneg_right hnum_ge hΛ.le).trans_lt (hN T ((le_max_left N 1).trans hT))
  rw [div_lt_div_iff₀ hΛ hB'_pos] at hc_lt
  exact (le_max_left B 1).trans (by nlinarith [mul_pos (hlam 0) (hα 0)] :
    B' < totalDualWeight lam T).le

end Asymptotic

/-! ### 5. Deterministic convergence without measurability or measure hypotheses -/

section DeterministicConvergence

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma primalIter_g_unit_eq (r : H → EReal) (g : Fin (m + 1) → H → Ω → H)
    (s : H → Fin (m + 1)) (α : ℕ → ℝ) (x₀ : H) (ω₀ : ℕ → Ω)
    (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂) (ξ₀ : Ω) (ξ_u : ℕ → Unit) (k : ℕ) :
    primalIter r (fun i z (_ : Unit) ↦ g i z ξ₀) s α x₀ ξ_u k = primalIter r g s α x₀ ω₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [primalIter_succ, primalIter_succ, primalStep_def, primalStep_def, ih,
      hg_det 0 _ ξ₀ (ω₀ k), hg_det (s _) _ ξ₀ (ω₀ k)]

private lemma primalIter_det_eq (r : H → EReal) (g : Fin (m + 1) → H → Ω → H)
    (s : H → Fin (m + 1)) (α : ℕ → ℝ) (x₀ : H)
    (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂) (ω₁ ω₂ : ℕ → Ω) (k : ℕ) :
    primalIter r g s α x₀ ω₁ k = primalIter r g s α x₀ ω₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [primalIter_succ, primalIter_succ, primalStep_def, primalStep_def, ih,
      hg_det 0 _ (ω₁ k) (ω₂ k), hg_det (s _) _ (ω₁ k) (ω₂ k)]

private lemma hasSubgradQuadGrowthAt_det_of_g_unit {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)}
    {y n_y : H} {L₀ L₁ : ℝ} {α : ℕ → ℝ} {x₀ : H} {ω₀ : ℕ → Ω}
    (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂)
    (hC : HasSubgradQuadGrowth (Measure.dirac ()) f
      (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) r s y n_y L₀ L₁ α x₀) (k : ℕ) :
    HasSubgradQuadGrowthAt (Measure.dirac ()) f (fun i z (_ : Unit) ↦ g i z (ω₀ k)) r s y n_y
      L₀ L₁ (primalIter r g s α x₀ ω₀ k) := by
  have hk := hC.at_iter k (fun _ ↦ ())
  rw [primalIter_g_unit_eq r g s α x₀ ω₀ hg_det (ω₀ 0) (fun _ ↦ ()) k] at hk
  rwa [show (fun i z (_ : Unit) ↦ g i z (ω₀ k)) = fun i z (_ : Unit) ↦ g i z (ω₀ 0) from
    funext fun i ↦ funext fun z ↦ funext fun _ ↦ hg_det i z (ω₀ k) (ω₀ 0)]

private lemma blowupTerm_dirac_eq (f : Fin (m + 1) → H → ℝ) (g : Fin (m + 1) → H → Ω → H)
    (r : H → EReal) (s : H → Fin (m + 1)) (α lam : ℕ → ℝ) (x₀ yOpt nOpt ySL nSL : H)
    (L₁ : ℝ) (ω₀ : ℕ → Ω) (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂) (k : ℕ) :
    blowupTerm (Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())) f
        (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) r s α lam x₀ yOpt nOpt ySL nSL L₁ k =
      lam k * max (L₁ * α k - 1) 0 *
        max (switchGap f r yOpt nOpt (s (primalIter r g s α x₀ ω₀ k)) (primalIter r g s α x₀ ω₀ k))
          (switchGap f r ySL nSL (s (primalIter r g s α x₀ ω₀ k)) (primalIter r g s α x₀ ω₀ k))
            := by
  have hx : ∀ ξ_u : ℕ → Unit, primalIter r (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) s α x₀ ξ_u k =
      primalIter r g s α x₀ ω₀ k := fun ξ_u ↦ primalIter_g_unit_eq r g s α x₀ ω₀ hg_det (ω₀ 0) ξ_u k
  rw [blowupTerm_def]; simp_rw [hx, integral_const, probReal_univ, one_smul]

/-- Bridge lemma: deterministic `HasSubgradQuadGrowth` over any probability measure `μ₀`
transfers to `Measure.dirac ()` on the deterministic oracle `fun i z (_ : Unit) ↦ g i z ξ₀`. -/
theorem hasSubgradQuadGrowth_dirac_of_det [MeasurableSpace Ω] {μ₀ : Measure Ω}
    [IsProbabilityMeasure μ₀] {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H}
    {r : H → EReal} {s : H → Fin (m + 1)} {y n_y : H} {L₀ L₁ : ℝ} {α : ℕ → ℝ} {x₀ : H}
    (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂)
    (hC : HasSubgradQuadGrowth μ₀ f g r s y n_y L₀ L₁ α x₀) (ξ₀ : Ω) :
    HasSubgradQuadGrowth (Measure.dirac ()) f (fun i z (_ : Unit) ↦ g i z ξ₀) r s y n_y L₀ L₁ α
      x₀ := fun k ξ_u ↦ by
  have hk := hC.at_iter k (fun _ ↦ ξ₀)
  rw [primalIter_g_unit_eq r g s α x₀ (fun _ ↦ ξ₀) hg_det ξ₀ ξ_u k]
  refine ⟨hk.nonneg, fun hs0 ↦ ⟨integrable_const _, ?_⟩, fun hsne ↦ ⟨integrable_const _, ?_⟩⟩
  · have hle := hk.le_of_eq_zero hs0
    rw [show (fun ξ ↦ ‖g 0 (primalIter r g s α x₀ (fun _ ↦ ξ₀) k) ξ + n_y‖ ^ 2) = fun _ ↦
        ‖g 0 (primalIter r g s α x₀ (fun _ ↦ ξ₀) k) ξ₀ + n_y‖ ^ 2 from
      funext fun ξ ↦ by rw [hg_det 0 _ ξ ξ₀], integral_const, probReal_univ, one_smul] at hle
    simpa only [integral_const, probReal_univ, one_smul] using hle
  · have hle := hk.le_of_ne_zero hsne
    rw [show (fun ξ ↦ ‖g (s (primalIter r g s α x₀ (fun _ ↦ ξ₀) k))
          (primalIter r g s α x₀ (fun _ ↦ ξ₀) k) ξ‖ ^ 2) = fun _ ↦
        ‖g (s (primalIter r g s α x₀ (fun _ ↦ ξ₀) k))
          (primalIter r g s α x₀ (fun _ ↦ ξ₀) k) ξ₀‖ ^ 2 from
      funext fun ξ ↦ by rw [hg_det _ _ ξ ξ₀], integral_const, probReal_univ, one_smul] at hle
    simpa only [integral_const, probReal_univ, one_smul] using hle

/-- Bridge lemma: for deterministic `g`, `blowupConst` over `Measure.infinitePi (fun _ ↦ μ₀)`
equals `blowupConst` over `Measure.infinitePi (fun _ ↦ Measure.dirac ())`. -/
theorem blowupConst_dirac_eq_of_det [MeasurableSpace Ω] {μ₀ : Measure Ω}
    [IsProbabilityMeasure μ₀] {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H}
    {r : H → EReal} {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {x₀ yOpt nOpt ySL nSL : H}
    {L₁ : ℝ} (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂) (ξ₀ : Ω) :
    blowupConst (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) f g r s α lam x₀ yOpt nOpt ySL nSL L₁ =
      blowupConst (Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())) f
        (fun i z (_ : Unit) ↦ g i z ξ₀) r s α lam x₀ yOpt nOpt ySL nSL L₁ := by
  rw [blowupConst_def, blowupConst_def]
  refine tsum_congr fun k ↦ ?_
  rw [blowupTerm_dirac_eq f g r s α lam x₀ yOpt nOpt ySL nSL L₁ (fun _ ↦ ξ₀) hg_det k,
    blowupTerm_def]
  have hx : ∀ ξ : ℕ → Ω, primalIter r g s α x₀ ξ k = primalIter r g s α x₀ (fun _ ↦ ξ₀) k :=
    fun ξ ↦ primalIter_det_eq r g s α x₀ hg_det ξ (fun _ ↦ ξ₀) k
  simp_rw [hx, integral_const, probReal_univ, one_smul]

/-- Deterministic `prop:slater-ratio` lower bound on `feasibleDualWeight`, without any
measurability, topology, or measure hypotheses on `H` or `Ω`. -/
theorem feasibleDualWeight_ge_det [CompleteSpace H] {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {α lam : ℕ → ℝ}
    {μ : ℝ} {x₀ xOpt nOpt xSL nSL : H} {L₀ L₁ : ℝ} (ω₀ : ℕ → Ω) (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : IsUniformlyStronglyConvex f μ) (hs : IsSwitchingMap f s)
    (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂)
    (hg_sub : ∀ i x, g i x (ω₀ 0) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t) (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hSL : IsSlaterPoint f r xSL) (hnSL : nSL ∈ TauCeti.subdifferential (innerₗ H) r xSL)
    (hC_SL : HasSubgradQuadGrowth (Measure.dirac ()) f (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) r s
      xSL nSL L₀ L₁ α x₀) (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k}) (T : ℕ) :
    let P_unit := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
    let g_unit := fun i z (_ : Unit) ↦ g i z (ω₀ 0)
    let τSL := slaterMargin f xSL
    let gapSL := relaxedObj (f 0) r xSL nSL xSL - sInf (Set.range (relaxedObj (f 0) r xSL nSL))
    let C₀ := blowupConst P_unit f g_unit r s α lam x₀ xOpt nOpt xSL nSL L₁
    (τSL * totalDualWeight lam T - L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) - C₀) /
        (2 * gapSL + τSL) ≤ feasibleDualWeight s lam (primalIter r g s α x₀ ω₀) T := by
  dsimp only
  let P_unit := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
  let g_unit := fun i z (_ : Unit) ↦ g i z (ω₀ 0)
  let X := primalIter r g s α x₀ ω₀
  let δ : ℕ → ℝ := fun k ↦ switchGap f r xSL nSL (s (X k)) (X k)
  have hτSL_pos : 0 < slaterMargin f xSL := slaterMargin_pos_of_isSlaterPoint hSL
  have hgap_nn : 0 ≤ relaxedObj (f 0) r xSL nSL xSL -
      sInf (Set.range (relaxedObj (f 0) r xSL nSL)) :=
    sub_nonneg.2 (sInf_range_relaxedObj_le_self hμ (hf 0) (hg_sub 0 xSL))
  have hL₁ : 0 ≤ L₁ := (hC_SL.at_iter 0 (fun _ ↦ ())).nonneg
  have htel : (totalCurv lam μ T / 2) * ‖X T - xSL‖ ^ 2 -
        (totalCurv lam μ 0 / 2) * ‖X 0 - xSL‖ ^ 2 ≤
      ∑ k ∈ Finset.range T, (lam k / 2) * ((L₁ * α k - 2) * δ k + L₀ ^ 2 * α k) := by
    induction T with
    | zero => simp
    | succ k ih =>
      have hk := primalInductionStep_det hr hconv hlsc hf hα (fun t ↦ (hlam t).le) hstep hnSL
        ω₀ k (hg_det _ _ (ω₀ k) (ω₀ 0) ▸ hg_sub _ _)
        (hasSubgradQuadGrowthAt_det_of_g_unit hg_det hC_SL k)
      dsimp only at hk; rw [Finset.sum_range_succ]
      change (totalCurv lam μ (k + 1) / 2) * ‖X (k + 1) - xSL‖ ^ 2 -
          (totalCurv lam μ 0 / 2) * ‖X 0 - xSL‖ ^ 2 ≤ _; linarith
  have hR0 : (totalCurv lam μ 0 / 2) * ‖X 0 - xSL‖ ^ 2 = 0 := by simp [totalCurv_zero]
  have hRT : 0 ≤ (totalCurv lam μ T / 2) * ‖X T - xSL‖ ^ 2 :=
    mul_nonneg (div_nonneg (totalCurv_nonneg hμ.le fun i _ ↦ (hlam i).le) zero_le_two) (sq_nonneg _)
  have hsum_nn : 0 ≤ (∑ k ∈ Finset.range T, lam k * (L₁ * α k - 2) * δ k) +
      L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) := by
    have h2 : 0 ≤ 2 * ∑ k ∈ Finset.range T, (lam k / 2) * ((L₁ * α k - 2) * δ k + L₀ ^ 2 * α k) :=
      by linarith
    have hrhs : 2 * ∑ k ∈ Finset.range T, (lam k / 2) * ((L₁ * α k - 2) * δ k + L₀ ^ 2 * α k) =
        (∑ k ∈ Finset.range T, lam k * (L₁ * α k - 2) * δ k) +
          L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hterm_slater : ∀ k, lam k * (L₁ * α k - 2) * δ k ≤
      blowupTerm P_unit f g_unit r s α lam x₀ xOpt nOpt xSL nSL L₁ k +
        ((2 * (relaxedObj (f 0) r xSL nSL xSL - sInf (Set.range (relaxedObj (f 0) r xSL nSL))) +
          slaterMargin f xSL) * (if s (X k) = 0 then lam k else 0) - slaterMargin f xSL * lam k) :=
    fun k ↦ by
      have hsplit : δ k = max (δ k) 0 + min (δ k) 0 := by linarith [max_add_min (δ k) 0]
      have hsl := slater_switchGap_split_le (nSL := nSL) hμ (hf 0) hs hSL (hg_sub 0 xSL)
        (hlam k).le (X k)
      dsimp only at hsl
      by_cases hcut : L₁ * α k ≤ 1
      · have ha := mul_le_mul_of_nonneg_right
          (by nlinarith [(hlam k).le] : lam k * (L₁ * α k - 2) ≤ -lam k) (le_max_right (δ k) 0)
        have htmp : -2 * lam k ≤ lam k * (L₁ * α k - 2) := by
          nlinarith [(hlam k).le, mul_nonneg hL₁ (hα k).le]
        have hb := mul_le_mul_of_nonpos_right htmp (min_le_right (δ k) 0)
        rw [blowupTerm_eq_zero_of_mul_le_one P_unit f g_unit r s α lam x₀ xOpt nOpt xSL nSL hcut,
          zero_add]
        have hm : lam k * (L₁ * α k - 2) * δ k = lam k * (L₁ * α k - 2) * max (δ k) 0 +
            lam k * (L₁ * α k - 2) * min (δ k) 0 := by
          linear_combination lam k * (L₁ * α k - 2) * hsplit
        linarith
      · push Not at hcut
        have hbl_ge : lam k * (L₁ * α k - 1) * δ k ≤
            blowupTerm P_unit f g_unit r s α lam x₀ xOpt nOpt xSL nSL L₁ k := by
          rw [blowupTerm_dirac_eq f g r s α lam x₀ xOpt nOpt xSL nSL L₁ ω₀ hg_det k,
            max_eq_left (sub_pos.2 hcut).le]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _)
            (mul_nonneg (hlam k).le (sub_pos.2 hcut).le)
        have hneg_ge : -lam k * min (δ k) 0 ≤ -2 * lam k * min (δ k) 0 := by
          nlinarith [(hlam k).le, min_le_right (δ k) 0]
        have halg : lam k * (L₁ * α k - 2) * δ k =
            lam k * (L₁ * α k - 1) * δ k - lam k * max (δ k) 0 - lam k * min (δ k) 0 := by
          linear_combination -lam k * hsplit
        linarith
  have h1 := Finset.sum_le_sum (s := Finset.range T) fun k _ ↦ hterm_slater k
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have hbl_le := sum_range_blowupTerm_le_blowupConst (P := P_unit) (g := g_unit) (x₀ := x₀)
    (ySL := xSL) (nSL := nSL) hbdd hopt hnOpt hs (fun t ↦ (hlam t).le) T
  change _ ≤ _ + (_ * feasibleDualWeight s lam (primalIter r g s α x₀ ω₀) T -
    _ * totalDualWeight lam T) at h1
  dsimp only [P_unit, g_unit] at h1 hbl_le
  exact (div_le_iff₀ (by linarith)).2 (by linarith)

/-- Deterministic positivity of `feasibleDualWeight` under `hmargin`, without any measurability,
topology, or measure hypotheses on `H` or `Ω`. -/
theorem feasibleDualWeight_pos_of_det [CompleteSpace H] {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {α lam : ℕ → ℝ}
    {μ : ℝ} {x₀ xOpt nOpt xSL nSL : H} {L₀ L₁ : ℝ} (ω₀ : ℕ → Ω) (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : IsUniformlyStronglyConvex f μ) (hs : IsSwitchingMap f s)
    (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂)
    (hg_sub : ∀ i x, g i x (ω₀ 0) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t) (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hSL : IsSlaterPoint f r xSL) (hnSL : nSL ∈ TauCeti.subdifferential (innerₗ H) r xSL)
    (hC_SL : HasSubgradQuadGrowth (Measure.dirac ()) f (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) r s
      xSL nSL L₀ L₁ α x₀) (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k}) {T : ℕ}
    (hmargin : L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) +
        blowupConst (Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())) f
          (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) r s α lam x₀ xOpt nOpt xSL nSL L₁ <
      slaterMargin f xSL * totalDualWeight lam T) :
    0 < feasibleDualWeight s lam (primalIter r g s α x₀ ω₀) T := by
  have hge := feasibleDualWeight_ge_det ω₀ hr hconv hlsc hμ hf hs hg_det hg_sub hα hlam hstep
    hopt hnOpt hSL hnSL hC_SL hbdd T
  dsimp only at hge
  have hτSL : 0 < slaterMargin f xSL := slaterMargin_pos_of_isSlaterPoint hSL
  have hgap : 0 ≤ relaxedObj (f 0) r xSL nSL xSL -
      sInf (Set.range (relaxedObj (f 0) r xSL nSL)) :=
    sub_nonneg.2 (sInf_range_relaxedObj_le_self hμ (hf 0) (hg_sub 0 xSL))
  exact lt_of_lt_of_le (div_pos (by linarith) (by linarith)) hge

private lemma unnorm_primalDual_rate_det_core {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {α lam : ℕ → ℝ}
    {μ : ℝ} {x₀ xOpt nOpt xSL nSL : H} {L₀ L₁ : ℝ} (ω₀ : ℕ → Ω) (hs : IsSwitchingMap f s)
    (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂) (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hC_Opt : HasSubgradQuadGrowth (Measure.dirac ()) f (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) r s
      xOpt nOpt L₀ L₁ α x₀) (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k})
    (hpr_step : ∀ k, (totalCurv lam μ (k + 1) / 2) * ‖primalIter r g s α x₀ ω₀ (k + 1) - xOpt‖ ^ 2 ≤
      (totalCurv lam μ k / 2) * ‖primalIter r g s α x₀ ω₀ k - xOpt‖ ^ 2 - (lam k / 2) *
        ((2 - L₁ * α k) * switchGap f r xOpt nOpt (s (primalIter r g s α x₀ ω₀ k))
          (primalIter r g s α x₀ ω₀ k) - L₀ ^ 2 * α k))
    (hdu_step : ∀ k, feasibleDualWeight s lam (primalIter r g s α x₀ ω₀) (k + 1) *
          (f 0 xOpt + (r xOpt).toReal) - sInf (Set.range (dualQuadModel f g r s lam μ
          (primalIter r g s α x₀ ω₀) (primalRegSubgrad r g s α x₀ ω₀) ω₀ (k + 1))) ≤
      (feasibleDualWeight s lam (primalIter r g s α x₀ ω₀) k * (f 0 xOpt + (r xOpt).toReal) -
          sInf (Set.range (dualQuadModel f g r s lam μ (primalIter r g s α x₀ ω₀)
            (primalRegSubgrad r g s α x₀ ω₀) ω₀ k))) - lam k * (switchGap f r xOpt nOpt
          (s (primalIter r g s α x₀ ω₀ k)) (primalIter r g s α x₀ ω₀ k) +
          if s (primalIter r g s α x₀ ω₀ k) =
            0 then 0 else f (s (primalIter r g s α x₀ ω₀ k)) xOpt) +
        (lam k * α k / 2) * ‖g (s (primalIter r g s α x₀ ω₀ k)) (primalIter r g s α x₀ ω₀ k)
          (ω₀ k) + if s (primalIter r g s α x₀ ω₀ k) = 0 then nOpt else 0‖ ^ 2) (T : ℕ) :
    let P_unit := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
    let g_unit := fun i z (_ : Unit) ↦ g i z (ω₀ 0)
    let x := primalIter r g s α x₀ ω₀
    let n := primalRegSubgrad r g s α x₀ ω₀
    (totalCurv lam μ T / 2) * ‖x T - xOpt‖ ^ 2 + (feasibleDualWeight s lam x T *
        (f 0 xOpt + (r xOpt).toReal) - sInf (Set.range (dualQuadModel f g r s lam μ x n ω₀ T))) +
      (unnormPrimalVal (f 0) r s lam x xOpt nOpt T -
        feasibleDualWeight s lam x T * (f 0 xOpt + (r xOpt).toReal)) ≤
      L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) +
        blowupConst P_unit f g_unit r s α lam x₀ xOpt nOpt xSL nSL L₁ := by
  let P_unit := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
  let g_unit := fun i z (_ : Unit) ↦ g i z (ω₀ 0)
  let x := primalIter r g s α x₀ ω₀; let n := primalRegSubgrad r g s α x₀ ω₀
  let δ : ℕ → ℝ := fun k ↦ switchGap f r xOpt nOpt (s (x k)) (x k)
  let Φ_feas : ℕ → ℝ := fun k ↦ if s (x k) = 0 then lam k * δ k else 0
  let res : ℕ → ℝ := fun k ↦ feasibleDualWeight s lam x k * (f 0 xOpt + (r xOpt).toReal) -
    sInf (Set.range (dualQuadModel f g r s lam μ x n ω₀ k))
  have hstep_comb : ∀ k, (totalCurv lam μ (k + 1) / 2) * ‖x (k + 1) - xOpt‖ ^ 2 +
        res (k + 1) + Φ_feas k ≤ (totalCurv lam μ k / 2) * ‖x k - xOpt‖ ^ 2 + res k +
        L₀ ^ 2 * (lam k * α k) + blowupTerm P_unit f g_unit r s α lam x₀ xOpt nOpt xSL nSL L₁ k :=
    fun k ↦ by
      have hC_k := hasSubgradQuadGrowthAt_det_of_g_unit hg_det hC_Opt k
      have hpr := hpr_step k; have hdu := hdu_step k
      have hv_bd : ‖g (s (x k)) (x k) (ω₀ k) + (if s (x k) = 0 then nOpt else 0)‖ ^ 2 ≤
          L₀ ^ 2 + L₁ * δ k := by
        by_cases hsk : s (x k) = 0
        · have hle := hC_k.le_of_eq_zero hsk; rw [integral_const, probReal_univ, one_smul] at hle
          simpa only [δ, hsk, ↓reduceIte] using hle
        · have hle := hC_k.le_of_ne_zero hsk; rw [integral_const, probReal_univ, one_smul] at hle
          simpa only [δ, hsk, ↓reduceIte, add_zero] using hle
      have hv_scaled := mul_le_mul_of_nonneg_left hv_bd
        (div_nonneg (mul_nonneg (hlam k).le (hα k).le) zero_le_two)
      have hΦ_le : Φ_feas k ≤ lam k * (δ k + if s (x k) = 0 then 0 else f (s (x k)) xOpt) := by
        by_cases hsk : s (x k) = 0
        · simp [Φ_feas, δ, hsk]
        · simp only [Φ_feas, δ, hsk, ↓reduceIte, switchGap_of_ne_zero _ _ _ _ hsk, sub_add_cancel]
          exact mul_nonneg (hlam k).le (hs.apply_pos_of_ne_zero hsk).le
      have hδ_nn : 0 ≤ δ k := switchGap_nonneg_of_isOptSubgradient hopt hnOpt
        (fun h0 ↦ (hs.eq_zero_iff _).1 h0) (fun hne ↦ hs.apply_pos_of_ne_zero hne)
      have hbl_ge : lam k * (L₁ * α k - 1) * δ k ≤
          blowupTerm P_unit f g_unit r s α lam x₀ xOpt nOpt xSL nSL L₁ k := by
        rw [blowupTerm_dirac_eq f g r s α lam x₀ xOpt nOpt xSL nSL L₁ ω₀ hg_det k]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _)
          (hlam k).le) hδ_nn).trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
          (mul_nonneg (hlam k).le (le_max_right _ _)))
      have halg : (lam k / 2) * ((2 - L₁ * α k) * δ k - L₀ ^ 2 * α k) + lam k * (δ k +
            if s (x k) = 0 then 0 else f (s (x k)) xOpt) - (lam k * α k / 2) * (L₀ ^ 2 + L₁ * δ k) =
          lam k * (δ k + if s (x k) = 0 then 0 else f (s (x k)) xOpt) - L₀ ^ 2 * (lam k * α k) -
            lam k * (L₁ * α k - 1) * δ k := by ring
      change (totalCurv lam μ (k + 1) / 2) * ‖x (k + 1) - xOpt‖ ^ 2 ≤ _ at hpr
      change res (k + 1) ≤ res k - _ + _ at hdu; linarith
  have htel : (totalCurv lam μ T / 2) * ‖x T - xOpt‖ ^ 2 + res T +
        (∑ k ∈ Finset.range T, Φ_feas k) ≤ L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) +
        ∑ k ∈ Finset.range T, blowupTerm P_unit f g_unit r s α lam x₀ xOpt nOpt xSL nSL L₁ k := by
    induction T with
    | zero =>
      simp [res, show dualQuadModel f g r s lam μ x n ω₀ 0 = fun _ ↦ (0 : ℝ) from
        funext fun w ↦ dualQuadModel_zero f g r s lam μ x n ω₀ w, totalCurv_zero]
    | succ k ih =>
      have hk := hstep_comb k
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]; linarith
  have hbl_le := sum_range_blowupTerm_le_blowupConst (P := P_unit) (g := g_unit) (x₀ := x₀)
    (ySL := xSL) (nSL := nSL) hbdd hopt hnOpt hs (fun t ↦ (hlam t).le) T
  have hsum_eq : ∑ k ∈ Finset.range T, Φ_feas k = unnormPrimalVal (f 0) r s lam x xOpt nOpt T -
      feasibleDualWeight s lam x T * (f 0 xOpt + (r xOpt).toReal) := by
    rw [unnormPrimalVal_sub_eq_sum_switchGap f r s lam x xOpt nOpt T]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : s (x k) = 0
    · simp only [Φ_feas, δ, h, ↓reduceIte]
    · simp only [Φ_feas, h, ↓reduceIte]
  dsimp only; rw [← hsum_eq]; linarith

private lemma primalDual_rate_of_unnorm_det {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {α lam : ℕ → ℝ}
    {μ : ℝ} {x₀ xOpt nOpt xSL nSL : H} {L₀ L₁ : ℝ} (ω₀ : ℕ → Ω) (hlam : ∀ t, 0 < lam t)
    {T : ℕ} (hT : 0 < T) (hfeas : 0 < feasibleDualWeight s lam (primalIter r g s α x₀ ω₀) T)
    (h_unnorm : (totalCurv lam μ T / 2) * ‖primalIter r g s α x₀ ω₀ T - xOpt‖ ^ 2 +
          (feasibleDualWeight s lam (primalIter r g s α x₀ ω₀) T * (f 0 xOpt + (r xOpt).toReal) -
            sInf (Set.range (dualQuadModel f g r s lam μ (primalIter r g s α x₀ ω₀)
              (primalRegSubgrad r g s α x₀ ω₀) ω₀ T))) +
          (unnormPrimalVal (f 0) r s lam (primalIter r g s α x₀ ω₀) xOpt nOpt T -
            feasibleDualWeight s lam (primalIter r g s α x₀ ω₀) T * (f 0 xOpt + (r xOpt).toReal)) ≤
        L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) + blowupConst
          (Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())) f (fun i z (_ : Unit) ↦ g i z (ω₀ 0))
          r s α lam x₀ xOpt nOpt xSL nSL L₁) :
    (feasibleDualWeight s lam (primalIter r g s α x₀ ω₀) T / totalDualWeight lam T) *
        (primalGap (f 0) r s lam (primalIter r g s α x₀ ω₀) xOpt nOpt T + dualGap f g r s lam μ
          (primalIter r g s α x₀ ω₀) (primalRegSubgrad r g s α x₀ ω₀) ω₀ xOpt T) +
        (μ / 2) * ‖primalIter r g s α x₀ ω₀ T - xOpt‖ ^ 2 ≤
      (L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) + blowupConst
        (Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())) f (fun i z (_ : Unit) ↦ g i z (ω₀ 0))
        r s α lam x₀ xOpt nOpt xSL nSL L₁) / totalDualWeight lam T := by
  have hΛ : 0 < totalDualWeight lam T := totalDualWeight_pos hT fun i _ ↦ hlam i
  have hdiv := div_le_div_of_nonneg_right h_unnorm hΛ.le
  have hp := feasibleDualWeight_mul_primalGap (f 0) r s lam (primalIter r g s α x₀ ω₀) xOpt nOpt
    hfeas.ne'
  have hd := feasibleDualWeight_mul_dualGap f g r s lam μ (primalIter r g s α x₀ ω₀)
    (primalRegSubgrad r g s α x₀ ω₀) ω₀ xOpt hfeas.ne'
  have hdist : ((totalCurv lam μ T / 2) * ‖primalIter r g s α x₀ ω₀ T - xOpt‖ ^ 2) /
      totalDualWeight lam T = (μ / 2) * ‖primalIter r g s α x₀ ω₀ T - xOpt‖ ^ 2 := by
    rw [totalCurv_def]; field_simp [hΛ.ne']
  rw [add_div, add_div, hdist] at hdiv; refine hdiv.trans_eq' ?_
  rw [show (feasibleDualWeight s lam (primalIter r g s α x₀ ω₀) T / totalDualWeight lam T) *
      (primalGap (f 0) r s lam (primalIter r g s α x₀ ω₀) xOpt nOpt T + dualGap f g r s lam μ
        (primalIter r g s α x₀ ω₀) (primalRegSubgrad r g s α x₀ ω₀) ω₀ xOpt T) =
      (feasibleDualWeight s lam (primalIter r g s α x₀ ω₀) T * primalGap (f 0) r s lam
          (primalIter r g s α x₀ ω₀) xOpt nOpt T + feasibleDualWeight s lam (primalIter r g s α x₀
          ω₀) T * dualGap f g r s lam μ (primalIter r g s α x₀ ω₀) (primalRegSubgrad r g s α x₀ ω₀)
          ω₀ xOpt T) / totalDualWeight lam T by ring, hp, hd]; ring

/-- Deterministic unnormalized primal–dual rate bound combining `primalInductionStep_det` and
`unnormDualResidual_pointwise_step`, without measurability or measure hypotheses. -/
theorem unnorm_primalDual_rate_det [CompleteSpace H] {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {α lam : ℕ → ℝ}
    {μ : ℝ} {x₀ xOpt nOpt xSL nSL : H} {L₀ L₁ : ℝ} (ω₀ : ℕ → Ω) (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : IsUniformlyStronglyConvex f μ) (hs : IsSwitchingMap f s)
    (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂)
    (hg_sub : ∀ i x, g i x (ω₀ 0) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t) (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hC_Opt : HasSubgradQuadGrowth (Measure.dirac ()) f (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) r s
      xOpt nOpt L₀ L₁ α x₀) (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k}) (T : ℕ) :
    let P_unit := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
    let g_unit := fun i z (_ : Unit) ↦ g i z (ω₀ 0)
    let x := primalIter r g s α x₀ ω₀
    let n := primalRegSubgrad r g s α x₀ ω₀
    (totalCurv lam μ T / 2) * ‖x T - xOpt‖ ^ 2 + (feasibleDualWeight s lam x T *
        (f 0 xOpt + (r xOpt).toReal) - sInf (Set.range (dualQuadModel f g r s lam μ x n ω₀ T))) +
      (unnormPrimalVal (f 0) r s lam x xOpt nOpt T -
        feasibleDualWeight s lam x T * (f 0 xOpt + (r xOpt).toReal)) ≤
      L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) +
        blowupConst P_unit f g_unit r s α lam x₀ xOpt nOpt xSL nSL L₁ :=
  unnorm_primalDual_rate_det_core ω₀ hs hg_det hα hlam hopt hnOpt hC_Opt hbdd
    (fun k ↦ primalInductionStep_det hr hconv hlsc hf hα (fun t ↦ (hlam t).le) hstep
      hnOpt.mem_subdifferential ω₀ k (hg_det _ _ (ω₀ k) (ω₀ 0) ▸ hg_sub _ _)
      (hasSubgradQuadGrowthAt_det_of_g_unit hg_det hC_Opt k))
    (fun k ↦ unnormDualResidual_pointwise_step f g hr hconv hlsc s lam α hμ x₀ xOpt nOpt ω₀
      (k := k) (fun t _ ↦ hα t) (fun t _ ↦ hlam t) (fun t _ ↦ hstep t) hnOpt.mem_subdifferential)
    T

/-- Deterministic `thm:super-rate` under positivity of `feasibleDualWeight`, without
measurability or measure hypotheses. -/
theorem primalDual_rate_of_feasibleDualWeight_pos_det [CompleteSpace H] {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {α lam : ℕ → ℝ}
    {μ : ℝ} {x₀ xOpt nOpt xSL nSL : H} {L₀ L₁ : ℝ} (ω₀ : ℕ → Ω) (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : IsUniformlyStronglyConvex f μ) (hs : IsSwitchingMap f s)
    (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂)
    (hg_sub : ∀ i x, g i x (ω₀ 0) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t) (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hC_Opt : HasSubgradQuadGrowth (Measure.dirac ()) f (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) r s
      xOpt nOpt L₀ L₁ α x₀) (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k}) {T : ℕ} (hT : 0 < T)
    (hfeas : 0 < feasibleDualWeight s lam (primalIter r g s α x₀ ω₀) T) :
    let P_unit := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
    let g_unit := fun i z (_ : Unit) ↦ g i z (ω₀ 0)
    let Λ := totalDualWeight lam T
    (feasibleDualWeight s lam (primalIter r g s α x₀ ω₀) T / Λ) *
        (primalGap (f 0) r s lam (primalIter r g s α x₀ ω₀) xOpt nOpt T + dualGap f g r s lam μ
          (primalIter r g s α x₀ ω₀) (primalRegSubgrad r g s α x₀ ω₀) ω₀ xOpt T) +
        (μ / 2) * ‖primalIter r g s α x₀ ω₀ T - xOpt‖ ^ 2 ≤
      (L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) +
        blowupConst P_unit f g_unit r s α lam x₀ xOpt nOpt xSL nSL L₁) / Λ :=
  primalDual_rate_of_unnorm_det ω₀ hlam hT hfeas
    (unnorm_primalDual_rate_det (xSL := xSL) (nSL := nSL) ω₀ hr hconv hlsc hμ hf hs hg_det hg_sub
      hα hlam hstep hopt hnOpt hC_Opt hbdd T)

/-- Deterministic unconstrained (`m = 0`) `thm:super-rate`, without measurability or measure
hypotheses. -/
theorem primalDual_rate_unconstrained_det [CompleteSpace H] {f : Fin 1 → H → ℝ}
    {g : Fin 1 → H → Ω → H} {r : H → EReal} {s : H → Fin 1} {α lam : ℕ → ℝ} {μ : ℝ}
    {x₀ xOpt nOpt xSL nSL : H} {L₀ L₁ : ℝ} (ω₀ : ℕ → Ω) (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : IsUniformlyStronglyConvex f μ) (hs : IsSwitchingMap f s)
    (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂)
    (hg_sub : ∀ i x, g i x (ω₀ 0) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t) (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hC_Opt : HasSubgradQuadGrowth (Measure.dirac ()) f (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) r s
      xOpt nOpt L₀ L₁ α x₀) (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k}) {T : ℕ} (hT : 0 < T) :
    let P_unit := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
    let g_unit := fun i z (_ : Unit) ↦ g i z (ω₀ 0)
    let Λ := totalDualWeight lam T
    primalGap (f 0) r s lam (primalIter r g s α x₀ ω₀) xOpt nOpt T + dualGap f g r s lam μ
        (primalIter r g s α x₀ ω₀) (primalRegSubgrad r g s α x₀ ω₀) ω₀ xOpt T +
        (μ / 2) * ‖primalIter r g s α x₀ ω₀ T - xOpt‖ ^ 2 ≤
      (L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) +
        blowupConst P_unit f g_unit r s α lam x₀ xOpt nOpt xSL nSL L₁) / Λ := by
  have hΛ : 0 < totalDualWeight lam T := totalDualWeight_pos hT fun i _ ↦ hlam i
  have hfw : feasibleDualWeight s lam (primalIter r g s α x₀ ω₀) T = totalDualWeight lam T := by
    simp [feasibleDualWeight_def, totalDualWeight_def, Fin.eq_zero]
  have hrate := primalDual_rate_of_feasibleDualWeight_pos_det (xSL := xSL) (nSL := nSL) ω₀ hr hconv
    hlsc hμ hf hs hg_det hg_sub hα hlam hstep hopt hnOpt hC_Opt hbdd hT (hfw ▸ hΛ)
  dsimp only at hrate ⊢; rwa [hfw, div_self hΛ.ne', one_mul] at hrate

/-- **Deterministic constrained convergence rate** combining `prop:slater-ratio` and
`thm:super-rate` (`super-results.tex:335–338` for arbitrary schedules), without measurability,
topology, or measure hypotheses on `H` or `Ω`. -/
theorem primalDual_rate_deterministic_of_slater [CompleteSpace H] {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {α lam : ℕ → ℝ}
    {μ : ℝ} {x₀ xOpt nOpt xSL nSL : H} {L₀ L₁ : ℝ} (ω₀ : ℕ → Ω) (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : IsUniformlyStronglyConvex f μ) (hs : IsSwitchingMap f s)
    (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂)
    (hg_sub : ∀ i x, g i x (ω₀ 0) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t) (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hSL : IsSlaterPoint f r xSL) (hnSL : nSL ∈ TauCeti.subdifferential (innerₗ H) r xSL)
    (hC_Opt : HasSubgradQuadGrowth (Measure.dirac ()) f (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) r s
      xOpt nOpt L₀ L₁ α x₀) (hC_SL : HasSubgradQuadGrowth (Measure.dirac ()) f
      (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) r s xSL nSL L₀ L₁ α x₀)
    (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k}) {T : ℕ} (hT : 0 < T)
    (hmargin : L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) + blowupConst
        (Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())) f (fun i z (_ : Unit) ↦ g i z (ω₀ 0))
        r s α lam x₀ xOpt nOpt xSL nSL L₁ < slaterMargin f xSL * totalDualWeight lam T) :
    let P_unit := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
    let g_unit := fun i z (_ : Unit) ↦ g i z (ω₀ 0)
    let Λ := totalDualWeight lam T; let τSL := slaterMargin f xSL
    let gapSL := relaxedObj (f 0) r xSL nSL xSL - sInf (Set.range (relaxedObj (f 0) r xSL nSL))
    let C₀ := blowupConst P_unit f g_unit r s α lam x₀ xOpt nOpt xSL nSL L₁
    let rate := (L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) + C₀) / Λ
    primalGap (f 0) r s lam (primalIter r g s α x₀ ω₀) xOpt nOpt T + dualGap f g r s lam μ
        (primalIter r g s α x₀ ω₀) (primalRegSubgrad r g s α x₀ ω₀) ω₀ xOpt T +
        (μ / 2) * ‖primalIter r g s α x₀ ω₀ T - xOpt‖ ^ 2 ≤
          ((2 * gapSL + τSL) / (τSL - rate)) * rate := by
  let P_unit := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
  let g_unit := fun i z (_ : Unit) ↦ g i z (ω₀ 0)
  let Λ := totalDualWeight lam T; let τSL := slaterMargin f xSL
  let gapSL := relaxedObj (f 0) r xSL nSL xSL - sInf (Set.range (relaxedObj (f 0) r xSL nSL))
  let C₀ := blowupConst P_unit f g_unit r s α lam x₀ xOpt nOpt xSL nSL L₁
  let rate := (L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) + C₀) / Λ
  have hΛ : 0 < Λ := totalDualWeight_pos hT fun i _ ↦ hlam i
  have hτSL : 0 < τSL := slaterMargin_pos_of_isSlaterPoint hSL
  have hgap : 0 ≤ gapSL := sub_nonneg.2 (sInf_range_relaxedObj_le_self hμ (hf 0) (hg_sub 0 xSL))
  have hge := feasibleDualWeight_ge_det ω₀ hr hconv hlsc hμ hf hs hg_det hg_sub hα hlam hstep
    hopt hnOpt hSL hnSL hC_SL hbdd T
  have hfeas := feasibleDualWeight_pos_of_det ω₀ hr hconv hlsc hμ hf hs hg_det hg_sub hα hlam
    hstep hopt hnOpt hSL hnSL hC_SL hbdd hmargin
  have hmain := primalDual_rate_of_feasibleDualWeight_pos_det (xSL := xSL) (nSL := nSL) ω₀ hr hconv
    hlsc hμ hf hs hg_det hg_sub hα hlam hstep hopt hnOpt hC_Opt hbdd hT hfeas
  change (τSL * Λ - L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) - C₀) / (2 * gapSL + τSL) ≤
    feasibleDualWeight s lam (primalIter r g s α x₀ ω₀) T at hge
  change (feasibleDualWeight s lam (primalIter r g s α x₀ ω₀) T / Λ) *
      (primalGap (f 0) r s lam (primalIter r g s α x₀ ω₀) xOpt nOpt T + dualGap f g r s lam μ
        (primalIter r g s α x₀ ω₀) (primalRegSubgrad r g s α x₀ ω₀) ω₀ xOpt T) +
      (μ / 2) * ‖primalIter r g s α x₀ ω₀ T - xOpt‖ ^ 2 ≤ rate at hmain
  set w := feasibleDualWeight s lam (primalIter r g s α x₀ ω₀) T / Λ
  set rLB := (τSL / (2 * gapSL + τSL)) * (1 - rate / τSL)
  have hrate_lt : rate < τSL := (div_lt_iff₀ hΛ).2 hmargin
  have hsl' : rLB ≤ w := by
    refine (div_le_div_of_nonneg_right hge hΛ.le).trans_eq' ?_
    dsimp only [rLB, rate]; field_simp [hΛ.ne', hτSL.ne', (by positivity : 2 * gapSL + τSL ≠ 0)]
    ring
  have hrLB_pos : 0 < rLB :=
    mul_pos (div_pos hτSL (by linarith)) (sub_pos.2 ((div_lt_one hτSL).2 hrate_lt))
  have hw_le : w ≤ 1 :=
    (div_le_one hΛ).2 (feasibleDualWeight_le_totalDualWeight fun i _ ↦ (hlam i).le)
  have hdist_nn : 0 ≤ (μ / 2) * ‖primalIter r g s α x₀ ω₀ T - xOpt‖ ^ 2 := by positivity
  have hw_prod : w * (primalGap (f 0) r s lam (primalIter r g s α x₀ ω₀) xOpt nOpt T + dualGap f g
        r s lam μ (primalIter r g s α x₀ ω₀) (primalRegSubgrad r g s α x₀ ω₀) ω₀ xOpt T +
        (μ / 2) * ‖primalIter r g s α x₀ ω₀ T - xOpt‖ ^ 2) ≤ rate := by nlinarith
  have hrate_nn : 0 ≤ rate := div_nonneg (add_nonneg (mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam k).le (hα k).le))
    (blowupConst_nonneg hopt hnOpt hs fun t ↦ (hlam t).le)) hΛ.le
  have hres : primalGap (f 0) r s lam (primalIter r g s α x₀ ω₀) xOpt nOpt T + dualGap f g r s
      lam μ (primalIter r g s α x₀ ω₀) (primalRegSubgrad r g s α x₀ ω₀) ω₀ xOpt T +
      (μ / 2) * ‖primalIter r g s α x₀ ω₀ T - xOpt‖ ^ 2 ≤ ((2 * gapSL + τSL) / (τSL - rate)) *
      rate := by
    refine ((le_div_iff₀' (hrLB_pos.trans_le hsl')).2 hw_prod).trans
      ((div_le_div_of_nonneg_left hrate_nn hrLB_pos hsl').trans_eq ?_)
    have hsub_ne : τSL - rate ≠ 0 := by linarith
    dsimp only [rLB]; field_simp [hτSL.ne', hsub_ne]
  exact hres

/-- **Remark 5 limiting primal–dual convergence (`super-results.tex:348–353`)**:
under deterministic subgradients, finite cutoff (`hbdd`), and `∑ λ_k α_k / ∑ λ_k → 0`,
`max {primalGap_T, dualGap_T, ‖x_T - xOpt‖²} → 0` as `T → ∞` (without measurability or
measure hypotheses). -/
theorem tendsto_primalDualGap_and_distSq_zero [CompleteSpace H] {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {α lam : ℕ → ℝ}
    {μ : ℝ} {x₀ xOpt nOpt xSL nSL : H} {L₀ L₁ : ℝ} (ω₀ : ℕ → Ω) (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r) (hμ : 0 < μ)
    (hf : IsUniformlyStronglyConvex f μ) (hs : IsSwitchingMap f s)
    (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂)
    (hg_sub : ∀ i x, g i x (ω₀ 0) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t) (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hopt : IsConstrainedOpt f r xOpt) (hnOpt : IsOptSubgradient f r xOpt nOpt)
    (hSL : IsSlaterPoint f r xSL) (hnSL : nSL ∈ TauCeti.subdifferential (innerₗ H) r xSL)
    (hC_Opt : HasSubgradQuadGrowth (Measure.dirac ()) f (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) r s
      xOpt nOpt L₀ L₁ α x₀) (hC_SL : HasSubgradQuadGrowth (Measure.dirac ()) f
      (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) r s xSL nSL L₀ L₁ α x₀)
    (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k})
    (hratio : Tendsto (fun T ↦ (∑ k ∈ Finset.range T, lam k * α k) / totalDualWeight lam T)
      atTop (𝓝 0)) :
    Tendsto (fun T ↦ max (primalGap (f 0) r s lam (primalIter r g s α x₀ ω₀) xOpt nOpt T)
        (max (dualGap f g r s lam μ (primalIter r g s α x₀ ω₀)
          (primalRegSubgrad r g s α x₀ ω₀) ω₀ xOpt T)
          (‖primalIter r g s α x₀ ω₀ T - xOpt‖ ^ 2))) atTop (𝓝 0) := by
  let P_unit := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
  let g_unit := fun i z (_ : Unit) ↦ g i z (ω₀ 0); let τSL := slaterMargin f xSL
  let gapSL := relaxedObj (f 0) r xSL nSL xSL - sInf (Set.range (relaxedObj (f 0) r xSL nSL))
  let C₀ := blowupConst P_unit f g_unit r s α lam x₀ xOpt nOpt xSL nSL L₁
  let rate : ℕ → ℝ := fun T ↦ (L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) + C₀) /
    totalDualWeight lam T
  have hτSL : 0 < τSL := slaterMargin_pos_of_isSlaterPoint hSL
  have hgap : 0 ≤ gapSL := sub_nonneg.2 (sInf_range_relaxedObj_le_self hμ (hf 0) (hg_sub 0 xSL))
  have hΛ_top := tendsto_totalDualWeight_atTop_of_ratio hα hlam hratio
  have hrate_tend : Tendsto rate atTop (𝓝 0) := by
    rw [show rate = fun T ↦ L₀ ^ 2 * ((∑ k ∈ Finset.range T, lam k * α k) /
        totalDualWeight lam T) + C₀ / totalDualWeight lam T from by ext T; dsimp [rate]; ring]
    simpa only [mul_zero, add_zero] using ((tendsto_const_nhds (x := L₀ ^ 2)).mul hratio).add
      (tendsto_const_nhds.div_atTop hΛ_top)
  let K : ℝ := (2 * gapSL + τSL) / (τSL / 2); let M : ℝ := max K (K / (μ / 2))
  have hK_nn : 0 ≤ K := by positivity
  have hupper_tend : Tendsto (fun T ↦ M * rate T) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := M)).mul hrate_tend
  have hev_le : ∀ᶠ T in atTop, max (primalGap (f 0) r s lam (primalIter r g s α x₀ ω₀) xOpt nOpt T)
      (max (dualGap f g r s lam μ (primalIter r g s α x₀ ω₀) (primalRegSubgrad r g s α x₀ ω₀) ω₀
        xOpt T) (‖primalIter r g s α x₀ ω₀ T - xOpt‖ ^ 2)) ≤ M * rate T := by
    filter_upwards [eventually_atTop.2 ⟨1, fun _ h ↦ h⟩,
      hrate_tend.eventually (Iio_mem_nhds (by positivity : 0 < τSL / 2))] with T hT hr_lt
    have hΛ : 0 < totalDualWeight lam T := totalDualWeight_pos hT fun i _ ↦ hlam i
    have hmargin : L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) + C₀ <
        τSL * totalDualWeight lam T := (div_lt_iff₀ hΛ).1 (hr_lt.trans (half_lt_self hτSL))
    have hfeas := feasibleDualWeight_pos_of_det ω₀ hr hconv hlsc hμ hf hs hg_det hg_sub hα hlam
      hstep hopt hnOpt hSL hnSL hC_SL hbdd hmargin
    have hp_nn := primalGap_nonneg_of_opt hs (fun k _ ↦ (hlam k).le) hnOpt.2 hfeas
    have hd_nn := dualGap_nonneg_of_subdifferential (n := primalRegSubgrad r g s α x₀ ω₀) hf
      (fun i _ ↦ (hlam i).le) hμ (fun i _ ↦ hg_det _ _ (ω₀ i) (ω₀ 0) ▸ hg_sub _ _)
      (fun i _ hsi ↦ by
        rw [primalRegSubgrad_succ]; simp only [hsi, ↓reduceIte]
        exact primalSubgrad_sub_mem_subdifferential hr hconv hlsc g s α x₀ ω₀ (hα i) hsi)
      hopt.feasible hopt.apply_ne_top hfeas
    have hdet := primalDual_rate_deterministic_of_slater ω₀ hr hconv hlsc hμ hf hs hg_det hg_sub
      hα hlam hstep hopt hnOpt hSL hnSL hC_Opt hC_SL hbdd hT hmargin
    dsimp only at hdet
    have hrate_nn : 0 ≤ rate T := div_nonneg (add_nonneg (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam k).le (hα k).le))
      (blowupConst_nonneg hopt hnOpt hs fun t ↦ (hlam t).le)) hΛ.le
    have hK_ge : (2 * gapSL + τSL) / (τSL - rate T) ≤ K :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    have hsum_le : primalGap (f 0) r s lam (primalIter r g s α x₀ ω₀) xOpt nOpt T + dualGap f g r s
        lam μ (primalIter r g s α x₀ ω₀) (primalRegSubgrad r g s α x₀ ω₀) ω₀ xOpt T +
        (μ / 2) * ‖primalIter r g s α x₀ ω₀ T - xOpt‖ ^ 2 ≤ K * rate T :=
      hdet.trans (mul_le_mul_of_nonneg_right hK_ge hrate_nn)
    have hnorm_nn : 0 ≤ (μ / 2) * ‖primalIter r g s α x₀ ω₀ T - xOpt‖ ^ 2 := by positivity
    have hK_le : K * rate T ≤ M * rate T := mul_le_mul_of_nonneg_right (le_max_left _ _) hrate_nn
    refine max_le (le_trans (by linarith) hK_le) (max_le (le_trans (by linarith) hK_le) ?_)
    have hdiv_μ : ‖primalIter r g s α x₀ ω₀ T - xOpt‖ ^ 2 ≤ (K / (μ / 2)) * rate T := by
      rw [div_mul_eq_mul_div, le_div_iff₀' (half_pos hμ)]; linarith
    exact hdiv_μ.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hrate_nn)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
    (Eventually.of_forall fun _ ↦ le_max_of_le_right (le_max_of_le_right (sq_nonneg _))) hev_le

/-- Deterministic unnormalized primal–dual rate bound for `r = 0`, requiring neither
`[CompleteSpace H]` nor any measurability or measure hypotheses. -/
theorem unnorm_primalDual_rate_det_zero_reg {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ}
    {x₀ xOpt xSL nSL : H} {L₀ L₁ : ℝ} (ω₀ : ℕ → Ω) (hμ : 0 < μ)
    (hf : IsUniformlyStronglyConvex f μ) (hs : IsSwitchingMap f s)
    (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂)
    (hg_sub : ∀ i x, g i x (ω₀ 0) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t) (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hopt : IsConstrainedOpt f 0 xOpt) (hC_Opt : HasSubgradQuadGrowth (Measure.dirac ()) f
      (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) 0 s xOpt 0 L₀ L₁ α x₀)
    (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k}) (T : ℕ) :
    let P_unit := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
    let g_unit := fun i z (_ : Unit) ↦ g i z (ω₀ 0)
    let x := primalIter (0 : H → EReal) g s α x₀ ω₀
    let n := primalRegSubgrad (0 : H → EReal) g s α x₀ ω₀
    (totalCurv lam μ T / 2) * ‖x T - xOpt‖ ^ 2 + (feasibleDualWeight s lam x T * f 0 xOpt -
        sInf (Set.range (dualQuadModel f g 0 s lam μ x n ω₀ T))) +
      (unnormPrimalVal (f 0) 0 s lam x xOpt 0 T - feasibleDualWeight s lam x T * f 0 xOpt) ≤
      L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) +
        blowupConst P_unit f g_unit 0 s α lam x₀ xOpt 0 xSL nSL L₁ := by
  have hn0 : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (0 : H → EReal) xOpt :=
    (TauCeti.mem_subdifferential_iff (innerₗ H)).2 ⟨by simp, by simp, fun _ ↦ by simp⟩
  have hnOpt : IsOptSubgradient f 0 xOpt 0 := ⟨hn0, fun z hz ↦ by
    rw [relaxedObj_zero_reg, relaxedObj_zero_reg]
    simpa only [Pi.zero_apply, add_zero, EReal.coe_le_coe_iff] using hopt.apply_le hz⟩
  have hcore := unnorm_primalDual_rate_det_core (xSL := xSL) (nSL := nSL) ω₀ hs hg_det hα hlam
    hopt hnOpt hC_Opt hbdd
    (fun k ↦ primalInductionStep_det_zero_reg hf hα (fun t ↦ (hlam t).le) hstep ω₀ k
      (hg_det _ _ (ω₀ k) (ω₀ 0) ▸ hg_sub _ _)
      (hasSubgradQuadGrowthAt_det_of_g_unit hg_det hC_Opt k))
    (fun k ↦ by
      have hdu := unnormDualResidual_pointwise_step_zero_reg f g s lam α hμ x₀ xOpt ω₀
        (k := k) (fun t _ ↦ hα t) (fun t _ ↦ hlam t) (fun t _ ↦ hstep t)
      simpa only [Pi.zero_apply, EReal.toReal_zero, add_zero, ite_self] using hdu)
    T
  simpa only [Pi.zero_apply, EReal.toReal_zero, add_zero] using hcore

/-- Deterministic `thm:super-rate` for `r = 0` under positivity of `feasibleDualWeight`,
requiring neither `[CompleteSpace H]` nor any measurability or measure hypotheses. -/
theorem primalDual_rate_of_feasibleDualWeight_pos_det_zero_reg {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {s : H → Fin (m + 1)} {α lam : ℕ → ℝ} {μ : ℝ}
    {x₀ xOpt xSL nSL : H} {L₀ L₁ : ℝ} (ω₀ : ℕ → Ω) (hμ : 0 < μ)
    (hf : IsUniformlyStronglyConvex f μ) (hs : IsSwitchingMap f s)
    (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂)
    (hg_sub : ∀ i x, g i x (ω₀ 0) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t) (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hopt : IsConstrainedOpt f 0 xOpt) (hC_Opt : HasSubgradQuadGrowth (Measure.dirac ()) f
      (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) 0 s xOpt 0 L₀ L₁ α x₀)
    (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k}) {T : ℕ} (hT : 0 < T)
    (hfeas : 0 < feasibleDualWeight s lam (primalIter (0 : H → EReal) g s α x₀ ω₀) T) :
    let P_unit := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
    let g_unit := fun i z (_ : Unit) ↦ g i z (ω₀ 0)
    let Λ := totalDualWeight lam T
    (feasibleDualWeight s lam (primalIter (0 : H → EReal) g s α x₀ ω₀) T / Λ) *
        (primalGap (f 0) 0 s lam (primalIter 0 g s α x₀ ω₀) xOpt 0 T + dualGap f g 0 s lam μ
          (primalIter 0 g s α x₀ ω₀) (primalRegSubgrad 0 g s α x₀ ω₀) ω₀ xOpt T) +
        (μ / 2) * ‖primalIter 0 g s α x₀ ω₀ T - xOpt‖ ^ 2 ≤
      (L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) +
        blowupConst P_unit f g_unit 0 s α lam x₀ xOpt 0 xSL nSL L₁) / Λ := by
  have h_unnorm := unnorm_primalDual_rate_det_zero_reg (xSL := xSL) (nSL := nSL) ω₀ hμ hf hs
    hg_det hg_sub hα hlam hstep hopt hC_Opt hbdd T
  dsimp only at h_unnorm ⊢
  refine primalDual_rate_of_unnorm_det ω₀ hlam hT hfeas ?_
  simpa only [Pi.zero_apply, EReal.toReal_zero, add_zero] using h_unnorm

/-- Deterministic unconstrained (`m = 0`) `thm:super-rate` for `r = 0`, requiring neither
`[CompleteSpace H]` nor any measurability or measure hypotheses. -/
theorem primalDual_rate_unconstrained_det_zero_reg {f : Fin 1 → H → ℝ} {g : Fin 1 → H → Ω → H}
    {s : H → Fin 1} {α lam : ℕ → ℝ} {μ : ℝ} {x₀ xOpt xSL nSL : H} {L₀ L₁ : ℝ} (ω₀ : ℕ → Ω)
    (hμ : 0 < μ) (hf : IsUniformlyStronglyConvex f μ) (hs : IsSwitchingMap f s)
    (hg_det : ∀ i x ξ₁ ξ₂, g i x ξ₁ = g i x ξ₂)
    (hg_sub : ∀ i x, g i x (ω₀ 0) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x)
    (hα : ∀ t, 0 < α t) (hlam : ∀ t, 0 < lam t) (hstep : ∀ t, totalCurv lam μ (t + 1) * α t = lam t)
    (hopt : IsConstrainedOpt f 0 xOpt) (hC_Opt : HasSubgradQuadGrowth (Measure.dirac ()) f
      (fun i z (_ : Unit) ↦ g i z (ω₀ 0)) 0 s xOpt 0 L₀ L₁ α x₀)
    (hbdd : BddAbove {k : ℕ | 1 < L₁ * α k}) {T : ℕ} (hT : 0 < T) :
    let P_unit := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())
    let g_unit := fun i z (_ : Unit) ↦ g i z (ω₀ 0); let Λ := totalDualWeight lam T
    primalGap (f 0) 0 s lam (primalIter (0 : H → EReal) g s α x₀ ω₀) xOpt 0 T +
        dualGap f g 0 s lam μ (primalIter 0 g s α x₀ ω₀) (primalRegSubgrad 0 g s α x₀ ω₀) ω₀
          xOpt T + (μ / 2) * ‖primalIter 0 g s α x₀ ω₀ T - xOpt‖ ^ 2 ≤
      (L₀ ^ 2 * (∑ k ∈ Finset.range T, lam k * α k) +
        blowupConst P_unit f g_unit 0 s α lam x₀ xOpt 0 xSL nSL L₁) / Λ := by
  have hΛ : 0 < totalDualWeight lam T := totalDualWeight_pos hT fun i _ ↦ hlam i
  have hfw : feasibleDualWeight s lam (primalIter (0 : H → EReal) g s α x₀ ω₀) T =
      totalDualWeight lam T := by
    simp [feasibleDualWeight_def, totalDualWeight_def, Fin.eq_zero]
  have hrate := primalDual_rate_of_feasibleDualWeight_pos_det_zero_reg (xSL := xSL) (nSL := nSL)
    ω₀ hμ hf hs hg_det hg_sub hα hlam hstep hopt hC_Opt hbdd hT (hfw ▸ hΛ)
  dsimp only at hrate ⊢; rwa [hfw, div_self hΛ.ne', one_mul] at hrate

end DeterministicConvergence

/-! ### 6. Non-vacuity and strict positivity witness on `[Nontrivial H]` -/

section Witnesses

/-- **`[Nontrivial H]` joint witness for `prop:slater-ratio` and `thm:super-rate`**:
on any nontrivial Hilbert space `H` with `m = 1`, `f 0 x = ‖x‖² / 2`, `f 1 x = ‖x‖² / 2 - ‖v‖² / 2`
(`v ≠ 0`), `μ = 1`, `α_k = 1 / (k + 1)`, `λ_k = 1`, `xOpt = xSL = 0`, and infeasible start
`x₀ = (2 : ℝ) • v`:
- `T = 2` has strictly positive Slater margin `τSL = ‖v‖² / 2 > 0`, positive blowup constant
  `C₀ = 2 * ‖v‖² > 0`, fractional feasible dual weight `1 / 2`, and positive dual gap
  `dualGap = ‖v‖² / 2 > 0`, while both `prop:slater-ratio` and `thm:super-rate` hold. -/
theorem exists_slater_and_primalDual_rate_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (f : Fin 2 → H → ℝ) (g : Fin 2 → H → Unit → H) (s : H → Fin 2) (x₀ : H),
      let μ₀ : Measure Unit := Measure.dirac (); let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
      let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1); let lam : ℕ → ℝ := fun _ ↦ 1
      let ω₀ : ℕ → Unit := fun _ ↦ ()
      IsUniformlyStronglyConvex f 1 ∧ IsConstrainedOpt f 0 0 ∧ IsOptSubgradient f 0 0 0 ∧
        IsSlaterPoint f 0 0 ∧ 0 < slaterMargin f 0 ∧
        HasSubgradQuadGrowth μ₀ f g 0 s 0 0 0 2 α x₀ ∧ s x₀ ≠ 0 ∧
        feasibleDualWeight s lam (primalIter 0 g s α x₀ ω₀) 2 / totalDualWeight lam 2 = 1 / 2 ∧
        0 < blowupConst P f g 0 s α lam x₀ 0 0 0 0 2 ∧
        0 < dualGap f g 0 s lam 1 (primalIter 0 g s α x₀ ω₀)
          (primalRegSubgrad 0 g s α x₀ ω₀) ω₀ 0 2 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let μ₀ : Measure Unit := Measure.dirac (); let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let f : Fin 2 → H → ℝ := fun i x ↦ if i = 0 then ‖x‖ ^ 2 / 2 else ‖x‖ ^ 2 / 2 - ‖v‖ ^ 2 / 2
  let g : Fin 2 → H → Unit → H := fun _ x _ ↦ x; let s : H → Fin 2 := defaultSwitch f
  let x₀ : H := (2 : ℝ) • v; let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let lam : ℕ → ℝ := fun _ ↦ 1; let ω₀ : ℕ → Unit := fun _ ↦ ()
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  have hx0_sq : ‖x₀‖ ^ 2 = 4 * ‖v‖ ^ 2 := by
    simp only [x₀, norm_smul, Real.norm_ofNat, mul_pow]; ring
  have hf_sc : IsUniformlyStronglyConvex f 1 := fun i ↦ by
    have heq : f i = quadAnchor (if i = 0 then (0 : ℝ) else -(‖v‖ ^ 2 / 2)) 1 (0 : H) := by
      ext x; simp only [f, quadAnchor_def, sub_zero]; split_ifs <;> ring
    rw [heq]; exact strongConvexOn_quadAnchor _ 1 0
  have hn0 : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (0 : H → EReal) 0 :=
    (TauCeti.mem_subdifferential_iff (innerₗ H)).2 ⟨by simp, by simp, fun _ ↦ by simp⟩
  have hopt : IsConstrainedOpt f 0 0 := ⟨fun j ↦ by
    simp only [Fin.eq_zero j, Fin.succ_zero_eq_one, f, one_ne_zero, ↓reduceIte, norm_zero]
    linarith, by simp, by simp, fun x _ ↦ by
      simp only [f, ↓reduceIte, norm_zero]; norm_num; positivity⟩
  have hopt_sub : IsOptSubgradient f 0 0 0 := ⟨hn0, fun x _ ↦ by
    rw [relaxedObj_self, relaxedObj_def]
    simp only [f, ↓reduceIte, norm_zero, Pi.zero_apply, EReal.toReal_zero, inner_zero_left,
      add_zero]; norm_num; positivity⟩
  have hSL : IsSlaterPoint f 0 0 := ⟨⟨0, hn0⟩, fun j ↦ by
    simp only [Fin.eq_zero j, Fin.succ_zero_eq_one, f, one_ne_zero, ↓reduceIte, norm_zero]
    linarith⟩
  have hτSL : slaterMargin f 0 = ‖v‖ ^ 2 / 2 := by
    simp only [slaterMargin_of_pos Nat.zero_lt_one, f, Finset.univ_unique, Finset.sup'_singleton]
    norm_num
  have hs_ne0 : s x₀ ≠ 0 := fun h0 ↦ by
    have hle := ((defaultSwitch_eq_zero_iff f x₀).1 h0) 0
    simp only [f, Fin.succ_zero_eq_one, one_ne_zero, ↓reduceIte, x₀, norm_smul, Real.norm_ofNat,
      mul_pow, sub_nonpos] at hle; linarith
  have hs0 : s 0 = 0 := (defaultSwitch_eq_zero_iff f 0).2 fun j ↦ by
    simp only [Fin.eq_zero j, Fin.succ_zero_eq_one, f, one_ne_zero, ↓reduceIte, norm_zero]; linarith
  have hx_eq : ∀ (k : ℕ) (ξ : ℕ → Unit),
      primalIter (0 : H → EReal) g s α x₀ ξ k = if k = 0 then x₀ else 0 := fun k ξ ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [primalIter_succ, primalStep_zero_reg, ih]; cases k <;> simp [α, g]
  have hs1 : s x₀ = 1 := Fin.eq_one_of_ne_zero _ hs_ne0
  have hC : HasSubgradQuadGrowth μ₀ f g 0 s 0 0 0 2 α x₀ := fun k ξ ↦ by
    refine ⟨by norm_num, fun hs_k ↦ ⟨integrable_dirac eNorm_lt_top, ?_⟩, fun hs_k ↦
      ⟨integrable_dirac eNorm_lt_top, ?_⟩⟩
    · have hk0 : k ≠ 0 := fun hk ↦ hs_ne0 (by rwa [hx_eq, hk] at hs_k)
      simp [g, hx_eq k ξ, hk0]
    · have hk0 : k = 0 := by_contra fun hne ↦ hs_k (by simp only [hx_eq k ξ, hne, ↓reduceIte, hs0])
      subst hk0; rw [primalIter_zero, switchGap_of_ne_zero _ _ _ _ hs_ne0]
      simp only [g, integral_const, probReal_univ, one_smul, zero_pow two_ne_zero, zero_add, hs1,
        f, one_ne_zero, ↓reduceIte, norm_zero, zero_div, zero_sub]
      rw [hx0_sq]; linarith
  have hfw : feasibleDualWeight s lam (primalIter 0 g s α x₀ ω₀) 2 / totalDualWeight lam 2 =
      1 / 2 := by
    simp only [feasibleDualWeight_def, totalDualWeight_def, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, lam, hx_eq 0 ω₀, ↓reduceIte, hs_ne0,
      hx_eq 1 ω₀, Nat.one_ne_zero, hs0]; norm_num
  have hC0 : blowupConst P f g 0 s α lam x₀ 0 0 0 0 2 = 2 * ‖v‖ ^ 2 := by
    have hbd_step : ∀ k : ℕ, k ≠ 0 → ¬ 1 < 2 * α k := fun k hk hlt ↦ by
      have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
      have h2 : 2 * (1 / ((k : ℝ) + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      dsimp [α] at hlt; linarith
    have hbdd : BddAbove {k : ℕ | 1 < 2 * α k} :=
      ⟨0, fun k hk ↦ by_contra fun hgt ↦ hbd_step k (Nat.ne_of_gt (not_le.1 hgt)) hk⟩
    have hset : {k : ℕ | 1 < 2 * α k} = {0} := by
      ext k; exact ⟨fun hk ↦ by_contra fun hne ↦ hbd_step k hne hk, by rintro rfl; norm_num [α]⟩
    have hcut : divergenceCutoff 2 α = 0 := by
      classical
      rw [divergenceCutoff_def, hset, ite_eq_left_iff.2 (fun h ↦ absurd bddAbove_singleton h),
        csSup_singleton]
    rw [blowupConst_eq_sum_range_of_bddAbove P f g 0 s α lam x₀ 0 0 0 0 hbdd, hcut, zero_add,
      Finset.range_one, Finset.sum_singleton, blowupTerm_def]
    simp only [lam, α, Nat.cast_zero, zero_add, div_one, one_mul, mul_one, primalIter_zero,
      max_self]
    have hδ0 : switchGap f 0 0 0 (s x₀) x₀ = 2 * ‖v‖ ^ 2 := by
      rw [switchGap_of_ne_zero _ _ _ _ hs_ne0, hs1]
      simp only [f, one_ne_zero, ↓reduceIte, norm_zero, zero_pow two_ne_zero, zero_div, zero_sub]
      linarith [hx0_sq]
    simp_rw [hδ0, integral_const, probReal_univ, one_smul]
    rw [show max ((2 : ℝ) - 1) 0 = 1 by norm_num, one_mul]
  have hdual_gap : dualGap f g 0 s lam 1 (primalIter 0 g s α x₀ ω₀)
      (primalRegSubgrad 0 g s α x₀ ω₀) ω₀ 0 2 = ‖v‖ ^ 2 / 2 := by
    have hfw1 : feasibleDualWeight s lam (primalIter 0 g s α x₀ ω₀) 2 = 1 := by
      simp only [feasibleDualWeight_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, lam, hx_eq 0 ω₀, ↓reduceIte, hs_ne0, hx_eq 1 ω₀, Nat.one_ne_zero, hs0]
    have hlin : ∀ z : H, dualLinearizedRegModel (0 : H → EReal) s lam
        (primalIter 0 g s α x₀ ω₀) (primalRegSubgrad 0 g s α x₀ ω₀) 2 z = 0 := fun z ↦ by
      rw [dualLinearizedRegModel_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        hx_eq 0 ω₀, hx_eq 1 ω₀]
      simp only [↓reduceIte, hs_ne0, Nat.one_ne_zero, hs0, Pi.zero_apply, EReal.toReal_zero,
        zero_add]
      rw [primalRegSubgrad_succ, primalSubgrad_zero_reg (g := g) (s := s) α x₀ ω₀
        (by simp [α] : α 1 ≠ 0), hx_eq 1 ω₀]; simp [hs0]
    have hmod_eq : dualQuadModel f g (0 : H → EReal) s lam 1 (primalIter 0 g s α x₀ ω₀)
        (primalRegSubgrad 0 g s α x₀ ω₀) ω₀ 2 = quadAnchor (-(‖v‖ ^ 2 / 2)) 2 (0 : H) := by
      ext z
      rw [dualQuadModel_def, hlin z, add_zero, Finset.sum_range_succ, Finset.range_one,
        Finset.sum_singleton, dualComponentModel_def, dualComponentModel_def, hx_eq 0 ω₀,
        hx_eq 1 ω₀]
      simp only [↓reduceIte, lam, one_mul, hs1, hs0, g, f, one_ne_zero, norm_zero,
        zero_pow two_ne_zero, zero_div, sub_zero, inner_zero_left, zero_add, quadAnchor_def]
      rw [norm_sub_sq_real z x₀, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_comm z x₀]
      linarith
    rw [dualGap_def, hfw1, hmod_eq, sInf_range_quadAnchor (by norm_num : (0 : ℝ) ≤ 2)]; simp [f]
  refine ⟨f, g, s, x₀, hf_sc, hopt, hopt_sub, hSL, by rw [hτSL]; positivity, hC, hs_ne0, hfw,
    by rw [hC0]; positivity, by rw [hdual_gap]; positivity⟩

end Witnesses

end Papers.arxiv_2305_17323
end
end
