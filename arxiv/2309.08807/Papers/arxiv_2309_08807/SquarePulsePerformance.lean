module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Luiz P. de Lima, Andrew K. Harter,
   Michael J. Martin, Anatoly Zlotnik, "Optimal Ensemble Control of Matter-Wave Splitting in
   Bose-Einstein Condensates", arXiv:2309.08807, https://arxiv.org/abs/2309.08807. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andre Luiz P. de Lima, Andrew K. Harter,
Michael J. Martin, and Anatoly Zlotnik, "Optimal Ensemble Control of Matter-Wave Splitting in
Bose-Einstein Condensates", arXiv:2309.08807 (v1), https://arxiv.org/abs/2309.08807.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See Papers/arxiv_2309_08807/README.md.
-/

public import Papers.arxiv_2309_08807.SquarePulseDesign

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Continuum Ensemble Fidelity Index and Two-Level Non-Robustness Analysis

This module formalizes the continuum ensemble performance index $I_e$ and fidelity $1 - I_e$ of
Section V (`\eqref{eq:performance_index}`) together with Riemann-sum convergence and the analytical
two-level ($N^+ = 1$) non-robustness witness for `arXiv:2309.08807v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_08807.ensemblePerformanceIndex`,
  `Papers.arxiv_2309_08807.ensembleFidelity`,
  `Papers.arxiv_2309_08807.ensemblePerformanceIndex_eq_zero_iff`,
  `Papers.arxiv_2309_08807.ensembleFidelity_eq_one_iff`,
  `Papers.arxiv_2309_08807.tendsto_sampledSquarePulseCost_ensemblePerformanceIndex`: continuum
  error $I_e$, fidelity $1 - I_e$, zero-error characterization, and Riemann-sum convergence.
- `Papers.arxiv_2309_08807.twoLevelPropagatorFormula`,
  `Papers.arxiv_2309_08807.twoLevelNominalSplitter`,
  `Papers.arxiv_2309_08807.nominalSquarePulseCost_twoLevelNominalSplitter`,
  `Papers.arxiv_2309_08807.ensemblePerformanceIndex_twoLevelNominalSplitter_pos`,
  `Papers.arxiv_2309_08807.ensembleFidelity_twoLevelNominalSplitter_lt_one`: exact two-level
  ($N^+ = 1$) propagator formula and analytical non-robustness witness.

## Source correspondence

Corresponds to Section III and Section V (`\label{sec:results}`,
`\eqref{eq:performance_index}`) of `arXiv:2309.08807v1`:
- Continuum ensemble error $I_e$ and fidelity $1 - I_e$: `ensemblePerformanceIndex`,
  `ensembleFidelity`, `tendsto_sampledSquarePulseCost_ensemblePerformanceIndex`,
  `twoLevelNominalSplitter`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_08807

noncomputable section
/-! ### 3. Continuum ensemble performance index, fidelity, and Riemann-sum convergence -/

/-- Continuum ensemble performance index
$I_e = \int_{1 - \delta}^{1 + \delta} \lVert |\psi_f| - |\psi_T(\varepsilon)| \rVert_2 \,
d\varepsilon$. -/
def ensemblePerformanceIndex {Nplus : ℕ} (δ : ℝ) (ψf : EuclideanSpace ℂ (Fin (Nplus + 1)))
    (ψT : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))) : ℝ :=
  ∫ ε in (1 - δ)..(1 + δ), modulusStateError ψf (ψT ε)
theorem ensemblePerformanceIndex_def {Nplus : ℕ} (δ : ℝ)
    (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) (ψT : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))) :
    ensemblePerformanceIndex δ ψf ψT = ∫ ε in (1 - δ)..(1 + δ), modulusStateError ψf (ψT ε) := rfl

/-- Continuum terminal ensemble fidelity $1 - I_e$. -/
def ensembleFidelity {Nplus : ℕ} (δ : ℝ) (ψf : EuclideanSpace ℂ (Fin (Nplus + 1)))
    (ψT : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))) : ℝ := 1 - ensemblePerformanceIndex δ ψf ψT
theorem ensembleFidelity_def {Nplus : ℕ} (δ : ℝ)
    (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) (ψT : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))) :
    ensembleFidelity δ ψf ψT = 1 - ensemblePerformanceIndex δ ψf ψT := rfl

/-- For $\delta \ge 0$, `ensemblePerformanceIndex δ ψf ψT` is nonnegative. -/
theorem ensemblePerformanceIndex_nonneg {Nplus : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) (ψT : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))) :
    0 ≤ ensemblePerformanceIndex δ ψf ψT :=
  intervalIntegral.integral_nonneg (by linarith) fun ε _ ↦ modulusStateError_nonneg ψf (ψT ε)

/-- For $\delta \ge 0$, `ensembleFidelity δ ψf ψT ≤ 1`. -/
theorem ensembleFidelity_le_one {Nplus : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) (ψT : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))) :
    ensembleFidelity δ ψf ψT ≤ 1 := by
  rw [ensembleFidelity_def]; linarith [ensemblePerformanceIndex_nonneg hδ ψf ψT]

private lemma continuousOn_modulusStateError_comp {Nplus : ℕ} {δ : ℝ}
    (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) {ψT : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))}
    (hcont : ContinuousOn ψT (ensembleInterval δ)) :
    ContinuousOn (fun ε ↦ modulusStateError ψf (ψT ε)) (Set.Icc (1 - δ) (1 + δ)) := by
  rw [← ensembleInterval_def]
  exact (continuous_modulusStateError_right ψf).comp_continuousOn hcont

/-- Upper bound $I_e \le 2 \sqrt{2} \delta$ on continuous unit-norm terminal state profiles. -/
theorem ensemblePerformanceIndex_le_two_sqrt_two_mul {Nplus : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {n : Fin (Nplus + 1)} {ψf : EuclideanSpace ℂ (Fin (Nplus + 1))}
    (hf : IsTargetMomentumState n ψf) {ψT : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))}
    (hcont : ContinuousOn ψT (ensembleInterval δ)) (hnorm : ∀ ε ∈ ensembleInterval δ, ‖ψT ε‖ = 1) :
    ensemblePerformanceIndex δ ψf ψT ≤ 2 * Real.sqrt 2 * δ := by
  have hab : 1 - δ ≤ 1 + δ := by linarith
  have hg_int : IntervalIntegrable (fun ε ↦ modulusStateError ψf (ψT ε))
      MeasureTheory.volume (1 - δ) (1 + δ) :=
    (continuousOn_modulusStateError_comp ψf hcont).intervalIntegrable_of_Icc hab
  have hmono := intervalIntegral.integral_mono_on hab hg_int intervalIntegrable_const
    fun ε hε ↦ modulusStateError_le_sqrt_two_of_isTargetMomentumState hf
      (hnorm ε (ensembleInterval_def δ ▸ hε))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  rw [ensemblePerformanceIndex_def]; linarith

private lemma integral_pos_of_continuousOn_of_pos {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b)) (hg_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ g x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hgx₀ : 0 < g x₀) : 0 < ∫ x in a..b, g x := by
  rcases Metric.continuousWithinAt_iff.mp (hg_cont x₀ hx₀) (g x₀ / 2) (by linarith) with
    ⟨r, hr_pos, hr⟩
  let c := max a (x₀ - r / 2); let d := min b (x₀ + r / 2)
  have hac : a ≤ c := le_max_left _ _; have hdb : d ≤ b := min_le_left _ _
  have hcd : c < d := by
    simp only [c, d, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx₀.2]⟩, ⟨by linarith [hx₀.1], by linarith⟩⟩
  have hsub_cd : Set.Icc c d ⊆ Set.Icc a b := Set.Icc_subset_Icc hac hdb
  have hlow : ∀ x ∈ Set.Icc c d, g x₀ / 2 ≤ g x := fun x hx ↦ by
    have hdist : dist x x₀ < r := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right a (x₀ - r / 2)).trans hx.1],
        by linarith [hx.2.trans (min_le_right b (x₀ + r / 2))]⟩
    linarith [(abs_lt.mp (Real.dist_eq (g x) (g x₀) ▸ hr (hsub_cd hx) hdist)).1]
  have hint_ac : IntervalIntegrable g MeasureTheory.volume a c :=
    (hg_cont.mono (Set.Icc_subset_Icc_right (hcd.le.trans hdb))).intervalIntegrable_of_Icc hac
  have hint_cd : IntervalIntegrable g MeasureTheory.volume c d :=
    (hg_cont.mono hsub_cd).intervalIntegrable_of_Icc hcd.le
  have hint_db : IntervalIntegrable g MeasureTheory.volume d b :=
    (hg_cont.mono (Set.Icc_subset_Icc_left (hac.trans hcd.le))).intervalIntegrable_of_Icc hdb
  have hsplit : (∫ x in a..b, g x) =
      (∫ x in a..c, g x) + (∫ x in c..d, g x) + (∫ x in d..b, g x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_ac.trans hint_cd) hint_db,
      ← intervalIntegral.integral_add_adjacent_intervals hint_ac hint_cd]
  have h1 : 0 ≤ ∫ x in a..c, g x := intervalIntegral.integral_nonneg hac fun x hx ↦
    hg_nonneg x ⟨hx.1, hx.2.trans (hcd.le.trans hdb)⟩
  have h3 : 0 ≤ ∫ x in d..b, g x := intervalIntegral.integral_nonneg hdb fun x hx ↦
    hg_nonneg x ⟨(hac.trans hcd.le).trans hx.1, hx.2⟩
  have hm := intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const hint_cd hlow
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  have h2_pos : 0 < (d - c) * (g x₀ / 2) := mul_pos (sub_pos.mpr hcd) (by linarith)
  linarith

/-- Zero-error characterization: for $\delta > 0$, `ensemblePerformanceIndex δ ψf ψT = 0` iff
$\psi_T(\varepsilon)$ achieves the target momentum state across all $\varepsilon \in [1 - \delta,
1 + \delta]$. -/
theorem ensemblePerformanceIndex_eq_zero_iff {Nplus : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {n : Fin (Nplus + 1)} {ψf : EuclideanSpace ℂ (Fin (Nplus + 1))}
    (hf : IsTargetMomentumState n ψf) {ψT : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))}
    (hcont : ContinuousOn ψT (ensembleInterval δ)) :
    ensemblePerformanceIndex δ ψf ψT = 0 ↔
      ∀ ε ∈ ensembleInterval δ, IsTargetMomentumState n (ψT ε) := by
  refine ⟨fun hzero ε hε ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hnot
    have hg_ne : modulusStateError ψf (ψT ε) ≠ 0 := fun h0 ↦
      hnot ((modulusStateError_eq_zero_iff_isTargetMomentumState hf).mp h0)
    have hg_pos := lt_of_le_of_ne (modulusStateError_nonneg ψf (ψT ε)) (Ne.symm hg_ne)
    have hint_pos := integral_pos_of_continuousOn_of_pos (a := 1 - δ) (b := 1 + δ) (by linarith)
      (continuousOn_modulusStateError_comp ψf hcont) (fun x _ ↦ modulusStateError_nonneg ψf (ψT x))
      (ensembleInterval_def δ ▸ hε) hg_pos
    rw [← ensemblePerformanceIndex_def] at hint_pos; linarith
  · rw [ensemblePerformanceIndex_def]
    have hcongr : Set.EqOn (fun ε ↦ modulusStateError ψf (ψT ε)) (fun _ ↦ 0)
        (Set.uIcc (1 - δ) (1 + δ)) := fun ε hε ↦ by
      rw [Set.uIcc_of_le (by linarith), ← ensembleInterval_def] at hε
      exact (modulusStateError_eq_zero_iff_isTargetMomentumState hf).mpr (hall ε hε)
    rw [intervalIntegral.integral_congr hcongr]; simp

/-- Unit-fidelity characterization: for $\delta > 0$, `ensembleFidelity δ ψf ψT = 1` iff
$\psi_T(\varepsilon)$ achieves the target momentum state across all $\varepsilon \in [1 - \delta,
1 + \delta]$. -/
theorem ensembleFidelity_eq_one_iff {Nplus : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {n : Fin (Nplus + 1)} {ψf : EuclideanSpace ℂ (Fin (Nplus + 1))}
    (hf : IsTargetMomentumState n ψf) {ψT : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))}
    (hcont : ContinuousOn ψT (ensembleInterval δ)) :
    ensembleFidelity δ ψf ψT = 1 ↔ ∀ ε ∈ ensembleInterval δ, IsTargetMomentumState n (ψT ε) := by
  rw [ensembleFidelity_def, sub_eq_self, ensemblePerformanceIndex_eq_zero_iff hδ hf hcont]

private lemma tendsto_panelScaled_uniformSample_integral {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (1 - δ) (1 + δ))) :
    Filter.Tendsto
      (fun m : ℕ ↦ (2 * δ / ((m - 1 : ℕ) : ℝ)) * ∑ i : Fin m, f (uniformEnsembleSample δ m i))
      Filter.atTop (nhds (∫ ε in (1 - δ)..(1 + δ), f ε)) := by
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · simp
  · have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
    let L : ℕ → ℝ := fun N ↦
      ∑ k ∈ Finset.range N, (2 * δ / (N : ℝ)) * f ((1 - δ) + (k : ℝ) * (2 * δ / (N : ℝ)))
    have hL : Filter.Tendsto L Filter.atTop (nhds (∫ ε in (1 - δ)..(1 + δ), f ε)) := by
      rw [Metric.tendsto_atTop]; intro η hη
      rcases Metric.uniformContinuousOn_iff.mp huc (η / (4 * δ))
        (div_pos hη (by positivity)) with ⟨r, hr_pos, hr⟩
      rcases exists_nat_gt (2 * δ / r : ℝ) with ⟨N₀, hN₀⟩
      refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
      have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      let h : ℝ := 2 * δ / (N : ℝ)
      have hh_pos : 0 < h := by positivity
      have hh_lt_r : h < r := by
        have hgt : 2 * δ / r < (N : ℝ) :=
          hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hN))
        rw [div_lt_iff₀ hr_pos] at hgt; exact (div_lt_iff₀ hN_pos).mpr (by linarith)
      let grid : ℕ → ℝ := fun k ↦ (1 - δ) + (k : ℝ) * h
      have hstep : ∀ k : ℕ, grid (k + 1) - grid k = h := fun k ↦ by dsimp [grid]; push_cast; ring
      have hle : ∀ k : ℕ, grid k ≤ grid (k + 1) := fun k ↦ by linarith [hstep k]
      have hgrid0 : grid 0 = 1 - δ := by simp [grid]
      have hgridN : grid N = 1 + δ := by dsimp [grid, h]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
      have hgrid_mem : ∀ k ≤ N, grid k ∈ Set.Icc (1 - δ) (1 + δ) := fun k hk ↦ by
        have hk0 : 0 ≤ (k : ℝ) * h := by positivity
        have hk_le : (k : ℝ) * h ≤ 2 * δ :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh_pos.le).trans_eq
            (mul_div_cancel₀ _ hN_pos.ne')
        exact ⟨by dsimp [grid]; linarith, by dsimp [grid]; linarith⟩
      have hint_adj : ∀ k < N, IntervalIntegrable f MeasureTheory.volume (grid k) (grid (k + 1)) :=
        fun k hk ↦ (hf.mono (Set.Icc_subset_Icc (hgrid_mem k hk.le).1
          (hgrid_mem (k + 1) hk).2)).intervalIntegrable_of_Icc (hle k)
      have hsum_int : (∫ ε in (1 - δ)..(1 + δ), f ε) =
          ∑ k ∈ Finset.range N, ∫ ε in (grid k)..(grid (k + 1)), f ε := by
        rw [← hgrid0, ← hgridN, ← intervalIntegral.sum_integral_adjacent_intervals hint_adj]
      rw [Real.dist_eq, hsum_int]; dsimp [L]
      have hterm_eq : ∀ k ∈ Finset.range N, h * f (grid k) -
          (∫ ε in (grid k)..(grid (k + 1)), f ε) =
            ∫ ε in (grid k)..(grid (k + 1)), (f (grid k) - f ε) := fun k hk ↦ by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (hint_adj k (Finset.mem_range.mp hk)), intervalIntegral.integral_const, smul_eq_mul,
          hstep k]
      change |∑ k ∈ Finset.range N, h * f (grid k) -
          ∑ k ∈ Finset.range N, ∫ ε in (grid k)..(grid (k + 1)), f ε| < η
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm_eq]
      have hpanel_bound : ∀ k ∈ Finset.range N,
          |∫ ε in (grid k)..(grid (k + 1)), (f (grid k) - f ε)| ≤ h * (η / (4 * δ)) := by
        intro k hk
        have hk_lt : k < N := Finset.mem_range.mp hk
        have habs_le := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
          (f := fun ε ↦ f (grid k) - f ε) (hle k)
        have hpt : ∀ ε ∈ Set.Icc (grid k) (grid (k + 1)), |f (grid k) - f ε| ≤ η / (4 * δ) :=
          fun ε hε ↦ by
            have hε_Icc : ε ∈ Set.Icc (1 - δ) (1 + δ) :=
              ⟨(hgrid_mem k hk_lt.le).1.trans hε.1, hε.2.trans (hgrid_mem (k + 1) hk_lt).2⟩
            have hd : dist (grid k) ε < r := by
              rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hε.1)]
              linarith [hε.2, hstep k]
            exact (Real.dist_eq (f (grid k)) (f ε) ▸
              hr (grid k) (hgrid_mem k hk_lt.le) ε hε_Icc hd).le
        have hint_abs : IntervalIntegrable (fun ε ↦ |f (grid k) - f ε|)
            MeasureTheory.volume (grid k) (grid (k + 1)) :=
          ((continuousOn_const.sub (hf.mono (Set.Icc_subset_Icc (hgrid_mem k hk_lt.le).1
            (hgrid_mem (k + 1) hk_lt).2))).abs).intervalIntegrable_of_Icc (hle k)
        have hmono := intervalIntegral.integral_mono_on (hle k) hint_abs
          intervalIntegrable_const hpt
        rw [intervalIntegral.integral_const, smul_eq_mul, hstep k] at hmono
        exact habs_le.trans hmono
      calc |∑ k ∈ Finset.range N, ∫ ε in (grid k)..(grid (k + 1)), (f (grid k) - f ε)|
          ≤ ∑ k ∈ Finset.range N, |∫ ε in (grid k)..(grid (k + 1)), (f (grid k) - f ε)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range N, h * (η / (4 * δ)) := Finset.sum_le_sum hpanel_bound
        _ = (N : ℝ) * (h * (η / (4 * δ))) := by simp
        _ = η / 2 := by dsimp [h]; field_simp [hN_pos.ne', hδ_pos.ne']; ring
        _ < η := by linarith
    have hshift := hL.comp (Filter.tendsto_sub_atTop_nat 1)
    have hrem : Filter.Tendsto (fun m : ℕ ↦ (2 * δ / ((m - 1 : ℕ) : ℝ)) * f (1 + δ))
        Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun N : ℕ ↦ (2 * δ / (N : ℝ)) * f (1 + δ))
          Filter.atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds (x := 2 * δ)).div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (f (1 + δ))
      exact hinv.comp (Filter.tendsto_sub_atTop_nat 1)
    refine (by simpa using hshift.add hrem : Filter.Tendsto
      (fun m : ℕ ↦ L (m - 1) + (2 * δ / ((m - 1 : ℕ) : ℝ)) * f (1 + δ))
      Filter.atTop (nhds (∫ ε in (1 - δ)..(1 + δ), f ε))).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, L]
    rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2; rw [uniformEnsembleSample_of_two_le δ (by omega), Fin.val_castSucc]
      simp only [Nat.add_sub_cancel]; ring
    · congr 2; exact (uniformEnsembleSample_last hδ_pos.le (m := N + 1) (by omega)).1.symm

/-- Riemann-sum convergence of uniform ensemble sample averages: for $\delta \ge 0$ and any
continuous terminal profile $\psi_T$ on `ensembleInterval δ`,
$\frac{2 \delta}{m} \sum_{i = 1}^m \lVert |\psi_f| - |\psi_T(\varepsilon_i)| \rVert_2 \to I_e$
as $m \to \infty$. -/
theorem tendsto_uniformSample_modulusStateError_ensemblePerformanceIndex {Nplus : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (ψf : EuclideanSpace ℂ (Fin (Nplus + 1)))
    {ψT : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))}
    (hcont : ContinuousOn ψT (ensembleInterval δ)) :
    Filter.Tendsto
      (fun m : ℕ ↦ (2 * δ / (m : ℝ)) *
        ∑ i : Fin m, modulusStateError ψf (ψT (uniformEnsembleSample δ m i)))
      Filter.atTop (nhds (ensemblePerformanceIndex δ ψf ψT)) := by
  have hpanel := tendsto_panelScaled_uniformSample_integral hδ
    (continuousOn_modulusStateError_comp ψf hcont)
  have hratio : Filter.Tendsto (fun m : ℕ ↦ ((m - 1 : ℕ) : ℝ) / (m : ℝ))
      Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hsub : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) - (m : ℝ)⁻¹) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [Nat.cast_sub hm, Nat.cast_one]; field_simp [hm_ne]
  rw [ensemblePerformanceIndex_def]
  refine (by simpa using hratio.mul hpanel : Filter.Tendsto
    (fun m : ℕ ↦ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) *
      ((2 * δ / ((m - 1 : ℕ) : ℝ)) *
        ∑ i : Fin m, modulusStateError ψf (ψT (uniformEnsembleSample δ m i))))
    Filter.atTop (nhds (∫ ε in (1 - δ)..(1 + δ), modulusStateError ψf (ψT ε)))).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m - 1 ≠ 0 by omega)
  field_simp [hm_ne, hm1_ne]

/-- Panel-step normalized `sampledSquarePulseCost` converges to `ensemblePerformanceIndex`. -/
theorem tendsto_panelScaled_sampledSquarePulseCost_ensemblePerformanceIndex (Nplus : ℕ) (ωr : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) (p : SquarePulseParams) :
    Filter.Tendsto
      (fun m : ℕ ↦ (2 * δ / ((m - 1 : ℕ) : ℝ)) * sampledSquarePulseCost Nplus ωr δ m ψf p)
      Filter.atTop
      (nhds (ensemblePerformanceIndex δ ψf (squarePulseTerminalFromRest Nplus ωr p))) :=
  tendsto_panelScaled_uniformSample_integral hδ
    (continuousOn_modulusStateError_comp ψf
      (continuous_squarePulseTerminalFromRest Nplus ωr p).continuousOn)

/-- Sample-average normalized `sampledSquarePulseCost`, scaled by $2 \delta / m$, converges to
`ensemblePerformanceIndex` as $m \to \infty$. -/
theorem tendsto_sampledSquarePulseCost_ensemblePerformanceIndex (Nplus : ℕ) (ωr : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) (p : SquarePulseParams) :
    Filter.Tendsto (fun m : ℕ ↦ (2 * δ / (m : ℝ)) * sampledSquarePulseCost Nplus ωr δ m ψf p)
      Filter.atTop
      (nhds (ensemblePerformanceIndex δ ψf (squarePulseTerminalFromRest Nplus ωr p))) :=
  tendsto_uniformSample_modulusStateError_ensemblePerformanceIndex hδ ψf
    (continuous_squarePulseTerminalFromRest Nplus ωr p).continuousOn

/-! ### 4. Zero-control sharpness and exact two-level ($N^+ = 1$) non-robustness witness -/

/-- Under zero optical control ($\Omega = 0$), `becPropagator` leaves `becRestState Nplus`
stationary for all $\tau \in \mathbb{R}$. -/
@[simp] theorem becPropagator_zero_control_becRestState (Nplus : ℕ) (ωr ε τ : ℝ) :
    becPropagator Nplus ωr ε 0 τ (becRestState Nplus) = becRestState Nplus := by
  have hrhs0 : becComplexRHS Nplus ωr ε 0 (becRestState Nplus) = 0 := by
    ext i; rw [becComplexRHS_apply, PiLp.zero_apply, becMatrix_zero_control]
    have hsum : (∑ j : Fin (Nplus + 1),
        ((becDriftMatrix Nplus i j : ℝ) : ℂ) * becRestState Nplus j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : j = 0
        · subst hj; by_cases hi : i = 0
          · subst hi; simp
          · rw [becDriftMatrix_apply_of_ne hi]; simp
        · rw [becRestState_apply_of_ne hj, mul_zero]
    rw [hsum, mul_zero]
  exact (eq_becPropagator_of_becComplexODE_all (ψ := fun _ ↦ becRestState Nplus)
    (fun t ↦ hrhs0.symm ▸ hasDerivAt_const t (becRestState Nplus)) τ).symm

/-- Sharpness of $I_e \le 2 \sqrt{2} \delta$: for $\Omega_1 = \Omega_2 = 0$, pointwise error equals
$\sqrt{2}$ and $I_e = 2 \sqrt{2} \delta$ for any target order $n \ne 0$. -/
theorem ensemblePerformanceIndex_zero_pulses_eq {Nplus : ℕ} (ωr δ : ℝ)
    {n : Fin (Nplus + 1)} (hn : n ≠ 0) {ψf : EuclideanSpace ℂ (Fin (Nplus + 1))}
    (hf : IsTargetMomentumState n ψf) {p : SquarePulseParams} (hΩ₁ : p.Ω₁ = 0) (hΩ₂ : p.Ω₂ = 0) :
    (∀ ε : ℝ, modulusStateError ψf (squarePulseTerminalFromRest Nplus ωr p ε) = Real.sqrt 2) ∧
      ensemblePerformanceIndex δ ψf (squarePulseTerminalFromRest Nplus ωr p) =
        2 * Real.sqrt 2 * δ := by
  have hterm : ∀ ε : ℝ, squarePulseTerminalFromRest Nplus ωr p ε = becRestState Nplus :=
    fun ε ↦ by simp [squarePulseTerminalFromRest_def, squarePulseEvolution_def, hΩ₁, hΩ₂]
  have herr : ∀ ε : ℝ,
      modulusStateError ψf (squarePulseTerminalFromRest Nplus ωr p ε) = Real.sqrt 2 := fun ε ↦ by
    rw [hterm ε, modulusStateError_eq_sqrt_of_isTargetMomentumState hf (norm_becRestState Nplus),
      becRestState_apply_of_ne hn, norm_zero, sub_zero, mul_one]
  refine ⟨herr, ?_⟩
  rw [ensemblePerformanceIndex_def]; simp_rw [herr, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- For $N^+ = 1$, the $2 \times 2$ symmetric BEC matrix `becMatrix 1 ωr ε Ω` has trace $4$. -/
theorem trace_becMatrix_one (ωr ε Ω : ℝ) : Matrix.trace (becMatrix 1 ωr ε Ω) = 4 := by
  rw [Matrix.trace, Fin.sum_univ_two]; simp [becMatrix_apply]; norm_num

/-- Off-diagonal coupling entry `becMatrix 1 ωr ε Ω 0 1 = ε * Ω / (√2 * ωr)` for $N^+ = 1$. -/
theorem becMatrix_one_zero_one (ωr ε Ω : ℝ) :
    becMatrix 1 ωr ε Ω 0 1 = ε * Ω / (Real.sqrt 2 * ωr) := by
  have h1 : (1 : Fin 2) = ⟨1, by decide⟩ := rfl
  rw [becMatrix_apply, becDriftMatrix_apply_of_ne (by decide), zero_add, h1,
    becCouplingMatrix_zero_one (by decide)]
  by_cases hωr : ωr = 0
  · simp [hωr]
  · have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    apply mul_right_cancel₀ hsqrt_ne
    calc ε * Ω / (2 * ωr) * Real.sqrt 2 * Real.sqrt 2
        = ε * Ω / (2 * ωr) * 2 := by rw [mul_assoc, Real.mul_self_sqrt (by norm_num)]
      _ = ε * Ω / ωr := by field_simp [hωr]
      _ = ε * Ω / (Real.sqrt 2 * ωr) * Real.sqrt 2 := by field_simp [hωr, hsqrt_ne]

/-- Exact closed-form two-level ($N^+ = 1$) propagator formula on `EuclideanSpace ℂ (Fin 2)` with
$g = \varepsilon \Omega / (\sqrt{2} \omega_r)$ and $\nu = \sqrt{4 + g^2}$. -/
def twoLevelPropagatorFormula (ωr ε Ω τ : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  let g := ε * Ω / (Real.sqrt 2 * ωr); let ν := Real.sqrt (4 + g ^ 2)
  let u := 2 / ν; let v := g / ν; let θ := ν * ωr * τ
  let phase := Complex.exp (-2 * Complex.I * (ωr : ℂ) * (τ : ℂ))
  WithLp.toLp 2 fun i ↦
    if i = 0 then phase * ((((Real.cos θ : ℂ) + Complex.I * (u : ℂ) * (Real.sin θ : ℂ)) * ψ₀ 0) -
        Complex.I * (v : ℂ) * (Real.sin θ : ℂ) * ψ₀ 1)
    else phase * (-Complex.I * (v : ℂ) * (Real.sin θ : ℂ) * ψ₀ 0 +
        (((Real.cos θ : ℂ) - Complex.I * (u : ℂ) * (Real.sin θ : ℂ)) * ψ₀ 1))
theorem twoLevelPropagatorFormula_def (ωr ε Ω τ : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin 2)) :
    twoLevelPropagatorFormula ωr ε Ω τ ψ₀ =
      let g := ε * Ω / (Real.sqrt 2 * ωr); let ν := Real.sqrt (4 + g ^ 2)
      let u := 2 / ν; let v := g / ν; let θ := ν * ωr * τ
      let phase := Complex.exp (-2 * Complex.I * (ωr : ℂ) * (τ : ℂ))
      WithLp.toLp 2 fun i ↦
        if i = 0 then
          phase * ((((Real.cos θ : ℂ) + Complex.I * (u : ℂ) * (Real.sin θ : ℂ)) * ψ₀ 0) -
            Complex.I * (v : ℂ) * (Real.sin θ : ℂ) * ψ₀ 1)
        else phase * (-Complex.I * (v : ℂ) * (Real.sin θ : ℂ) * ψ₀ 0 +
            (((Real.cos θ : ℂ) - Complex.I * (u : ℂ) * (Real.sin θ : ℂ)) * ψ₀ 1)) := rfl

/-- Exact agreement between `becPropagator 1 ωr ε Ω τ ψ₀` and `twoLevelPropagatorFormula`. -/
theorem becPropagator_one_eq_twoLevelPropagatorFormula (ωr ε Ω τ : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin 2)) :
    becPropagator 1 ωr ε Ω τ ψ₀ = twoLevelPropagatorFormula ωr ε Ω τ ψ₀ := by
  let g := ε * Ω / (Real.sqrt 2 * ωr); let ν := Real.sqrt (4 + g ^ 2)
  have hν_pos : 0 < ν := Real.sqrt_pos.mpr (by positivity)
  have hν_ne : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν_pos.ne'
  have hν_sq : (ν : ℂ) ^ 2 = 4 + (g : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 4 + g ^ 2)
  let u := 2 / ν; let v := g / ν
  have hu_c : (u : ℂ) = 2 / (ν : ℂ) := by dsimp only [u]; exact_mod_cast rfl
  have hv_c : (v : ℂ) = (g : ℂ) / (ν : ℂ) := Complex.ofReal_div g ν
  have hm00 : becMatrix 1 ωr ε Ω 0 0 = 0 := by simp [becMatrix_apply]
  have hm01 : becMatrix 1 ωr ε Ω 0 1 = g := becMatrix_one_zero_one ωr ε Ω
  have hm10 : becMatrix 1 ωr ε Ω 1 0 = g := by
    have hsym := congr_fun (congr_fun (isSymm_becMatrix 1 ωr ε Ω) 0) 1
    dsimp [Matrix.transpose_apply] at hsym; rw [hsym, hm01]
  have hm11 : becMatrix 1 ωr ε Ω 1 1 = 4 := by simp [becMatrix_apply]; norm_num
  let φ : ℝ → EuclideanSpace ℂ (Fin 2) := fun t ↦ twoLevelPropagatorFormula ωr ε Ω t ψ₀
  have hφ0 : φ 0 = ψ₀ := by ext i; fin_cases i <;> simp [φ, twoLevelPropagatorFormula_def]
  have hODE : ∀ t : ℝ, HasDerivAt φ (becComplexRHS 1 ωr ε Ω (φ t)) t := fun t ↦ by
    let rhs := becComplexRHS 1 ωr ε Ω (φ t)
    suffices hcoord : ∀ i : Fin 2, HasDerivAt (fun s ↦ (φ s).ofLp i) (rhs.ofLp i) t by
      exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (φ t).ofLp).comp_hasDerivAt t
        (hasDerivAt_pi.mpr hcoord : HasDerivAt (fun s ↦ (φ s).ofLp) rhs.ofLp t)
    intro i
    have hθ : HasDerivAt (fun s : ℝ ↦ ν * ωr * s) (ν * ωr) t := by
      simpa using (hasDerivAt_id' t).const_mul (ν * ωr)
    have hcos : HasDerivAt (fun s : ℝ ↦ (Real.cos (ν * ωr * s) : ℂ))
        (-((Real.sin (ν * ωr * t) : ℂ) * (ν : ℂ) * (ωr : ℂ))) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((Real.hasDerivAt_cos _).comp t hθ))
        |>.congr_deriv (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_neg,
          Complex.ofReal_mul]; ring)
    have hsin : HasDerivAt (fun s : ℝ ↦ (Real.sin (ν * ωr * s) : ℂ))
        ((Real.cos (ν * ωr * t) : ℂ) * (ν : ℂ) * (ωr : ℂ)) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((Real.hasDerivAt_sin _).comp t hθ))
        |>.congr_deriv (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]; ring)
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-2 * Complex.I * (ωr : ℂ) * (s : ℂ)))
        ((-2 * Complex.I * (ωr : ℂ)) * Complex.exp (-2 * Complex.I * (ωr : ℂ) * (t : ℂ))) t :=
      ((by simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_id' t)).const_mul (-2 * Complex.I * (ωr : ℂ)) :
          HasDerivAt (fun s : ℝ ↦ -2 * Complex.I * (ωr : ℂ) * (s : ℂ))
            (-2 * Complex.I * (ωr : ℂ)) t).cexp).congr_deriv (by ring)
    change HasDerivAt (fun s ↦ φ s i) (becComplexRHS 1 ωr ε Ω (φ t) i) t
    rw [becComplexRHS_apply, Fin.sum_univ_two]
    set ct : ℂ := (Real.cos (ν * ωr * t) : ℂ); set st : ℂ := (Real.sin (ν * ωr * t) : ℂ)
    set et : ℂ := Complex.exp (-2 * Complex.I * (ωr : ℂ) * (t : ℂ))
    have hφt0 : φ t 0 = et * (((ct + Complex.I * (u : ℂ) * st) * ψ₀ 0) -
        Complex.I * (v : ℂ) * st * ψ₀ 1) := by dsimp [φ, twoLevelPropagatorFormula_def, et, ct, st]
    have hφt1 : φ t 1 = et * (-Complex.I * (v : ℂ) * st * ψ₀ 0 +
        (ct - Complex.I * (u : ℂ) * st) * ψ₀ 1) := by
      dsimp [φ, twoLevelPropagatorFormula_def, et, ct, st]
    fin_cases i
    · simp only [Fin.zero_eta, hm00, hm01, Complex.ofReal_zero, zero_mul, zero_add]
      have hd0 := hexp.fun_mul (((hcos.fun_add (hsin.const_mul (Complex.I * (u : ℂ)))).mul_const
        (ψ₀ 0)).fun_sub ((hsin.const_mul (Complex.I * (v : ℂ))).mul_const (ψ₀ 1)))
      rw [show (fun s : ℝ ↦ φ s 0) = fun s : ℝ ↦
          Complex.exp (-2 * Complex.I * (ωr : ℂ) * (s : ℂ)) *
            ((((Real.cos (ν * ωr * s) : ℂ) + Complex.I * (u : ℂ) * (Real.sin (ν * ωr * s) : ℂ)) *
              ψ₀ 0) - Complex.I * (v : ℂ) * (Real.sin (ν * ωr * s) : ℂ) * ψ₀ 1) by
        ext s; dsimp [φ, twoLevelPropagatorFormula_def]]
      refine hd0.congr_deriv ?_
      change (-2 * Complex.I * (ωr : ℂ) * et *
            (((ct + Complex.I * (u : ℂ) * st) * ψ₀ 0) - Complex.I * (v : ℂ) * st * ψ₀ 1) +
          et * (((-(st * (ν : ℂ) * (ωr : ℂ)) + Complex.I * (u : ℂ) * (ct * (ν : ℂ) * (ωr : ℂ))) *
              ψ₀ 0) - Complex.I * (v : ℂ) * (ct * (ν : ℂ) * (ωr : ℂ)) * ψ₀ 1)) = _
      rw [hφt1, hu_c, hv_c]; field_simp [hν_ne]; ring_nf; simp only [Complex.I_sq, hν_sq]; ring
    · simp only [Fin.mk_one, hm10, hm11, Complex.ofReal_ofNat]
      have hd1 := hexp.fun_mul (((hsin.const_mul (-Complex.I * (v : ℂ))).mul_const (ψ₀ 0)).fun_add
        ((hcos.fun_sub (hsin.const_mul (Complex.I * (u : ℂ)))).mul_const (ψ₀ 1)))
      rw [show (fun s : ℝ ↦ φ s 1) = fun s : ℝ ↦
          Complex.exp (-2 * Complex.I * (ωr : ℂ) * (s : ℂ)) *
            (-Complex.I * (v : ℂ) * (Real.sin (ν * ωr * s) : ℂ) * ψ₀ 0 +
              (((Real.cos (ν * ωr * s) : ℂ) - Complex.I * (u : ℂ) * (Real.sin (ν * ωr * s) : ℂ)) *
                ψ₀ 1)) by ext s; dsimp [φ, twoLevelPropagatorFormula_def]]
      refine hd1.congr_deriv ?_
      change (-2 * Complex.I * (ωr : ℂ) * et *
            (-Complex.I * (v : ℂ) * st * ψ₀ 0 + (ct - Complex.I * (u : ℂ) * st) * ψ₀ 1) +
          et * (-Complex.I * (v : ℂ) * (ct * (ν : ℂ) * (ωr : ℂ)) * ψ₀ 0 +
            ((-(st * (ν : ℂ) * (ωr : ℂ)) - Complex.I * (u : ℂ) * (ct * (ν : ℂ) * (ωr : ℂ))) *
              ψ₀ 1))) = _
      rw [hφt0, hφt1, hu_c, hv_c]; field_simp [hν_ne]; ring_nf
      simp only [Complex.I_sq, hν_sq]; ring
  have heq := eq_becPropagator_of_becComplexODE_all hODE τ
  rw [hφ0] at heq; exact heq.symm

/-- Analytical double square-pulse sequence for $N^+ = 1$ achieving exact $100\%$ transfer from
`becRestState 1` to $C_2^+$ ($n = 1$) at $\varepsilon = 1$:
$\Omega_1 = \Omega_2 = 2 \sqrt{2} \omega_r$, $\tau_1 = \tau_3 = \frac{\pi}{4 \sqrt{2} \omega_r}$,
$\tau_2 = \frac{\pi}{4 \omega_r}$. -/
def twoLevelNominalSplitter (ωr : ℝ) : SquarePulseParams where
  Ω₁ := 2 * Real.sqrt 2 * ωr
  Ω₂ := 2 * Real.sqrt 2 * ωr
  τ₁ := Real.pi / (4 * Real.sqrt 2 * ωr)
  τ₂ := Real.pi / (4 * ωr)
  τ₃ := Real.pi / (4 * Real.sqrt 2 * ωr)

/-- For $\omega_r > 0$, `twoLevelNominalSplitter ωr` has valid nonnegative durations. -/
theorem validDurations_twoLevelNominalSplitter {ωr : ℝ} (hωr : 0 < ωr) :
    (twoLevelNominalSplitter ωr).ValidDurations := by
  have hpi := Real.pi_pos; have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨by dsimp [twoLevelNominalSplitter]; positivity,
    by dsimp [twoLevelNominalSplitter]; positivity, by dsimp [twoLevelNominalSplitter]; positivity⟩

private lemma twoLevelNominalSplitter_ground_amplitude {ωr : ℝ} (hωr : 0 < ωr) (ε : ℝ) :
    let θ := Real.sqrt (1 + ε ^ 2) * (Real.pi / (2 * Real.sqrt 2))
    let u := 1 / Real.sqrt (1 + ε ^ 2); let v := ε / Real.sqrt (1 + ε ^ 2)
    ‖squarePulseTerminalFromRest 1 ωr (twoLevelNominalSplitter ωr) ε 0‖ =
      ‖((Real.cos θ ^ 2 - u ^ 2 * Real.sin θ ^ 2 + v ^ 2 * Real.sin θ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * u * Real.cos θ * Real.sin θ : ℝ) : ℂ)‖ := by
  intro θ u v
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; have hωr_ne := hωr.ne'
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hg_eq : ε * (2 * Real.sqrt 2 * ωr) / (Real.sqrt 2 * ωr) = 2 * ε := by
    field_simp [hs2_ne, hωr_ne]
  have hν_eq : Real.sqrt (4 + (2 * ε) ^ 2) = 2 * Real.sqrt (1 + ε ^ 2) := by
    rw [show (4 + (2 * ε) ^ 2 : ℝ) = 4 * (1 + ε ^ 2) by ring, Real.sqrt_mul (by norm_num), hsqrt4]
  have hsq_ne : Real.sqrt (1 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hu_eq : 2 / (2 * Real.sqrt (1 + ε ^ 2)) = u := by dsimp [u]; field_simp [hsq_ne]
  have hv_eq : (2 * ε) / (2 * Real.sqrt (1 + ε ^ 2)) = v := by dsimp [v]; field_simp [hsq_ne]
  have hθ_eq : (2 * Real.sqrt (1 + ε ^ 2)) * ωr * (Real.pi / (4 * Real.sqrt 2 * ωr)) = θ := by
    dsimp [θ]; field_simp [hs2_ne, hωr_ne]; ring
  have hg0 : ε * 0 / (Real.sqrt 2 * ωr) = 0 := by simp
  have hν0 : Real.sqrt (4 + (0 : ℝ) ^ 2) = 2 := by simpa using hsqrt4
  have hθ0 : 2 * ωr * (Real.pi / (4 * ωr)) = Real.pi / 2 := by field_simp [hωr_ne]; ring
  have h2div2 : ((2 : ℝ) / 2 : ℝ) = 1 := by norm_num
  set p := twoLevelNominalSplitter ωr; set ψ₁ := becPropagator 1 ωr ε p.Ω₁ p.τ₁ (becRestState 1)
  set ψ₂ := becPropagator 1 ωr ε 0 p.τ₂ ψ₁; set ψ₃ := becPropagator 1 ωr ε p.Ω₂ p.τ₃ ψ₂
  set φ₁ := Complex.exp (-2 * Complex.I * (ωr : ℂ) * ((Real.pi / (4 * Real.sqrt 2 * ωr) : ℝ) : ℂ))
  set φ₂ := Complex.exp (-2 * Complex.I * (ωr : ℂ) * ((Real.pi / (4 * ωr) : ℝ) : ℂ))
  set cθ : ℂ := (Real.cos θ : ℂ); set sθ : ℂ := (Real.sin θ : ℂ)
  have hψ₁_0 : ψ₁ 0 = φ₁ * (cθ + Complex.I * (u : ℂ) * sθ) := by
    dsimp only [ψ₁, p, twoLevelNominalSplitter]
    rw [becPropagator_one_eq_twoLevelPropagatorFormula, twoLevelPropagatorFormula_def]
    simp only [hg_eq, hν_eq, hu_eq, hv_eq, hθ_eq, ↓reduceIte, becRestState_apply_zero,
      becRestState_apply_of_ne (show (1 : Fin 2) ≠ 0 by decide), mul_one, mul_zero, sub_zero]; rfl
  have hψ₁_1 : ψ₁ 1 = φ₁ * (-Complex.I * (v : ℂ) * sθ) := by
    dsimp only [ψ₁, p, twoLevelNominalSplitter]
    rw [becPropagator_one_eq_twoLevelPropagatorFormula, twoLevelPropagatorFormula_def]
    simp only [hg_eq, hν_eq, hu_eq, hv_eq, hθ_eq, one_ne_zero, ↓reduceIte, becRestState_apply_zero,
      becRestState_apply_of_ne (show (1 : Fin 2) ≠ 0 by decide), mul_one, mul_zero, add_zero]; rfl
  have hψ₂_0 : ψ₂ 0 = φ₂ * (Complex.I * ψ₁ 0) := by
    dsimp only [ψ₂, p, twoLevelNominalSplitter]
    rw [becPropagator_one_eq_twoLevelPropagatorFormula, twoLevelPropagatorFormula_def]
    simp only [hg0, hν0, hθ0, h2div2, zero_div, Real.cos_pi_div_two, Real.sin_pi_div_two,
      ↓reduceIte, Complex.ofReal_zero, Complex.ofReal_one]; ring
  have hψ₂_1 : ψ₂ 1 = φ₂ * (-Complex.I * ψ₁ 1) := by
    dsimp only [ψ₂, p, twoLevelNominalSplitter]
    rw [becPropagator_one_eq_twoLevelPropagatorFormula, twoLevelPropagatorFormula_def]
    simp only [hg0, hν0, hθ0, h2div2, zero_div, Real.cos_pi_div_two, Real.sin_pi_div_two,
      one_ne_zero, ↓reduceIte, Complex.ofReal_zero, Complex.ofReal_one]; ring
  have hψ₃_0 : ψ₃ 0 = (φ₁ * φ₂ * φ₁ * Complex.I) *
      (((Real.cos θ ^ 2 - u ^ 2 * Real.sin θ ^ 2 + v ^ 2 * Real.sin θ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * u * Real.cos θ * Real.sin θ : ℝ) : ℂ)) := by
    dsimp only [ψ₃, p, twoLevelNominalSplitter]
    rw [becPropagator_one_eq_twoLevelPropagatorFormula, twoLevelPropagatorFormula_def]
    simp only [hg_eq, hν_eq, hu_eq, hv_eq, hθ_eq, ↓reduceIte, hψ₂_0, hψ₂_1, hψ₁_0, hψ₁_1,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    dsimp only [cθ, sθ, φ₁, φ₂]
    linear_combination (φ₁ * φ₂ * φ₁ * Complex.I * ((u : ℂ) ^ 2 - (v : ℂ) ^ 2) *
      (Real.sin θ : ℂ) ^ 2) * Complex.I_mul_I
  have hnorm_exp (x : ℝ) : ‖Complex.exp (-2 * Complex.I * (ωr : ℂ) * (x : ℂ))‖ = 1 := by
    rw [show -2 * Complex.I * (ωr : ℂ) * (x : ℂ) = ((-2 * ωr * x : ℝ) : ℂ) * Complex.I by
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  change ‖ψ₃ 0‖ = _
  rw [hψ₃_0, norm_mul, norm_mul, norm_mul, norm_mul,
    hnorm_exp _, hnorm_exp _, Complex.norm_I]; ring

/-- At $\varepsilon = 1$, `twoLevelNominalSplitter ωr` ($\omega_r > 0$) achieves zero nominal error
for any target state in $C_2^+$ ($n = 1$). -/
theorem nominalSquarePulseCost_twoLevelNominalSplitter {ωr : ℝ} (hωr : 0 < ωr)
    {ψf : EuclideanSpace ℂ (Fin 2)} (hf : IsTargetMomentumState 1 ψf) :
    nominalSquarePulseCost 1 ωr ψf (twoLevelNominalSplitter ωr) = 0 := by
  have hg0 := twoLevelNominalSplitter_ground_amplitude hωr 1; dsimp only at hg0
  have htheta1 : Real.sqrt (1 + 1 ^ 2) * (Real.pi / (2 * Real.sqrt 2)) = Real.pi / 2 := by
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [show (1 + 1 ^ 2 : ℝ) = 2 by norm_num]; field_simp [hs2_ne]
  rw [htheta1, Real.cos_pi_div_two] at hg0
  have hzero0 : ‖squarePulseTerminalFromRest 1 ωr (twoLevelNominalSplitter ωr) 1 0‖ = 0 := by
    rw [hg0]; simp
  rw [nominalSquarePulseCost_def, (modulusStateError_eq_zero_tfae_of_unit hf
    (norm_squarePulseTerminalFromRest 1 ωr (twoLevelNominalSplitter ωr) 1)).2]
  have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [herase, Finset.sum_singleton, hzero0, sq, zero_mul]

/-- Ground-state leakage lower bound $(\varepsilon^2 - 1) / (1 + \varepsilon^2) > 0$ for
$\varepsilon > 1$. -/
theorem norm_twoLevelNominalSplitter_ground_ge {ωr : ℝ} (hωr : 0 < ωr) {ε : ℝ} (hε : 1 < ε) :
    (ε ^ 2 - 1) / (1 + ε ^ 2) ≤
      ‖squarePulseTerminalFromRest 1 ωr (twoLevelNominalSplitter ωr) ε 0‖ := by
  rw [twoLevelNominalSplitter_ground_amplitude hωr ε]
  set θ := Real.sqrt (1 + ε ^ 2) * (Real.pi / (2 * Real.sqrt 2))
  set u := 1 / Real.sqrt (1 + ε ^ 2); set v := ε / Real.sqrt (1 + ε ^ 2)
  set z : ℂ := ((Real.cos θ ^ 2 - u ^ 2 * Real.sin θ ^ 2 + v ^ 2 * Real.sin θ ^ 2 : ℝ) : ℂ) +
    Complex.I * ((2 * u * Real.cos θ * Real.sin θ : ℝ) : ℂ)
  have hz_re : z.re = Real.cos θ ^ 2 + ((ε ^ 2 - 1) / (1 + ε ^ 2)) * Real.sin θ ^ 2 := by
    have hre : z.re = Real.cos θ ^ 2 - u ^ 2 * Real.sin θ ^ 2 + v ^ 2 * Real.sin θ ^ 2 := by
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]; ring
    have huv : v ^ 2 - u ^ 2 = (ε ^ 2 - 1) / (1 + ε ^ 2) := by
      dsimp [u, v]; rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
    calc z.re = Real.cos θ ^ 2 + (v ^ 2 - u ^ 2) * Real.sin θ ^ 2 := by rw [hre]; ring
      _ = Real.cos θ ^ 2 + ((ε ^ 2 - 1) / (1 + ε ^ 2)) * Real.sin θ ^ 2 := by rw [huv]
  let α := (ε ^ 2 - 1) / (1 + ε ^ 2)
  have hα_le : α ≤ 1 := by dsimp [α]; rw [div_le_one (by positivity)]; linarith
  have hre_ge : α ≤ z.re := by
    rw [hz_re]
    calc α = α * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = α * Real.cos θ ^ 2 + α * Real.sin θ ^ 2 := by ring
      _ ≤ 1 * Real.cos θ ^ 2 + α * Real.sin θ ^ 2 := by gcongr
      _ = Real.cos θ ^ 2 + α * Real.sin θ ^ 2 := by ring
  exact hre_ge.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))

/-- Non-robustness of nominal square-pulse splitting: for $\omega_r > 0$ and $\delta > 0$,
`twoLevelNominalSplitter ωr` achieves zero nominal error at $\varepsilon = 1$, yet incurs strictly
positive continuum ensemble error $I_e > 0$ on $[1 - \delta, 1 + \delta]$. -/
theorem ensemblePerformanceIndex_twoLevelNominalSplitter_pos {ωr δ : ℝ} (hωr : 0 < ωr) (hδ : 0 < δ)
    {ψf : EuclideanSpace ℂ (Fin 2)} (hf : IsTargetMomentumState 1 ψf) :
    nominalSquarePulseCost 1 ωr ψf (twoLevelNominalSplitter ωr) = 0 ∧
      0 < ensemblePerformanceIndex δ ψf
        (squarePulseTerminalFromRest 1 ωr (twoLevelNominalSplitter ωr)) := by
  refine ⟨nominalSquarePulseCost_twoLevelNominalSplitter hωr hf, ?_⟩
  refine lt_of_le_of_ne (ensemblePerformanceIndex_nonneg hδ.le ψf
    (squarePulseTerminalFromRest 1 ωr (twoLevelNominalSplitter ωr))) fun hzero ↦ ?_
  have hall := (ensemblePerformanceIndex_eq_zero_iff hδ hf
    (continuous_squarePulseTerminalFromRest 1 ωr (twoLevelNominalSplitter ωr)).continuousOn).mp
      hzero.symm
  have hmem : 1 + δ ∈ ensembleInterval δ := mem_ensembleInterval_iff.mpr ⟨by linarith, le_rfl⟩
  have hzero0 := (hall (1 + δ) hmem).2.2 0 (by decide)
  have hge := norm_twoLevelNominalSplitter_ground_ge hωr (ε := 1 + δ) (by linarith)
  linarith [div_pos (show 0 < (1 + δ) ^ 2 - 1 by nlinarith) (by positivity : 0 < 1 + (1 + δ) ^ 2)]

/-- Continuum ensemble fidelity of `twoLevelNominalSplitter ωr` is strictly less than $1$ for every
$\delta > 0$. -/
theorem ensembleFidelity_twoLevelNominalSplitter_lt_one {ωr δ : ℝ} (hωr : 0 < ωr) (hδ : 0 < δ)
    {ψf : EuclideanSpace ℂ (Fin 2)} (hf : IsTargetMomentumState 1 ψf) :
    ensembleFidelity δ ψf (squarePulseTerminalFromRest 1 ωr (twoLevelNominalSplitter ωr)) < 1 := by
  rw [ensembleFidelity_def]
  linarith [(ensemblePerformanceIndex_twoLevelNominalSplitter_pos hωr hδ hf).2]

end

end Papers.arxiv_2309_08807

end
