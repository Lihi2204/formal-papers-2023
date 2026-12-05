module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhajit Ghosh, "On the number of
   components of random polynomial lemniscates", arXiv:2306.10795,
   https://arxiv.org/abs/2306.10795, DOI: https://doi.org/10.1214/24-ejp1147. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2306_10795.DerivativeBounds
public import Papers.arxiv_2306_10795.Potentials
public import Papers.arxiv_2306_10795.RootCriteria

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2306_10795.Concentration
import Papers.arxiv_2306_10795.Moments

/-!
# Circle Lower Limit, Ball-in-Lemniscate Lemma, and Unscaled `G_{n-1}` Erratum

Formalization of the lower limit in Theorem 1.2, Lemma 4.1 with repaired `hasseDeriv` scaling
and Cauchy–Schwarz
exponents, and the `G_1 ∩ G_{n-1} = ∅` erratum counterexample for `main.tex` line 871, from
Subhajit Ghosh, *On the Number of components of random polynomial lemniscates*
(`main.tex`, Section 4).

## Main declarations

- **Circle lower limit**: `Papers.arxiv_2306_10795.circle_expectation_div_ge_half_sub`,
  `Papers.arxiv_2306_10795.circle_expectation_liminf_ge_half`.
- **Tail polynomial and ball criterion**: `Papers.arxiv_2306_10795.tailMonicFromRoots`,
  `Papers.arxiv_2306_10795.tailMonicFromRoots_def`,
  `Papers.arxiv_2306_10795.eval_tailMonicFromRoots`,
  `Papers.arxiv_2306_10795.natDegree_tailMonicFromRoots`,
  `Papers.arxiv_2306_10795.tailMonicFromRoots_monic`,
  `Papers.arxiv_2306_10795.tailMonicFromRoots_ne_zero`,
  `Papers.arxiv_2306_10795.monicFromRoots_eq_X_sub_mul_tailMonicFromRoots`,
  `Papers.arxiv_2306_10795.hasseDeriv_tailMonicFromRoots_eval_div`,
  `Papers.arxiv_2306_10795.iteratedDeriv_tailMonicFromRoots_eval_top`,
  `Papers.arxiv_2306_10795.ball_subset_lemniscate_of_tail_taylor_bounds`.
- **Lemma 4.1**: `Papers.arxiv_2306_10795.circleBallGoodAt`,
  `Papers.arxiv_2306_10795.circleBallGoodAt_def`,
  `Papers.arxiv_2306_10795.circleBallGoodAt_imp_norm_eq_one`,
  `Papers.arxiv_2306_10795.circleBallGoodAt_imp_ball_subset`,
  `Papers.arxiv_2306_10795.measurableSet_circleBallGoodAt`,
  `Papers.arxiv_2306_10795.measureReal_circleBallGoodAt_eq_zero`,
  `Papers.arxiv_2306_10795.measureReal_circleBallGoodAt_ge`,
  `Papers.arxiv_2306_10795.measureReal_ball_subset_lemniscate_ge`.
- **Erratum counterexample**:
  `Papers.arxiv_2306_10795.exists_unscaled_lemma_ball_erratum_counterexample`.

## Source correspondence & errata

- Circle lower limit (`main.tex`, lines 735–776) —
  `Papers.arxiv_2306_10795.circle_expectation_div_ge_half_sub`,
  `Papers.arxiv_2306_10795.circle_expectation_liminf_ge_half`.
- `\label{Lemma ball in lemnicsate}` and `\eqref{l01}`–`\eqref{l06}` (`main.tex`, lines 837–917) —
  `Papers.arxiv_2306_10795.ball_subset_lemniscate_of_tail_taylor_bounds`,
  `Papers.arxiv_2306_10795.measureReal_ball_subset_lemniscate_ge`.
- Errata (`README.md#formalization-notes`): (1) `main.tex` lines 850, 871 omit `1 / k!`
  (`Polynomial.hasseDeriv k`,
  `\sqrt{\binom{n-1}{k}}`), making `G_1 ∩ G_{n-1}` empty on `(S^1)^n` for large `n`
  (`Papers.arxiv_2306_10795.exists_unscaled_lemma_ball_erratum_counterexample`); (2) lines
  862–865 use `1/2 + \varepsilon/2` instead of `a = n^{-(1/2+\varepsilon)}`,
  `b = 4 n^{-(1/2-2\varepsilon)}`; (3) line 871 writes `k = 2, \dots, n` instead of `1 \le k < n`.
-/

public section

open Complex Filter MeasureTheory Metric Polynomial ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal NNReal Topology

namespace Papers.arxiv_2306_10795

noncomputable section

/-! ### 1. Tail monic polynomial and elementary helpers -/

/-- The monic complex polynomial of degree `n - 1` whose roots are `z 1, ..., z (n - 1)`
(`\tilde{Q}_n` in `main.tex`). -/
def tailMonicFromRoots (n : ℕ) (z : ℕ → ℂ) : ℂ[X] :=
  ∏ j ∈ Finset.Ico 1 n, (Polynomial.X - Polynomial.C (z j))

/-- Definitional unfolding of `tailMonicFromRoots`. -/
theorem tailMonicFromRoots_def (n : ℕ) (z : ℕ → ℂ) :
    tailMonicFromRoots n z = ∏ j ∈ Finset.Ico 1 n, (Polynomial.X - Polynomial.C (z j)) := by rfl

/-- Evaluation of `tailMonicFromRoots n z` at `w : ℂ`. -/
@[simp, grind =]
theorem eval_tailMonicFromRoots (n : ℕ) (z : ℕ → ℂ) (w : ℂ) :
    (tailMonicFromRoots n z).eval w = ∏ j ∈ Finset.Ico 1 n, (w - z j) := by
  simp [tailMonicFromRoots_def, Polynomial.eval_prod]

/-- Every `tailMonicFromRoots n z` is monic. -/
theorem tailMonicFromRoots_monic (n : ℕ) (z : ℕ → ℂ) : (tailMonicFromRoots n z).Monic := by
  rw [tailMonicFromRoots_def]
  exact Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (z j)

/-- The natural degree of `tailMonicFromRoots n z` is `n - 1`. -/
theorem natDegree_tailMonicFromRoots (n : ℕ) (z : ℕ → ℂ) :
    (tailMonicFromRoots n z).natDegree = n - 1 := by
  rw [tailMonicFromRoots_def,
    Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (z j)]; simp

/-- Every `tailMonicFromRoots n z` is nonzero. -/
theorem tailMonicFromRoots_ne_zero (n : ℕ) (z : ℕ → ℂ) : tailMonicFromRoots n z ≠ 0 :=
  (tailMonicFromRoots_monic n z).ne_zero

/-- For `1 ≤ n`, `monicFromRoots n z = (X - C (z 0)) * tailMonicFromRoots n z`. -/
theorem monicFromRoots_eq_X_sub_mul_tailMonicFromRoots {n : ℕ} (hn : 1 ≤ n) (z : ℕ → ℂ) :
    monicFromRoots n z = (Polynomial.X - Polynomial.C (z 0)) * tailMonicFromRoots n z := by
  rw [tailMonicFromRoots_def, monicFromRoots_eq_X_sub_mul hn z]

/-- Divided Hasse-derivative identity for `tailMonicFromRoots n z` away from its roots. -/
theorem hasseDeriv_tailMonicFromRoots_eval_div {n k : ℕ} {z : ℕ → ℂ} {w : ℂ}
    (hw : ∀ j ∈ Finset.Ico 1 n, w ≠ z j) :
    (Polynomial.hasseDeriv k (tailMonicFromRoots n z)).eval w / (tailMonicFromRoots n z).eval w =
      ∑ t ∈ (Finset.Ico 1 n).powersetCard k, ∏ j ∈ t, (w - z j)⁻¹ := by
  rw [tailMonicFromRoots_def, eval_prod]; simp only [eval_sub, eval_X, eval_C]
  exact hasseDeriv_prod_sub_C_eval_div (Finset.Ico 1 n) z k hw

/-- Top `(n - 1)`-th iterated derivative of `tailMonicFromRoots n z` equals `(n - 1)!`. -/
theorem iteratedDeriv_tailMonicFromRoots_eval_top (n : ℕ) (z : ℕ → ℂ) (w : ℂ) :
    (Polynomial.derivative^[n - 1] (tailMonicFromRoots n z)).eval w =
      ((Nat.factorial (n - 1) : ℕ) : ℂ) := by
  rw [← factorial_mul_eval_hasseDeriv (n - 1) (tailMonicFromRoots n z) w,
    tailMonicFromRoots_def, hasseDeriv_prod_sub_C_eval, ← Nat.card_Ico 1 n,
    Finset.powersetCard_self, Finset.sum_singleton, Finset.sdiff_self, Finset.prod_empty, mul_one]

private lemma uniformCircleMeasure_one_noatom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℂ} (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = uniformCircleMeasure 1) (z : ℂ) : P.real {ω | X 0 ω = z} = 0 := by
  change P.real (X 0 ⁻¹' {z}) = 0
  rw [Measure.real,
    ← Measure.map_apply_of_aemeasurable (hident 0).aemeasurable_fst (measurableSet_singleton z),
    hmap, ← Measure.real]
  refine le_antisymm ?_ measureReal_nonneg; by_contra! hpos
  linarith [(measureReal_mono (Set.singleton_subset_iff.mpr
    (Metric.mem_ball_self (half_pos hpos)))).trans
      (uniformCircleMeasure_one_real_ball_le z (half_pos hpos).le)]

private lemma ae_norm_eq_one_of_map_uniformCircleMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℂ} (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = uniformCircleMeasure 1) (j : ℕ) :
    ∀ᵐ ω ∂P, X j ω ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [ae_iff]; change P (X j ⁻¹' (Metric.sphere (0 : ℂ) 1)ᶜ) = 0
  rw [← Measure.map_apply_of_aemeasurable (hident j).aemeasurable_fst
    Metric.isClosed_sphere.measurableSet.compl, (hident j).map_eq, hmap]
  exact ae_iff.mp (ae_mem_sphere_uniformCircleMeasure zero_le_one)

private lemma measureReal_compl_of_nullMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Set Ω} (hs : NullMeasurableSet s P) :
    P.real sᶜ = 1 - P.real s := by
  have hsum := congrArg ENNReal.toReal
    (show P s + P sᶜ = 1 by rw [measure_add_measure_compl₀ hs, measure_univ])
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), ENNReal.toReal_one] at hsum
  rw [Measure.real, Measure.real]; linarith

private lemma uniformCircleMeasure_one_real_sphere :
    (uniformCircleMeasure 1).real (Metric.sphere (0 : ℂ) 1) = 1 := by
  have h0 : (uniformCircleMeasure 1).real (Metric.sphere (0 : ℂ) 1)ᶜ = 0 := by
    rw [Measure.real, show (uniformCircleMeasure 1) (Metric.sphere (0 : ℂ) 1)ᶜ = 0 from
      ae_iff.mp (ae_mem_sphere_uniformCircleMeasure zero_le_one), ENNReal.toReal_zero]
  linarith [measureReal_compl_of_nullMeasurable (P := uniformCircleMeasure 1)
    (s := Metric.sphere (0 : ℂ) 1) Metric.isClosed_sphere.measurableSet.nullMeasurableSet]

private lemma circle_annulus_log_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℂ} (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = uniformCircleMeasure 1) {C₃ : ℝ}
    (hC₃_ub : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      ∫ x : ℂ, |Real.log ‖w - x‖| ^ (3 : ℝ) ∂uniformCircleMeasure 1 ≤ C₃)
    {z : ℂ} (hz_low : 1 / 2 ≤ ‖z‖) (hz_high : ‖z‖ ≤ 1) :
    P.real {ω | X 0 ω = z} = 0 ∧ Integrable (fun ω ↦ |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ)) P ∧
      ∫ ω, |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ) ∂P ≤ C₃ ∧ ∫ ω, Real.log ‖z - X 0 ω‖ ∂P = 0 ∧
      (1 / 8 : ℝ) * Real.log (5 / 4) ^ 2 ≤
        ∫ ω, (Real.log ‖z - X 0 ω‖ - ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2 ∂P := by
  have hX0 : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hint3 : Integrable (fun ω ↦ |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ)) P :=
    (integrable_map_measure (by fun_prop : Measurable fun x : ℂ ↦ |Real.log ‖z - x‖| ^ (3 : ℝ)
      ).aestronglyMeasurable hX0).mp (hmap ▸
      integrable_abs_log_norm_sub_rpow_uniformCircleMeasure (by norm_num) z)
  have hC₃ : ∫ ω, |Real.log ‖z - X 0 ω‖| ^ (3 : ℝ) ∂P ≤ C₃ := by
    rw [← integral_map hX0 (f := fun x : ℂ ↦ |Real.log ‖z - x‖| ^ (3 : ℝ))
      (by fun_prop : Measurable _).aestronglyMeasurable, hmap]
    exact hC₃_ub z (by simpa using hz_high)
  have hlog_np : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (by linarith) hz_high
  have hmean : ∫ ω, Real.log ‖z - X 0 ω‖ ∂P = 0 := by
    rw [← integral_map hX0 (f := fun x : ℂ ↦ Real.log ‖z - x‖)
      (by fun_prop : Measurable _).aestronglyMeasurable, hmap,
      integral_log_norm_sub_uniformCircleMeasure_one, max_eq_left hlog_np]
  have hvar : (1 / 8 : ℝ) * Real.log (5 / 4) ^ 2 ≤
      ∫ ω, (Real.log ‖z - X 0 ω‖ - ∫ ω', Real.log ‖z - X 0 ω'‖ ∂P) ^ 2 ∂P := by
    rw [hmean, ← integral_map hX0 (f := fun x : ℂ ↦ (Real.log ‖z - x‖ - 0) ^ 2)
      (by fun_prop : Measurable _).aestronglyMeasurable, hmap]
    have hlow := uniformCircleMeasure_one_variance_log_lower_bound hz_low hz_high
    rwa [integral_log_norm_sub_uniformCircleMeasure_one, max_eq_left hlog_np] at hlow
  exact ⟨uniformCircleMeasure_one_noatom hident hmap z, hint3, hC₃, hmean, hvar⟩

private lemma rpow_inv_div_sqrt_sub_one_le {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    (n : ℝ) ^ α / √((n : ℝ) - 1) ≤ √2 * (n : ℝ) ^ (α - 1 / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt : √(n : ℝ) / √2 ≤ √((n : ℝ) - 1) := by
    rw [← Real.sqrt_div (by positivity)]; exact Real.sqrt_le_sqrt (by linarith)
  refine (div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le _)
    (by positivity) hsqrt).trans_eq ?_
  rw [Real.sqrt_eq_rpow, div_div_eq_mul_div, mul_comm ((n : ℝ) ^ α) √2, mul_div_assoc,
    ← Real.rpow_sub hn_pos]

private lemma le_rpow_of_inv_rpow_le {c x p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) (hx : c ^ p⁻¹ ≤ x) :
    c ≤ x ^ p := by
  calc c = (c ^ p⁻¹) ^ p := by rw [← Real.rpow_mul hc, inv_mul_cancel₀ hp.ne', Real.rpow_one]
    _ ≤ x ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hc _) hx hp.le

private lemma swap_mem_range {n i j : ℕ} (hi : i < n) (hj : j ∈ Finset.range n) :
    Equiv.swap 0 i j ∈ Finset.range n := by
  rw [Finset.mem_range] at hj ⊢; rcases eq_or_ne j 0 with rfl | h0
  · simp [hi]
  · rcases eq_or_ne j i with rfl | hi'
    · simp; omega
    · simpa [Equiv.swap_apply_of_ne_of_ne h0 hi'] using hj

private lemma monicFromRoots_comp_swap {n i : ℕ} (hi : i < n) (z : ℕ → ℂ) :
    monicFromRoots n (fun k ↦ z (Equiv.swap 0 i k)) = monicFromRoots n z :=
  monicFromRoots_def _ _ ▸ (monicFromRoots_def _ _).symm ▸
    Finset.prod_bij (fun j _ ↦ Equiv.swap 0 i j) (fun _ hj ↦ swap_mem_range hi hj)
      (fun _ _ _ _ h ↦ (Equiv.swap 0 i).injective h)
      (fun b hb ↦ ⟨Equiv.swap 0 i b, swap_mem_range hi hb, by simp⟩) (fun _ _ ↦ rfl)

private lemma le_measureReal_mem_sphere_and_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℂ} (hind : iIndepFun X P) {n : ℕ} (hn : 1 ≤ n)
    (hX : ∀ j < n, AEMeasurable (X j) P) (hmap : P.map (X 0) = uniformCircleMeasure 1)
    {S : Set (ℂ × (Finset.Ico 1 n → ℂ))} (hS : MeasurableSet S) {c : ℝ}
    (hle : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      c ≤ P.real {ω | (z, fun j : Finset.Ico 1 n ↦ X j.1 ω) ∈ S}) :
    c ≤ P.real {ω | X 0 ω ∈ Metric.sphere (0 : ℂ) 1 ∧
      (X 0 ω, fun j : Finset.Ico 1 n ↦ X j.1 ω) ∈ S} := by
  rw [measureReal_mem_and_prod_eq_setIntegral hind hn hX Metric.isClosed_sphere.measurableSet hS]
  let Y : Ω → (Finset.Ico 1 n → ℂ) := fun ω j ↦ X j.1 ω
  have hY_aem : AEMeasurable Y P := aemeasurable_pi_iff.mpr fun j ↦ hX j.1 (Finset.mem_Ico.mp j.2).2
  have hf_meas : Measurable fun z : ℂ ↦ P.real {ω | (z, Y ω) ∈ S} := by
    have hfib : ∀ z : ℂ, P.real {ω | (z, Y ω) ∈ S} = ((P.map Y) (Prod.mk z ⁻¹' S)).toReal :=
      fun z ↦ by
        change (P (Y ⁻¹' (Prod.mk z ⁻¹' S))).toReal = _
        rw [Measure.map_apply_of_aemeasurable hY_aem (hS.preimage measurable_prodMk_left)]
    rw [funext hfib]; exact (measurable_measure_prodMk_left hS).ennreal_toReal
  have hf_int : IntegrableOn (fun z : ℂ ↦ P.real {ω | (z, Y ω) ∈ S})
      (Metric.sphere (0 : ℂ) 1) (P.map (X 0)) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hm := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _)) hf_int
    Metric.isClosed_sphere.measurableSet hle
  rwa [setIntegral_const, smul_eq_mul, show (P.map (X 0)).real (Metric.sphere (0 : ℂ) 1) = 1 by
    rw [hmap]; exact uniformCircleMeasure_one_real_sphere, one_mul] at hm

private lemma circle_be_err_le {n : ℕ} (hn : 2 ≤ n) {v₀ C₃ α : ℝ} (hv₀ : 0 < v₀) (hC₃ : 0 ≤ C₃)
    (hα_half : α ≤ 1 / 2) :
    (n : ℝ) ^ (1 / 2 - α) / (√v₀ * √((n : ℝ) - 1)) ≤ (√2 / √v₀) / (n : ℝ) ^ α ∧
    24 * C₃ / (v₀ * √v₀ * √((n : ℝ) - 1)) ≤ (24 * √2 * C₃ / (v₀ * √v₀)) / (n : ℝ) ^ α := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨?_, ?_⟩
  · have h1 := rpow_inv_div_sqrt_sub_one_le hn (1 / 2 - α)
    rw [show 1 / 2 - α - 1 / 2 = -α by ring, Real.rpow_neg hn_pos.le] at h1
    calc (n : ℝ) ^ (1 / 2 - α) / (√v₀ * √((n : ℝ) - 1))
        = ((n : ℝ) ^ (1 / 2 - α) / √((n : ℝ) - 1)) / √v₀ := by ring
      _ ≤ (√2 * ((n : ℝ) ^ α)⁻¹) / √v₀ := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = (√2 / √v₀) / (n : ℝ) ^ α := by rw [div_eq_mul_inv]; ring
  · have h1 := rpow_inv_div_sqrt_sub_one_le hn 0; rw [Real.rpow_zero, zero_sub] at h1
    have h2 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((n : ℝ) ^ α)⁻¹ := by
      rw [← Real.rpow_neg hn_pos.le]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc 24 * C₃ / (v₀ * √v₀ * √((n : ℝ) - 1))
        = (24 * C₃ / (v₀ * √v₀)) * (1 / √((n : ℝ) - 1)) := by ring
      _ ≤ (24 * C₃ / (v₀ * √v₀)) * (√2 * ((n : ℝ) ^ α)⁻¹) :=
          mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (by positivity)
      _ = (24 * √2 * C₃ / (v₀ * √v₀)) / (n : ℝ) ^ α := by rw [div_eq_mul_inv]; ring

private lemma choose_le_pow (m k : ℕ) : (Nat.choose m k : ℝ) ≤ (m : ℝ) ^ k := by
  have h1 : Nat.choose m k ≤ m.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose m k]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
  exact_mod_cast h1.trans (Nat.descFactorial_le_pow m k)

/-! ### 2. Circle lower limit (`main.tex` lines 735–776) -/

private lemma exists_N_exp_three_eighths_ge_two_mul_pow_six :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, 2 * (n : ℝ) ^ 6 ≤ Real.exp ((n : ℝ) ^ (3 / 8 : ℝ)) := by
  let C : ℝ := 2 * (Nat.factorial 17 : ℝ)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (C ^ (8 / 3 : ℝ) + 1)
  refine ⟨max N₀ 2, le_max_right _ _, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by norm_num)
    (by exact_mod_cast le_of_max_le_right hn : (2 : ℝ) ≤ (n : ℝ))
  let x : ℝ := (n : ℝ) ^ (3 / 8 : ℝ); have hx_nn : 0 ≤ x := Real.rpow_nonneg hn_pos.le _
  have hC_ge : C ≤ x := le_rpow_of_inv_rpow_le (by positivity) (by norm_num : (0 : ℝ) < 3 / 8)
    (by rw [show (3 / 8 : ℝ)⁻¹ = 8 / 3 by norm_num]
        exact (le_add_of_nonneg_right zero_le_one).trans
          (hN₀.trans (by exact_mod_cast le_of_max_le_left hn)))
  have hterm : x ^ 17 / (Nat.factorial 17 : ℝ) ≤ ∑ i ∈ Finset.range 18, x ^ i / Nat.factorial i :=
    Finset.single_le_sum (f := fun i : ℕ ↦ x ^ i / (Nat.factorial i : ℝ))
      (fun i _ ↦ div_nonneg (pow_nonneg hx_nn i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (by decide : 17 < 18))
  have h2x : 2 * x ^ 16 ≤ x ^ 17 / (Nat.factorial 17 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    calc 2 * x ^ 16 * (Nat.factorial 17 : ℝ) = C * x ^ 16 := by dsimp [C]; ring
      _ ≤ x * x ^ 16 := mul_le_mul_of_nonneg_right hC_ge (pow_nonneg hx_nn _)
      _ = x ^ 17 := by ring
  rw [show (n : ℝ) ^ 6 = x ^ 16 by
    dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num]
  exact h2x.trans (hterm.trans (Real.sum_le_exp_of_nonneg hx_nn 18))

private lemma isIsolatedRootAt_of_circle_event {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) {z : ℕ → ℂ}
    (hderiv_exp : 2 * (n : ℝ) ^ 6 ≤ Real.exp ((n : ℝ) ^ (3 / 8 : ℝ)))
    (hder : Real.exp ((n : ℝ) ^ (3 / 8 : ℝ)) ≤ ∏ j ∈ (Finset.range n).erase i, ‖z i - z j‖)
    (hsep : ∀ j ∈ Finset.range n, j ≠ i → ((n : ℝ) ^ 3)⁻¹ < ‖z i - z j‖) :
    IsIsolatedRootAt n z i := by
  let σ : Equiv.Perm ℕ := Equiv.swap 0 i; let z' : ℕ → ℂ := fun k ↦ z (σ k)
  have hpoly_eq : monicFromRoots n z' = monicFromRoots n z := monicFromRoots_comp_swap hi z
  have hz'0 : z' 0 = z i := by simp [z', σ]
  have hder_z' : ∏ j ∈ Finset.Ico 1 n, ‖z' 0 - z' j‖ =
      ∏ j ∈ (Finset.range n).erase i, ‖z i - z j‖ := by
    refine Finset.prod_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ σ.injective h) (fun b hb ↦ ?_) (fun _ _ ↦ by rw [hz'0])
    · rw [Finset.mem_Ico] at hj
      refine Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, swap_mem_range hi (Finset.mem_range.mpr hj.2)⟩
      have : j = 0 := σ.injective (by simpa [σ] using h0); omega
    · obtain ⟨hbne, hbr⟩ := Finset.mem_erase.mp hb
      refine ⟨σ b, Finset.mem_Ico.mpr ⟨?_, Finset.mem_range.mp (swap_mem_range hi hbr)⟩,
        by simp [σ]⟩
      by_contra! h0; exact hbne (by simpa [σ] using congrArg σ (show σ b = 0 by omega))
  have hsep_z' : ∀ j ∈ Finset.Ico 1 n, ((n : ℝ) ^ 3)⁻¹ < ‖z' 0 - z' j‖ := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    simpa [z', hz'0] using hsep (σ j) (swap_mem_range hi (Finset.mem_range.mpr hj.2))
      (fun h ↦ (by omega : j ≠ 0) (σ.injective (by simpa [σ] using h)))
  let r_n : ℝ := ((n : ℝ) ^ 6)⁻¹; have hr_n_pos : 0 < r_n := by positivity
  have hderiv_ge : 2 ≤ ‖(monicFromRoots n z').derivative.eval (z' 0)‖ * r_n := by
    have h1 : 2 * (n : ℝ) ^ 6 ≤ ‖(monicFromRoots n z').derivative.eval (z' 0)‖ := by
      rw [derivative_monicFromRoots_eval_zero (by omega), norm_prod, hder_z']
      exact hderiv_exp.trans hder
    simpa [r_n, div_eq_mul_inv] using (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 6)).mpr h1
  have hderiv_pos : 0 < ‖(monicFromRoots n z').derivative.eval (z' 0)‖ :=
    pos_of_mul_pos_left (by linarith) hr_n_pos.le
  have hk_bound : ∀ k ∈ Finset.Icc 2 n,
      ‖(Polynomial.hasseDeriv k (monicFromRoots n z')).eval (z' 0)‖ * r_n ^ (k - 1) ≤
        ((n : ℝ) ^ 2)⁻¹ ^ (k - 1) * ‖(monicFromRoots n z').derivative.eval (z' 0)‖ := by
    intro k hk; have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hsep_bound := norm_hasseDeriv_monicFromRoots_eval_zero_div_le_of_sep (k := k)
      (by omega : 1 ≤ n) hk1 (by positivity) hsep_z'
    rw [norm_div, div_le_iff₀ hderiv_pos] at hsep_bound
    have hchoose : (Nat.choose (n - 1) (k - 1) : ℝ) ≤ (n : ℝ) ^ (k - 1) :=
      (choose_le_pow (n - 1) (k - 1)).trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.sub_le n 1) _)
    have hpow_eq : (n : ℝ) ^ (k - 1) * (((n : ℝ) ^ 3)⁻¹)⁻¹ ^ (k - 1) * r_n ^ (k - 1) =
        ((n : ℝ) ^ 2)⁻¹ ^ (k - 1) := by
      rw [inv_inv, ← mul_pow, ← mul_pow]; congr 1; dsimp [r_n]
      field_simp [show (n : ℝ) ≠ 0 by positivity]
    calc ‖(Polynomial.hasseDeriv k (monicFromRoots n z')).eval (z' 0)‖ * r_n ^ (k - 1)
        ≤ ((Nat.choose (n - 1) (k - 1) : ℝ) * (((n : ℝ) ^ 3)⁻¹)⁻¹ ^ (k - 1) *
            ‖(monicFromRoots n z').derivative.eval (z' 0)‖) * r_n ^ (k - 1) :=
          mul_le_mul_of_nonneg_right hsep_bound (pow_nonneg hr_n_pos.le _)
      _ = ((Nat.choose (n - 1) (k - 1) : ℝ) * (((n : ℝ) ^ 3)⁻¹)⁻¹ ^ (k - 1) * r_n ^ (k - 1)) *
            ‖(monicFromRoots n z').derivative.eval (z' 0)‖ := by ring
      _ ≤ ((n : ℝ) ^ (k - 1) * (((n : ℝ) ^ 3)⁻¹)⁻¹ ^ (k - 1) * r_n ^ (k - 1)) *
            ‖(monicFromRoots n z').derivative.eval (z' 0)‖ := by gcongr
      _ = ((n : ℝ) ^ 2)⁻¹ ^ (k - 1) * ‖(monicFromRoots n z').derivative.eval (z' 0)‖ := by
          rw [hpow_eq]
  have hsep_rn : ∀ j ∈ Finset.Ico 1 n, r_n < ‖z' 0 - z' j‖ := fun j hj ↦
    (inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀
      (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < (n : ℝ)) (by decide : 3 < 6))).trans
      (hsep_z' j hj)
  obtain ⟨c, r, hr_pos, hzc, hsep_c, hsph_c⟩ :=
    isIsolatedRootAt_zero_of_taylor_inv_sq_pow hn hr_n_pos hderiv_ge hk_bound hsep_rn
  refine ⟨c, r, hr_pos, by rwa [← hz'0], fun j hj hji ↦ ?_, fun w hw ↦ by
    simpa [hpoly_eq] using hsph_c w hw⟩
  simpa [z', σ] using hsep_c (σ j) (swap_mem_range hi hj)
    (fun h ↦ hji (by simpa [σ] using congrArg σ h))

/-- Finite-`n` quantitative lower bound on `𝔼[C(Λ_n)] / n` for uniform roots on `S^1`
(`main.tex`, lines 735–776). -/
theorem circle_expectation_div_ge_half_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℂ} (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = uniformCircleMeasure 1) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      1 / 2 - C / (n : ℝ) ^ (1 / 8 : ℝ) ≤
        (∫ ω, (Nat.card (ConnectedComponents
          ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P) / (n : ℝ) := by
  let v₀ : ℝ := (1 / 8 : ℝ) * Real.log (5 / 4) ^ 2
  have hv₀_pos : 0 < v₀ := by have : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num); positivity
  obtain ⟨C₃, hC₃_pos, hC₃_ub⟩ := exists_integral_abs_log_norm_sub_rpow_le_uniformCircleMeasure
    (p := 3) (by norm_num)
  obtain ⟨N₁, hN₁_2, hN₁⟩ := exists_N_exp_three_eighths_ge_two_mul_pow_six
  let C : ℝ := √2 / √v₀ + 24 * √2 * C₃ / (v₀ * √v₀) + 2
  refine ⟨C, by positivity, N₁, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := hN₁_2.trans hn
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let S_fin : ℕ → Set (Fin n → ℂ) := fun i ↦ if hi : i < n then
    {z : Fin n → ℂ | Real.exp ((n : ℝ) ^ (3 / 8 : ℝ)) ≤
        ∏ j ∈ Finset.univ.erase ⟨i, hi⟩, ‖z ⟨i, hi⟩ - z j‖ ∧
      ∀ j : Fin n, j ≠ ⟨i, hi⟩ → ((n : ℝ) ^ 3)⁻¹ < ‖z ⟨i, hi⟩ - z j‖} else ∅
  have hS_meas : ∀ i : ℕ, MeasurableSet (S_fin i) := fun i ↦ by
    by_cases hi : i < n
    · simp only [S_fin, hi, ↓reduceDIte]
      have h1 : MeasurableSet {z : Fin n → ℂ | Real.exp ((n : ℝ) ^ (3 / 8 : ℝ)) ≤
          ∏ j ∈ Finset.univ.erase ⟨i, hi⟩, ‖z ⟨i, hi⟩ - z j‖} :=
        (isClosed_Ici.preimage (by fun_prop : Continuous fun z : Fin n → ℂ ↦
          ∏ j ∈ Finset.univ.erase ⟨i, hi⟩, ‖z ⟨i, hi⟩ - z j‖)).measurableSet
      have h2 : MeasurableSet {z : Fin n → ℂ |
          ∀ j : Fin n, j ≠ ⟨i, hi⟩ → ((n : ℝ) ^ 3)⁻¹ < ‖z ⟨i, hi⟩ - z j‖} := by
        rw [show {z : Fin n → ℂ | ∀ j : Fin n, j ≠ ⟨i, hi⟩ → ((n : ℝ) ^ 3)⁻¹ < ‖z ⟨i, hi⟩ - z j‖} =
            ⋂ j : Fin n, ⋂ (_ : j ≠ ⟨i, hi⟩), {z : Fin n → ℂ | ((n : ℝ) ^ 3)⁻¹ < ‖z ⟨i, hi⟩ - z j‖}
          by ext z; simp]
        exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          (isOpen_Ioi.preimage (by fun_prop : Continuous fun z : Fin n → ℂ ↦
            ‖z ⟨i, hi⟩ - z j‖)).measurableSet
      exact h1.inter h2
    · simp only [S_fin, hi, ↓reduceDIte, MeasurableSet.empty]
  let E : ℕ → Set Ω := fun i ↦ {ω | (fun k : Fin n ↦ X k.1 ω) ∈ S_fin i}
  have hX_aem : ∀ j : ℕ, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  have hE_meas : ∀ i < n, NullMeasurableSet (E i) P := fun i _ ↦
    (aemeasurable_pi_iff.mpr fun k : Fin n ↦ hX_aem k.1).nullMeasurableSet_preimage (hS_meas i)
  have hE_sym : ∀ i < n, P.real (E i) = P.real (E 0) := fun i hi ↦ by
    let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn0⟩ ⟨i, hi⟩
    have hpre : E i = {ω | (fun k : Fin n ↦ X (σ k).1 ω) ∈ S_fin 0} := by
      ext ω; simp only [E, Set.mem_ofPred_eq, S_fin, hi, hn0, ↓reduceDIte]
      refine and_congr ?_ ⟨fun h j hj0 ↦ by
          simpa [σ] using h (σ j) (fun heq ↦ hj0 (σ.injective (by simpa [σ] using heq))),
        fun h j hji ↦ by
          simpa [σ] using h (σ j) (fun heq ↦ hji (by simpa [σ] using congrArg σ heq))⟩
      rw [show (∏ j ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn0⟩,
          ‖X (σ ⟨0, hn0⟩).1 ω - X (σ j).1 ω‖) =
          ∏ j ∈ (Finset.univ : Finset (Fin n)).erase ⟨i, hi⟩, ‖X i ω - X j.1 ω‖ from
        Finset.prod_bij (fun j _ ↦ σ j)
          (fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1
            (σ.injective (by simpa [σ] using h)), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun b hb ↦ ⟨σ b, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb).1
            (by simpa [σ] using congrArg σ h), Finset.mem_univ _⟩, by simp [σ]⟩)
          (fun _ _ ↦ by simp [σ])]
    rw [hpre]; exact measureReal_pi_comp_perm_eq hind (fun j _ ↦ hident j) σ (hS_meas 0)
  have hE_le : ∀ ω, (@Finset.filter _ (fun i ↦ ω ∈ E i) (Classical.decPred _)
      (Finset.range n)).card ≤
      Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) := fun ω ↦ by
    classical
    rw [randomRootPoly_def]
    refine (Finset.card_le_card fun i hi ↦ ?_).trans
      (card_filter_isIsolatedRootAt_le n (fun k ↦ X k ω))
    obtain ⟨hi_r, hω⟩ := Finset.mem_filter.mp hi
    have hi_lt : i < n := Finset.mem_range.mp hi_r
    simp only [E, Set.mem_ofPred_eq, S_fin, hi_lt, ↓reduceDIte] at hω
    refine Finset.mem_filter.mpr ⟨hi_r, isIsolatedRootAt_of_circle_event hn2 hi_lt (hN₁ n hn)
      (hω.1.trans_eq (Finset.prod_bij (fun (j : Fin n) _ ↦ j.1)
        (fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h),
          Finset.mem_range.mpr j.2⟩) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun b hb ↦ ⟨⟨b, Finset.mem_range.mp (Finset.mem_erase.mp hb).2⟩, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hb).1 (congrArg Fin.val h), Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)))
      (fun j hj hji ↦ hω.2 ⟨j, Finset.mem_range.mp hj⟩ (fun h ↦ hji (congrArg Fin.val h)))⟩
  have hmul_le := mul_measureReal_le_integral_natCard_connectedComponents
    (fun j _ ↦ hX_aem j) hE_meas hE_sym hE_le
  have hA_prob : 1 - 2 / (n : ℝ) ^ 2 ≤
      P.real {ω | ∀ j ∈ Finset.Ico 1 n, ((n : ℝ) ^ 3)⁻¹ < ‖X 0 ω - X j ω‖} := by
    let t : ℝ := ((n : ℝ) ^ 3)⁻¹; let f : ℝ → ℝ := fun x ↦ 2 * x
    have hf_le : f t ≤ 1 := by
      dsimp [f, t]; rw [mul_inv_le_iff₀ (by positivity)]
      linarith [show (8 : ℝ) ≤ (n : ℝ) ^ 3 by exact_mod_cast Nat.pow_le_pow_left hn2 3]
    have hball : ∀ z ∈ (Set.univ : Set ℂ), 1 - f t ≤ P.real {ω | t < ‖z - X 0 ω‖} := fun z _ ↦ by
      have hcompl : P.real {ω | ‖z - X 0 ω‖ ≤ t} ≤ f t := by
        have hsub_b : {ω | ‖z - X 0 ω‖ ≤ t} ⊆ X 0 ⁻¹' Metric.ball z (2 * t) := fun ω hω ↦ by
          rw [Set.mem_preimage, Metric.mem_ball, dist_comm, dist_eq_norm]
          exact hω.trans_lt (by dsimp [t]; linarith [show 0 < ((n : ℝ) ^ 3)⁻¹ by positivity])
        refine (measureReal_mono hsub_b).trans ?_
        rw [Measure.real, ← Measure.map_apply_of_aemeasurable (hX_aem 0)
          Metric.isOpen_ball.measurableSet, hmap, ← Measure.real]
        exact uniformCircleMeasure_one_real_ball_le z (by dsimp [t]; positivity)
      have hmeas : NullMeasurableSet {ω | ‖z - X 0 ω‖ ≤ t} P :=
        (hX_aem 0).nullMeasurableSet_preimage
          ((isClosed_Iic.preimage (continuous_const.sub continuous_id).norm).measurableSet)
      rw [show {ω | t < ‖z - X 0 ω‖} = {ω | ‖z - X 0 ω‖ ≤ t}ᶜ by ext ω; simp [not_le],
        measureReal_compl_of_nullMeasurable hmeas]; linarith
    have hsep := measureReal_mem_and_forall_lt_norm_sub_ge_pow hind hident MeasurableSet.univ
      (by dsimp [f, t]; positivity) hf_le hball n
    simp only [Set.mem_univ, Set.ofPred_true, probReal_univ, one_mul, true_and] at hsep
    have hpow_ge : 1 - 2 / (n : ℝ) ^ 2 ≤ (1 - f t) ^ n := by
      calc 1 - 2 / (n : ℝ) ^ 2 = 1 + (n : ℝ) * (-f t) := by
            dsimp [f, t]; field_simp [hn_pos.ne']; ring
        _ ≤ (1 + -f t) ^ n := one_add_mul_le_pow (by linarith) n
        _ = (1 - f t) ^ n := by ring
    exact hpow_ge.trans hsep
  let F₁ : Set Ω := {ω | Real.exp ((n : ℝ) ^ (3 / 8 : ℝ)) ≤
    ∏ j ∈ Finset.Ico 1 n, ‖X 0 ω - X j ω‖}
  have hF₁_prob : 1 / 2 - (√2 / √v₀ + 24 * √2 * C₃ / (v₀ * √v₀)) / (n : ℝ) ^ (1 / 8 : ℝ) ≤
      P.real F₁ := by
    let Y : Ω → (Finset.Ico 1 n → ℂ) := fun ω j ↦ X j.1 ω
    let S : Set (ℂ × (Finset.Ico 1 n → ℂ)) :=
      {p | Real.exp ((n : ℝ) ^ (3 / 8 : ℝ)) ≤ ∏ j : Finset.Ico 1 n, ‖p.1 - p.2 j‖}
    have hS_meas' : MeasurableSet S :=
      (isClosed_Ici.preimage (by fun_prop : Continuous fun p : ℂ × (Finset.Ico 1 n → ℂ) ↦
        ∏ j : Finset.Ico 1 n, ‖p.1 - p.2 j‖)).measurableSet
    refine (le_measureReal_mem_sphere_and_prod hind hn1 (fun j _ ↦ hX_aem j) hmap hS_meas'
        fun z hz ↦ ?_).trans (measureReal_mono fun ω hω ↦ ?_)
    · have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
      obtain ⟨hnoatom, hint3, hC₃, hmean, hvar⟩ :=
        circle_annulus_log_moments hident hmap hC₃_ub (z := z) (by linarith) (by linarith)
      let a : ℝ := (n : ℝ) ^ (3 / 8 : ℝ); let x_max : ℝ := a / (√v₀ * √((n : ℝ) - 1))
      have hx_max_nn : 0 ≤ x_max := by positivity
      have hbe := measureReal_exp_le_prod_Ico_norm_sub_ge hind hident hnoatom hv₀_pos hint3 hC₃
        hvar hn2 (a := a) hx_max_nn (by
          rw [hmean, mul_zero, sub_zero]; dsimp [x_max]
          have : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
          exact (div_mul_cancel₀ _ (by positivity)).symm.le)
      obtain ⟨hx_max_le, herr_le⟩ := circle_be_err_le hn2 hv₀_pos hC₃_pos.le (α := 1 / 8)
        (by norm_num)
      rw [show (1 / 2 - 1 / 8 : ℝ) = 3 / 8 by norm_num] at hx_max_le
      have hc_le_cdf := half_sub_le_cdf_gaussianReal_neg hx_max_nn
      rw [show {ω | (z, Y ω) ∈ S} = {ω | Real.exp a ≤ ∏ j ∈ Finset.Ico 1 n, ‖z - X j ω‖} by
        ext ω; simp only [Set.mem_ofPred_eq, S, Y, a]
        rw [Finset.prod_coe_sort (Finset.Ico 1 n) (fun j ↦ ‖z - X j ω‖)]]
      have hsplit : (√2 / √v₀ + 24 * √2 * C₃ / (v₀ * √v₀)) / (n : ℝ) ^ (1 / 8 : ℝ) =
          (√2 / √v₀) / (n : ℝ) ^ (1 / 8 : ℝ) +
            (24 * √2 * C₃ / (v₀ * √v₀)) / (n : ℝ) ^ (1 / 8 : ℝ) := add_div _ _ _
      dsimp only [x_max, a] at hc_le_cdf hbe; linarith
    · change Real.exp ((n : ℝ) ^ (3 / 8 : ℝ)) ≤ ∏ j ∈ Finset.Ico 1 n, ‖X 0 ω - X j ω‖
      rw [← Finset.prod_coe_sort (Finset.Ico 1 n) (fun j ↦ ‖X 0 ω - X j ω‖)]; exact hω.2
  let B_sep : Set Ω := {ω | ∀ j ∈ Finset.Ico 1 n, ((n : ℝ) ^ 3)⁻¹ < ‖X 0 ω - X j ω‖}
  have hE0_sub : F₁ ∩ B_sep ⊆ E 0 := fun ω ⟨hω1, hω2⟩ ↦ by
    simp only [E, Set.mem_ofPred_eq, S_fin, hn0, ↓reduceDIte]
    refine ⟨hω1.trans_eq (Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_Ico.mp hj).2⟩)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
        have := (Finset.mem_Ico.mp hj).1; have : j = 0 := congrArg Fin.val h; omega,
        Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun b hb ↦ ⟨b.1, Finset.mem_Ico.mpr ⟨by
        rcases eq_or_ne b.1 0 with hb0 | hb0
        · exact False.elim ((Finset.mem_erase.mp hb).1 (Fin.ext hb0))
        · omega, b.2⟩, rfl⟩) (fun _ _ ↦ rfl)),
      fun j hj0 ↦ hω2 j.1 (Finset.mem_Ico.mpr ⟨by
        rcases eq_or_ne j.1 0 with hj0' | hj0'
        · exact False.elim (hj0 (Fin.ext hj0'))
        · omega, j.2⟩)⟩
  have hcompl_le : P.real B_sepᶜ ≤ 2 / (n : ℝ) ^ 2 := by
    have hB_meas : NullMeasurableSet B_sep P := by
      rw [show B_sep = ⋂ j ∈ Finset.Ico 1 n, {ω | ((n : ℝ) ^ 3)⁻¹ < ‖X 0 ω - X j ω‖} by
        ext ω; simp [B_sep]]
      exact NullMeasurableSet.biInter (Finset.countable_toSet (Finset.Ico 1 n)) fun j _ ↦
        ((hX_aem 0).sub (hX_aem j)).nullMeasurableSet_preimage
          (isOpen_Ioi.preimage continuous_norm).measurableSet
    rw [measureReal_compl_of_nullMeasurable hB_meas]; linarith
  have hinter_ge : P.real F₁ - P.real B_sepᶜ ≤ P.real (E 0) := by
    have hu : P.real F₁ ≤ P.real (F₁ ∩ B_sep) + P.real B_sepᶜ :=
      (measureReal_mono fun ω hω ↦ if h : ω ∈ B_sep then Or.inl ⟨hω, h⟩ else Or.inr h).trans
        (measureReal_union_le _ _)
    have hm := measureReal_mono (μ := P) hE0_sub; linarith
  have h2_le : 2 / (n : ℝ) ^ 2 ≤ 2 / (n : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (x := (n : ℝ)) (by exact_mod_cast hn1)
      (by norm_num : (1 / 8 : ℝ) ≤ 2)
    rw [Real.rpow_two] at h1; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
  have hE0_ge : 1 / 2 - C / (n : ℝ) ^ (1 / 8 : ℝ) ≤ P.real (E 0) := by
    have hc_split : C / (n : ℝ) ^ (1 / 8 : ℝ) =
        (√2 / √v₀ + 24 * √2 * C₃ / (v₀ * √v₀)) / (n : ℝ) ^ (1 / 8 : ℝ) +
          2 / (n : ℝ) ^ (1 / 8 : ℝ) := by dsimp [C]; exact add_div _ _ _
    linarith
  exact hE0_ge.trans ((le_div_iff₀ hn_pos).mpr (by linarith))

/-- Lower limit in Theorem 1.2:
`1 / 2 ≤ liminf (E[C(Λ_n)] / n)` for i.i.d. uniform roots on `S^1`. -/
theorem circle_expectation_liminf_ge_half
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℂ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = uniformCircleMeasure 1) :
    1 / 2 ≤ Filter.liminf (fun n : ℕ ↦
      (∫ ω, (Nat.card (ConnectedComponents
        ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P) / (n : ℝ)) Filter.atTop := by
  obtain ⟨C, _, N₀, hN₀⟩ := circle_expectation_div_ge_half_sub hind hident hmap
  let u : ℕ → ℝ := fun n ↦
    (∫ ω, (Nat.card (ConnectedComponents
      ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P) / (n : ℝ)
  have hu_le : ∀ n : ℕ, u n ≤ 1 := fun n ↦ by
    dsimp [u]; rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hX : ∀ j < n, AEMeasurable (X j) P := fun j _ ↦ (hident j).aemeasurable_fst
    have hint_le : ∫ ω, (Nat.card (ConnectedComponents
        ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P ≤ (n : ℝ) := by
      refine (integral_mono (integrable_natCard_connectedComponents_randomRootPoly hX)
        (integrable_const (n : ℝ)) fun ω ↦ ?_).trans_eq (by simp)
      rw [randomRootPoly_def]
      exact_mod_cast natCard_connectedComponents_lemniscate_one_monicFromRoots_le n (fun i ↦ X i ω)
    exact (div_le_one (by positivity)).mpr hint_le
  have htend : Filter.Tendsto (fun n : ℕ ↦ 1 / 2 - C / (n : ℝ) ^ (1 / 8 : ℝ))
      Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop))
  have hcob : Filter.IsCoboundedUnder (fun x1 x2 ↦ x2 ≤ x1) Filter.atTop u :=
    Filter.isCoboundedUnder_ge_of_le Filter.atTop hu_le
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 1 / 2 - δ ≤ u n := by
    filter_upwards [htend.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) - δ < 1 / 2)),
      Filter.eventually_ge_atTop N₀] with n hn_lt hn_ge
    exact hn_lt.le.trans (hN₀ n hn_ge)
  linarith [Filter.le_liminf_of_le hcob hev]

/-! ### 3. Deterministic ball-in-lemniscate criterion (\eqref{l01}) -/

private lemma sum_Icc_half_pow_le_one (m : ℕ) : ∑ k ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ k ≤ 1 := by
  have heq : ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ j = 1 - (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ih, pow_succ]; ring
  rw [heq]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]

private lemma exists_N_taylor_cauchySchwarz_lt_one {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ∃ N : ℕ, 5 ≤ N ∧ ∀ n ≥ N,
      let r_tilde : ℝ := 2 * (n : ℝ) ^ (-(1 - ε))
      4 * r_tilde < 1 ∧
      Real.exp (-(n : ℝ) ^ (1 / 2 - ε)) *
        (1 + ∑ k ∈ Finset.Icc 1 (n - 1),
          (n : ℝ) * √(Nat.choose (n - 1) k : ℝ) *
            (4 / (n : ℝ) ^ (1 - ε)) ^ ((k : ℝ) / 2)) < 1 := by
  have hε0 : 0 < ε := hε.1
  have hε4 : ε < 1 / 4 := hε.2
  have h_one_sub : 0 < 1 - ε := by linarith
  have h_gap : 0 < 1 / 2 - 2 * ε := by linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((9 : ℝ) ^ ((1 - ε)⁻¹) + 1)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((8 : ℝ) ^ ((1 / 2 - 2 * ε)⁻¹) + 1)
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge ((15360 : ℝ) ^ 4 + 1)
  refine ⟨max (max N₁ N₂) (max N₃ 5), le_trans (le_max_right _ _) (le_max_right _ _), fun n hn ↦ ?_⟩
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnN₂ : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnN₃ : N₃ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 5)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  dsimp only
  have h4r : 4 * (2 * (n : ℝ) ^ (-(1 - ε))) < 1 := by
    have hpow9 : (9 : ℝ) ≤ (n : ℝ) ^ (1 - ε) := le_rpow_of_inv_rpow_le (by norm_num) h_one_sub
      ((le_add_of_nonneg_right zero_le_one).trans (hN₁.trans (by exact_mod_cast hnN₁)))
    rw [Real.rpow_neg hn_pos.le, show 4 * (2 * ((n : ℝ) ^ (1 - ε))⁻¹) =
      8 / (n : ℝ) ^ (1 - ε) by ring]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow9).trans_lt (by norm_num)
  refine ⟨h4r, ?_⟩
  let a : ℝ := (n : ℝ) ^ (-(1 / 2 + ε))
  let b : ℝ := 4 * (n : ℝ) ^ (-(1 / 2 - 2 * ε))
  have ha_nn : 0 ≤ a := Real.rpow_nonneg hn_pos.le _
  have hb_nn : 0 ≤ b := by positivity
  have hb_le : b ≤ 1 / 2 := by
    have hpow8 : (8 : ℝ) ≤ (n : ℝ) ^ (1 / 2 - 2 * ε) := le_rpow_of_inv_rpow_le (by norm_num) h_gap
      ((le_add_of_nonneg_right zero_le_one).trans (hN₂.trans (by exact_mod_cast hnN₂)))
    dsimp [b]
    rw [Real.rpow_neg hn_pos.le, show 4 * ((n : ℝ) ^ (1 / 2 - 2 * ε))⁻¹ =
      4 / (n : ℝ) ^ (1 / 2 - 2 * ε) by ring]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow8).trans_eq (by norm_num)
  have hab : a * b = 4 / (n : ℝ) ^ (1 - ε) := by
    dsimp [a, b]
    rw [mul_left_comm, ← Real.rpow_add hn_pos,
      show -(1 / 2 + ε) + -(1 / 2 - 2 * ε) = -(1 - ε) by ring, Real.rpow_neg hn_pos.le]; ring
  let u : ℕ → ℝ := fun k ↦ √(Nat.choose (n - 1) k : ℝ) * √(a ^ k)
  let v : ℕ → ℝ := fun k ↦ √(b ^ k)
  have hterm_eq : ∀ k : ℕ,
      √(Nat.choose (n - 1) k : ℝ) * (4 / (n : ℝ) ^ (1 - ε)) ^ ((k : ℝ) / 2) = u k * v k :=
    fun k ↦ by
      have hrpow : (4 / (n : ℝ) ^ (1 - ε)) ^ ((k : ℝ) / 2) = √((a * b) ^ k) := by
        rw [hab, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [hrpow, mul_pow, Real.sqrt_mul (pow_nonneg ha_nn k)]; dsimp [u, v]; ring
  have hu_sq : ∑ k ∈ Finset.Icc 1 (n - 1), u k ^ 2 ≤ Real.exp ((n : ℝ) ^ (1 / 2 - ε)) := by
    have hsub : Finset.Icc 1 (n - 1) ⊆ Finset.range (n - 1 + 1) := fun k hk ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
    have hna : ((n - 1 : ℕ) : ℝ) * a ≤ (n : ℝ) ^ (1 / 2 - ε) := by
      calc ((n - 1 : ℕ) : ℝ) * a ≤ (n : ℝ) * a :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) ha_nn
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 2 + ε)) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 / 2 - ε) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc ∑ k ∈ Finset.Icc 1 (n - 1), u k ^ 2
        = ∑ k ∈ Finset.Icc 1 (n - 1), (Nat.choose (n - 1) k : ℝ) * a ^ k :=
          Finset.sum_congr rfl fun k _ ↦ by
            dsimp [u]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
              Real.sq_sqrt (pow_nonneg ha_nn k)]
      _ ≤ ∑ k ∈ Finset.range (n - 1 + 1), (Nat.choose (n - 1) k : ℝ) * a ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha_nn k)
      _ = (a + 1) ^ (n - 1) := by
          rw [add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm]
      _ ≤ (Real.exp a) ^ (n - 1) :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp a) (n - 1)
      _ ≤ Real.exp ((n : ℝ) ^ (1 / 2 - ε)) := by
          rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr hna
  have hv_sq : ∑ k ∈ Finset.Icc 1 (n - 1), v k ^ 2 ≤ 1 :=
    (Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (pow_nonneg hb_nn k)).trans_le
      ((Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ hb_nn hb_le k).trans
        (sum_Icc_half_pow_le_one (n - 1)))
  have hsum_uv : ∑ k ∈ Finset.Icc 1 (n - 1), u k * v k ≤
      Real.exp ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 - ε)) := by
    have hsq_le : (∑ k ∈ Finset.Icc 1 (n - 1), u k * v k) ^ 2 ≤
        (Real.exp ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 - ε))) ^ 2 := by
      rw [sq (Real.exp _), ← Real.exp_add, show (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 - ε) +
        (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 - ε) = (n : ℝ) ^ (1 / 2 - ε) by ring]
      exact (Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (n - 1)) u v).trans
        ((mul_le_mul hu_sq hv_sq (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
          (Real.exp_pos _).le).trans_eq (mul_one _))
    have hnn_lhs : 0 ≤ ∑ k ∈ Finset.Icc 1 (n - 1), u k * v k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (by dsimp [u]; positivity) (by dsimp [v]; positivity)
    rw [← Real.sqrt_sq hnn_lhs, ← Real.sqrt_sq (Real.exp_pos _).le]
    exact Real.sqrt_le_sqrt hsq_le
  have hsum_main : ∑ k ∈ Finset.Icc 1 (n - 1),
      (n : ℝ) * √(Nat.choose (n - 1) k : ℝ) * (4 / (n : ℝ) ^ (1 - ε)) ^ ((k : ℝ) / 2) ≤
      (n : ℝ) * Real.exp ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 - ε)) := by
    rw [show (∑ k ∈ Finset.Icc 1 (n - 1),
        (n : ℝ) * √(Nat.choose (n - 1) k : ℝ) * (4 / (n : ℝ) ^ (1 - ε)) ^ ((k : ℝ) / 2)) =
        (n : ℝ) * ∑ k ∈ Finset.Icc 1 (n - 1), u k * v k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc, hterm_eq k]]
    exact mul_le_mul_of_nonneg_left hsum_uv hn_pos.le
  let y : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
  have hy_ge : 7680 ≤ y := by
    have hpow4 : (15360 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      le_rpow_of_inv_rpow_le (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4)
        (by rw [show (1 / 4 : ℝ)⁻¹ = (4 : ℕ) by norm_num, Real.rpow_natCast]
            exact (le_add_of_nonneg_right zero_le_one).trans (hN₃.trans (by exact_mod_cast hnN₃)))
    dsimp [y]; linarith
  have hy_pos : 0 < y := by linarith
  have hy_le_half : y ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 - ε) := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)) (by norm_num)
  have hn_eq_y : (n : ℝ) = 16 * y ^ 4 := by
    dsimp [y]
    calc (n : ℝ) = ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      _ = 16 * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by ring
  have hexp_y : y ^ 5 / 120 ≤ Real.exp y := by
    have hterm := (Finset.single_le_sum (f := fun i : ℕ ↦ y ^ i / (Nat.factorial i : ℝ))
      (fun i _ ↦ div_nonneg (pow_nonneg hy_pos.le i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (by decide : 5 < 6))).trans
      (Real.sum_le_exp_of_nonneg hy_pos.le 6)
    norm_num [Nat.factorial] at hterm; exact hterm
  have h1_lt : Real.exp (-(n : ℝ) ^ (1 / 2 - ε)) < 1 / 2 := by
    have hexp2 : (2 : ℝ) < Real.exp ((n : ℝ) ^ (1 / 2 - ε)) := by
      linarith [Real.add_one_le_exp ((n : ℝ) ^ (1 / 2 - ε))]
    rw [Real.exp_neg]; exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp2 |>.trans_eq
      (by norm_num)
  have h2_le : (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 - ε)) ≤ 1 / 4 := by
    have hexp_neg_le : Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 - ε)) ≤ (Real.exp y)⁻¹ := by
      rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
    calc (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 - ε))
        ≤ (16 * y ^ 4) * (Real.exp y)⁻¹ :=
          by rw [← hn_eq_y]; exact mul_le_mul_of_nonneg_left hexp_neg_le hn_pos.le
      _ ≤ (16 * y ^ 4) * (y ^ 5 / 120)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hexp_y) (by positivity)
      _ = 1920 / y := by field_simp [hy_pos.ne']; ring
      _ ≤ 1 / 4 := (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy_ge).trans_eq
          (by norm_num)
  calc Real.exp (-(n : ℝ) ^ (1 / 2 - ε)) *
        (1 + ∑ k ∈ Finset.Icc 1 (n - 1),
          (n : ℝ) * √(Nat.choose (n - 1) k : ℝ) * (4 / (n : ℝ) ^ (1 - ε)) ^ ((k : ℝ) / 2))
      ≤ Real.exp (-(n : ℝ) ^ (1 / 2 - ε)) *
          (1 + (n : ℝ) * Real.exp ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 - ε))) := by gcongr
    _ = Real.exp (-(n : ℝ) ^ (1 / 2 - ε)) +
          (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 - ε)) := by
          rw [mul_add, mul_one, mul_left_comm, ← Real.exp_add,
            show -(n : ℝ) ^ (1 / 2 - ε) + (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 - ε) =
              -(1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 - ε) by ring]
    _ < 1 := by linarith

/-- Deterministic ball-in-lemniscate criterion (`\eqref{l01}`, `main.tex` lines 845–866): if `z 0`
lies on the unit circle, `|1 - r₁| + r_tilde ≤ 1`, and the Hasse-derivative Taylor terms of
`tailMonicFromRoots n z` around `(r₁ : ℂ) * z 0` satisfy `B₀ * (1 + ∑ c k) < 1`, then
`Metric.ball ((r₁ : ℂ) * z 0) r_tilde ⊆ (monicFromRoots n z).lemniscate 1`. -/
theorem ball_subset_lemniscate_of_tail_taylor_bounds {n : ℕ} (hn : 1 ≤ n) {z : ℕ → ℂ}
    (hz0 : ‖z 0‖ = 1) {r₁ r_tilde B₀ : ℝ} (hr_tilde : 0 ≤ r_tilde)
    (hdist : |1 - r₁| + r_tilde ≤ 1) {c : ℕ → ℝ}
    (hQ0 : ‖(tailMonicFromRoots n z).eval ((r₁ : ℂ) * z 0)‖ ≤ B₀)
    (hQk : ∀ k ∈ Finset.Icc 1 (n - 1),
      ‖(Polynomial.hasseDeriv k (tailMonicFromRoots n z)).eval ((r₁ : ℂ) * z 0) *
          (r_tilde : ℂ) ^ k‖ ≤
        c k * ‖(tailMonicFromRoots n z).eval ((r₁ : ℂ) * z 0)‖)
    (hc_nn : ∀ k ∈ Finset.Icc 1 (n - 1), 0 ≤ c k)
    (htot : B₀ * (1 + ∑ k ∈ Finset.Icc 1 (n - 1), c k) < 1) :
    Metric.ball ((r₁ : ℂ) * z 0) r_tilde ⊆ (monicFromRoots n z).lemniscate 1 := by
  intro ζ hζ
  let Q : ℂ[X] := tailMonicFromRoots n z
  let w : ℂ := (r₁ : ℂ) * z 0
  have hζw : ‖ζ - w‖ < r_tilde := by simpa [Metric.mem_ball, dist_eq_norm, w] using hζ
  have hζz0 : ‖ζ - z 0‖ ≤ 1 := by
    have hwz0 : w - z 0 = (((r₁ - 1 : ℝ) : ℂ)) * z 0 := by dsimp [w]; push_cast; ring
    have hnorm_wz0 : ‖w - z 0‖ = |1 - r₁| := by
      rw [hwz0, norm_mul, hz0, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    calc ‖ζ - z 0‖ = ‖(ζ - w) + (w - z 0)‖ := by ring_nf
      _ ≤ ‖ζ - w‖ + ‖w - z 0‖ := norm_add_le _ _
      _ ≤ r_tilde + |1 - r₁| := by linarith
      _ ≤ 1 := by linarith
  have htaylor : Q.eval ζ =
      Q.eval w + ∑ k ∈ Finset.Icc 1 (n - 1), (Polynomial.hasseDeriv k Q).eval w * (ζ - w) ^ k := by
    rw [eval_eq_sum_hasseDeriv_sub Q w ζ, show Q.natDegree = n - 1 from
      natDegree_tailMonicFromRoots n z, show n - 1 + 1 = n by omega,
      show Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    simp
  have hterm_le : ∀ k ∈ Finset.Icc 1 (n - 1),
      ‖(Polynomial.hasseDeriv k Q).eval w * (ζ - w) ^ k‖ ≤ c k * ‖Q.eval w‖ := fun k hk ↦ by
    calc ‖(Polynomial.hasseDeriv k Q).eval w * (ζ - w) ^ k‖
        = ‖(Polynomial.hasseDeriv k Q).eval w‖ * ‖ζ - w‖ ^ k := by rw [norm_mul, norm_pow]
      _ ≤ ‖(Polynomial.hasseDeriv k Q).eval w‖ * r_tilde ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hζw.le k) (norm_nonneg _)
      _ = ‖(Polynomial.hasseDeriv k Q).eval w * (r_tilde : ℂ) ^ k‖ := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_tilde]
      _ ≤ c k * ‖Q.eval w‖ := hQk k hk
  have hQ_lt : ‖Q.eval ζ‖ < 1 := by
    have h1 : ‖Q.eval ζ‖ ≤ ‖Q.eval w‖ + ∑ k ∈ Finset.Icc 1 (n - 1), c k * ‖Q.eval w‖ := by
      rw [htaylor]; exact (norm_add_le _ _).trans
        (add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)))
    have h2 : ‖Q.eval w‖ + ∑ k ∈ Finset.Icc 1 (n - 1), c k * ‖Q.eval w‖ =
        ‖Q.eval w‖ * (1 + ∑ k ∈ Finset.Icc 1 (n - 1), c k) := by
      rw [mul_add, mul_one, ← Finset.sum_mul, mul_comm (∑ k ∈ _, c k)]
    have hsum_nn : 0 ≤ 1 + ∑ k ∈ Finset.Icc 1 (n - 1), c k :=
      add_nonneg zero_le_one (Finset.sum_nonneg hc_nn)
    exact (h1.trans_eq h2).trans_lt ((mul_le_mul_of_nonneg_right hQ0 hsum_nn).trans_lt htot)
  rw [Polynomial.mem_lemniscate, monicFromRoots_eq_X_sub_mul_tailMonicFromRoots hn z,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_mul]
  calc ‖ζ - z 0‖ * ‖Q.eval ζ‖ ≤ 1 * ‖Q.eval ζ‖ := mul_le_mul_of_nonneg_right hζz0 (norm_nonneg _)
    _ = ‖Q.eval ζ‖ := one_mul _
    _ < 1 := hQ_lt

/-! ### 4. Lemma 4.1 and measurable good-ball event -/

/-- Good-ball Taylor event for the `i`-th root (`i < n`) on `S^1`, combining `z i ∈ sphere 0 1`
with the repaired `\mathcal{G}_1` and `\mathcal{G}_k` (`1 ≤ k ≤ n - 1`) Hasse-derivative bounds
around `(1 - n^{-(1 - ε)}) * z i` (`main.tex`, lines 869–873). -/
def circleBallGoodAt (ε : ℝ) (n : ℕ) (z : ℕ → ℂ) (i : ℕ) : Prop :=
  let r : ℝ := 1 - (n : ℝ) ^ (-(1 - ε)); let r_tilde : ℝ := 2 * (n : ℝ) ^ (-(1 - ε))
  let z' : ℕ → ℂ := fun m ↦ z (Equiv.swap 0 i m); let w : ℂ := (r : ℂ) * z i
  i < n ∧ z i ∈ Metric.sphere (0 : ℂ) 1 ∧
    ‖(tailMonicFromRoots n z').eval w‖ ≤ Real.exp (-(n : ℝ) ^ (1 / 2 - ε)) ∧
    ∀ k ∈ Finset.Icc 1 (n - 1),
      ‖(Polynomial.hasseDeriv k (tailMonicFromRoots n z')).eval w * (r_tilde : ℂ) ^ k‖ ≤
        (n : ℝ) * √(Nat.choose (n - 1) k : ℝ) *
          (4 / (n : ℝ) ^ (1 - ε)) ^ ((k : ℝ) / 2) * ‖(tailMonicFromRoots n z').eval w‖

/-- Definitional unfolding of `circleBallGoodAt`. -/
theorem circleBallGoodAt_def (ε : ℝ) (n : ℕ) (z : ℕ → ℂ) (i : ℕ) :
    circleBallGoodAt ε n z i ↔
      let r : ℝ := 1 - (n : ℝ) ^ (-(1 - ε)); let r_tilde : ℝ := 2 * (n : ℝ) ^ (-(1 - ε))
      let z' : ℕ → ℂ := fun m ↦ z (Equiv.swap 0 i m); let w : ℂ := (r : ℂ) * z i
      i < n ∧ z i ∈ Metric.sphere (0 : ℂ) 1 ∧
        ‖(tailMonicFromRoots n z').eval w‖ ≤ Real.exp (-(n : ℝ) ^ (1 / 2 - ε)) ∧
        ∀ k ∈ Finset.Icc 1 (n - 1),
          ‖(Polynomial.hasseDeriv k (tailMonicFromRoots n z')).eval w * (r_tilde : ℂ) ^ k‖ ≤
            (n : ℝ) * √(Nat.choose (n - 1) k : ℝ) *
              (4 / (n : ℝ) ^ (1 - ε)) ^ ((k : ℝ) / 2) * ‖(tailMonicFromRoots n z').eval w‖ :=
  Iff.rfl

/-- Every root satisfying `circleBallGoodAt` has unit modulus `‖z i‖ = 1`. -/
theorem circleBallGoodAt_imp_norm_eq_one {ε : ℝ} {n i : ℕ} {z : ℕ → ℂ}
    (h : circleBallGoodAt ε n z i) : ‖z i‖ = 1 :=
  mem_sphere_zero_iff_norm.mp h.2.1

/-- For `ε ∈ (0, 1 / 4)` and all sufficiently large `n`, `circleBallGoodAt ε n z i` implies
`Metric.ball ((r : ℂ) * z i) r_tilde ⊆ (monicFromRoots n z).lemniscate 1`. -/
theorem circleBallGoodAt_imp_ball_subset {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ∃ N₀ : ℕ, 5 ≤ N₀ ∧ ∀ {n : ℕ}, N₀ ≤ n → ∀ {z : ℕ → ℂ} {i : ℕ},
      circleBallGoodAt ε n z i →
      Metric.ball (((1 - (n : ℝ) ^ (-(1 - ε)) : ℝ) : ℂ) * z i)
        (2 * (n : ℝ) ^ (-(1 - ε))) ⊆ (monicFromRoots n z).lemniscate 1 := by
  obtain ⟨N₀, hN₀_5, hN₀⟩ := exists_N_taylor_cauchySchwarz_lt_one hε
  refine ⟨N₀, hN₀_5, fun {n} hn {z i} ⟨hi, hzi_sph, hQ0, hQk⟩ ↦ ?_⟩
  let z' : ℕ → ℂ := fun m ↦ z (Equiv.swap 0 i m)
  have hz'0 : z' 0 = z i := by simp [z']
  let δ : ℝ := (n : ℝ) ^ (-(1 - ε))
  have hdist : |1 - (1 - δ)| + 2 * δ ≤ 1 := by
    rw [show 1 - (1 - δ) = δ by ring, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    linarith [(hN₀ n hn).1]
  rw [← monicFromRoots_comp_swap hi z, ← hz'0]
  exact ball_subset_lemniscate_of_tail_taylor_bounds (by omega)
    (mem_sphere_zero_iff_norm.mp (hz'0.symm ▸ hzi_sph)) (by positivity) hdist
    (by simpa [z', hz'0] using hQ0) (fun k hk ↦ by simpa [z', hz'0] using hQk k hk)
    (fun k _ ↦ by positivity) (hN₀ n hn).2

private lemma hasseDeriv_tailMonicFromRoots_eval_eq (n k : ℕ) (x : ℕ → ℂ) (w : ℂ) :
    (Polynomial.hasseDeriv k (tailMonicFromRoots n x)).eval w =
      ∑ s ∈ (Finset.Ico 1 n).powersetCard k,
        ∏ j : Finset.Ico 1 n, (if j.1 ∉ s then w - x j.1 else 1) := by
  rw [tailMonicFromRoots_def, hasseDeriv_prod_sub_C_eval]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sdiff_eq_filter, Finset.prod_filter,
    ← Finset.prod_coe_sort (Finset.Ico 1 n) (fun j ↦ if j ∉ s then w - x j else 1)]

/-- Borel measurability of `circleBallGoodAt` on finite root tuples `Fin n → ℂ`. -/
theorem measurableSet_circleBallGoodAt (ε : ℝ) (n i : ℕ) :
    MeasurableSet {z : Fin n → ℂ |
      circleBallGoodAt ε n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0) i} := by
  by_cases hi : i < n
  · let r : ℝ := 1 - (n : ℝ) ^ (-(1 - ε)); let r_tilde : ℝ := 2 * (n : ℝ) ^ (-(1 - ε))
    let extZ : (Fin n → ℂ) → ℕ → ℂ := fun z k ↦ if hk : k < n then z ⟨k, hk⟩ else 0
    let wfn : (Fin n → ℂ) → ℂ := fun z ↦ (r : ℂ) * z ⟨i, hi⟩
    have hcont_hk : ∀ k : ℕ, Continuous fun z : Fin n → ℂ ↦
        (Polynomial.hasseDeriv k (tailMonicFromRoots n (fun m ↦ extZ z (Equiv.swap 0 i m)))).eval
          (wfn z) := fun k ↦ by
      have hterm : ∀ j : ℕ, Continuous fun z : Fin n → ℂ ↦ wfn z - extZ z (Equiv.swap 0 i j) :=
        fun j ↦ (continuous_const.mul (continuous_apply (⟨i, hi⟩ : Fin n))).sub <| by
          by_cases hswap : Equiv.swap 0 i j < n <;> simp only [extZ, hswap, ↓reduceDIte]
          · exact continuous_apply _
          · exact continuous_const
      rw [show (fun z : Fin n → ℂ ↦
          (Polynomial.hasseDeriv k (tailMonicFromRoots n (fun m ↦ extZ z (Equiv.swap 0 i m)))).eval
            (wfn z)) = fun z : Fin n → ℂ ↦ ∑ t ∈ (Finset.Ico 1 n).powersetCard k,
              ∏ j ∈ Finset.Ico 1 n \ t, (wfn z - extZ z (Equiv.swap 0 i j)) by
        ext z; rw [tailMonicFromRoots_def, hasseDeriv_prod_sub_C_eval]]
      fun_prop
    have hcont_ev := hcont_hk 0; simp only [Polynomial.hasseDeriv_zero, LinearMap.id_coe, id_eq]
      at hcont_ev
    rw [show {z : Fin n → ℂ | circleBallGoodAt ε n (extZ z) i} =
        {z : Fin n → ℂ | z ⟨i, hi⟩ ∈ Metric.sphere (0 : ℂ) 1} ∩
        {z : Fin n → ℂ | ‖(tailMonicFromRoots n (fun m ↦ extZ z (Equiv.swap 0 i m))).eval
          (wfn z)‖ ≤ Real.exp (-(n : ℝ) ^ (1 / 2 - ε))} ∩
        ⋂ k ∈ Finset.Icc 1 (n - 1), {z : Fin n → ℂ |
          ‖(Polynomial.hasseDeriv k
              (tailMonicFromRoots n (fun m ↦ extZ z (Equiv.swap 0 i m)))).eval (wfn z) *
            (r_tilde : ℂ) ^ k‖ ≤ (n : ℝ) * √(Nat.choose (n - 1) k : ℝ) *
              (4 / (n : ℝ) ^ (1 - ε)) ^ ((k : ℝ) / 2) *
              ‖(tailMonicFromRoots n (fun m ↦ extZ z (Equiv.swap 0 i m))).eval (wfn z)‖} by
      ext z; simp [circleBallGoodAt, hi, extZ, wfn, r, r_tilde, and_assoc]]
    exact ((Metric.isClosed_sphere.preimage (continuous_apply ⟨i, hi⟩)).measurableSet.inter
      (isClosed_le hcont_ev.norm continuous_const).measurableSet).inter
      (MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc 1 (n - 1))) fun k _ ↦
        (isClosed_le ((hcont_hk k).mul continuous_const).norm
          (continuous_const.mul hcont_ev.norm)).measurableSet)
  · rw [show {z : Fin n → ℂ |
        circleBallGoodAt ε n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0) i} = ∅ by
      ext z; simp [circleBallGoodAt, hi]]
    exact MeasurableSet.empty

/-- Root-permutation symmetry for `circleBallGoodAt`: for i.i.d. `X` and `i < n`,
`P.real {ω | circleBallGoodAt ε n (X · ω) i} = P.real {ω | circleBallGoodAt ε n (X · ω) 0}`. -/
theorem measureReal_circleBallGoodAt_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℂ} (hind : iIndepFun X P) {n : ℕ}
    (hident : ∀ j < n, IdentDistrib (X j) (X 0) P P) (ε : ℝ) {i : ℕ} (hi : i < n) :
    P.real {ω | circleBallGoodAt ε n (fun k ↦ X k ω) i} =
      P.real {ω | circleBallGoodAt ε n (fun k ↦ X k ω) 0} := by
  have hn0 : 0 < n := hi.bot_lt
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn0⟩ ⟨i, hi⟩
  let S : Set (Fin n → ℂ) :=
    {z | circleBallGoodAt ε n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0) 0}
  have htail_eq : ∀ (z₁ z₂ : ℕ → ℂ), (∀ m ∈ Finset.Ico 1 n, z₁ m = z₂ m) →
      tailMonicFromRoots n z₁ = tailMonicFromRoots n z₂ := fun z₁ z₂ h ↦ by
    rw [tailMonicFromRoots_def, tailMonicFromRoots_def]
    exact Finset.prod_congr rfl fun m hm ↦ by rw [h m hm]
  have hpre_i : {ω | circleBallGoodAt ε n (fun k ↦ X k ω) i} =
      {ω | (fun k : Fin n ↦ X (σ k).1 ω) ∈ S} := by
    ext ω; simp only [Set.mem_ofPred_eq, S, circleBallGoodAt, hi, hn0, ↓reduceDIte, Equiv.swap_self,
      Equiv.refl_apply]
    have htail : tailMonicFromRoots n (fun m ↦ X (Equiv.swap 0 i m) ω) =
        tailMonicFromRoots n (fun m ↦ if hk : m < n then X (σ ⟨m, hk⟩).1 ω else 0) := by
      refine htail_eq _ _ fun m hm ↦ ?_
      have hm_lt : m < n := (Finset.mem_Ico.mp hm).2
      have hm_ne0 : m ≠ 0 := by have := (Finset.mem_Ico.mp hm).1; omega
      simp only [hm_lt, ↓reduceDIte]
      by_cases hmi : m = i
      · subst hmi; rw [show σ ⟨m, hm_lt⟩ = ⟨0, hn0⟩ by simp [σ], Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hm_ne0 (congrArg Fin.val h))
            (fun h ↦ hmi (congrArg Fin.val h)), Equiv.swap_apply_of_ne_of_ne hm_ne0 hmi]
    rw [show (σ ⟨0, hn0⟩).1 = i by simp [σ], htail]
  have hpre_0 : {ω | circleBallGoodAt ε n (fun k ↦ X k ω) 0} =
      {ω | (fun k : Fin n ↦ X k.1 ω) ∈ S} := by
    ext ω; simp only [Set.mem_ofPred_eq, S, circleBallGoodAt, hn0, ↓reduceDIte, Equiv.swap_self,
      Equiv.refl_apply]
    have htail : tailMonicFromRoots n (fun m ↦ X m ω) =
        tailMonicFromRoots n (fun m ↦ if hk : m < n then X m ω else 0) :=
      htail_eq _ _ fun m hm ↦ by simp [(Finset.mem_Ico.mp hm).2]
    rw [htail]
  rw [hpre_i, hpre_0]; exact measureReal_pi_comp_perm_eq hind hident σ
    (measurableSet_circleBallGoodAt ε n 0)

private lemma integral_norm_sum_powersetCard_sub_inv_sq_pi {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (n k : ℕ) :
    Integrable (fun y : Finset.Ico 1 n → ℂ ↦
      ‖∑ s ∈ (Finset.Ico 1 n).powersetCard k,
        ∏ j : Finset.Ico 1 n, (if j.1 ∈ s then (z - y j)⁻¹ else 1)‖ ^ 2)
      (Measure.pi (fun _ : Finset.Ico 1 n ↦ uniformCircleMeasure 1)) ∧
    ∫ y : Finset.Ico 1 n → ℂ,
        ‖∑ s ∈ (Finset.Ico 1 n).powersetCard k,
          ∏ j : Finset.Ico 1 n, (if j.1 ∈ s then (z - y j)⁻¹ else 1)‖ ^ 2
        ∂Measure.pi (fun _ : Finset.Ico 1 n ↦ uniformCircleMeasure 1) =
      (Nat.choose (n - 1) k : ℝ) * ((1 - ‖z‖ ^ 2)⁻¹) ^ k := by
  let J := Finset.Ico 1 n; let μ₁ : Measure ℂ := uniformCircleMeasure 1
  let μ_pi : Measure (J → ℂ) := Measure.pi (fun _ : J ↦ μ₁)
  let A : Finset ℕ → (J → ℂ) → ℂ := fun s y ↦ ∏ m : J, if m.1 ∈ s then (z - y m)⁻¹ else 1
  let φ : Finset ℕ → Finset ℕ → J → ℂ → ℂ := fun s t m x ↦
    (if m.1 ∈ s then (z - x)⁻¹ else 1) * starRingEnd ℂ (if m.1 ∈ t then (z - x)⁻¹ else 1)
  have hconj_inv_sq : ∀ x : ℂ,
      (z - x)⁻¹ * (starRingEnd ℂ) ((z - x)⁻¹) = Complex.ofRealCLM ((‖z - x‖ ^ 2)⁻¹) := fun x ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inv, inv_pow]; rfl
  have hφ_int : ∀ (s t : Finset ℕ) (m : J), Integrable (φ s t m) μ₁ := fun s t m ↦ by
    dsimp only [φ]
    by_cases hms : m.1 ∈ s <;> by_cases hmt : m.1 ∈ t
    · simp only [hms, hmt, ↓reduceIte, hconj_inv_sq]
      exact Complex.ofRealCLM.integrable_comp
        (integrable_norm_sub_sq_inv_uniformCircleMeasure_one hz)
    · simp only [hms, hmt, ↓reduceIte, map_one, mul_one]
      exact integrable_sub_inv_uniformCircleMeasure_one hz
    · simp only [hms, hmt, ↓reduceIte, one_mul]
      exact Complex.conjCLE.toContinuousLinearMap.integrable_comp
        (integrable_sub_inv_uniformCircleMeasure_one hz)
    · simp only [hms, hmt, ↓reduceIte, map_one, mul_one]; exact integrable_const 1
  have hpair_eq : ∀ (s t : Finset ℕ) (y : J → ℂ),
      A s y * starRingEnd ℂ (A t y) = ∏ m : J, φ s t m (y m) := fun s t y ↦ by
    dsimp only [A, φ]; rw [map_prod, ← Finset.prod_mul_distrib]
  have hpair_int : ∀ s t : Finset ℕ,
      Integrable (fun y : J → ℂ ↦ A s y * starRingEnd ℂ (A t y)) μ_pi := fun s t ↦ by
    simp_rw [hpair_eq s t]; exact Integrable.fintype_prod (fun m ↦ hφ_int s t m)
  have hpair_val : ∀ s ∈ J.powersetCard k, ∀ t ∈ J.powersetCard k,
      ∫ y : J → ℂ, A s y * starRingEnd ℂ (A t y) ∂μ_pi =
        if s = t then (((1 - ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) ^ k else 0 := fun s hs t ht ↦ by
    obtain ⟨hs_sub, hs_card⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨ht_sub, ht_card⟩ := Finset.mem_powersetCard.mp ht
    simp_rw [hpair_eq s t]; rw [integral_fintype_prod_eq_prod]
    by_cases hst : s = t
    · subst hst; simp only [↓reduceIte]
      have hm_val : ∀ m : J, ∫ x : ℂ, φ s s m x ∂μ₁ =
          if m.1 ∈ s then (((1 - ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) else 1 := fun m ↦ by
        dsimp only [φ]
        by_cases hms : m.1 ∈ s
        · simp only [hms, ↓reduceIte, hconj_inv_sq]
          rw [Complex.ofRealCLM.integral_comp_comm
            (integrable_norm_sub_sq_inv_uniformCircleMeasure_one hz),
            integral_norm_sub_sq_inv_uniformCircleMeasure_one hz]; rfl
        · simp only [hms, ↓reduceIte, map_one, mul_one, integral_const, probReal_univ, one_smul]
      simp_rw [hm_val]
      let c_inv : ℂ := (((1 - ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ)
      rw [Finset.prod_coe_sort J (fun m ↦ if m ∈ s then c_inv else 1),
        Finset.prod_ite_mem J s (fun _ ↦ c_inv), Finset.inter_eq_right.mpr hs_sub,
        Finset.prod_const, hs_card]
    · simp only [hst, ↓reduceIte]
      obtain ⟨i₀, hi₀s, hi₀t⟩ := Finset.not_subset.mp fun hsub ↦
        hst (Finset.eq_of_subset_of_card_le hsub (by rw [hs_card, ht_card]))
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨i₀, hs_sub hi₀s⟩ : J)) ?_
      rw [show φ s t ⟨i₀, hs_sub hi₀s⟩ = fun x : ℂ ↦ (z - x)⁻¹ by ext x; simp [φ, hi₀s, hi₀t]]
      exact integral_sub_inv_uniformCircleMeasure_one hz
  have hnorm_sq : ∀ y : J → ℂ, ‖∑ s ∈ J.powersetCard k, A s y‖ ^ 2 =
      Complex.reCLM (∑ s ∈ J.powersetCard k, ∑ t ∈ J.powersetCard k,
        A s y * starRingEnd ℂ (A t y)) := fun y ↦ by
    have hmul : (∑ s ∈ J.powersetCard k, A s y) * starRingEnd ℂ (∑ t ∈ J.powersetCard k, A t y) =
        ∑ s ∈ J.powersetCard k, ∑ t ∈ J.powersetCard k, A s y * starRingEnd ℂ (A t y) := by
      rw [map_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
    change ‖∑ s ∈ J.powersetCard k, A s y‖ ^ 2 =
      (∑ s ∈ J.powersetCard k, ∑ t ∈ J.powersetCard k, A s y * starRingEnd ℂ (A t y)).re
    rw [← hmul, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hsum_int : Integrable (fun y : J → ℂ ↦
      ∑ s ∈ J.powersetCard k, ∑ t ∈ J.powersetCard k, A s y * starRingEnd ℂ (A t y)) μ_pi :=
    integrable_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ hpair_int s t
  refine ⟨by change Integrable (fun y : J → ℂ ↦ ‖∑ s ∈ J.powersetCard k, A s y‖ ^ 2) μ_pi
             simp_rw [hnorm_sq]; exact Complex.reCLM.integrable_comp hsum_int, ?_⟩
  change ∫ y : J → ℂ, ‖∑ s ∈ J.powersetCard k, A s y‖ ^ 2 ∂μ_pi = _
  simp_rw [hnorm_sq]
  rw [Complex.reCLM.integral_comp_comm hsum_int,
    integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ hpair_int s t,
    show (∑ s ∈ J.powersetCard k,
        ∫ y : J → ℂ, (∑ t ∈ J.powersetCard k, A s y * starRingEnd ℂ (A t y)) ∂μ_pi) =
        ∑ _s ∈ J.powersetCard k, (((1 - ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) ^ k from
      Finset.sum_congr rfl fun s hs ↦ by
        rw [integral_finsetSum _ fun t _ ↦ hpair_int s t,
          Finset.sum_congr rfl fun t ht ↦ hpair_val s hs t ht, Finset.sum_ite_eq, ite_eq_left hs],
    Finset.sum_const, Finset.card_powersetCard, Nat.card_Ico]
  change ((Nat.choose (n - 1) k • ((((1 - ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) ^ k))).re = _
  rw [nsmul_eq_mul, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- Quantitative lower bound for `circleBallGoodAt ε n (X · ω) 0` (`main.tex`, lines 869–917):
for `ε ∈ (0, 1 / 4)`, its probability is at least `1 / 2 - C / n^ε` for all `n ≥ N₀`. -/
theorem measureReal_circleBallGoodAt_ge {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ∃ C > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℂ}, iIndepFun X P →
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
        P.map (X 0) = uniformCircleMeasure 1 →
        ∀ n ≥ N₀,
          1 / 2 - C / (n : ℝ) ^ ε ≤
            P.real {ω | circleBallGoodAt ε n (fun k ↦ X k ω) 0} := by
  let v₀ : ℝ := (1 / 8 : ℝ) * Real.log (5 / 4) ^ 2
  have hv₀_pos : 0 < v₀ := by have : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num); positivity
  obtain ⟨C₃, hC₃_pos, hC₃_ub⟩ := exists_integral_abs_log_norm_sub_rpow_le_uniformCircleMeasure
    (p := 3) (by norm_num)
  let C : ℝ := √2 / √v₀ + 24 * √2 * C₃ / (v₀ * √v₀) + 1
  refine ⟨C, by positivity, 4, by decide, fun {Ω _ P _ X} hind hident hmap n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hX_aem : ∀ j : ℕ, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  let δ : ℝ := (n : ℝ) ^ (-(1 - ε)); let r : ℝ := 1 - δ; let r_tilde : ℝ := 2 * δ
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hn_pos _
  have hδ_le : δ ≤ 1 / 2 := by
    have hpow2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 - ε) :=
      (le_rpow_of_inv_rpow_le (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
        (by rw [show (1 / 2 : ℝ)⁻¹ = (2 : ℕ) by norm_num, Real.rpow_natCast]
            exact_mod_cast hn)).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith [hε.2]))
    dsimp [δ]; rw [Real.rpow_neg hn_pos.le]
    exact (inv_anti₀ (by norm_num) hpow2).trans_eq (by norm_num)
  have hr_ge : 1 / 2 ≤ r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  let J := Finset.Ico 1 n; let Y : Ω → (J → ℂ) := fun ω j ↦ X j.1 ω
  have hY_aem : AEMeasurable Y P := aemeasurable_pi_iff.mpr fun j ↦ hX_aem j.1
  let μ_pi : Measure (J → ℂ) := Measure.pi (fun _ : J ↦ uniformCircleMeasure 1)
  have hY_map : P.map Y = μ_pi := by
    rw [(hind.precomp Subtype.val_injective).map_fun_eq_pi_map (fun j : J ↦ hX_aem j.1)]
    congr 1; funext j; exact (hident j.1).map_eq.trans hmap
  let M : ℕ → ℝ := fun k ↦
    (n : ℝ) * √(Nat.choose (n - 1) k : ℝ) * (4 / (n : ℝ) ^ (1 - ε)) ^ ((k : ℝ) / 2)
  let S : Set (ℂ × (J → ℂ)) :=
    {p | ‖∏ j : J, ((r : ℂ) * p.1 - p.2 j)‖ ≤ Real.exp (-(n : ℝ) ^ (1 / 2 - ε)) ∧
      ∀ k ∈ Finset.Icc 1 (n - 1),
        ‖(∑ s ∈ J.powersetCard k, ∏ j : J, (if j.1 ∉ s then (r : ℂ) * p.1 - p.2 j else 1)) *
          (r_tilde : ℂ) ^ k‖ ≤ M k * ‖∏ j : J, ((r : ℂ) * p.1 - p.2 j)‖}
  have hS_meas : MeasurableSet S := by
    have hp0 : Continuous fun p : ℂ × (J → ℂ) ↦ ∏ j : J, ((r : ℂ) * p.1 - p.2 j) := by fun_prop
    have hterm_c : ∀ (s : Finset ℕ) (j : J),
        Continuous fun p : ℂ × (J → ℂ) ↦ if j.1 ∉ s then (r : ℂ) * p.1 - p.2 j else 1 :=
      fun s j ↦ by
        by_cases hj : j.1 ∈ s
        · simp only [hj, not_true_eq_false, ite_false]; exact continuous_const
        · simp only [hj, not_false_eq_true, ite_true]; fun_prop
    have hpk : ∀ k : ℕ, Continuous fun p : ℂ × (J → ℂ) ↦
        (∑ s ∈ J.powersetCard k, ∏ j : J, (if j.1 ∉ s then (r : ℂ) * p.1 - p.2 j else 1)) *
          (r_tilde : ℂ) ^ k := fun k ↦ by fun_prop
    rw [show S = {p | ‖∏ j : J, ((r : ℂ) * p.1 - p.2 j)‖ ≤ Real.exp (-(n : ℝ) ^ (1 / 2 - ε))} ∩
        ⋂ k ∈ Finset.Icc 1 (n - 1), {p | ‖(∑ s ∈ J.powersetCard k,
          ∏ j : J, (if j.1 ∉ s then (r : ℂ) * p.1 - p.2 j else 1)) * (r_tilde : ℂ) ^ k‖ ≤
          M k * ‖∏ j : J, ((r : ℂ) * p.1 - p.2 j)‖} by ext p; simp [S]]
    exact (isClosed_le hp0.norm continuous_const).measurableSet.inter
      (MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc 1 (n - 1))) fun k _ ↦
        (isClosed_le (hpk k).norm (continuous_const.mul hp0.norm)).measurableSet)
  have hgood_eq : {ω | circleBallGoodAt ε n (fun k ↦ X k ω) 0} =
      {ω | X 0 ω ∈ Metric.sphere (0 : ℂ) 1 ∧ (X 0 ω, Y ω) ∈ S} := by
    ext ω; simp only [Set.mem_ofPred_eq, circleBallGoodAt, show 0 < n by omega, true_and,
      Equiv.swap_self, Equiv.refl_apply, S, Y]
    refine and_congr_right fun _ ↦ ?_
    have hev : (tailMonicFromRoots n (fun m ↦ X m ω)).eval ((r : ℂ) * X 0 ω) =
        ∏ j : J, ((r : ℂ) * X 0 ω - X j.1 ω) := by
      rw [eval_tailMonicFromRoots, ← Finset.prod_coe_sort J]
    have hhk : ∀ k : ℕ, (Polynomial.hasseDeriv k (tailMonicFromRoots n (fun m ↦ X m ω))).eval
        ((r : ℂ) * X 0 ω) = ∑ s ∈ J.powersetCard k,
          ∏ j : J, (if j.1 ∉ s then (r : ℂ) * X 0 ω - X j.1 ω else 1) :=
      fun k ↦ hasseDeriv_tailMonicFromRoots_eval_eq n k (fun m ↦ X m ω) ((r : ℂ) * X 0 ω)
    change (‖(tailMonicFromRoots n (fun m ↦ X m ω)).eval ((r : ℂ) * X 0 ω)‖ ≤
        Real.exp (-(n : ℝ) ^ (1 / 2 - ε)) ∧ ∀ k ∈ Finset.Icc 1 (n - 1),
        ‖(Polynomial.hasseDeriv k (tailMonicFromRoots n (fun m ↦ X m ω))).eval ((r : ℂ) * X 0 ω) *
          (r_tilde : ℂ) ^ k‖ ≤ M k * ‖(tailMonicFromRoots n (fun m ↦ X m ω)).eval
          ((r : ℂ) * X 0 ω)‖) ↔ _
    rw [hev]; simp_rw [hhk]
  rw [hgood_eq]
  refine le_measureReal_mem_sphere_and_prod hind hn1 (fun j _ ↦ hX_aem j) hmap hS_meas fun z hz ↦ ?_
  have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz; let w : ℂ := (r : ℂ) * z
  have hw_norm : ‖w‖ = r := by
    rw [norm_mul, hz_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by simp [hw_norm, hr_lt]
  obtain ⟨hnoatom, hint3, hC₃, hmean, hvar⟩ :=
    circle_annulus_log_moments hident hmap hC₃_ub (hw_norm ▸ hr_ge) (hw_norm ▸ hr_lt.le)
  let a : ℝ := (n : ℝ) ^ (1 / 2 - ε); let x_max : ℝ := a / (√v₀ * √((n : ℝ) - 1))
  have hx_max_nn : 0 ≤ x_max := by positivity
  have hbe := measureReal_prod_Ico_norm_sub_le_exp_neg_ge hind hident hnoatom hv₀_pos hint3 hC₃
    hvar hn2 (a := a) hx_max_nn (by
      rw [hmean, mul_zero, add_zero]; dsimp [x_max]
      have : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
      exact (div_mul_cancel₀ _ (by positivity)).symm.le)
  obtain ⟨hx_max_le, herr_le⟩ :=
    circle_be_err_le hn2 hv₀_pos hC₃_pos.le (α := ε) (by linarith [hε.2])
  have hc_cdf := half_sub_le_cdf_gaussianReal_neg hx_max_nn
  let G₀ : Set Ω := {ω | ∏ j ∈ J, ‖w - X j ω‖ ≤ Real.exp (-a)}
  have hG₀_ge : 1 / 2 - (√2 / √v₀ + 24 * √2 * C₃ / (v₀ * √v₀)) / (n : ℝ) ^ ε ≤ P.real G₀ := by
    have hsplit : (√2 / √v₀ + 24 * √2 * C₃ / (v₀ * √v₀)) / (n : ℝ) ^ ε =
        (√2 / √v₀) / (n : ℝ) ^ ε + (24 * √2 * C₃ / (v₀ * √v₀)) / (n : ℝ) ^ ε := add_div _ _ _
    dsimp [G₀, J, x_max, a] at hbe hc_cdf ⊢; linarith
  let H : ℕ → (J → ℂ) → ℂ := fun k y ↦
    ∑ s ∈ J.powersetCard k, ∏ j : J, (if j.1 ∈ s then (w - y j)⁻¹ else 1)
  let B : ℕ → Set (J → ℂ) := fun k ↦ {y | M k ^ 2 ≤ ‖H k y‖ ^ 2 * (r_tilde ^ 2) ^ k}
  have hB_le : ∀ k ∈ Finset.Icc 1 (n - 1), P.real (Y ⁻¹' B k) ≤ 1 / (n : ℝ) ^ 2 := fun k hk ↦ by
    have hH_meas : Measurable (H k) := by
      refine Finset.measurable_sum _ fun s _ ↦ Finset.measurable_prod _ fun j _ ↦ ?_
      by_cases hj : j.1 ∈ s
      · simp only [hj, ite_true]; fun_prop
      · simp only [hj, ite_false]; exact measurable_const
    have hBk_meas : MeasurableSet (B k) :=
      measurableSet_le measurable_const ((hH_meas.norm.pow_const 2).mul_const _)
    rw [show P.real (Y ⁻¹' B k) = μ_pi.real (B k) by
      rw [Measure.real, ← Measure.map_apply_of_aemeasurable hY_aem hBk_meas, hY_map, Measure.real]]
    obtain ⟨hint_sq, hval_sq⟩ := integral_norm_sum_powersetCard_sub_inv_sq_pi hw_ball n k
    have hMk_sq : M k ^ 2 =
        (n : ℝ) ^ 2 * (Nat.choose (n - 1) k : ℝ) * (4 / (n : ℝ) ^ (1 - ε)) ^ k := by
      dsimp [M]; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (by positivity),
        show (k : ℝ) / 2 * (2 : ℕ) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hMk_pos : 0 < M k ^ 2 := by
      rw [hMk_sq]; have := Nat.choose_pos (Finset.mem_Icc.mp hk).2; positivity
    have h1mr2 : δ ≤ 1 - r ^ 2 := by
      have : 1 - r ^ 2 = δ * (2 - δ) := by dsimp [r]; ring
      rw [this]; nlinarith
    have hr2_pos : 0 < 1 - r ^ 2 := lt_of_lt_of_le hδ_pos h1mr2
    have hratio : (1 - r ^ 2)⁻¹ * r_tilde ^ 2 ≤ 4 / (n : ℝ) ^ (1 - ε) := by
      calc (1 - r ^ 2)⁻¹ * r_tilde ^ 2 ≤ δ⁻¹ * (2 * δ) ^ 2 :=
            mul_le_mul_of_nonneg_right (inv_anti₀ hδ_pos h1mr2) (by positivity)
        _ = 4 * δ := by field_simp [hδ_pos.ne']; ring
        _ = 4 / (n : ℝ) ^ (1 - ε) := by dsimp [δ]; rw [Real.rpow_neg hn_pos.le]; ring
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun y ↦ by positivity)
      (hint_sq.mul_const ((r_tilde ^ 2) ^ k)) (M k ^ 2)
    rw [integral_mul_const, hval_sq, hw_norm] at hmarkov
    have hint_ub : (Nat.choose (n - 1) k : ℝ) * ((1 - r ^ 2)⁻¹) ^ k * (r_tilde ^ 2) ^ k ≤
        M k ^ 2 * (1 / (n : ℝ) ^ 2) := by
      rw [hMk_sq, mul_assoc ((Nat.choose (n - 1) k : ℝ)), ← mul_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio k)
        (Nat.cast_nonneg _)).trans_eq (by field_simp [hn_pos.ne'])
    exact le_of_mul_le_mul_left (hmarkov.trans hint_ub) hMk_pos
  let E_sph : Set Ω := {ω | ∀ j : J, X j.1 ω ∈ Metric.sphere (0 : ℂ) 1}
  have hEsph_null : P.real E_sphᶜ = 0 := by
    have hsub : E_sphᶜ ⊆ ⋃ j : J, {ω | X j.1 ω ∉ Metric.sphere (0 : ℂ) 1} := fun ω hω ↦ by
      simp only [E_sph, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
      obtain ⟨j, hj⟩ := hω; exact Set.mem_iUnion.mpr ⟨j, hj⟩
    have hnull : P (⋃ j : J, {ω | X j.1 ω ∉ Metric.sphere (0 : ℂ) 1}) = 0 :=
      measure_iUnion_null fun j ↦
        ae_iff.mp (ae_norm_eq_one_of_map_uniformCircleMeasure hident hmap j.1)
    refine le_antisymm ((measureReal_mono hsub).trans ?_) measureReal_nonneg
    rw [Measure.real, hnull, ENNReal.toReal_zero]
  have hcov : G₀ ⊆ {ω | (z, Y ω) ∈ S} ∪ E_sphᶜ ∪ ⋃ k ∈ Finset.Icc 1 (n - 1), Y ⁻¹' B k :=
    fun ω hω ↦ by
      by_cases hsp : ω ∈ E_sph
      · by_cases hbad : ω ∈ ⋃ k ∈ Finset.Icc 1 (n - 1), Y ⁻¹' B k
        · exact Or.inr hbad
        · refine Or.inl (Or.inl ⟨by rwa [norm_prod, Finset.prod_coe_sort J (fun j ↦ ‖w - X j ω‖)],
              fun k hk ↦ ?_⟩)
          have hnotB : Y ω ∉ B k := fun h ↦ hbad (Set.mem_biUnion hk h)
          simp only [B, Set.mem_ofPred_eq, not_le] at hnotB
          have hne : ∀ j ∈ J, w ≠ X j ω := fun j hj heq ↦ by
            linarith [mem_sphere_zero_iff_norm.mp (hsp ⟨j, hj⟩), congrArg norm heq]
          have hQ_pos : 0 < ‖(tailMonicFromRoots n (fun m ↦ X m ω)).eval w‖ := by
            rw [eval_tailMonicFromRoots]
            exact norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun j hj ↦
              sub_ne_zero.mpr (hne j hj))
          have hdiv_eq : (Polynomial.hasseDeriv k (tailMonicFromRoots n (fun m ↦ X m ω))).eval w /
              (tailMonicFromRoots n (fun m ↦ X m ω)).eval w = H k (Y ω) := by
            rw [hasseDeriv_tailMonicFromRoots_eval_div hne]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            calc ∏ j ∈ s, (w - X j ω)⁻¹ = ∏ j ∈ J ∩ s, (w - X j ω)⁻¹ := by
                  rw [Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hs).1]
              _ = ∏ j ∈ J, (if j ∈ s then (w - X j ω)⁻¹ else 1) :=
                  (Finset.prod_ite_mem J s (fun j ↦ (w - X j ω)⁻¹)).symm
              _ = ∏ j : J, (if j.1 ∈ s then (w - Y ω j)⁻¹ else 1) :=
                  (Finset.prod_coe_sort J (fun j ↦ if j ∈ s then (w - X j ω)⁻¹ else 1)).symm
          have hHk_le : ‖H k (Y ω)‖ * r_tilde ^ k ≤ M k := by
            rw [← Real.sqrt_sq (by dsimp [r_tilde]; positivity : 0 ≤ ‖H k (Y ω)‖ * r_tilde ^ k),
              ← Real.sqrt_sq (by dsimp [M]; positivity : 0 ≤ M k)]
            refine Real.sqrt_le_sqrt ?_
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; exact hnotB.le
          rw [(hasseDeriv_tailMonicFromRoots_eval_eq n k (fun m ↦ X m ω) w).symm,
            show (∏ j : J, (w - Y ω j)) = (tailMonicFromRoots n (fun m ↦ X m ω)).eval w by
              rw [eval_tailMonicFromRoots, ← Finset.prod_coe_sort J],
            norm_mul, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (by dsimp [r_tilde]; positivity),
            ← div_le_iff₀ hQ_pos, mul_div_right_comm, ← norm_div, hdiv_eq]
          exact hHk_le
      · exact Or.inl (Or.inr hsp)
  have hunion : P.real G₀ ≤ P.real {ω | (z, Y ω) ∈ S} + P.real E_sphᶜ +
      ∑ k ∈ Finset.Icc 1 (n - 1), P.real (Y ⁻¹' B k) :=
    (measureReal_mono hcov).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) (measureReal_biUnion_finset_le _ _)))
  have hsum_B : ∑ k ∈ Finset.Icc 1 (n - 1), P.real (Y ⁻¹' B k) ≤ 1 / (n : ℝ) ^ ε := by
    calc ∑ k ∈ Finset.Icc 1 (n - 1), P.real (Y ⁻¹' B k)
        ≤ ∑ _k ∈ Finset.Icc 1 (n - 1), 1 / (n : ℝ) ^ 2 := Finset.sum_le_sum hB_le
      _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) := by
          simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (by positivity)
      _ = 1 / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; field_simp [hn_pos.ne']
      _ ≤ 1 / (n : ℝ) ^ ε := div_le_div_of_nonneg_left zero_le_one (by positivity)
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith [hε.1, hε.2]))
  have hc_split : C / (n : ℝ) ^ ε =
      (√2 / √v₀ + 24 * √2 * C₃ / (v₀ * √v₀)) / (n : ℝ) ^ ε + 1 / (n : ℝ) ^ ε := by
    dsimp [C]; exact add_div _ _ _
  linarith

/-- Lemma 4.1 (`\label{Lemma ball in lemnicsate}`, `main.tex` lines 837–842): for every
`ε ∈ (0, 1 / 4)`, there exists `C > 0` such that for all `n ≥ 1` and i.i.d. uniform roots `X` on
`S^1`, `1 / 2 - C / n^ε ≤ P(ball (r X₀) \tilde{r} ⊆ Λ_n)`. -/
theorem measureReal_ball_subset_lemniscate_ge {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℂ}, iIndepFun X P → (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
        P.map (X 0) = uniformCircleMeasure 1 → ∀ n : ℕ, 1 ≤ n →
          let r : ℝ := 1 - (n : ℝ) ^ (-(1 - ε)); let r_tilde : ℝ := 2 * (n : ℝ) ^ (-(1 - ε))
          1 / 2 - C / (n : ℝ) ^ ε ≤
            P.real {ω | Metric.ball ((r : ℂ) * X 0 ω) r_tilde ⊆
              (randomRootPoly X n ω).lemniscate 1} := by
  obtain ⟨C₁, hC₁_pos, N₁, _, hgood_ge⟩ := measureReal_circleBallGoodAt_ge hε
  obtain ⟨N₂, _, himp⟩ := circleBallGoodAt_imp_ball_subset hε
  let N₀ : ℕ := max N₁ N₂; let C : ℝ := max C₁ ((N₀ : ℝ) ^ ε)
  refine ⟨C, lt_of_lt_of_le hC₁_pos (le_max_left _ _),
    fun {Ω _ P _ X} hind hident hmap n hn1 ↦ ?_⟩
  dsimp only; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  by_cases hn : N₀ ≤ n
  · have hsub : {ω | circleBallGoodAt ε n (fun k ↦ X k ω) 0} ⊆
        {ω | Metric.ball (((1 - (n : ℝ) ^ (-(1 - ε)) : ℝ) : ℂ) * X 0 ω)
          (2 * (n : ℝ) ^ (-(1 - ε))) ⊆ (randomRootPoly X n ω).lemniscate 1} := fun ω hω ↦ by
      change Metric.ball _ _ ⊆ (randomRootPoly X n ω).lemniscate 1; rw [randomRootPoly_def]
      exact himp (le_trans (le_max_right _ _) hn) (Set.mem_ofPred_eq.mp hω)
    exact (sub_le_sub_left (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)) _).trans
      ((hgood_ge hind hident hmap n (le_trans (le_max_left _ _) hn)).trans (measureReal_mono hsub))
  · have h1 : 1 ≤ C / (n : ℝ) ^ ε := (one_le_div (by positivity)).mpr
      ((Real.rpow_le_rpow hn_pos.le (by exact_mod_cast le_of_lt (not_le.mp hn)) hε.1.le).trans
        (le_max_right _ _))
    linarith [measureReal_nonneg (μ := P)
      (s := {ω | Metric.ball (((1 - (n : ℝ) ^ (-(1 - ε)) : ℝ) : ℂ) * X 0 ω)
        (2 * (n : ℝ) ^ (-(1 - ε))) ⊆ (randomRootPoly X n ω).lemniscate 1})]

/-! ### 5. Erratum counterexample for the unscaled `k = n - 1` event (`main.tex` line 871) -/

/-- Erratum counterexample for `main.tex` line 871: on
`(ℕ → ℂ, infinitePi (uniformCircleMeasure 1))`, for every `ε ∈ (0, 1 / 4)` and all `n ≥ N₀`, the
intersection of `G₁` with the unscaled `k = n - 1` derivative event `G_top` is disjoint from
`(S^1)^n` and has probability `0`. -/
theorem exists_unscaled_lemma_ball_erratum_counterexample
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    let P : Measure (ℕ → ℂ) := Measure.infinitePi (fun _ : ℕ ↦ uniformCircleMeasure 1)
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n ≥ N₀,
      let r : ℝ := 1 - (n : ℝ) ^ (-(1 - ε)); let r_tilde : ℝ := 2 * (n : ℝ) ^ (-(1 - ε))
      let G₁ : Set (ℕ → ℂ) :=
        {ω | ‖(tailMonicFromRoots n ω).eval ((r : ℂ) * ω 0)‖ ≤ Real.exp (-(n : ℝ) ^ (1 / 2 - ε))}
      let G_top : Set (ℕ → ℂ) :=
        {ω | ‖(Polynomial.derivative^[n - 1] (tailMonicFromRoots n ω)).eval ((r : ℂ) * ω 0) *
            (r_tilde : ℂ) ^ (n - 1) / (tailMonicFromRoots n ω).eval ((r : ℂ) * ω 0)‖ ≤
          (n : ℝ) * √(Nat.factorial (n - 1) : ℝ) *
            (4 / (n : ℝ) ^ (1 - ε)) ^ (((n - 1 : ℕ) : ℝ) / 2)}
      G₁ ∩ G_top ∩ {ω | ∀ j < n, ω j ∈ Metric.sphere (0 : ℂ) 1} = ∅ ∧ P.real (G₁ ∩ G_top) = 0 := by
  intro P
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((8 : ℝ) ^ ((ε / 2)⁻¹) + 1)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (6 / ε + 2)
  refine ⟨max (max N₁ N₂) 2, le_max_right _ _, fun n hn ↦ ?_⟩
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnN₂ : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  intro r r_tilde G₁ G_top
  have hr_nn : 0 ≤ r := sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith [hε.2]))
  have hr_tilde_nn : 0 ≤ r_tilde := by dsimp [r_tilde]; positivity
  let m : ℕ := n - 1
  have hm_eq : (m : ℝ) = (n : ℝ) - 1 := by
    dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hempty : G₁ ∩ G_top ∩ {ω : ℕ → ℂ | ∀ j < n, ω j ∈ Metric.sphere (0 : ℂ) 1} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨⟨hG₁, hG_top⟩, hsph⟩ ↦ ?_
    let w : ℂ := (r : ℂ) * ω 0
    have hQ_pos : 0 < ‖(tailMonicFromRoots n ω).eval w‖ := by
      rw [eval_tailMonicFromRoots, norm_prod]
      refine Finset.prod_pos fun j hj ↦ norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
      have hw_r : ‖w‖ = r := by
        rw [norm_mul, mem_sphere_zero_iff_norm.mp (hsph 0 (by omega)), mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr_nn]
      linarith [mem_sphere_zero_iff_norm.mp (hsph j (Finset.mem_Ico.mp hj).2), congrArg norm heq,
        sub_lt_self (1 : ℝ) (Real.rpow_pos_of_pos hn_pos (-(1 - ε)))]
    have hQ_le_one : ‖(tailMonicFromRoots n ω).eval w‖ ≤ 1 :=
      hG₁.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hn_pos.le _)))
    have htop_lhs : (Nat.factorial m : ℝ) * r_tilde ^ m ≤
        ‖(Polynomial.derivative^[m] (tailMonicFromRoots n ω)).eval w *
          (r_tilde : ℂ) ^ m / (tailMonicFromRoots n ω).eval w‖ := by
      dsimp [m]; rw [iteratedDeriv_tailMonicFromRoots_eval_top, norm_div, norm_mul,
        Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_tilde_nn]
      exact (le_div_iff₀ hQ_pos).mpr (mul_le_of_le_one_right (by positivity) hQ_le_one)
    have hsq := pow_le_pow_left₀ (by positivity) (htop_lhs.trans hG_top) 2
    have hfac_le : (Nat.factorial m : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ ((1 - ε) * (m : ℝ)) := by
      have hrhs_sq : ((n : ℝ) * √(Nat.factorial m : ℝ) *
          (4 / (n : ℝ) ^ (1 - ε)) ^ ((m : ℝ) / 2)) ^ 2 =
          (n : ℝ) ^ 2 * (Nat.factorial m : ℝ) * (4 / (n : ℝ) ^ (1 - ε)) ^ m := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Real.rpow_natCast (_ ^ _) 2,
          ← Real.rpow_mul (by positivity), show (m : ℝ) / 2 * (2 : ℕ) = (m : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      have hr2 : r_tilde ^ 2 = (4 / (n : ℝ) ^ (1 - ε)) * ((n : ℝ) ^ (1 - ε))⁻¹ := by
        dsimp [r_tilde]; rw [Real.rpow_neg hn_pos.le]; ring
      have h1 : ((Nat.factorial m : ℝ) * (((n : ℝ) ^ (1 - ε))⁻¹) ^ m) *
          ((Nat.factorial m : ℝ) * (4 / (n : ℝ) ^ (1 - ε)) ^ m) ≤
          (n : ℝ) ^ 2 * ((Nat.factorial m : ℝ) * (4 / (n : ℝ) ^ (1 - ε)) ^ m) := by
        calc ((Nat.factorial m : ℝ) * (((n : ℝ) ^ (1 - ε))⁻¹) ^ m) *
              ((Nat.factorial m : ℝ) * (4 / (n : ℝ) ^ (1 - ε)) ^ m)
            = ((Nat.factorial m : ℝ) * r_tilde ^ m) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, hr2, mul_pow]; ring
          _ ≤ (n : ℝ) ^ 2 * ((Nat.factorial m : ℝ) * (4 / (n : ℝ) ^ (1 - ε)) ^ m) := by
              simpa only [mul_assoc] using hsq.trans_eq hrhs_sq
      have h2 := le_of_mul_le_mul_right h1
        (by positivity : 0 < (Nat.factorial m : ℝ) * (4 / (n : ℝ) ^ (1 - ε)) ^ m)
      rwa [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← Real.rpow_natCast _ m,
        ← Real.rpow_mul hn_pos.le] at h2
    have hstirling : ((n : ℝ) / 8) ^ m ≤ (Nat.factorial m : ℝ) := by
      have hexp1_le4 : Real.exp 1 ≤ 4 := by
        have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          rw [show (1 / 2 : ℝ) = -(-1 / 2 : ℝ) by ring, Real.exp_neg]
          exact (inv_anti₀ (by positivity : (0 : ℝ) < 1 / 2)
            (by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)])).trans_eq (by norm_num)
        rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hsum := (Finset.single_le_sum (f := fun i : ℕ ↦ (m : ℝ) ^ i / (Nat.factorial i : ℝ))
        (fun i _ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg _) i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
        (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1))
      rw [div_le_iff₀ (by positivity), mul_comm] at hsum
      have hexp_m : Real.exp (m : ℝ) ≤ (4 : ℝ) ^ m := by
        rw [show (m : ℝ) = (m : ℝ) * 1 by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hexp1_le4 m
      have hm8 : ((n : ℝ) / 8) ^ m * (4 : ℝ) ^ m ≤ (m : ℝ) ^ m := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity)
          (by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]) m
      exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hexp_m (by positivity)).trans
        (hm8.trans hsum)) (Real.exp_pos _)
    have h8_le : (8 : ℝ) ≤ (n : ℝ) ^ (ε / 2) :=
      le_rpow_of_inv_rpow_le (by norm_num) (by positivity [hε.1])
        ((le_add_of_nonneg_right zero_le_one).trans (hN₁.trans (by exact_mod_cast hnN₁)))
    have hpow_low : (n : ℝ) ^ ((1 - ε / 2) * (m : ℝ)) ≤ (Nat.factorial m : ℝ) := by
      calc (n : ℝ) ^ ((1 - ε / 2) * (m : ℝ))
          = ((n : ℝ) ^ (1 - ε / 2)) ^ m := by rw [Real.rpow_mul hn_pos.le, Real.rpow_natCast]
        _ ≤ ((n : ℝ) / 8) ^ m := pow_le_pow_left₀ (by positivity)
            (by rw [Real.rpow_sub hn_pos, Real.rpow_one]
                exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) h8_le) m
        _ ≤ (Nat.factorial m : ℝ) := hstirling
    have hexp_gt : (1 - ε) * (m : ℝ) + 2 < (1 - ε / 2) * (m : ℝ) := by
      have hn_6 : 6 / ε + 2 ≤ (n : ℝ) := hN₂.trans (by exact_mod_cast hnN₂)
      have hmul := mul_le_mul_of_nonneg_right (show 6 / ε + 1 ≤ (m : ℝ) by linarith)
        (by positivity [hε.1] : 0 ≤ ε / 2)
      have hsimp : (6 / ε + 1) * (ε / 2) = 3 + ε / 2 := by field_simp [hε.1.ne']; ring
      linarith [hε.1]
    have hpow_gt : (n : ℝ) ^ 2 * (n : ℝ) ^ ((1 - ε) * (m : ℝ)) <
        (n : ℝ) ^ ((1 - ε / 2) * (m : ℝ)) := by
      rw [← Real.rpow_two (n : ℝ), ← Real.rpow_add hn_pos, add_comm (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hn2) hexp_gt
    linarith
  refine ⟨hempty, ?_⟩
  have hsub : G₁ ∩ G_top ⊆ ⋃ j ∈ Finset.range n, {ω : ℕ → ℂ | ω j ∉ Metric.sphere (0 : ℂ) 1} :=
    fun ω hω ↦ by
      by_contra hnot
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, not_exists, not_not] at hnot
      exact Set.eq_empty_iff_forall_notMem.mp hempty ω ⟨hω, hnot⟩
  have hnull : P (G₁ ∩ G_top) = 0 :=
    measure_mono_null hsub ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun j _ ↦ by
      change P ((fun ω : ℕ → ℂ ↦ ω j) ⁻¹' (Metric.sphere (0 : ℂ) 1)ᶜ) = 0
      rw [← Measure.map_apply (measurable_pi_apply j) Metric.isClosed_sphere.measurableSet.compl,
        Measure.infinitePi_map_eval]
      exact ae_iff.mp (ae_mem_sphere_uniformCircleMeasure zero_le_one))
  rw [Measure.real, hnull, ENNReal.toReal_zero]

/-- **Source erratum counterexample (`main.tex`, lines 769–770)**: for every `n ≥ 3`, the
`k = 2` upper bound `k (n - 1) ... (n - k + 1) n^{3(k - 1)} / (n^{6(k - 1)} k!)` evaluates to
`(n - 1) / n^3`, which strictly exceeds the claimed bound `1 / (2 n^2)`. -/
theorem circle_lower_k2_ratio_erratum_counterexample {n : ℕ} (hn : 3 ≤ n) :
    (1 : ℝ) / (2 * (n : ℝ) ^ 2) <
      (2 : ℝ) * ((n : ℝ) - 1) * (n : ℝ) ^ 3 / ((n : ℝ) ^ 6 * (Nat.factorial 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdiff :
      (2 : ℝ) * ((n : ℝ) - 1) * (n : ℝ) ^ 3 / ((n : ℝ) ^ 6 * (Nat.factorial 2 : ℝ)) -
          1 / (2 * (n : ℝ) ^ 2) =
        ((n : ℝ) - 2) / (2 * (n : ℝ) ^ 3) := by
    norm_num [Nat.factorial]; field_simp [hn_pos.ne']; ring
  have hpos : 0 < ((n : ℝ) - 2) / (2 * (n : ℝ) ^ 3) :=
    div_pos (sub_pos.mpr (by exact_mod_cast (by omega : 2 < n) : (2 : ℝ) < (n : ℝ))) (by positivity)
  linarith

end

end Papers.arxiv_2306_10795
