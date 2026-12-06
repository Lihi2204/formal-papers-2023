module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Faulhuber, Stefan Steinerberger,
   "Maximal Polarization for Periodic Configurations on the Real Line", arXiv:2305.01532,
   https://arxiv.org/abs/2305.01532v2, DOI: https://doi.org/10.1093/imrn/rnae003. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01532.CohnKumarPolarization
public import Papers.arxiv_2305_01532.PartOneFourier

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2305_01532.PartTwoMain

/-!
# Heat Equation Sampling on `UnitAddCircle` (`arXiv:2305.01532`, Section 2.4)

This module formalizes Section 2.4 (heat equation sampling and the referee remark on
$\mathbb{S}^1 \simeq \mathbb{R}/\mathbb{Z}$) of Faulhuber and Steinerberger (*Maximal
polarization for periodic configurations on the real line*, IMRN 2024, `arXiv:2305.01532`):

1. **Conservation and quadrature error**: Total-heat conservation (`integral_heatSemigroup_eq`)
   and quadrature error representation (`avg_heatSemigroup_sub_integral_eq`).
2. **`$L^1$–$L^\infty$` duality and extremal reduction**: Worst-case sampling error
   `worstCaseHeatSamplingError`, `$L^1$–$L^\infty$` duality
   (`worstCaseHeatSamplingError_eq_linfty`, `worstCaseHeatSamplingError_eq_max`), and the direct
   extremal argument from simultaneous maximum minimization and minimum maximization
   (`worstCaseHeatSamplingError_minimized_of_max_and_min`).
3. **Theta doubling and all-`$n$` optimality**: The theta doubling identity
   (`maxCircleThetaSum_add_minCircleThetaSum_equispaced`,
   `two_mul_lt_maxCircleThetaSum_equispaced_two_mul`) and optimality of equispaced sampling for
   all `$n \ge 1$` (Eq. (2.5), `polarization_final_arxiv.tex:221`), eventually in `$n$`, and
   unconditionally for `$n = 1$` and `$n = 2$`.

All theorems in this module — total-heat conservation, `$L^1$–$L^\infty$` duality, the direct
extremal reduction, the theta doubling identity, `$n = 1, 2$` heat-sampling optimality, and
general-`$n$` / eventual heat-sampling optimality (`worstCaseHeatSamplingError_minimized_all_n`,
`worstCaseHeatSamplingError_minimized_eventually`) — are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_01532.integral_heatSemigroup_eq`,
  `Papers.arxiv_2305_01532.avg_heatSemigroup_sub_integral_eq`,
  `Papers.arxiv_2305_01532.worstCaseHeatSamplingError`,
  `Papers.arxiv_2305_01532.worstCaseHeatSamplingError_eq_linfty`,
  `Papers.arxiv_2305_01532.worstCaseHeatSamplingError_eq_max`,
  `Papers.arxiv_2305_01532.worstCaseHeatSamplingError_minimized_of_max_and_min`.
* `Papers.arxiv_2305_01532.maxCircleThetaSum_add_minCircleThetaSum_equispaced`,
  `Papers.arxiv_2305_01532.two_mul_lt_maxCircleThetaSum_equispaced_two_mul`,
  `Papers.arxiv_2305_01532.worstCaseHeatSamplingError_minimized_all_n`,
  `Papers.arxiv_2305_01532.worstCaseHeatSamplingError_minimized_eventually`,
  `Papers.arxiv_2305_01532.worstCaseHeatSamplingError_minimized_fin_one`,
  `Papers.arxiv_2305_01532.worstCaseHeatSamplingError_minimized_fin_two`.

## Source correspondence

* `polarization_final_arxiv.tex`:
  * Section 2.4 (`polarization_final_arxiv.tex:192-218`, Corollary 2.4.1):
    `integral_heatSemigroup_eq`, `avg_heatSemigroup_sub_integral_eq`,
    `worstCaseHeatSamplingError`, `worstCaseHeatSamplingError_eq_linfty`,
    `worstCaseHeatSamplingError_eq_max`,
    `worstCaseHeatSamplingError_minimized_of_max_and_min`,
    `worstCaseHeatSamplingError_minimized_eventually`.
  * Section 2.4 (`polarization_final_arxiv.tex:219-240`, Referee Remark, Eq. (2.5)):
    `maxCircleThetaSum_add_minCircleThetaSum_equispaced`,
    `two_mul_lt_maxCircleThetaSum_equispaced_two_mul`,
    `worstCaseHeatSamplingError_minimized_all_n`, `worstCaseHeatSamplingError_minimized_fin_one`,
    `worstCaseHeatSamplingError_minimized_fin_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2305_01532

private lemma volume_unitAddCircle_eq_haar :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private lemma minCircleThetaSum_eq_of_isEquispaced (α : ℝ) {n : ℕ}
    {x : Fin n → UnitAddCircle} (hx : AddCircle.IsEquispaced x) :
    minCircleThetaSum α x = minCircleThetaSum α (fun j ↦ (realGrid n j : UnitAddCircle)) := by
  obtain ⟨σ, z, hσ⟩ := (AddCircle.isEquispaced_def x).mp hx
  have hfun : x ∘ σ = fun j : Fin n ↦ (realGrid n j : UnitAddCircle) + z := by
    ext j; simp [hσ j, realGrid_def]
  rw [← minCircleThetaSum_comp_equiv α x σ, hfun, minCircleThetaSum_add_const]

private lemma maxCircleThetaSum_eq_of_isEquispaced (α : ℝ) {n : ℕ}
    {x : Fin n → UnitAddCircle} (hx : AddCircle.IsEquispaced x) :
    maxCircleThetaSum α x = maxCircleThetaSum α (fun j ↦ (realGrid n j : UnitAddCircle)) := by
  obtain ⟨σ, z, hσ⟩ := (AddCircle.isEquispaced_def x).mp hx
  have hfun : x ∘ σ = fun j : Fin n ↦ (realGrid n j : UnitAddCircle) + z := by
    ext j; simp [hσ j, realGrid_def]
  rw [← maxCircleThetaSum_comp_equiv α x σ, hfun, maxCircleThetaSum_add_const]

private lemma integrable_and_integral_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → UnitAddCircle → ℝ) (hF : ∀ i ∈ s, Integrable (F i)) :
    Integrable (fun y ↦ ∑ i ∈ s, F i y) ∧
      (∑ i ∈ s, ∫ y : UnitAddCircle, F i y) = ∫ y : UnitAddCircle, ∑ i ∈ s, F i y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have ha_int : Integrable (F a) := hF a (Finset.mem_insert_self a s)
    have hfun : (fun y ↦ ∑ i ∈ insert a s, F i y) = F a + fun y ↦ ∑ i ∈ s, F i y := by
      ext y; exact Finset.sum_insert ha
    have hfun' : (fun y ↦ ∑ i ∈ insert a s, F i y) = fun y ↦ F a y + ∑ i ∈ s, F i y := by
      ext y; exact Finset.sum_insert ha
    exact ⟨hfun ▸ ha_int.add hs_int, by
      rw [Finset.sum_insert ha, hs_eq, hfun', integral_add ha_int hs_int]⟩

/-- Conservation of total heat on `UnitAddCircle`: for `t > 0` and integrable `f`, the integral
of `AddCircle.heatSemigroup t f` equals the integral of `f`. -/
theorem integral_heatSemigroup_eq {t : ℝ} (ht : 0 < t) {f : UnitAddCircle → ℝ}
    (hf : Integrable f) :
    ∫ x : UnitAddCircle, AddCircle.heatSemigroup t f x = ∫ x : UnitAddCircle, f x := by
  have hfun : AddCircle.heatSemigroup t f = fun x : UnitAddCircle ↦
      ∫ y : UnitAddCircle, AddCircle.periodicTheta t (x - y) * f y := by
    ext x; rw [AddCircle.heatSemigroup_def, ← volume_unitAddCircle_eq_haar]
  rw [hfun]
  have hcont : Continuous (fun p : UnitAddCircle × UnitAddCircle ↦
      AddCircle.periodicTheta t (p.1 - p.2)) :=
    (AddCircle.continuous_periodicTheta ht).comp (continuous_fst.sub continuous_snd)
  have hf_snd : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦ f p.2)
      ((volume : Measure UnitAddCircle).prod volume) :=
    hf.comp_snd (volume : Measure UnitAddCircle)
  have hint : Integrable (Function.uncurry fun x y : UnitAddCircle ↦
      AddCircle.periodicTheta t (x - y) * f y)
      ((volume : Measure UnitAddCircle).prod volume) := by
    have hprod_eq : (volume : Measure (UnitAddCircle × UnitAddCircle)) =
        (volume : Measure UnitAddCircle).prod volume := Measure.volume_eq_prod _ _
    refine (hf_snd.norm.const_mul (AddCircle.periodicTheta t 0)).mono' ?_ ?_
    · rw [← hprod_eq]
      exact hcont.aestronglyMeasurable.mul (by rw [hprod_eq]; exact hf_snd.aestronglyMeasurable)
    · refine Filter.Eventually.of_forall fun p ↦ ?_
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (AddCircle.periodicTheta_nonneg ht _),
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (AddCircle.periodicTheta_le_zero ht _) (abs_nonneg _)
  rw [integral_integral_swap hint]
  have hinner (y : UnitAddCircle) :
      (∫ x : UnitAddCircle, AddCircle.periodicTheta t (x - y) * f y) = f y := by
    rw [integral_mul_const, integral_sub_right_eq_self (AddCircle.periodicTheta t),
      volume_unitAddCircle_eq_haar, AddCircle.integral_periodicTheta ht, one_mul]
  simp_rw [hinner]

/-- Quadrature error identity for heat-semigroup sampling on `UnitAddCircle` against the centered
periodic theta sum `(n : ℝ)⁻¹ * circleThetaSum t x - 1`. -/
theorem avg_heatSemigroup_sub_integral_eq {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n)
    (x : Fin n → UnitAddCircle) {f : UnitAddCircle → ℝ} (hf : Integrable f) :
    (n : ℝ)⁻¹ * (∑ k : Fin n, AddCircle.heatSemigroup t f (x k)) - ∫ y : UnitAddCircle, f y =
      ∫ y : UnitAddCircle, f y * ((n : ℝ)⁻¹ * circleThetaSum t x y - 1) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hterm (k : Fin n) : AddCircle.heatSemigroup t f (x k) =
      ∫ y : UnitAddCircle, f y * AddCircle.periodicTheta t (y - x k) := by
    rw [AddCircle.heatSemigroup_def, ← volume_unitAddCircle_eq_haar]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [show x k - y = -(y - x k) by abel, AddCircle.periodicTheta_neg, mul_comm]
  have hint (k : Fin n) :
      Integrable (fun y : UnitAddCircle ↦ f y * AddCircle.periodicTheta t (y - x k)) := by
    have hc : Continuous (fun y : UnitAddCircle ↦ AddCircle.periodicTheta t (y - x k)) :=
      (AddCircle.continuous_periodicTheta ht).comp (continuous_id.sub continuous_const)
    refine (hf.norm.mul_const (AddCircle.periodicTheta t 0)).mono'
      (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (AddCircle.periodicTheta_nonneg ht _),
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (AddCircle.periodicTheta_le_zero ht _) (abs_nonneg _)
  obtain ⟨hint_sum, hsum_int⟩ :=
    integrable_and_integral_finset_sum Finset.univ _ fun k _ ↦ hint k
  simp_rw [hterm]
  rw [hsum_int, ← integral_const_mul, ← integral_sub (hint_sum.const_mul _) hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [← Finset.mul_sum, ← circleThetaSum_def]
  have h1 : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hn_ne
  calc
    (n : ℝ)⁻¹ * (f y * circleThetaSum t x y) - f y
      = f y * ((n : ℝ)⁻¹ * circleThetaSum t x y - (n : ℝ)⁻¹ * (n : ℝ)) := by rw [h1]; ring
    _ = f y * ((n : ℝ)⁻¹ * circleThetaSum t x y - 1) := by rw [h1]

/-- Worst-case `$L^1$`-normalized heat-semigroup sampling error on `UnitAddCircle`. -/
def worstCaseHeatSamplingError (t : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle) : ℝ :=
  sSup {r : ℝ | ∃ f : UnitAddCircle → ℝ, Integrable f ∧ (∫ y : UnitAddCircle, |f y|) ≠ 0 ∧
    r = |(n : ℝ)⁻¹ * (∑ k : Fin n, AddCircle.heatSemigroup t f (x k)) -
      ∫ y : UnitAddCircle, f y| / ∫ y : UnitAddCircle, |f y|}

/-- Definitional unfolding of `worstCaseHeatSamplingError`. -/
theorem worstCaseHeatSamplingError_def (t : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle) :
    worstCaseHeatSamplingError t x =
      sSup {r : ℝ | ∃ f : UnitAddCircle → ℝ, Integrable f ∧ (∫ y : UnitAddCircle, |f y|) ≠ 0 ∧
        r = |(n : ℝ)⁻¹ * (∑ k : Fin n, AddCircle.heatSemigroup t f (x k)) -
          ∫ y : UnitAddCircle, f y| / ∫ y : UnitAddCircle, |f y|} := by rfl

/-- `$L^1$–$L^\infty$` duality for heat equation sampling: for `0 < t` and `0 < n`, the
worst-case sampling error equals `sup_{y ∈ 𝕋} |(n : ℝ)⁻¹ * circleThetaSum t x y - 1|`. -/
theorem worstCaseHeatSamplingError_eq_linfty {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n)
    (x : Fin n → UnitAddCircle) :
    worstCaseHeatSamplingError t x =
      sSup (Set.range fun y : UnitAddCircle ↦ |(n : ℝ)⁻¹ * circleThetaSum t x y - 1|) := by
  let K : UnitAddCircle → ℝ := fun y ↦ (n : ℝ)⁻¹ * circleThetaSum t x y - 1
  have hK_cont : Continuous K :=
    (continuous_const.mul (continuous_circleThetaSum ht x)).sub continuous_const
  let M : ℝ := sSup (Set.range fun y : UnitAddCircle ↦ |K y|)
  have hcomp : IsCompact (Set.range fun y : UnitAddCircle ↦ |K y|) := by
    rw [← Set.image_univ]; exact isCompact_univ.image hK_cont.abs
  obtain ⟨_, ⟨y₀, rfl⟩, hm_ge⟩ := hcomp.exists_isGreatest (Set.range_nonempty _)
  have hM_eq : M = |K y₀| :=
    IsGreatest.csSup_eq ⟨⟨y₀, rfl⟩, hm_ge⟩
  have hK_le (y : UnitAddCircle) : |K y| ≤ M := hM_eq ▸ hm_ge ⟨y, rfl⟩
  let S : Set ℝ := {r : ℝ | ∃ f : UnitAddCircle → ℝ, Integrable f ∧
    (∫ y : UnitAddCircle, |f y|) ≠ 0 ∧
    r = |(n : ℝ)⁻¹ * (∑ k : Fin n, AddCircle.heatSemigroup t f (x k)) -
      ∫ y : UnitAddCircle, f y| / ∫ y : UnitAddCircle, |f y|}
  have hS_ub : ∀ r ∈ S, r ≤ M := by
    rintro r ⟨f, hf, hnorm, rfl⟩
    have hnorm_pos : 0 < ∫ y : UnitAddCircle, |f y| :=
      lt_of_le_of_ne (integral_nonneg fun _ ↦ abs_nonneg _) hnorm.symm
    rw [avg_heatSemigroup_sub_integral_eq ht hn x hf, div_le_iff₀ hnorm_pos]
    have hint_fK : Integrable (fun y : UnitAddCircle ↦ |f y| * |K y|) := by
      refine (hf.norm.mul_const M).mono'
        (hf.norm.aestronglyMeasurable.mul hK_cont.abs.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hK_le y) (abs_nonneg _)
    calc
      |∫ y : UnitAddCircle, f y * K y| ≤ ∫ y : UnitAddCircle, |f y * K y| :=
          abs_integral_le_integral_abs
      _ = ∫ y : UnitAddCircle, |f y| * |K y| := by simp_rw [abs_mul]
      _ ≤ ∫ y : UnitAddCircle, |f y| * M := integral_mono hint_fK (hf.abs.mul_const M) fun y ↦
          mul_le_mul_of_nonneg_left (hK_le y) (abs_nonneg _)
      _ = M * ∫ y : UnitAddCircle, |f y| := by rw [integral_mul_const, mul_comm]
  have h_approx : ∀ δ : ℝ, 0 < δ → |AddCircle.heatSemigroup δ K y₀| ∈ S := by
    intro δ hδ
    let fδ : UnitAddCircle → ℝ := fun y ↦ AddCircle.periodicTheta δ (y₀ - y)
    have hfδ_int : Integrable fδ := ((AddCircle.continuous_periodicTheta hδ).comp
      (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hfδ_norm : (∫ y : UnitAddCircle, |fδ y|) = 1 := by
      have habs : (fun y : UnitAddCircle ↦ |fδ y|) = fδ := by
        ext y; exact abs_of_nonneg (AddCircle.periodicTheta_nonneg hδ _)
      rw [habs, integral_sub_left_eq_self (AddCircle.periodicTheta δ),
        volume_unitAddCircle_eq_haar, AddCircle.integral_periodicTheta hδ]
    refine ⟨fδ, hfδ_int, by rw [hfδ_norm]; exact one_ne_zero, ?_⟩
    rw [avg_heatSemigroup_sub_integral_eq ht hn x hfδ_int, hfδ_norm, div_one,
      AddCircle.heatSemigroup_def, ← volume_unitAddCircle_eq_haar]
  rw [worstCaseHeatSamplingError_def]
  refine le_antisymm (csSup_le ⟨_, h_approx 1 one_pos⟩ hS_ub) ?_
  change M ≤ sSup S; rw [hM_eq]
  refine le_of_tendsto (AddCircle.tendsto_heatSemigroup hK_cont y₀).abs ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact le_csSup ⟨M, hS_ub⟩ (h_approx δ hδ)

/-- Explicit extremal formula for `worstCaseHeatSamplingError` in terms of `maxCircleThetaSum`
and `minCircleThetaSum`. -/
theorem worstCaseHeatSamplingError_eq_max {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n)
    (x : Fin n → UnitAddCircle) :
    worstCaseHeatSamplingError t x =
      (n : ℝ)⁻¹ * max (maxCircleThetaSum t x - n) (n - minCircleThetaSum t x) := by
  rw [worstCaseHeatSamplingError_eq_linfty ht hn x]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hpt (y : UnitAddCircle) :
      |(n : ℝ)⁻¹ * circleThetaSum t x y - 1| = (n : ℝ)⁻¹ * |circleThetaSum t x y - n| := by
    rw [show (n : ℝ)⁻¹ * circleThetaSum t x y - 1 = (n : ℝ)⁻¹ * (circleThetaSum t x y - n) by
      field_simp [hn_pos.ne'], abs_mul, abs_of_pos hinv_pos]
  let R : Set ℝ := Set.range fun y : UnitAddCircle ↦ |(n : ℝ)⁻¹ * circleThetaSum t x y - 1|
  have h_ub : ∀ r ∈ R, r ≤
      (n : ℝ)⁻¹ * max (maxCircleThetaSum t x - n) (n - minCircleThetaSum t x) := by
    rintro _ ⟨y, rfl⟩; dsimp only; rw [hpt y]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hinv_pos.le
    · linarith [minCircleThetaSum_le ht x y,
        le_max_right (maxCircleThetaSum t x - n) (n - minCircleThetaSum t x)]
    · linarith [le_maxCircleThetaSum ht x y,
        le_max_left (maxCircleThetaSum t x - n) (n - minCircleThetaSum t x)]
  refine le_antisymm (csSup_le (Set.range_nonempty _) h_ub) ?_
  rw [mul_max_of_nonneg _ _ hinv_pos.le]
  obtain ⟨y_max, hy_max⟩ := exists_eq_maxCircleThetaSum ht x
  obtain ⟨y_min, hy_min⟩ := exists_eq_minCircleThetaSum ht x
  refine max_le ?_ ?_
  · calc (n : ℝ)⁻¹ * (maxCircleThetaSum t x - n)
      _ ≤ (n : ℝ)⁻¹ * |maxCircleThetaSum t x - n| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hinv_pos.le
      _ = |(n : ℝ)⁻¹ * circleThetaSum t x y_max - 1| := by rw [← hy_max, hpt]
      _ ≤ sSup R := le_csSup ⟨_, h_ub⟩ ⟨y_max, rfl⟩
  · calc (n : ℝ)⁻¹ * (n - minCircleThetaSum t x)
      _ ≤ (n : ℝ)⁻¹ * |minCircleThetaSum t x - n| := by
          rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) hinv_pos.le
      _ = |(n : ℝ)⁻¹ * circleThetaSum t x y_min - 1| := by rw [← hy_min, hpt]
      _ ≤ sSup R := le_csSup ⟨_, h_ub⟩ ⟨y_min, rfl⟩

/-- Direct extremal reduction for heat-sampling optimality: if equispaced grids uniquely minimize
`maxCircleThetaSum` and uniquely maximize `minCircleThetaSum` at `x`, then equispaced grids
uniquely minimize `worstCaseHeatSamplingError` at `x`. -/
theorem worstCaseHeatSamplingError_minimized_of_max_and_min {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hn : 0 < n) (x : Fin n → UnitAddCircle)
    (hmax :
      maxCircleThetaSum t (fun j ↦ (realGrid n j : UnitAddCircle)) ≤ maxCircleThetaSum t x ∧
      (maxCircleThetaSum t x = maxCircleThetaSum t (fun j ↦ (realGrid n j : UnitAddCircle)) ↔
        AddCircle.IsEquispaced x))
    (hmin :
      minCircleThetaSum t x ≤ minCircleThetaSum t (fun j ↦ (realGrid n j : UnitAddCircle)) ∧
      (minCircleThetaSum t x = minCircleThetaSum t (fun j ↦ (realGrid n j : UnitAddCircle)) ↔
        AddCircle.IsEquispaced x)) :
    worstCaseHeatSamplingError t (fun j ↦ (realGrid n j : UnitAddCircle)) ≤
      worstCaseHeatSamplingError t x ∧
    (worstCaseHeatSamplingError t x =
      worstCaseHeatSamplingError t (fun j ↦ (realGrid n j : UnitAddCircle)) ↔
        AddCircle.IsEquispaced x) := by
  let x₀ : Fin n → UnitAddCircle := fun j ↦ (realGrid n j : UnitAddCircle)
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  rw [worstCaseHeatSamplingError_eq_max ht hn x₀, worstCaseHeatSamplingError_eq_max ht hn x]
  have hmax_mono :
      max (maxCircleThetaSum t x₀ - n) (n - minCircleThetaSum t x₀) ≤
        max (maxCircleThetaSum t x - n) (n - minCircleThetaSum t x) :=
    max_le_max (sub_le_sub_right hmax.1 _) (sub_le_sub_left hmin.1 _)
  refine ⟨mul_le_mul_of_nonneg_left hmax_mono hinv_pos.le, ⟨fun heq ↦ ?_, fun hx ↦ ?_⟩⟩
  · have hmax_eq :
        max (maxCircleThetaSum t x - n) (n - minCircleThetaSum t x) =
          max (maxCircleThetaSum t x₀ - n) (n - minCircleThetaSum t x₀) :=
      mul_left_cancel₀ hinv_pos.ne' heq
    rcases le_total ((n : ℝ) - minCircleThetaSum t x₀) (maxCircleThetaSum t x₀ - n) with
      hdom | hdom
    · have hle : maxCircleThetaSum t x - n ≤ maxCircleThetaSum t x₀ - n :=
        (le_max_left _ _).trans_eq (hmax_eq.trans (max_eq_left hdom))
      exact hmax.2.mp (by linarith [hmax.1])
    · have hle : (n : ℝ) - minCircleThetaSum t x ≤ n - minCircleThetaSum t x₀ :=
        (le_max_right _ _).trans_eq (hmax_eq.trans (max_eq_right hdom))
      exact hmin.2.mp (by linarith [hmin.1])
  · rw [hmax.2.mpr hx, hmin.2.mpr hx]

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (F : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), F k = ∑ j ∈ Finset.range m, (F (2 * j) + F (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

/-- Theta doubling identity for equispaced configurations on `UnitAddCircle`: the sum of the
maximum and minimum of `circleThetaSum t (realGrid n)` equals the maximum of
`circleThetaSum t (realGrid (2 * n))`. -/
theorem maxCircleThetaSum_add_minCircleThetaSum_equispaced {t : ℝ} (ht : 0 < t) {n : ℕ}
    (hn : 0 < n) :
    maxCircleThetaSum t (fun j ↦ (realGrid n j : UnitAddCircle)) +
      minCircleThetaSum t (fun j ↦ (realGrid n j : UnitAddCircle)) =
    maxCircleThetaSum t (fun j ↦ (realGrid (2 * n) j : UnitAddCircle)) := by
  have h2n : 0 < 2 * n := Nat.mul_pos (by omega) hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmax_at_zero (m : ℕ) (hm : 0 < m) :
      maxCircleThetaSum t (fun j : Fin m ↦ (realGrid m j : UnitAddCircle)) =
        circleThetaSum t (fun j : Fin m ↦ (realGrid m j : UnitAddCircle)) 0 := by
    rw [maxCircleThetaSum_equispaced_eq ht hm (isEquispaced_coe_realGrid m),
      circleThetaSum_equispaced_eq ht hm 0, nsmul_zero, AddCircle.periodicTheta_zero]
  rw [hmax_at_zero n hn, hmax_at_zero (2 * n) h2n,
    minCircleThetaSum_equispaced_eq_midpoint_int ht hn (-1)]
  simp only [circleThetaSum_def, realGrid_def]
  let F : ℕ → ℝ := fun k ↦
    AddCircle.periodicTheta t (0 - (((k : ℝ) / ((2 * n : ℕ) : ℝ) : ℝ) : UnitAddCircle))
  rw [Fin.sum_univ_eq_sum_range F (2 * n), sum_range_two_mul F n, Finset.sum_add_distrib]
  congr 1
  · rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ AddCircle.periodicTheta t (0 - (((k : ℝ) / n : ℝ) : UnitAddCircle))) n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [F]; congr 2; push_cast; field_simp [hn_ne]
  · rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ AddCircle.periodicTheta t
        ((((((-1 : ℤ) : ℝ) + 1 / 2) / n : ℝ) : UnitAddCircle) -
          (((k : ℝ) / n : ℝ) : UnitAddCircle))) n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [F]; congr 1; rw [zero_sub, ← AddCircle.coe_neg, ← AddCircle.coe_sub]
    congr 1; push_cast; field_simp [hn_ne]; ring

/-- Strict lower bound `2 * n < maxCircleThetaSum t (realGrid (2 * n))` for `0 < t` and
`0 < n`. -/
theorem two_mul_lt_maxCircleThetaSum_equispaced_two_mul {t : ℝ} (ht : 0 < t) {n : ℕ}
    (hn : 0 < n) :
    2 * (n : ℝ) < maxCircleThetaSum t (fun j ↦ (realGrid (2 * n) j : UnitAddCircle)) := by
  have h2n : 0 < 2 * n := Nat.mul_pos (by omega) hn
  have hα : 0 < ((2 * n : ℕ) : ℝ) ^ 2 * t := by positivity
  rw [maxCircleThetaSum_equispaced_eq ht h2n (isEquispaced_coe_realGrid (2 * n))]
  calc 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) * 1 := by push_cast; ring
    _ < ((2 * n : ℕ) : ℝ) * Real.jacobiTheta₃ (((2 * n : ℕ) : ℝ) ^ 2 * t) :=
      mul_lt_mul_of_pos_left (Real.one_lt_jacobiTheta₃ hα) (Nat.cast_pos.mpr h2n)

private theorem worstCaseHeatSamplingError_minimized_of_max_minimized {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hn : 0 < n) (x : Fin n → UnitAddCircle)
    (hmax :
      maxCircleThetaSum t (fun j ↦ (realGrid n j : UnitAddCircle)) ≤ maxCircleThetaSum t x ∧
      (maxCircleThetaSum t x = maxCircleThetaSum t (fun j ↦ (realGrid n j : UnitAddCircle)) ↔
        AddCircle.IsEquispaced x)) :
    worstCaseHeatSamplingError t (fun j ↦ (realGrid n j : UnitAddCircle)) ≤
      worstCaseHeatSamplingError t x ∧
    (worstCaseHeatSamplingError t x =
      worstCaseHeatSamplingError t (fun j ↦ (realGrid n j : UnitAddCircle)) ↔
        AddCircle.IsEquispaced x) := by
  let x₀ : Fin n → UnitAddCircle := fun j ↦ (realGrid n j : UnitAddCircle)
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hdom : (n : ℝ) - minCircleThetaSum t x₀ ≤ maxCircleThetaSum t x₀ - n := by
    linarith [maxCircleThetaSum_add_minCircleThetaSum_equispaced ht hn,
      two_mul_lt_maxCircleThetaSum_equispaced_two_mul ht hn]
  have hx₀_err : worstCaseHeatSamplingError t x₀ = (n : ℝ)⁻¹ * (maxCircleThetaSum t x₀ - n) := by
    rw [worstCaseHeatSamplingError_eq_max ht hn x₀, max_eq_left hdom]
  have hchain₁ : (n : ℝ)⁻¹ * (maxCircleThetaSum t x₀ - n) ≤
      (n : ℝ)⁻¹ * (maxCircleThetaSum t x - n) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hmax.1 _) hinv_pos.le
  have hchain₂ : (n : ℝ)⁻¹ * (maxCircleThetaSum t x - n) ≤ worstCaseHeatSamplingError t x := by
    rw [worstCaseHeatSamplingError_eq_max ht hn x]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hinv_pos.le
  refine ⟨hx₀_err ▸ hchain₁.trans hchain₂, ⟨fun heq ↦ ?_, fun hx ↦ ?_⟩⟩
  · rw [hx₀_err] at heq
    have hmid_eq := le_antisymm (heq ▸ hchain₂) hchain₁
    exact hmax.2.mp (by linarith [mul_left_cancel₀ hinv_pos.ne' hmid_eq])
  · rw [worstCaseHeatSamplingError_eq_max ht hn x, worstCaseHeatSamplingError_eq_max ht hn x₀,
      maxCircleThetaSum_eq_of_isEquispaced t hx, minCircleThetaSum_eq_of_isEquispaced t hx]

/-- Optimality of equispaced heat equation sampling for all `n ≥ 1` and `t > 0`. -/
theorem worstCaseHeatSamplingError_minimized_all_n {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n)
    (x : Fin n → UnitAddCircle) :
    worstCaseHeatSamplingError t (fun j ↦ (realGrid n j : UnitAddCircle)) ≤
      worstCaseHeatSamplingError t x ∧
    (worstCaseHeatSamplingError t x =
      worstCaseHeatSamplingError t (fun j ↦ (realGrid n j : UnitAddCircle)) ↔
        AddCircle.IsEquispaced x) :=
  worstCaseHeatSamplingError_minimized_of_max_minimized ht hn x
    (circleThetaSum_max_minimized_iff_isEquispaced ht hn x)

/-- Eventual optimality of equispaced heat equation sampling on `UnitAddCircle` for `t > 0`,
proved directly from simultaneous maximum minimization and eventual minimum maximization. -/
theorem worstCaseHeatSamplingError_minimized_eventually {t : ℝ} (ht : 0 < t) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ x : Fin n → UnitAddCircle,
      worstCaseHeatSamplingError t (fun j ↦ (realGrid n j : UnitAddCircle)) ≤
        worstCaseHeatSamplingError t x ∧
      (worstCaseHeatSamplingError t x =
        worstCaseHeatSamplingError t (fun j ↦ (realGrid n j : UnitAddCircle)) ↔
          AddCircle.IsEquispaced x) := by
  obtain ⟨N, hN2, hmin⟩ := circleThetaSum_min_maximized_eventually ht
  refine ⟨N, hN2, fun n hn x ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  exact worstCaseHeatSamplingError_minimized_of_max_and_min ht hn_pos x
    (circleThetaSum_max_minimized_iff_isEquispaced ht hn_pos x) (hmin n hn x)

/-- Unconditional `n = 1` heat-sampling optimality proved under standard Lean axioms. -/
theorem worstCaseHeatSamplingError_minimized_fin_one {t : ℝ} (ht : 0 < t)
    (x : Fin 1 → UnitAddCircle) :
    worstCaseHeatSamplingError t (fun j ↦ (realGrid 1 j : UnitAddCircle)) ≤
      worstCaseHeatSamplingError t x ∧
    (worstCaseHeatSamplingError t x =
      worstCaseHeatSamplingError t (fun j ↦ (realGrid 1 j : UnitAddCircle)) ↔
        AddCircle.IsEquispaced x) :=
  worstCaseHeatSamplingError_minimized_of_max_minimized ht one_pos x
    (circleThetaSum_max_minimized_fin_one ht x)

/-- Unconditional `n = 2` heat-sampling optimality proved under standard Lean axioms. -/
theorem worstCaseHeatSamplingError_minimized_fin_two {t : ℝ} (ht : 0 < t)
    (x : Fin 2 → UnitAddCircle) :
    worstCaseHeatSamplingError t (fun j ↦ (realGrid 2 j : UnitAddCircle)) ≤
      worstCaseHeatSamplingError t x ∧
    (worstCaseHeatSamplingError t x =
      worstCaseHeatSamplingError t (fun j ↦ (realGrid 2 j : UnitAddCircle)) ↔
        AddCircle.IsEquispaced x) :=
  worstCaseHeatSamplingError_minimized_of_max_minimized ht (by omega) x
    (circleThetaSum_max_minimized_fin_two ht x)

end Papers.arxiv_2305_01532
