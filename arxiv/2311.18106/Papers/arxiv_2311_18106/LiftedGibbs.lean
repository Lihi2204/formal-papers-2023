module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Generic proving of
   replica symmetry breaking", arXiv:2311.18106 (v1), https://arxiv.org/abs/2311.18106. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18106.LiftedCascade

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Multi-Replica Gibbs Operators and Parametric Energy-Tilt Derivatives

Establishes uniform norm bounds, joint continuity, factorization, and linearity for the nested
multi-replica Gibbs expectation operators (`liftedExpect`, `liftedExpectSameRow`,
`liftedExpectSameRowPaper`, `liftedExpectPair`, `liftedExpect2`), together with parametric
directional derivatives of `liftedCascade` and `liftedExpect` along linear energy tilts
`u ↦ D + u • Δ` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18106.reweighted_step_bounds_and_cont`: single-level reweighting step bound
  and joint continuity.
- `Papers.arxiv_2311_18106.abs_liftedExpect_le`,
  `Papers.arxiv_2311_18106.continuous_liftedExpect`,
  `Papers.arxiv_2311_18106.abs_liftedExpectSameRow_le`,
  `Papers.arxiv_2311_18106.continuous_liftedExpectSameRow`,
  `Papers.arxiv_2311_18106.abs_liftedExpectSameRowPaper_le`,
  `Papers.arxiv_2311_18106.continuous_liftedExpectSameRowPaper`,
  `Papers.arxiv_2311_18106.abs_liftedExpectPair_le`,
  `Papers.arxiv_2311_18106.continuous_liftedExpectPair`,
  `Papers.arxiv_2311_18106.abs_liftedExpect2_le`,
  `Papers.arxiv_2311_18106.continuous_liftedExpect2`: uniform bounds and joint continuity.
- `Papers.arxiv_2311_18106.liftedExpectPair_mul`,
  `Papers.arxiv_2311_18106.liftedExpect_const`,
  `Papers.arxiv_2311_18106.liftedExpect_smul`,
  `Papers.arxiv_2311_18106.liftedExpect_add`,
  `Papers.arxiv_2311_18106.liftedExpect_finsetSum`: factorization and linearity of nested Gibbs
  expectations.
- `Papers.arxiv_2311_18106.hasDerivAt_liftedCascade_add_smul_at`,
  `Papers.arxiv_2311_18106.hasDerivAt_liftedCascade_add_smul`,
  `Papers.arxiv_2311_18106.hasDerivAt_liftedExpect_add_smul_at`,
  `Papers.arxiv_2311_18106.hasDerivAt_liftedExpect_add_smul`: directional derivatives along
  linear energy tilts.

## Source correspondence

In `genprovrsb.tex` (`arXiv:2311.18106v1`):
- Section 3, Theorem 1, Eqs.,.
- Section 3, Theorem 2, Eq..

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_18106

section LiftedGibbsOperators

/-- Single-level Parisi Gibbs reweighting preserves uniform bounds and joint continuity. -/
lemma reweighted_step_bounds_and_cont {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i)
    {G : (Fin r → Fin N → ℝ) → (Fin l × Fin l → ℝ) → ℝ} {B : ℝ}
    (hBnd : ∀ σ' D', |G σ' D'| ≤ B)
    (hCont : Continuous (fun p : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦ G p.1 p.2)) :
    (∀ (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ),
      |liftedReweight N l β s V r m σ D (G (fun i ↦ σ i.succ))| ≤ B) ∧
    Continuous (fun p : (Fin (r + 1) → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedReweight N l β s V r m p.1 p.2 (G (fun i ↦ p.1 i.succ))) := by
  set m' : Fin r → ℝ := fun i ↦ m i.succ
  have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
  have hX_cont := continuous_liftedCascade_shift β s V hm
  have hY_cont := continuous_comp_shift V hCont
  refine ⟨fun σ D ↦ ?_, ?_⟩
  · rw [liftedReweight_def]
    have hE_int := integrable_exp_liftedCascade β s V hm σ D
    have hD_pos := integral_exp_liftedCascade_pos β s V hm σ D
    have hEY_int := integrable_exp_liftedCascade_mul_bdd β s V hm σ D
      (hY_cont.comp ((continuous_const (y := (σ, D))).prodMk continuous_id)) fun z ↦ hBnd _ _
    rw [abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono hEY_int.norm (hE_int.const_mul _) fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (hBnd _ _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  · simp only [liftedReweight_def]
    have hNum_cont : Continuous (fun p : (Fin (r + 1) → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
        ∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ p.1 i.succ)
          (fun q ↦ p.2 q + cascadeShift V (p.1 0) z q)) *
        G (fun i ↦ p.1 i.succ) (fun q ↦ p.2 q + cascadeShift V (p.1 0) z q)
          ∂gaussVecCascade N) := by
      rw [continuous_iff_continuousAt]; intro p₀
      set M : ℝ := ‖p₀.1‖ + 1; have hM : 0 ≤ M := by positivity
      obtain ⟨K, _, hK⟩ := exists_bound_liftedCascade_zero β s V hm' hM
      set R₀ : ℝ := K + |s * β| * (‖p₀.2‖ + 1)
      refine continuousAt_of_dominated
        (bound := fun z ↦ Real.exp (m 0 * R₀) * B * prodExpAbs (m 0 * (|s * β| * M * ‖V‖)) z)
        (Eventually.of_forall fun p ↦ ((Real.continuous_exp.comp (continuous_const.mul
          (hX_cont.comp ((continuous_const (y := p)).prodMk continuous_id)))).mul
          (hY_cont.comp ((continuous_const (y := p)).prodMk continuous_id))).aestronglyMeasurable)
        ?_ ((integrable_prodExpAbs _).const_mul _) (ae_of_all _ fun z ↦
          ((Real.continuous_exp.comp (continuous_const.mul
            (hX_cont.comp (continuous_id.prodMk continuous_const)))).mul
            (hY_cont.comp (continuous_id.prodMk continuous_const))).continuousAt)
      filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff] at hp
      have hp1 : ‖p.1 - p₀.1‖ < 1 := hp.1; have hp2 : ‖p.2 - p₀.2‖ < 1 := hp.2
      have hσ : ‖p.1‖ ≤ M := (norm_le_norm_sub_add p.1 p₀.1).trans (by dsimp only [M]; linarith)
      have hD : ‖p.2‖ ≤ ‖p₀.2‖ + 1 := (norm_le_norm_sub_add p.2 p₀.2).trans (by linarith)
      refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (exp_liftedCascade_shift_le β s V hm hM hK hσ hD z) (hBnd _ _)
        (abs_nonneg _) (mul_pos (Real.exp_pos _) (prodExpAbs_pos _ z)).le).trans_eq (by ring)
    exact hNum_cont.div (continuous_integral_exp_liftedCascade β s V hm)
      fun p ↦ (integral_exp_liftedCascade_pos β s V hm p.1 p.2).ne'

private lemma liftedReweight_const {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ) (c : ℝ) :
    liftedReweight N l β s V r m σ D (fun _ ↦ c) = c := by
  rw [liftedReweight_def, integral_mul_const,
    mul_div_cancel_left₀ _ (integral_exp_liftedCascade_pos β s V hm σ D).ne']
private lemma liftedReweight_smul {N l r : ℕ} (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) (m : Fin (r + 1) → ℝ)
    (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (G : (Fin l × Fin l → ℝ) → ℝ) (c : ℝ) :
    liftedReweight N l β s V r m σ D (fun D' ↦ c * G D') =
      c * liftedReweight N l β s V r m σ D G := by
  rw [liftedReweight_def, liftedReweight_def, ← mul_div_assoc, ← integral_const_mul]
  congr 1; exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; ring)
private lemma liftedIterReweight_bounds_and_cont {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    {G : (Fin l × Fin l → ℝ) → ℝ} {B : ℝ} (hBnd : ∀ D, |G D| ≤ B) (hCont : Continuous G) :
    (∀ σ D, |liftedIterReweight N l β s V r m σ D G| ≤ B) ∧
    Continuous (fun p : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedIterReweight N l β s V r m p.1 p.2 G) := by
  induction r with
  | zero =>
    simp only [liftedIterReweight_zero]
    exact ⟨fun _ D ↦ hBnd D, hCont.comp continuous_snd⟩
  | succ r ih =>
    rcases ih (fun i ↦ hm i.succ) with ⟨hB, hC⟩
    simp only [liftedIterReweight_succ]
    exact reweighted_step_bounds_and_cont β s V hm hB hC
private lemma liftedIterReweight_smul {N l r : ℕ} (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) (m : Fin r → ℝ) (σ : Fin r → Fin N → ℝ)
    (D : Fin l × Fin l → ℝ) (G : (Fin l × Fin l → ℝ) → ℝ) (c : ℝ) :
    liftedIterReweight N l β s V r m σ D (fun D' ↦ c * G D') =
      c * liftedIterReweight N l β s V r m σ D G := by
  induction r generalizing D with
  | zero => simp
  | succ r ih =>
    simp_rw [liftedIterReweight_succ, ih (fun i ↦ m i.succ) (fun i ↦ σ i.succ),
      liftedReweight_smul]
private lemma liftedExpect_eq_iterReweight {N l r : ℕ} (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) (m : Fin r → ℝ) (σ : Fin r → Fin N → ℝ)
    (D Φ : Fin l × Fin l → ℝ) : liftedExpect N l β s V r m σ D Φ =
      liftedIterReweight N l β s V r m σ D
        (fun D' ↦ ∑ p : Fin l × Fin l, gamma0 β s D' p.1 p.2 * Φ p) := by
  induction r generalizing D with
  | zero => simp
  | succ r ih =>
    simp only [liftedExpect_succ, liftedIterReweight_succ]
    congr 1; ext D'; exact ih (fun i ↦ m i.succ) (fun i ↦ σ i.succ) D'
private lemma liftedExpectSameRow_eq_iterReweight {N l r : ℕ} (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) (m : Fin r → ℝ) (σ : Fin r → Fin N → ℝ)
    (D : Fin l × Fin l → ℝ) (Φ : Fin l → Fin l → Fin l → ℝ) :
    liftedExpectSameRow N l β s V r m σ D Φ = liftedIterReweight N l β s V r m σ D
      (fun D' ↦ ∑ i₁ : Fin l, ∑ i₂ : Fin l, ∑ p₂ : Fin l,
        gamma0SameRow β s D' i₁ i₂ p₂ * Φ i₁ i₂ p₂) := by
  induction r generalizing D with
  | zero => simp
  | succ r ih =>
    simp only [liftedExpectSameRow_succ, liftedIterReweight_succ]
    congr 1; ext D'; exact ih (fun i ↦ m i.succ) (fun i ↦ σ i.succ) D'
private lemma liftedExpectSameRowPaper_eq_iterReweight {N l r : ℕ} (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) (m : Fin r → ℝ) (σ : Fin r → Fin N → ℝ)
    (D : Fin l × Fin l → ℝ) (Φ : Fin l → Fin l → Fin l → ℝ) :
    liftedExpectSameRowPaper N l β s V r m σ D Φ = liftedIterReweight N l β s V r m σ D
      (fun D' ↦ ∑ i₁ : Fin l, ∑ i₂ : Fin l, ∑ p₂ : Fin l,
        gamma0PairPaper β s D' i₁ i₂ p₂ * Φ i₁ i₂ p₂) := by
  induction r generalizing D with
  | zero => simp
  | succ r ih =>
    simp only [liftedExpectSameRowPaper_succ, liftedIterReweight_succ]
    congr 1; ext D'; exact ih (fun i ↦ m i.succ) (fun i ↦ σ i.succ) D'

private lemma abs_sum_gamma0_mul_le {l : ℕ} [NeZero l] (β s : ℝ) (D Φ : Fin l × Fin l → ℝ) :
    |∑ p : Fin l × Fin l, gamma0 β s D p.1 p.2 * Φ p| ≤ ‖Φ‖ := by
  calc |∑ p : Fin l × Fin l, gamma0 β s D p.1 p.2 * Φ p|
      ≤ ∑ p : Fin l × Fin l, gamma0 β s D p.1 p.2 * ‖Φ‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ by
          rw [abs_mul, abs_of_nonneg (gamma0_nonneg β s D p.1 p.2)]
          exact mul_le_mul_of_nonneg_left
            ((Real.norm_eq_abs (Φ p)) ▸ norm_le_pi_norm Φ p) (gamma0_nonneg β s D p.1 p.2))
    _ = ‖Φ‖ := by rw [← Finset.sum_mul, sum_gamma0_eq_one β s D, one_mul]

/-- Uniform bound and joint continuity of `liftedExpect`. -/
lemma liftedExpect_bounds_and_cont (N l r : ℕ) [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (Φ : Fin l × Fin l → ℝ) :
    (∀ σ D, |liftedExpect N l β s V r m σ D Φ| ≤ ‖Φ‖) ∧
    Continuous (fun p : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedExpect N l β s V r m p.1 p.2 Φ) := by
  simp_rw [liftedExpect_eq_iterReweight]
  exact liftedIterReweight_bounds_and_cont β s V hm (fun D ↦ abs_sum_gamma0_mul_le β s D Φ)
    (continuous_finsetSum _ fun p _ ↦ (continuous_gamma0 β s p.1 p.2).mul continuous_const)
lemma abs_liftedExpect_le {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D Φ : Fin l × Fin l → ℝ) :
    |liftedExpect N l β s V r m σ D Φ| ≤ ‖Φ‖ :=
  (liftedExpect_bounds_and_cont N l r β s V hm Φ).1 σ D
@[fun_prop] lemma continuous_liftedExpect {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (Φ : Fin l × Fin l → ℝ) :
    Continuous (fun p : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedExpect N l β s V r m p.1 p.2 Φ) :=
  (liftedExpect_bounds_and_cont N l r β s V hm Φ).2

lemma liftedExpect_const {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) (c : ℝ) :
    liftedExpect N l β s V r m σ D (fun _ ↦ c) = c := by
  induction r generalizing D with
  | zero => rw [liftedExpect_zero, ← Finset.sum_mul, sum_gamma0_eq_one, one_mul]
  | succ r ih =>
    simp_rw [liftedExpect_succ, ih (fun i ↦ hm i.succ), liftedReweight_const β s V hm]
lemma liftedExpect_smul {N l r : ℕ} (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) (m : Fin r → ℝ)
    (σ : Fin r → Fin N → ℝ) (D Φ : Fin l × Fin l → ℝ) (c : ℝ) :
    liftedExpect N l β s V r m σ D (fun q ↦ c * Φ q) =
      c * liftedExpect N l β s V r m σ D Φ := by
  simp_rw [liftedExpect_eq_iterReweight, ← mul_assoc, mul_comm _ c, mul_assoc,
    ← Finset.mul_sum, liftedIterReweight_smul]
lemma liftedExpect_add {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D Φ Ψ : Fin l × Fin l → ℝ) :
    liftedExpect N l β s V r m σ D (fun q ↦ Φ q + Ψ q) =
      liftedExpect N l β s V r m σ D Φ + liftedExpect N l β s V r m σ D Ψ := by
  induction r generalizing D with
  | zero => simp_rw [liftedExpect_zero, mul_add, Finset.sum_add_distrib]
  | succ r ih =>
    simp_rw [liftedExpect_succ, liftedReweight_def, ih (fun i ↦ hm i.succ)]
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
    have hInt (χ : Fin l × Fin l → ℝ) :
        Integrable (fun z : Fin N → ℝ ↦ Real.exp (m 0 * liftedCascade N l β s V r m'
          (fun i ↦ σ i.succ) (fun p ↦ D p + cascadeShift V (σ 0) z p)) *
          liftedExpect N l β s V r m' (fun i ↦ σ i.succ)
            (fun p ↦ D p + cascadeShift V (σ 0) z p) χ) (gaussVecCascade N) :=
      integrable_exp_liftedCascade_mul_bdd β s V hm σ D
        (continuous_z_shift V (σ 0) D
          ((continuous_liftedExpect β s V hm' χ).comp (continuous_const.prodMk continuous_id)))
        fun z ↦ abs_liftedExpect_le β s V hm' _ _ χ
    simp_rw [mul_add]; rw [integral_add (hInt Φ) (hInt Ψ), add_div]
lemma liftedExpect_finsetSum {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) {ι : Type*} (S : Finset ι)
    (Φ : ι → Fin l × Fin l → ℝ) :
    liftedExpect N l β s V r m σ D (fun q ↦ ∑ i ∈ S, Φ i q) =
      ∑ i ∈ S, liftedExpect N l β s V r m σ D (Φ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [liftedExpect_const β s V hm]
  | @insert j S hj ih => simp only [Finset.sum_insert hj]; rw [liftedExpect_add β s V hm, ih]
lemma liftedExpect_nonneg {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    {Φ : Fin l × Fin l → ℝ} (hΦ : ∀ q, 0 ≤ Φ q) :
    0 ≤ liftedExpect N l β s V r m σ D Φ := by
  induction r generalizing D with
  | zero => exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (gamma0_nonneg β s D q.1 q.2) (hΦ q)
  | succ r ih =>
    rw [liftedExpect_succ, liftedReweight_def]
    exact div_nonneg (integral_nonneg fun z ↦ mul_nonneg (Real.exp_pos _).le
      (ih (fun i ↦ hm i.succ) (fun i ↦ σ i.succ) _))
      (integral_exp_liftedCascade_pos β s V hm σ D).le

private lemma abs_sum_gamma0SameRow_mul_le {l : ℕ} [NeZero l] (β s : ℝ)
    (D : Fin l × Fin l → ℝ) (Φ : Fin l → Fin l → Fin l → ℝ) :
    |∑ i₁ : Fin l, ∑ i₂ : Fin l, ∑ p₂ : Fin l, gamma0SameRow β s D i₁ i₂ p₂ * Φ i₁ i₂ p₂| ≤
      ‖Φ‖ := by
  have h1 : ∀ i₁ i₂ p₂, |gamma0SameRow β s D i₁ i₂ p₂ * Φ i₁ i₂ p₂| ≤
      gamma0SameRow β s D i₁ i₂ p₂ * ‖Φ‖ := fun i₁ i₂ p₂ ↦ by
    rw [abs_mul, abs_of_nonneg (gamma0SameRow_nonneg β s D i₁ i₂ p₂)]
    exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs (Φ i₁ i₂ p₂)) ▸ ((norm_le_pi_norm (Φ i₁ i₂) p₂).trans
        ((norm_le_pi_norm (Φ i₁) i₂).trans (norm_le_pi_norm Φ i₁))))
      (gamma0SameRow_nonneg β s D i₁ i₂ p₂)
  calc |∑ i₁ : Fin l, ∑ i₂ : Fin l, ∑ p₂ : Fin l, gamma0SameRow β s D i₁ i₂ p₂ * Φ i₁ i₂ p₂|
      ≤ ∑ i₁ : Fin l, ∑ i₂ : Fin l, ∑ p₂ : Fin l, gamma0SameRow β s D i₁ i₂ p₂ * ‖Φ‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₁ _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₂ _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p₂ _ ↦ h1 i₁ i₂ p₂)))
    _ = ‖Φ‖ := by simp_rw [← Finset.sum_mul]; rw [sum_gamma0SameRow_eq_one β s D, one_mul]

/-- Uniform bound and joint continuity of `liftedExpectSameRow`. -/
lemma liftedExpectSameRow_bounds_and_cont (N l r : ℕ) [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (Φ : Fin l → Fin l → Fin l → ℝ) :
    (∀ σ D, |liftedExpectSameRow N l β s V r m σ D Φ| ≤ ‖Φ‖) ∧
    Continuous (fun p : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedExpectSameRow N l β s V r m p.1 p.2 Φ) := by
  simp_rw [liftedExpectSameRow_eq_iterReweight]
  exact liftedIterReweight_bounds_and_cont β s V hm (fun D ↦ abs_sum_gamma0SameRow_mul_le β s D Φ)
    (continuous_finsetSum _ fun i₁ _ ↦ continuous_finsetSum _ fun i₂ _ ↦
      continuous_finsetSum _ fun p₂ _ ↦
        (continuous_gamma0SameRow β s i₁ i₂ p₂).mul continuous_const)
lemma abs_liftedExpectSameRow_le {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) (Φ : Fin l → Fin l → Fin l → ℝ) :
    |liftedExpectSameRow N l β s V r m σ D Φ| ≤ ‖Φ‖ :=
  (liftedExpectSameRow_bounds_and_cont N l r β s V hm Φ).1 σ D
@[fun_prop] lemma continuous_liftedExpectSameRow {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (Φ : Fin l → Fin l → Fin l → ℝ) :
    Continuous (fun p : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedExpectSameRow N l β s V r m p.1 p.2 Φ) :=
  (liftedExpectSameRow_bounds_and_cont N l r β s V hm Φ).2
lemma liftedExpectSameRow_smul {N l r : ℕ} (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) (m : Fin r → ℝ)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (Φ : Fin l → Fin l → Fin l → ℝ) (c : ℝ) :
    liftedExpectSameRow N l β s V r m σ D (fun i₁ i₂ p₂ ↦ c * Φ i₁ i₂ p₂) =
      c * liftedExpectSameRow N l β s V r m σ D Φ := by
  simp_rw [liftedExpectSameRow_eq_iterReweight, ← mul_assoc, mul_comm _ c, mul_assoc,
    ← Finset.mul_sum, liftedIterReweight_smul]

private lemma abs_sum_gamma0PairPaper_mul_le {l : ℕ} [NeZero l] (β s : ℝ)
    (D : Fin l × Fin l → ℝ) (Φ : Fin l → Fin l → Fin l → ℝ) :
    |∑ i₁ : Fin l, ∑ i₂ : Fin l, ∑ p₂ : Fin l, gamma0PairPaper β s D i₁ i₂ p₂ * Φ i₁ i₂ p₂| ≤
      ‖Φ‖ := by
  have h1 : ∀ i₁ i₂ p₂, |gamma0PairPaper β s D i₁ i₂ p₂ * Φ i₁ i₂ p₂| ≤
      gamma0PairPaper β s D i₁ i₂ p₂ * ‖Φ‖ := fun i₁ i₂ p₂ ↦ by
    rw [abs_mul, abs_of_nonneg (gamma0PairPaper_nonneg β s D i₁ i₂ p₂)]
    exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs (Φ i₁ i₂ p₂)) ▸ ((norm_le_pi_norm (Φ i₁ i₂) p₂).trans
        ((norm_le_pi_norm (Φ i₁) i₂).trans (norm_le_pi_norm Φ i₁))))
      (gamma0PairPaper_nonneg β s D i₁ i₂ p₂)
  calc |∑ i₁ : Fin l, ∑ i₂ : Fin l, ∑ p₂ : Fin l, gamma0PairPaper β s D i₁ i₂ p₂ * Φ i₁ i₂ p₂|
      ≤ ∑ i₁ : Fin l, ∑ i₂ : Fin l, ∑ p₂ : Fin l, gamma0PairPaper β s D i₁ i₂ p₂ * ‖Φ‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₁ _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₂ _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p₂ _ ↦ h1 i₁ i₂ p₂)))
    _ = (∑ i₁ : Fin l, ∑ i₂ : Fin l, ∑ p₂ : Fin l, gamma0PairPaper β s D i₁ i₂ p₂) * ‖Φ‖ := by
        simp_rw [← Finset.sum_mul]
    _ ≤ 1 * ‖Φ‖ := mul_le_mul_of_nonneg_right (sum_gamma0PairPaper_le_one β s D) (norm_nonneg Φ)
    _ = ‖Φ‖ := one_mul _

/-- Uniform bound and joint continuity of `liftedExpectSameRowPaper`. -/
lemma liftedExpectSameRowPaper_bounds_and_cont (N l r : ℕ) [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (Φ : Fin l → Fin l → Fin l → ℝ) :
    (∀ σ D, |liftedExpectSameRowPaper N l β s V r m σ D Φ| ≤ ‖Φ‖) ∧
    Continuous (fun p : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedExpectSameRowPaper N l β s V r m p.1 p.2 Φ) := by
  simp_rw [liftedExpectSameRowPaper_eq_iterReweight]
  exact liftedIterReweight_bounds_and_cont β s V hm (fun D ↦ abs_sum_gamma0PairPaper_mul_le β s D Φ)
    (continuous_finsetSum _ fun i₁ _ ↦ continuous_finsetSum _ fun i₂ _ ↦
      continuous_finsetSum _ fun p₂ _ ↦
        (continuous_gamma0PairPaper β s i₁ i₂ p₂).mul continuous_const)
lemma abs_liftedExpectSameRowPaper_le {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) (Φ : Fin l → Fin l → Fin l → ℝ) :
    |liftedExpectSameRowPaper N l β s V r m σ D Φ| ≤ ‖Φ‖ :=
  (liftedExpectSameRowPaper_bounds_and_cont N l r β s V hm Φ).1 σ D
@[fun_prop] lemma continuous_liftedExpectSameRowPaper {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (Φ : Fin l → Fin l → Fin l → ℝ) :
    Continuous (fun p : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedExpectSameRowPaper N l β s V r m p.1 p.2 Φ) :=
  (liftedExpectSameRowPaper_bounds_and_cont N l r β s V hm Φ).2

lemma abs_liftedExpectPair_le {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D₁ D₂ : Fin l × Fin l → ℝ)
    (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    |liftedExpectPair N l β s V r m σ D₁ D₂ Φ₂| ≤ ‖Φ₂‖ := by
  rw [liftedExpectPair_def]; refine (abs_liftedExpect_le β s V hm σ D₁ _).trans ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg Φ₂)).mpr fun q₁ ↦ ?_
  rw [Real.norm_eq_abs]
  exact (abs_liftedExpect_le β s V hm σ D₂ (Φ₂ q₁)).trans (norm_le_pi_norm Φ₂ q₁)
@[fun_prop] lemma continuous_liftedExpectPair {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    Continuous (fun p : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedExpectPair N l β s V r m p.1 p.2.1 p.2.2 Φ₂) := by
  have hdecomp : (fun p : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedExpectPair N l β s V r m p.1 p.2.1 p.2.2 Φ₂) =
      fun p ↦ ∑ p₁ : Fin l × Fin l,
        liftedExpect N l β s V r m p.1 p.2.2 (Φ₂ p₁) *
          liftedExpect N l β s V r m p.1 p.2.1 (fun q₁ ↦ if q₁ = p₁ then 1 else 0) := by
    ext p; rw [liftedExpectPair_def]
    have hfun : (fun q₁ : Fin l × Fin l ↦
        liftedExpect N l β s V r m p.1 p.2.2 (fun q₂ ↦ Φ₂ q₁ q₂)) =
        fun q₁ ↦ ∑ p₁ : Fin l × Fin l,
          liftedExpect N l β s V r m p.1 p.2.2 (Φ₂ p₁) * (if q₁ = p₁ then (1 : ℝ) else 0) := by
      ext q₁; simp
    rw [hfun, liftedExpect_finsetSum β s V hm]
    exact Finset.sum_congr rfl fun p₁ _ ↦ liftedExpect_smul β s V m p.1 p.2.1 _ _
  rw [hdecomp]
  exact continuous_finsetSum _ fun p₁ _ ↦
    ((continuous_liftedExpect β s V hm (Φ₂ p₁)).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).mul
      ((continuous_liftedExpect β s V hm _).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
lemma liftedExpectPair_mul {N l r : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin r → ℝ) (σ : Fin r → Fin N → ℝ) (D₁ D₂ Φ Δ : Fin l × Fin l → ℝ) :
    liftedExpectPair N l β s V r m σ D₁ D₂ (fun q₁ q₂ ↦ Φ q₁ * Δ q₂) =
      liftedExpect N l β s V r m σ D₁ Φ * liftedExpect N l β s V r m σ D₂ Δ := by
  rw [liftedExpectPair_def]
  have h1 : (fun q₁ ↦ liftedExpect N l β s V r m σ D₂ (fun q₂ ↦ Φ q₁ * Δ q₂)) =
      fun q₁ ↦ liftedExpect N l β s V r m σ D₂ Δ * Φ q₁ := by
    ext q₁; rw [liftedExpect_smul, mul_comm]
  rw [h1, liftedExpect_smul, mul_comm]
lemma liftedExpectPair_smul_right {N l r : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin r → ℝ) (σ : Fin r → Fin N → ℝ) (D₁ D₂ : Fin l × Fin l → ℝ)
    (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) (k : ℝ) :
    liftedExpectPair N l β s V r m σ D₁ D₂ (fun q₁ q₂ ↦ k * Φ₂ q₁ q₂) =
      k * liftedExpectPair N l β s V r m σ D₁ D₂ Φ₂ := by
  simp_rw [liftedExpectPair_def, liftedExpect_smul]
private lemma continuous_liftedExpectPair_diag {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    Continuous (fun p : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedExpectPair N l β s V r m p.1 p.2 p.2 Φ₂) :=
  (continuous_liftedExpectPair β s V hm Φ₂).comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))

/-- Uniform bound and joint continuity of `liftedExpect2`. -/
lemma liftedExpect2_bounds_and_cont (N l r c : ℕ) [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    (∀ σ D, |liftedExpect2 N l β s V r c m σ D Φ₂| ≤ ‖Φ₂‖) ∧
    Continuous (fun p : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedExpect2 N l β s V r c m p.1 p.2 Φ₂) := by
  induction r generalizing c with
  | zero =>
    cases c with
    | zero =>
      exact ⟨fun σ D ↦ abs_liftedExpectPair_le β s V hm σ D D Φ₂,
        continuous_liftedExpectPair_diag β s V hm Φ₂⟩
    | succ c =>
      simp only [liftedExpect2_zero_succ]
      refine ⟨fun _ D ↦ (abs_sum_gamma0_mul_le β s D (fun q ↦ Φ₂ q q)).trans ?_,
        continuous_finsetSum _ fun q _ ↦
          ((continuous_gamma0 β s q.1 q.2).comp continuous_snd).mul continuous_const⟩
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg Φ₂)).mpr fun q ↦
        (norm_le_pi_norm (Φ₂ q) q).trans (norm_le_pi_norm Φ₂ q)
  | succ r ih =>
    cases c with
    | zero =>
      exact ⟨fun σ D ↦ abs_liftedExpectPair_le β s V hm σ D D Φ₂,
        continuous_liftedExpectPair_diag β s V hm Φ₂⟩
    | succ c =>
      rcases ih c (fun i ↦ hm i.succ) with ⟨hBnd, hCont⟩
      simp only [liftedExpect2_succ_succ]
      exact reweighted_step_bounds_and_cont β s V hm hBnd hCont
lemma abs_liftedExpect2_le {N l r c : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    |liftedExpect2 N l β s V r c m σ D Φ₂| ≤ ‖Φ₂‖ :=
  (liftedExpect2_bounds_and_cont N l r c β s V hm Φ₂).1 σ D
@[fun_prop] lemma continuous_liftedExpect2 {N l r c : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    Continuous (fun p : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedExpect2 N l β s V r c m p.1 p.2 Φ₂) :=
  (liftedExpect2_bounds_and_cont N l r c β s V hm Φ₂).2
lemma liftedExpect2_smul_right {N l r c : ℕ} (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) (m : Fin r → ℝ)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) (k : ℝ) :
    liftedExpect2 N l β s V r c m σ D (fun q₁ q₂ ↦ k * Φ₂ q₁ q₂) =
      k * liftedExpect2 N l β s V r c m σ D Φ₂ := by
  induction r generalizing c D with
  | zero =>
    cases c with
    | zero => rw [liftedExpect2_zero, liftedExpect2_zero, liftedExpectPair_smul_right]
    | succ c =>
      simp only [liftedExpect2_zero_succ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
  | succ r ih =>
    cases c with
    | zero => rw [liftedExpect2_zero, liftedExpect2_zero, liftedExpectPair_smul_right]
    | succ c =>
      simp_rw [liftedExpect2_succ_succ, ih (fun i ↦ m i.succ) (fun i ↦ σ i.succ),
        liftedReweight_smul]

end LiftedGibbsOperators

section ParametricTiltDerivatives

private lemma integral_add_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ z, (f₁ z + f₂ z - f₃ z) ∂μ = (∫ z, f₁ z ∂μ) + (∫ z, f₂ z ∂μ) - ∫ z, f₃ z ∂μ := by
  rw [integral_sub (f := fun z ↦ f₁ z + f₂ z) (g := f₃) (h₁.add h₂) h₃,
    integral_add (f := f₁) (g := f₂) h₁ h₂]

private lemma integral_add_mul_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (c : ℝ) (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ z, (f₁ z + c * ((f₂ z + f₃ z) - f₄ z)) ∂μ =
      (∫ z, f₁ z ∂μ) + c * (((∫ z, f₂ z ∂μ) + ∫ z, f₃ z ∂μ) - ∫ z, f₄ z ∂μ) := by
  rw [integral_add (f := f₁) (g := fun z ↦ c * ((f₂ z + f₃ z) - f₄ z)) h₁
    (((h₂.add h₃).sub h₄).const_mul c), integral_const_mul, integral_add_sub h₂ h₃ h₄]

/-- Dominated differentiation under the Gaussian integral `gaussVecCascade N` with subexponential
dominating bound `C * (1 + vecAbsSum z) * prodExpAbs c z`. -/
lemma hasDerivAt_integral_gaussVecCascade {N : ℕ}
    {F F' : ℝ → (Fin N → ℝ) → ℝ} {t₀ η t C c : ℝ} (ht : t ∈ Metric.ball t₀ η)
    (hF_cont : ∀ s, Continuous (F s)) (hFt_int : Integrable (F t) (gaussVecCascade N))
    (hF'_cont : Continuous (F' t))
    (h_diff : ∀ z, ∀ s ∈ Metric.ball t₀ η, HasDerivAt (fun u ↦ F u z) (F' s z) s)
    (h_bnd : ∀ z, ∀ s ∈ Metric.ball t₀ η,
      |F' s z| ≤ C * (1 + vecAbsSum z) * prodExpAbs c z) :
    HasDerivAt (fun s ↦ ∫ z, F s z ∂gaussVecCascade N)
      (∫ z, F' t z ∂gaussVecCascade N) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds ht)
    (Eventually.of_forall fun s ↦ (hF_cont s).aestronglyMeasurable)
    hFt_int hF'_cont.aestronglyMeasurable (ae_of_all _ fun z s hs ↦ ?_)
    (((integrable_prodExpAbs c).add (integrable_vecAbsSum_mul_prodExpAbs c)).const_mul C)
    (ae_of_all _ h_diff)).2
  rw [Real.norm_eq_abs]; exact (h_bnd z s hs).trans_eq (by dsimp only [Pi.add_apply]; ring)

private lemma continuous_tilt_shift {N l : ℕ} (V : Fin N → Fin l × Fin l → ℝ)
    (a : Fin N → ℝ) (D Δ : Fin l × Fin l → ℝ) {G : (Fin l × Fin l → ℝ) → ℝ} (hG : Continuous G) :
    Continuous (fun p : ℝ × (Fin N → ℝ) ↦
      G (fun q ↦ D q + p.1 * Δ q + cascadeShift V a p.2 q)) :=
  hG.comp (continuous_pi fun q ↦ (continuous_const.add (continuous_fst.mul continuous_const)).add
    ((continuous_cascadeShift V q).comp (continuous_const.prodMk continuous_snd)))

/-- Pointwise exponential growth bound for `exp (m 0 * liftedCascade ...)` along a linear tilt on a
unit ball around `u₀`. -/
lemma exp_liftedCascade_tilt_le {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i)
    {σ : Fin (r + 1) → Fin N → ℝ} {K : ℝ}
    (hK : ∀ (σ' : Fin r → Fin N → ℝ), ‖σ'‖ ≤ ‖σ‖ →
      |liftedCascade N l β s V r (fun i ↦ m i.succ) σ' (0 : Fin l × Fin l → ℝ)| ≤ K)
    {D Δ : Fin l × Fin l → ℝ} {u₀ u : ℝ} (hu : u ∈ Metric.ball u₀ 1) (z : Fin N → ℝ) :
    Real.exp (m 0 * liftedCascade N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
      (fun q ↦ D q + u * Δ q + cascadeShift V (σ 0) z q)) ≤
      Real.exp (m 0 * (K + |s * β| * (‖D‖ + (|u₀| + 1) * ‖Δ‖))) *
        prodExpAbs (m 0 * (|s * β| * ‖σ‖ * ‖V‖)) z := by
  have hu_le : |u| ≤ |u₀| + 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at hu; linarith [abs_sub_abs_le_abs_sub u u₀]
  have hD_le : ‖fun q ↦ D q + u * Δ q‖ ≤ ‖D‖ + (|u₀| + 1) * ‖Δ‖ := by
    calc ‖fun q ↦ D q + u * Δ q‖ ≤ ‖D‖ + ‖u • Δ‖ := norm_add_le D (u • Δ)
      _ = ‖D‖ + |u| * ‖Δ‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖D‖ + (|u₀| + 1) * ‖Δ‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hu_le (norm_nonneg Δ))
  exact exp_liftedCascade_shift_le β s V hm (norm_nonneg σ) hK le_rfl hD_le z

/-- Directional derivative of `liftedCascade` along a linear energy tilt `u ↦ D + u • Δ` at `u₀`. -/
lemma hasDerivAt_liftedCascade_add_smul_at {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D Δ : Fin l × Fin l → ℝ) (u₀ : ℝ) :
    HasDerivAt (fun u ↦ liftedCascade N l β s V r m σ (fun p ↦ D p + u * Δ p))
      (s * β * liftedExpect N l β s V r m σ (fun p ↦ D p + u₀ * Δ p) Δ) u₀ := by
  induction r generalizing D u₀ with
  | zero => exact hasDerivAt_liftedLogZ_add_smul_at β s D Δ u₀
  | succ r ih =>
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
    set E : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦ Real.exp (m 0 * liftedCascade N l β s V r m'
      (fun i ↦ σ i.succ) (fun q ↦ D q + u * Δ q + cascadeShift V (σ 0) z q))
    set YΔ : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦ liftedExpect N l β s V r m'
      (fun i ↦ σ i.succ) (fun q ↦ D q + u * Δ q + cascadeShift V (σ 0) z q) Δ
    set E' : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦ m 0 * (s * β) * (E u z * YΔ u z)
    have hX_cont : Continuous (fun p : ℝ × (Fin N → ℝ) ↦ liftedCascade N l β s V r m'
        (fun i ↦ σ i.succ) (fun q ↦ D q + p.1 * Δ q + cascadeShift V (σ 0) p.2 q)) :=
      continuous_tilt_shift V (σ 0) D Δ
        ((continuous_liftedCascade β s V hm').comp (continuous_const.prodMk continuous_id))
    have hY_cont : Continuous (fun p : ℝ × (Fin N → ℝ) ↦ YΔ p.1 p.2) :=
      continuous_tilt_shift V (σ 0) D Δ
        ((continuous_liftedExpect β s V hm' Δ).comp (continuous_const.prodMk continuous_id))
    obtain ⟨K, _, hK⟩ := exists_bound_liftedCascade_zero β s V hm' (norm_nonneg σ)
    set R : ℝ := ‖D‖ + (|u₀| + 1) * ‖Δ‖
    have hI_deriv : HasDerivAt (fun u ↦ ∫ z, E u z ∂gaussVecCascade N)
        (∫ z, E' u₀ z ∂gaussVecCascade N) u₀ := by
      refine hasDerivAt_integral_gaussVecCascade (Metric.mem_ball_self zero_lt_one)
        (fun u ↦ Real.continuous_exp.comp (continuous_const.mul
          (hX_cont.comp ((continuous_const (y := u)).prodMk continuous_id))))
        (integrable_exp_liftedCascade β s V hm σ (fun q ↦ D q + u₀ * Δ q))
        (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul
          (hX_cont.comp ((continuous_const (y := u₀)).prodMk continuous_id)))).mul
          (hY_cont.comp ((continuous_const (y := u₀)).prodMk continuous_id))))
        (fun z u _ ↦ ?_)
        (C := m 0 * |s * β| * Real.exp (m 0 * (K + |s * β| * R)) * ‖Δ‖)
        (c := m 0 * (|s * β| * ‖σ‖ * ‖V‖)) (fun z u hu ↦ ?_)
      · have hX_d : HasDerivAt (fun t ↦ liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
            (fun q ↦ D q + t * Δ q + cascadeShift V (σ 0) z q)) (s * β * YΔ u z) u := by
          have heq : (fun t ↦ liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
              (fun q ↦ D q + t * Δ q + cascadeShift V (σ 0) z q)) =
              fun t ↦ liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
                (fun q ↦ (D q + cascadeShift V (σ 0) z q) + t * Δ q) := by
            ext t; congr 1; ext q; ring
          have hY_eq : YΔ u z = liftedExpect N l β s V r m' (fun i ↦ σ i.succ)
              (fun q ↦ (D q + cascadeShift V (σ 0) z q) + u * Δ q) Δ := by
            dsimp only [YΔ]; congr 1; ext q; ring
          rw [heq, hY_eq]; exact ih hm' (fun i ↦ σ i.succ) _ u
        exact ((hX_d.const_mul (m 0)).exp).congr_deriv (by dsimp only [E', E]; ring)
      · have hE'_abs : |E' u z| = m 0 * |s * β| * (E u z * |YΔ u z|) := by
          dsimp only [E', E]
          rw [abs_mul, abs_mul (m 0), abs_mul (Real.exp _),
            abs_of_pos (hm 0), abs_of_pos (Real.exp_pos _)]
        rw [hE'_abs]
        have hm0 : 0 < m 0 := hm 0
        have hEu := exp_liftedCascade_tilt_le β s V hm hK (D := D) (Δ := Δ) hu z
        have hYu := abs_liftedExpect_le β s V hm' (fun i ↦ σ i.succ)
          (fun q ↦ D q + u * Δ q + cascadeShift V (σ 0) z q) Δ
        have h1 : 1 ≤ 1 + vecAbsSum z := by linarith [vecAbsSum_nonneg z]
        calc m 0 * |s * β| * (E u z * |YΔ u z|)
            ≤ m 0 * |s * β| * ((Real.exp (m 0 * (K + |s * β| * R)) *
                prodExpAbs (m 0 * (|s * β| * ‖σ‖ * ‖V‖)) z) * ‖Δ‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hEu hYu (abs_nonneg _)
                (mul_pos (Real.exp_pos _) (prodExpAbs_pos _ z)).le) (by positivity)
          _ = (m 0 * |s * β| * Real.exp (m 0 * (K + |s * β| * R)) * ‖Δ‖) * 1 *
                prodExpAbs (m 0 * (|s * β| * ‖σ‖ * ‖V‖)) z := by ring
          _ ≤ (m 0 * |s * β| * Real.exp (m 0 * (K + |s * β| * R)) * ‖Δ‖) *
                (1 + vecAbsSum z) * prodExpAbs (m 0 * (|s * β| * ‖σ‖ * ‖V‖)) z :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
                (prodExpAbs_pos _ z).le
    have hD_pos := integral_exp_liftedCascade_pos β s V hm σ (fun q ↦ D q + u₀ * Δ q)
    have hlog := (hI_deriv.log hD_pos.ne').const_mul (m 0)⁻¹
    have heq_f : (fun u ↦ liftedCascade N l β s V (r + 1) m σ (fun q ↦ D q + u * Δ q)) =
        fun u ↦ (m 0)⁻¹ * Real.log (∫ z, E u z ∂gaussVecCascade N) := by
      ext u; rw [liftedCascade_succ]
    rw [heq_f]; refine hlog.congr_deriv ?_
    rw [liftedExpect_succ, liftedReweight_def]
    dsimp only [E', E, YΔ, m']; rw [integral_const_mul]
    have hm0_ne : m 0 ≠ 0 := (hm 0).ne'
    field_simp [hm0_ne]

/-- Directional derivative of `liftedCascade` along `u ↦ D + u • Δ` at `u = 0`. -/
lemma hasDerivAt_liftedCascade_add_smul {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D Δ : Fin l × Fin l → ℝ) :
    HasDerivAt (fun u ↦ liftedCascade N l β s V r m σ (fun p ↦ D p + u * Δ p))
      (s * β * liftedExpect N l β s V r m σ D Δ) 0 := by
  simpa using hasDerivAt_liftedCascade_add_smul_at β s V hm σ D Δ 0

/-- Directional derivative of `liftedExpect` along a linear energy tilt `u ↦ D + u • Δ` at `u₀`. -/
lemma hasDerivAt_liftedExpect_add_smul_at {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D Δ Φ : Fin l × Fin l → ℝ) (u₀ : ℝ) :
    HasDerivAt (fun u ↦ liftedExpect N l β s V r m σ (fun p ↦ D p + u * Δ p) Φ)
      (β * (liftedExpect N l β s V r m σ (fun p ↦ D p + u₀ * Δ p) (fun q ↦ Φ q * Δ q) +
        (s - 1) * liftedExpectSameRow N l β s V r m σ (fun p ↦ D p + u₀ * Δ p)
          (fun i₁ i₂ p₂ ↦ Φ (i₁, i₂) * Δ (i₁, p₂)) -
        s * ∑ c : Fin (r + 1), parisiDeltaM r m c *
          liftedExpect2 N l β s V r c m σ (fun p ↦ D p + u₀ * Δ p)
            (fun q₁ q₂ ↦ Φ q₁ * Δ q₂))) u₀ := by
  induction r generalizing D u₀ with
  | zero =>
    simp_rw [liftedExpect_zero]
    set D₀ : Fin l × Fin l → ℝ := fun p ↦ D p + u₀ * Δ p
    refine (HasDerivAt.fun_sum fun q _ ↦
      (hasDerivAt_gamma0_add_smul_at β s D Δ q.1 q.2 u₀).mul_const (Φ q)).congr_deriv ?_
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, parisiDeltaM_zero, one_mul,
      liftedExpectSameRow_zero, liftedExpect2_zero, liftedExpectPair_zero]
    have h1 : (∑ q : Fin l × Fin l,
        β * (gamma0 β s D₀ q.1 q.2 * Δ (q.1, q.2) +
          (s - 1) * (∑ p₂ : Fin l, gamma0SameRow β s D₀ q.1 q.2 p₂ * Δ (q.1, p₂)) -
          s * gamma0 β s D₀ q.1 q.2 * ∑ p : Fin l × Fin l, gamma0 β s D₀ p.1 p.2 * Δ p) * Φ q) =
        β * ((∑ q : Fin l × Fin l, gamma0 β s D₀ q.1 q.2 * (Φ q * Δ q)) +
          (s - 1) * (∑ q : Fin l × Fin l, ∑ p₂ : Fin l,
            gamma0SameRow β s D₀ q.1 q.2 p₂ * (Φ (q.1, q.2) * Δ (q.1, p₂))) -
          s * (∑ q₁ : Fin l × Fin l, ∑ q₂ : Fin l × Fin l,
            gamma0 β s D₀ q₁.1 q₁.2 * gamma0 β s D₀ q₂.1 q₂.2 * (Φ q₁ * Δ q₂))) := by
      have hterm (q : Fin l × Fin l) :
          β * (gamma0 β s D₀ q.1 q.2 * Δ (q.1, q.2) +
            (s - 1) * (∑ p₂ : Fin l, gamma0SameRow β s D₀ q.1 q.2 p₂ * Δ (q.1, p₂)) -
            s * gamma0 β s D₀ q.1 q.2 * ∑ p : Fin l × Fin l, gamma0 β s D₀ p.1 p.2 * Δ p) * Φ q =
          β * (gamma0 β s D₀ q.1 q.2 * (Φ q * Δ q)) +
            (β * (s - 1)) * (∑ p₂ : Fin l,
              gamma0SameRow β s D₀ q.1 q.2 p₂ * (Φ (q.1, q.2) * Δ (q.1, p₂))) -
            (β * s) * (∑ q₂ : Fin l × Fin l,
              gamma0 β s D₀ q.1 q.2 * gamma0 β s D₀ q₂.1 q₂.2 * (Φ q * Δ q₂)) := by
        have hs1 : (∑ p₂ : Fin l, gamma0SameRow β s D₀ q.1 q.2 p₂ * Δ (q.1, p₂)) * Φ q =
            ∑ p₂ : Fin l, gamma0SameRow β s D₀ q.1 q.2 p₂ * (Φ (q.1, q.2) * Δ (q.1, p₂)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p₂ _ ↦ by ring
        have hs2 : gamma0 β s D₀ q.1 q.2 *
              (∑ p : Fin l × Fin l, gamma0 β s D₀ p.1 p.2 * Δ p) * Φ q =
            ∑ q₂ : Fin l × Fin l,
              gamma0 β s D₀ q.1 q.2 * gamma0 β s D₀ q₂.1 q₂.2 * (Φ q * Δ q₂) := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun q₂ _ ↦ by ring
        linear_combination β * (s - 1) * hs1 - β * s * hs2
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [h1, Fintype.sum_prod_type (f := fun q : Fin l × Fin l ↦
      ∑ p₂ : Fin l, gamma0SameRow β s D₀ q.1 q.2 p₂ * (Φ (q.1, q.2) * Δ (q.1, p₂)))]
  | succ r ih =>
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
    set σ' : Fin r → Fin N → ℝ := fun i ↦ σ i.succ
    set D_uz : ℝ → (Fin N → ℝ) → Fin l × Fin l → ℝ :=
      fun u z q ↦ D q + u * Δ q + cascadeShift V (σ 0) z q
    set E : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦
      Real.exp (m 0 * liftedCascade N l β s V r m' σ' (D_uz u z))
    set YΦ : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦ liftedExpect N l β s V r m' σ' (D_uz u z) Φ
    set YΔ : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦ liftedExpect N l β s V r m' σ' (D_uz u z) Δ
    set Y' : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦
      β * (liftedExpect N l β s V r m' σ' (D_uz u z) (fun q ↦ Φ q * Δ q) +
        (s - 1) * liftedExpectSameRow N l β s V r m' σ' (D_uz u z)
          (fun i₁ i₂ p₂ ↦ Φ (i₁, i₂) * Δ (i₁, p₂)) -
        s * ∑ c : Fin (r + 1), parisiDeltaM r m' c *
          liftedExpect2 N l β s V r c m' σ' (D_uz u z) (fun q₁ q₂ ↦ Φ q₁ * Δ q₂))
    set G' : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦ E u z * (m 0 * (s * β) * (YΔ u z * YΦ u z) + Y' u z)
    have hE_p : Continuous (fun p : ℝ × (Fin N → ℝ) ↦ E p.1 p.2) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_tilt_shift V (σ 0) D Δ
        ((continuous_liftedCascade β s V hm').comp (continuous_const.prodMk continuous_id))))
    have hYΦ_p : Continuous (fun p : ℝ × (Fin N → ℝ) ↦ YΦ p.1 p.2) :=
      continuous_tilt_shift V (σ 0) D Δ
        ((continuous_liftedExpect β s V hm' Φ).comp (continuous_const.prodMk continuous_id))
    have hYΔ_p : Continuous (fun p : ℝ × (Fin N → ℝ) ↦ YΔ p.1 p.2) :=
      continuous_tilt_shift V (σ 0) D Δ
        ((continuous_liftedExpect β s V hm' Δ).comp (continuous_const.prodMk continuous_id))
    have hY'_p : Continuous (fun p : ℝ × (Fin N → ℝ) ↦ Y' p.1 p.2) :=
      continuous_const.mul (((continuous_tilt_shift V (σ 0) D Δ
        ((continuous_liftedExpect β s V hm' _).comp (continuous_const.prodMk continuous_id))).add
        (continuous_const.mul (continuous_tilt_shift V (σ 0) D Δ
          ((continuous_liftedExpectSameRow β s V hm' _).comp
            (continuous_const.prodMk continuous_id))))).sub
        (continuous_const.mul (continuous_finsetSum _ fun c _ ↦ continuous_const.mul
          (continuous_tilt_shift V (σ 0) D Δ ((continuous_liftedExpect2 β s V hm' _).comp
            (continuous_const.prodMk continuous_id))))))
    set D₀ : Fin l × Fin l → ℝ := fun q ↦ D q + u₀ * Δ q
    have hI_pos : 0 < ∫ z, E u₀ z ∂gaussVecCascade N :=
      integral_exp_liftedCascade_pos β s V hm σ D₀
    have hI_deriv : HasDerivAt (fun u ↦ ∫ z, E u z ∂gaussVecCascade N)
        (m 0 * (s * β) * (∫ z, E u₀ z ∂gaussVecCascade N) *
          liftedExpect N l β s V (r + 1) m σ D₀ Δ) u₀ := by
      have heq : (fun u ↦ ∫ z, E u z ∂gaussVecCascade N) =
          fun u ↦ Real.exp (m 0 * liftedCascade N l β s V (r + 1) m σ (fun q ↦ D q + u * Δ q)) := by
        ext u; rw [liftedCascade_succ, ← mul_assoc, mul_inv_cancel₀ (hm 0).ne', one_mul,
          Real.exp_log (integral_exp_liftedCascade_pos β s V hm σ (fun q ↦ D q + u * Δ q))]
      have h1 := ((hasDerivAt_liftedCascade_add_smul_at β s V hm σ D Δ u₀).const_mul (m 0)).exp
      rw [← congr_fun heq u₀] at h1
      rw [heq]; exact h1.congr_deriv (by ring)
    obtain ⟨K, _, hK⟩ := exists_bound_liftedCascade_zero β s V hm' (norm_nonneg σ)
    set R : ℝ := ‖D‖ + (|u₀| + 1) * ‖Δ‖
    set ΦΔ_1 : Fin l × Fin l → ℝ := fun q ↦ Φ q * Δ q
    set ΦΔ_row : Fin l → Fin l → Fin l → ℝ := fun i₁ i₂ p₂ ↦ Φ (i₁, i₂) * Δ (i₁, p₂)
    set ΦΔ_2 : (Fin l × Fin l) → (Fin l × Fin l) → ℝ := fun q₁ q₂ ↦ Φ q₁ * Δ q₂
    set C_Y : ℝ := m 0 * |s * β| * (‖Δ‖ * ‖Φ‖) + |β| * (‖ΦΔ_1‖ + |s - 1| * ‖ΦΔ_row‖ +
      |s| * ∑ c : Fin (r + 1), |parisiDeltaM r m' c| * ‖ΦΔ_2‖)
    have hJ_deriv : HasDerivAt (fun u ↦ ∫ z, E u z * YΦ u z ∂gaussVecCascade N)
        (∫ z, G' u₀ z ∂gaussVecCascade N) u₀ := by
      refine hasDerivAt_integral_gaussVecCascade (Metric.mem_ball_self zero_lt_one)
        (fun u ↦ (hE_p.mul hYΦ_p).comp ((continuous_const (y := u)).prodMk continuous_id))
        (integrable_exp_liftedCascade_mul_bdd β s V hm σ D₀
          (hYΦ_p.comp ((continuous_const (y := u₀)).prodMk continuous_id))
          fun z ↦ abs_liftedExpect_le β s V hm' σ' _ Φ)
        ((hE_p.mul ((continuous_const.mul (hYΔ_p.mul hYΦ_p)).add hY'_p)).comp
          ((continuous_const (y := u₀)).prodMk continuous_id))
        (fun z u _ ↦ ?_)
        (C := Real.exp (m 0 * (K + |s * β| * R)) * C_Y)
        (c := m 0 * (|s * β| * ‖σ‖ * ‖V‖)) (fun z u hu ↦ ?_)
      · have hE_d : HasDerivAt (fun t ↦ E t z) (m 0 * (s * β) * E u z * YΔ u z) u := by
          have heq : (fun t ↦ liftedCascade N l β s V r m' σ' (D_uz t z)) =
              fun t ↦ liftedCascade N l β s V r m' σ'
                (fun q ↦ (D q + cascadeShift V (σ 0) z q) + t * Δ q) := by
            ext t; congr 1; ext q; dsimp only [D_uz]; ring
          have hY_eq : YΔ u z = liftedExpect N l β s V r m' σ'
              (fun q ↦ (D q + cascadeShift V (σ 0) z q) + u * Δ q) Δ := by
            dsimp only [YΔ, D_uz]; congr 1; ext q; ring
          have hX_d : HasDerivAt (fun t ↦ liftedCascade N l β s V r m' σ' (D_uz t z))
              (s * β * YΔ u z) u := by
            rw [heq, hY_eq]
            exact hasDerivAt_liftedCascade_add_smul_at β s V hm' σ' _ Δ u
          exact ((hX_d.const_mul (m 0)).exp).congr_deriv (by dsimp only [E]; ring)
        have hY_d : HasDerivAt (fun t ↦ YΦ t z) (Y' u z) u := by
          have heq : (fun t ↦ YΦ t z) = fun t ↦ liftedExpect N l β s V r m' σ'
              (fun q ↦ (D q + cascadeShift V (σ 0) z q) + t * Δ q) Φ := by
            ext t; dsimp only [YΦ, D_uz]; congr 1; ext q; ring
          have hY'_eq : Y' u z = β * (liftedExpect N l β s V r m' σ'
              (fun q ↦ (D q + cascadeShift V (σ 0) z q) + u * Δ q) ΦΔ_1 +
            (s - 1) * liftedExpectSameRow N l β s V r m' σ'
              (fun q ↦ (D q + cascadeShift V (σ 0) z q) + u * Δ q) ΦΔ_row -
            s * ∑ c : Fin (r + 1), parisiDeltaM r m' c *
              liftedExpect2 N l β s V r c m' σ'
                (fun q ↦ (D q + cascadeShift V (σ 0) z q) + u * Δ q) ΦΔ_2) := by
            dsimp only [Y', D_uz, ΦΔ_1, ΦΔ_row, ΦΔ_2]
            have hD_eq : (fun q ↦ D q + u * Δ q + cascadeShift V (σ 0) z q) =
                fun q ↦ (D q + cascadeShift V (σ 0) z q) + u * Δ q := by ext q; ring
            rw [hD_eq]
          rw [heq, hY'_eq]; exact ih hm' σ' _ u
        exact (hE_d.mul hY_d).congr_deriv (by dsimp only [G']; ring)
      · dsimp only [G']
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hm0 : 0 < m 0 := hm 0
        have hEu := exp_liftedCascade_tilt_le β s V hm hK (D := D) (Δ := Δ) hu z
        have hY_bnd : |m 0 * (s * β) * (YΔ u z * YΦ u z) + Y' u z| ≤ C_Y := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_mul (m 0), abs_mul (YΔ u z), abs_of_pos hm0]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (abs_liftedExpect_le β s V hm' σ' _ Δ)
                (abs_liftedExpect_le β s V hm' σ' _ Φ) (abs_nonneg _) (norm_nonneg Δ))
              (by positivity)
          · dsimp only [Y']
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
              ((abs_add_le _ _).trans (add_le_add (abs_liftedExpect_le β s V hm' σ' _ ΦΔ_1) ?_))
              ?_)) (abs_nonneg β)
            · rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (abs_liftedExpectSameRow_le β s V hm' σ' _ ΦΔ_row) (abs_nonneg _)
            · rw [abs_mul]
              refine mul_le_mul_of_nonneg_left
                ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_))
                (abs_nonneg s)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (abs_liftedExpect2_le β s V hm' σ' _ ΦΔ_2) (abs_nonneg _)
        have hC_Y0 : 0 ≤ C_Y := (abs_nonneg _).trans hY_bnd
        have h1 : 1 ≤ 1 + vecAbsSum z := by linarith [vecAbsSum_nonneg z]
        calc E u z * |m 0 * (s * β) * (YΔ u z * YΦ u z) + Y' u z|
            ≤ (Real.exp (m 0 * (K + |s * β| * R)) *
                prodExpAbs (m 0 * (|s * β| * ‖σ‖ * ‖V‖)) z) * C_Y :=
              mul_le_mul hEu hY_bnd (abs_nonneg _)
                (mul_pos (Real.exp_pos _) (prodExpAbs_pos _ z)).le
          _ = (Real.exp (m 0 * (K + |s * β| * R)) * C_Y) * 1 *
                prodExpAbs (m 0 * (|s * β| * ‖σ‖ * ‖V‖)) z := by ring
          _ ≤ (Real.exp (m 0 * (K + |s * β| * R)) * C_Y) * (1 + vecAbsSum z) *
                prodExpAbs (m 0 * (|s * β| * ‖σ‖ * ‖V‖)) z :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.exp_pos _).le hC_Y0))
                (prodExpAbs_pos _ z).le
    have hdiv := hJ_deriv.div hI_deriv hI_pos.ne'
    have heq_f : (fun u ↦ liftedExpect N l β s V (r + 1) m σ (fun p ↦ D p + u * Δ p) Φ) =
        fun u ↦ (∫ z, E u z * YΦ u z ∂gaussVecCascade N) / ∫ z, E u z ∂gaussVecCascade N := by
      ext u; rw [liftedExpect_succ, liftedReweight_def]
    rw [heq_f]; refine hdiv.congr_deriv ?_
    set I₀ : ℝ := ∫ z, E u₀ z ∂gaussVecCascade N
    have hI₀_ne : I₀ ≠ 0 := hI_pos.ne'
    have hJ_div : (∫ z, E u₀ z * YΦ u₀ z ∂gaussVecCascade N) / I₀ =
        liftedExpect N l β s V (r + 1) m σ D₀ Φ := by
      rw [liftedExpect_succ, liftedReweight_def]
    have hpair_0 : (liftedExpect N l β s V (r + 1) m σ D₀ Δ) *
        (liftedExpect N l β s V (r + 1) m σ D₀ Φ) =
        liftedExpect2 N l β s V (r + 1) 0 m σ D₀ ΦΔ_2 := by
      rw [liftedExpect2_zero, liftedExpectPair_mul β s V m σ D₀ D₀ Φ Δ, mul_comm]
    have hYΔYΦ_eq (z : Fin N → ℝ) : YΔ u₀ z * YΦ u₀ z =
        liftedExpect2 N l β s V r 0 m' σ' (D_uz u₀ z) ΦΔ_2 := by
      rw [liftedExpect2_zero, liftedExpectPair_mul β s V m' σ' _ _ Φ Δ, mul_comm]
    have hInt_1 : Integrable (fun z ↦ E u₀ z *
        liftedExpect N l β s V r m' σ' (D_uz u₀ z) ΦΔ_1) (gaussVecCascade N) :=
      integrable_exp_liftedCascade_mul_bdd β s V hm σ D₀
        (continuous_z_shift V (σ 0) D₀
          ((continuous_liftedExpect β s V hm' ΦΔ_1).comp (continuous_const.prodMk continuous_id)))
        fun z ↦ abs_liftedExpect_le β s V hm' σ' _ ΦΔ_1
    have hInt_row : Integrable (fun z ↦ E u₀ z *
        liftedExpectSameRow N l β s V r m' σ' (D_uz u₀ z) ΦΔ_row) (gaussVecCascade N) :=
      integrable_exp_liftedCascade_mul_bdd β s V hm σ D₀
        (continuous_z_shift V (σ 0) D₀ ((continuous_liftedExpectSameRow β s V hm' ΦΔ_row).comp
          (continuous_const.prodMk continuous_id)))
        fun z ↦ abs_liftedExpectSameRow_le β s V hm' σ' _ ΦΔ_row
    have hInt_2 (c : ℕ) : Integrable (fun z ↦ E u₀ z *
        liftedExpect2 N l β s V r c m' σ' (D_uz u₀ z) ΦΔ_2) (gaussVecCascade N) :=
      integrable_exp_liftedCascade_mul_bdd β s V hm σ D₀
        (continuous_z_shift V (σ 0) D₀ ((continuous_liftedExpect2 β s V hm' ΦΔ_2).comp
          (continuous_const.prodMk continuous_id)))
        fun z ↦ abs_liftedExpect2_le β s V hm' σ' _ ΦΔ_2
    have hG'_split : (∫ z, G' u₀ z ∂gaussVecCascade N) / I₀ =
        m 0 * (s * β) * liftedExpect2 N l β s V (r + 1) 1 m σ D₀ ΦΔ_2 +
        β * (liftedExpect N l β s V (r + 1) m σ D₀ ΦΔ_1 +
          (s - 1) * liftedExpectSameRow N l β s V (r + 1) m σ D₀ ΦΔ_row -
          s * ∑ c : Fin (r + 1), parisiDeltaM r m' c *
            liftedExpect2 N l β s V (r + 1) (c + 1) m σ D₀ ΦΔ_2) := by
      have hsum_E (z : Fin N → ℝ) :
          E u₀ z * ∑ c : Fin (r + 1), parisiDeltaM r m' c *
            liftedExpect2 N l β s V r c m' σ' (D_uz u₀ z) ΦΔ_2 =
          ∑ c : Fin (r + 1), parisiDeltaM r m' c *
            (E u₀ z * liftedExpect2 N l β s V r c m' σ' (D_uz u₀ z) ΦΔ_2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
      have hG'_eq : G' u₀ = fun z ↦
          m 0 * (s * β) * (E u₀ z * liftedExpect2 N l β s V r 0 m' σ' (D_uz u₀ z) ΦΔ_2) +
          β * ((E u₀ z * liftedExpect N l β s V r m' σ' (D_uz u₀ z) ΦΔ_1 +
            (s - 1) * (E u₀ z * liftedExpectSameRow N l β s V r m' σ' (D_uz u₀ z) ΦΔ_row)) -
            s * ∑ c : Fin (r + 1), parisiDeltaM r m' c *
              (E u₀ z * liftedExpect2 N l β s V r c m' σ' (D_uz u₀ z) ΦΔ_2)) := by
        ext z; dsimp only [G', Y']; rw [hYΔYΦ_eq z, ← hsum_E z]; ring
      rw [hG'_eq, integral_add_mul_sub β ((hInt_2 0).const_mul _) hInt_1 (hInt_row.const_mul _)
          ((integrable_finsetSum Finset.univ
            fun (c : Fin (r + 1)) _ ↦ (hInt_2 c).const_mul _).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_finsetSum Finset.univ fun (c : Fin (r + 1)) _ ↦ (hInt_2 c).const_mul _,
        add_div, mul_div_assoc, mul_div_assoc, sub_div, add_div, mul_div_assoc, mul_div_assoc,
        Finset.sum_div]
      congr 2; congr 1; congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [integral_const_mul, mul_div_assoc]; rfl
    have hquot : ((∫ z, G' u₀ z ∂gaussVecCascade N) * I₀ -
        (∫ z, E u₀ z * YΦ u₀ z ∂gaussVecCascade N) *
          (m 0 * (s * β) * I₀ * liftedExpect N l β s V (r + 1) m σ D₀ Δ)) / I₀ ^ 2 =
        (∫ z, G' u₀ z ∂gaussVecCascade N) / I₀ -
          m 0 * (s * β) * ((liftedExpect N l β s V (r + 1) m σ D₀ Δ) *
            ((∫ z, E u₀ z * YΦ u₀ z ∂gaussVecCascade N) / I₀)) := by
      field_simp [hI₀_ne]
    rw [hquot, hJ_div, hpair_0, hG'_split]
    conv_rhs =>
      rw [Fin.sum_univ_succ, parisiDeltaM_succ_zero, Fin.sum_univ_succ, parisiDeltaM_succ_one]
    have htail_eq : ∑ j : Fin r, parisiDeltaM (r + 1) m j.succ.succ *
        liftedExpect2 N l β s V (r + 1) j.succ.succ m σ D₀ ΦΔ_2 =
        ∑ j : Fin r, parisiDeltaM r m' j.succ *
          liftedExpect2 N l β s V (r + 1) (j.succ + 1) m σ D₀ ΦΔ_2 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [parisiDeltaM_succ_succ_of_ne_zero m (Fin.succ_ne_zero j)]; rfl
    rw [htail_eq, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, zero_add]; ring

/-- Directional derivative of `liftedExpect` along `u ↦ D + u • Δ` at `u = 0`. -/
lemma hasDerivAt_liftedExpect_add_smul {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D Δ Φ : Fin l × Fin l → ℝ) :
    HasDerivAt (fun u ↦ liftedExpect N l β s V r m σ (fun p ↦ D p + u * Δ p) Φ)
      (β * (liftedExpect N l β s V r m σ D (fun q ↦ Φ q * Δ q) +
        (s - 1) * liftedExpectSameRow N l β s V r m σ D
          (fun i₁ i₂ p₂ ↦ Φ (i₁, i₂) * Δ (i₁, p₂)) -
        s * ∑ c : Fin (r + 1), parisiDeltaM r m c *
          liftedExpect2 N l β s V r c m σ D (fun q₁ q₂ ↦ Φ q₁ * Δ q₂))) 0 := by
  simpa using hasDerivAt_liftedExpect_add_smul_at β s V hm σ D Δ Φ 0

end ParametricTiltDerivatives

end Papers.arxiv_2311_18106
