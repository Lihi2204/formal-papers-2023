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

public import Papers.arxiv_2311_18106.FullyLiftedDerivatives

/-!
# Uniform Cascade Bounds and Parisi Exponent Derivative Kernels

Extends `LiftedCascade` and `FullyLiftedDerivatives` with uniform bounds over bounded positive
Parisi exponent intervals `m : Fin r → ℝ` (`exists_bound_liftedCascade_m_zero`), product-exponential
integrability (`integrable_cascade_mul_exp`), and the recursive Parisi block-size derivative
functional `liftedMDerivTerm`, together with its uniform-in-`D` bound `abs_liftedMDerivTerm_le` and
joint continuity `continuous_liftedMDerivTerm`, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18106.exists_bound_liftedCascade_m_zero`: uniform bound on
  `|liftedCascade N l β s V r m σ 0|` over `m i ∈ [m_lo, M_m]` and `‖σ‖ ≤ Mσ`.
- `Papers.arxiv_2311_18106.liftedMDerivTerm`, `Papers.arxiv_2311_18106.liftedMDerivTerm_succ`:
  recursive derivative of `liftedCascade` with respect to the Parisi block-size vector
  `m : Fin r → ℝ`.
- `Papers.arxiv_2311_18106.abs_liftedMDerivTerm_le`,
  `Papers.arxiv_2311_18106.continuous_liftedMDerivTerm`: uniform-in-`D` norm bound over
  `[m_lo, M_m]` and joint continuity in `(σ, D)` for fixed positive `m`.

## Source correspondence

Supports Section 3, stationarity system, and Theorem 3 of `genprovrsb.tex` (`arXiv:2311.18106v1`).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_18106

/-! ### 1. Uniform Cascade Bounds on Bounded Exponent Intervals and `liftedMDerivTerm` -/

private lemma prodExpAbs_zero {N : ℕ} (z : Fin N → ℝ) : prodExpAbs 0 z = 1 := by
  simp [prodExpAbs_eq_exp]

lemma exists_bound_liftedCascade_m_zero {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m_lo M_m Mσ : ℝ} (hm_lo : 0 < m_lo) (hMσ : 0 ≤ Mσ) :
    ∃ K ≥ 0, ∀ (m : Fin r → ℝ), (∀ i, m_lo ≤ m i) → (∀ i, m i ≤ M_m) →
      ∀ (σ : Fin r → Fin N → ℝ), ‖σ‖ ≤ Mσ →
        |liftedCascade N l β s V r m σ (0 : Fin l × Fin l → ℝ)| ≤ K := by
  induction r with
  | zero => exact ⟨|liftedLogZ β s 0|, abs_nonneg _, fun _ _ _ _ _ ↦ le_rfl⟩
  | succ r ih =>
    obtain ⟨K', hK', hK'_spec⟩ := ih
    set cM : ℝ := max M_m 0 * (|s * β| * Mσ * ‖V‖)
    set L_lo : ℝ := Real.exp (-(max M_m 0 * K')) *
      ∫ z : Fin N → ℝ, prodExpAbs (-cM) z ∂gaussVecCascade N
    set L_hi : ℝ := Real.exp (max M_m 0 * K') *
      ∫ z : Fin N → ℝ, prodExpAbs cM z ∂gaussVecCascade N
    have hL_lo_pos : 0 < L_lo := mul_pos (Real.exp_pos _) (integral_prodExpAbs_pos _)
    have hL_hi_pos : 0 < L_hi := mul_pos (Real.exp_pos _) (integral_prodExpAbs_pos _)
    refine ⟨m_lo⁻¹ * max |Real.log L_lo| |Real.log L_hi|, by positivity,
      fun m hm_l hm_u σ hσ ↦ ?_⟩
    have hm_pos : ∀ i : Fin (r + 1), 0 < m i := fun i ↦ hm_lo.trans_le (hm_l i)
    have hMm : 0 ≤ max M_m 0 := le_max_right _ _
    have hm0_le : m 0 ≤ max M_m 0 := (hm_u 0).trans (le_max_left _ _)
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm'_pos : ∀ i : Fin r, 0 < m' i := fun i ↦ hm_pos i.succ
    have hσ'_norm : ‖fun i : Fin r ↦ σ i.succ‖ ≤ Mσ :=
      (pi_norm_le_iff_of_nonneg hMσ).mpr fun i ↦ (norm_le_pi_norm σ i.succ).trans hσ
    have hσ0_norm : ‖σ 0‖ ≤ Mσ := (norm_le_pi_norm σ 0).trans hσ
    have hK_z (z : Fin N → ℝ) :
        |liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
          (fun q ↦ (0 : Fin l × Fin l → ℝ) q + cascadeShift V (σ 0) z q)| ≤
          K' + |s * β| * Mσ * ‖V‖ * vecAbsSum z := by
      have h := abs_shift_of_lip β s V (abs_liftedCascade_sub_le β s V hm'_pos (fun i ↦ σ i.succ))
        (hK'_spec m' (fun i ↦ hm_l i.succ) (fun i ↦ hm_u i.succ) (fun i ↦ σ i.succ) hσ'_norm)
        hσ0_norm (D := (0 : Fin l × Fin l → ℝ)) (R := 0)
        (norm_zero (E := Fin l × Fin l → ℝ)).le z
      simpa only [mul_zero, add_zero] using h
    have hExpInt := integrable_exp_liftedCascade β s V hm_pos σ 0
    have hExpPos := integral_exp_liftedCascade_pos β s V hm_pos σ 0
    have hlo : L_lo ≤ ∫ z, Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
        (fun q ↦ (0 : Fin l × Fin l → ℝ) q + cascadeShift V (σ 0) z q))
        ∂gaussVecCascade N := by
      dsimp only [L_lo]; rw [← integral_const_mul]
      refine integral_mono ((integrable_prodExpAbs _).const_mul _) hExpInt fun z ↦ ?_
      rw [prodExpAbs_eq_exp, ← Real.exp_add]
      have hneg := neg_le_of_abs_le (hK_z z)
      have hm_abs : -(m 0 * (K' + |s * β| * Mσ * ‖V‖ * vecAbsSum z)) ≥
          -(max M_m 0 * (K' + |s * β| * Mσ * ‖V‖ * vecAbsSum z)) := by
        refine neg_le_neg (mul_le_mul_of_nonneg_right hm0_le ?_)
        exact add_nonneg hK' (mul_nonneg (by positivity) (vecAbsSum_nonneg z))
      refine Real.exp_le_exp.mpr ?_
      have h1 : -(max M_m 0 * K') + -cM * vecAbsSum z =
          -(max M_m 0 * (K' + |s * β| * Mσ * ‖V‖ * vecAbsSum z)) := by dsimp [cM]; ring
      linarith [mul_le_mul_of_nonneg_left hneg (hm_pos 0).le]
    have hhi : ∫ z, Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
        (fun q ↦ (0 : Fin l × Fin l → ℝ) q + cascadeShift V (σ 0) z q))
        ∂gaussVecCascade N ≤ L_hi := by
      dsimp only [L_hi]; rw [← integral_const_mul]
      refine integral_mono hExpInt ((integrable_prodExpAbs _).const_mul _) fun z ↦ ?_
      rw [prodExpAbs_eq_exp, ← Real.exp_add]
      have hpos := (le_abs_self _).trans (hK_z z)
      have h1 : m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
          (fun q ↦ (0 : Fin l × Fin l → ℝ) q + cascadeShift V (σ 0) z q) ≤
          m 0 * (K' + |s * β| * Mσ * ‖V‖ * vecAbsSum z) :=
        mul_le_mul_of_nonneg_left hpos (hm_pos 0).le
      have h2 : m 0 * (K' + |s * β| * Mσ * ‖V‖ * vecAbsSum z) ≤
          max M_m 0 * (K' + |s * β| * Mσ * ‖V‖ * vecAbsSum z) :=
        mul_le_mul_of_nonneg_right hm0_le
          (add_nonneg hK' (mul_nonneg (by positivity) (vecAbsSum_nonneg z)))
      refine Real.exp_le_exp.mpr ?_
      dsimp only [cM]; linarith
    rw [liftedCascade_succ, abs_mul, abs_of_pos (inv_pos.mpr (hm_pos 0))]
    refine mul_le_mul (inv_anti₀ hm_lo (hm_l 0)) (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg _)
      (inv_nonneg.mpr hm_lo.le)
    · linarith [Real.log_le_log hL_lo_pos hlo, neg_abs_le (Real.log L_lo),
        le_max_left |Real.log L_lo| |Real.log L_hi|]
    · linarith [Real.log_le_log hExpPos hhi, le_abs_self (Real.log L_hi),
        le_max_right |Real.log L_lo| |Real.log L_hi|]

/-- Recursive derivative of `liftedCascade N l β s V r m σ D` with respect to the Parisi
block-size parameter `m k`. -/
noncomputable def liftedMDerivTerm (N l : ℕ) (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ) :
    (r : ℕ) → (Fin r → ℝ) → (Fin r → Fin N → ℝ) → (Fin l × Fin l → ℝ) → Fin r → ℝ
  | 0, _, _, _, k => Fin.elim0 k
  | r + 1, m, σ, D, k => Fin.cases
      (let m' : Fin r → ℝ := fun i ↦ m i.succ
       let σ' : Fin r → Fin N → ℝ := fun i ↦ σ i.succ
       let E := ∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r m' σ'
         (fun q ↦ D q + cascadeShift V (σ 0) z q)) ∂gaussVecCascade N
       let Y := ∫ z : Fin N → ℝ, liftedCascade N l β s V r m' σ'
         (fun q ↦ D q + cascadeShift V (σ 0) z q) *
         Real.exp (m 0 * liftedCascade N l β s V r m' σ'
           (fun q ↦ D q + cascadeShift V (σ 0) z q)) ∂gaussVecCascade N;
       -(m 0)⁻¹ * liftedCascade N l β s V (r + 1) m σ D + (m 0)⁻¹ * (Y / E))
      (fun j ↦ liftedReweight N l β s V r m σ D fun D' ↦
        liftedMDerivTerm N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ) D' j) k

lemma liftedMDerivTerm_succ (N l r : ℕ) (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin (r + 1) → ℝ) (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (k : Fin (r + 1)) :
    liftedMDerivTerm N l β s V (r + 1) m σ D k = Fin.cases
      (let m' : Fin r → ℝ := fun i ↦ m i.succ
       let σ' : Fin r → Fin N → ℝ := fun i ↦ σ i.succ
       let E := ∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r m' σ'
         (fun q ↦ D q + cascadeShift V (σ 0) z q)) ∂gaussVecCascade N
       let Y := ∫ z : Fin N → ℝ, liftedCascade N l β s V r m' σ'
         (fun q ↦ D q + cascadeShift V (σ 0) z q) *
         Real.exp (m 0 * liftedCascade N l β s V r m' σ'
           (fun q ↦ D q + cascadeShift V (σ 0) z q)) ∂gaussVecCascade N;
       -(m 0)⁻¹ * liftedCascade N l β s V (r + 1) m σ D + (m 0)⁻¹ * (Y / E))
      (fun j ↦ liftedReweight N l β s V r m σ D fun D' ↦
        liftedMDerivTerm N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ) D' j) k := by rfl

lemma integrable_cascade_mul_exp {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ) :
    Integrable (fun z : Fin N → ℝ ↦
      liftedCascade N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
        (fun q ↦ D q + cascadeShift V (σ 0) z q) *
      Real.exp (m 0 * liftedCascade N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
        (fun q ↦ D q + cascadeShift V (σ 0) z q))) (gaussVecCascade N) := by
  set m' : Fin r → ℝ := fun i ↦ m i.succ
  have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
  obtain ⟨K, hK0, hK⟩ := exists_bound_liftedCascade_zero β s V hm' (norm_nonneg σ)
  set C₀ : ℝ := K + |s * β| * ‖D‖
  set A : ℝ := |s * β| * ‖σ‖ * ‖V‖
  have hcont : Continuous (fun z : Fin N → ℝ ↦
      liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
        (fun q ↦ D q + cascadeShift V (σ 0) z q) *
      Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
        (fun q ↦ D q + cascadeShift V (σ 0) z q))) := by
    have hX : Continuous (fun z : Fin N → ℝ ↦ liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
        (fun q ↦ D q + cascadeShift V (σ 0) z q)) :=
      continuous_z_shift V (σ 0) D
        ((continuous_liftedCascade β s V hm').comp (continuous_const.prodMk continuous_id))
    exact hX.mul (Real.continuous_exp.comp (continuous_const.mul hX))
  have hdom : Integrable (fun z : Fin N → ℝ ↦
      Real.exp (m 0 * C₀) * (C₀ + A * vecAbsSum z) * prodExpAbs (m 0 * A) z)
      (gaussVecCascade N) := by
    have h1 : Integrable (fun z : Fin N → ℝ ↦
        Real.exp (m 0 * C₀) * C₀ * prodExpAbs (m 0 * A) z +
          Real.exp (m 0 * C₀) * A * (vecAbsSum z * prodExpAbs (m 0 * A) z))
        (gaussVecCascade N) :=
      ((integrable_prodExpAbs (m 0 * A)).const_mul (Real.exp (m 0 * C₀) * C₀)).add
        ((integrable_vecAbsSum_mul_prodExpAbs (m 0 * A)).const_mul (Real.exp (m 0 * C₀) * A))
    refine h1.congr (ae_of_all _ fun z ↦ ?_)
    ring
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hX_bnd : |liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
      (fun q ↦ D q + cascadeShift V (σ 0) z q)| ≤ C₀ + A * vecAbsSum z :=
    abs_shift_of_lip β s V (abs_liftedCascade_sub_le β s V hm' (fun i ↦ σ i.succ))
      (hK (fun i ↦ σ i.succ)
        ((pi_norm_le_iff_of_nonneg (norm_nonneg σ)).mpr fun i ↦ norm_le_pi_norm σ i.succ))
      (norm_le_pi_norm σ 0) (D := D) le_rfl z
  have hE_bnd := exp_liftedCascade_shift_le β s V hm (norm_nonneg σ) hK le_rfl (D := D) le_rfl z
  have hC₀ : 0 ≤ C₀ := add_nonneg hK0 (by positivity)
  calc |liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
        (fun q ↦ D q + cascadeShift V (σ 0) z q)| *
      Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
        (fun q ↦ D q + cascadeShift V (σ 0) z q))
      ≤ (C₀ + A * vecAbsSum z) * (Real.exp (m 0 * C₀) * prodExpAbs (m 0 * A) z) :=
        mul_le_mul hX_bnd hE_bnd (Real.exp_pos _).le
          (add_nonneg hC₀ (mul_nonneg (by dsimp only [A]; positivity) (vecAbsSum_nonneg z)))
    _ = Real.exp (m 0 * C₀) * (C₀ + A * vecAbsSum z) * prodExpAbs (m 0 * A) z := by ring

/-- Explicit uniform-in-`D` bound on `|liftedMDerivTerm|` depending only on `(β, s, V, m, σ)`. -/
lemma abs_liftedMDerivTerm_le {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m_lo M_m Mσ : ℝ} (hm_lo : 0 < m_lo) (hMσ : 0 ≤ Mσ) :
    ∃ B ≥ 0, ∀ (m : Fin r → ℝ), (∀ i, m_lo ≤ m i) → (∀ i, m i ≤ M_m) →
      ∀ (σ : Fin r → Fin N → ℝ), ‖σ‖ ≤ Mσ → ∀ (D : Fin l × Fin l → ℝ) (k : Fin r),
        |liftedMDerivTerm N l β s V r m σ D k| ≤ B := by
  induction r with
  | zero => exact ⟨0, le_rfl, fun _ _ _ _ _ _ k ↦ Fin.elim0 k⟩
  | succ r ih =>
    obtain ⟨B', hB', hB'_spec⟩ := ih
    set A : ℝ := |s * β| * Mσ * ‖V‖
    set Mm_nn : ℝ := max M_m 0
    set I_lo : ℝ := ∫ z : Fin N → ℝ, prodExpAbs (-(Mm_nn * A)) z ∂gaussVecCascade N
    set I_hi : ℝ := ∫ z : Fin N → ℝ, prodExpAbs (Mm_nn * A) z ∂gaussVecCascade N
    set I_vhi : ℝ :=
      ∫ z : Fin N → ℝ, vecAbsSum z * prodExpAbs (Mm_nn * A) z ∂gaussVecCascade N
    have hI_lo_pos : 0 < I_lo := integral_prodExpAbs_pos _
    have hI_hi_pos : 0 < I_hi := integral_prodExpAbs_pos _
    have hI_vhi_nn : 0 ≤ I_vhi :=
      integral_nonneg fun z ↦ mul_nonneg (vecAbsSum_nonneg z) (prodExpAbs_pos _ z).le
    set B₀ : ℝ :=
      m_lo⁻¹ * (m_lo⁻¹ * max |Real.log I_lo| |Real.log I_hi| + A * I_vhi / I_lo)
    refine ⟨max B₀ B', by positivity, fun m hm_l hm_u σ hσ D k ↦ ?_⟩
    have hm_pos : ∀ i, 0 < m i := fun i ↦ hm_lo.trans_le (hm_l i)
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    set σ' : Fin r → Fin N → ℝ := fun i ↦ σ i.succ
    have hm'_pos : ∀ i, 0 < m' i := fun i ↦ hm_pos i.succ
    have hσ'_norm : ‖σ'‖ ≤ Mσ :=
      (pi_norm_le_iff_of_nonneg hMσ).mpr fun i ↦ (norm_le_pi_norm σ i.succ).trans hσ
    have hσ0_norm : ‖σ 0‖ ≤ Mσ := (norm_le_pi_norm σ 0).trans hσ
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [liftedMDerivTerm_succ, Fin.cases_zero]
      dsimp only
      set C : ℝ := liftedCascade N l β s V r m' σ' D
      set E := ∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r m' σ'
        (fun q ↦ D q + cascadeShift V (σ 0) z q)) ∂gaussVecCascade N
      set Y := ∫ z : Fin N → ℝ, liftedCascade N l β s V r m' σ'
        (fun q ↦ D q + cascadeShift V (σ 0) z q) *
        Real.exp (m 0 * liftedCascade N l β s V r m' σ'
          (fun q ↦ D q + cascadeShift V (σ 0) z q)) ∂gaussVecCascade N
      have hE_pos : 0 < E := integral_exp_liftedCascade_pos β s V hm_pos σ D
      have hE_int : Integrable (fun z ↦ Real.exp (m 0 * liftedCascade N l β s V r m' σ'
          (fun q ↦ D q + cascadeShift V (σ 0) z q))) (gaussVecCascade N) :=
        integrable_exp_liftedCascade β s V hm_pos σ D
      have hY_int : Integrable (fun z ↦ liftedCascade N l β s V r m' σ'
          (fun q ↦ D q + cascadeShift V (σ 0) z q) *
          Real.exp (m 0 * liftedCascade N l β s V r m' σ'
            (fun q ↦ D q + cascadeShift V (σ 0) z q))) (gaussVecCascade N) :=
        integrable_cascade_mul_exp β s V hm_pos σ D
      have hX_diff (z : Fin N → ℝ) :
          |liftedCascade N l β s V r m' σ' (fun q ↦ D q + cascadeShift V (σ 0) z q) - C| ≤
            A * vecAbsSum z := by
        have h1 := abs_liftedCascade_sub_le β s V hm'_pos σ'
          (fun q ↦ D q + cascadeShift V (σ 0) z q) D
        have hsub : (fun q ↦ D q + cascadeShift V (σ 0) z q) - D =
            fun q ↦ cascadeShift V (σ 0) z q := by ext q; simp
        rw [hsub] at h1
        have h2 : |s * β| * ‖fun q ↦ cascadeShift V (σ 0) z q‖ ≤ A * vecAbsSum z := by
          refine (mul_le_mul_of_nonneg_left (norm_cascadeShift_le V (σ 0) z)
            (abs_nonneg (s * β))).trans ?_
          dsimp only [A]
          rw [← mul_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ0_norm (abs_nonneg _))
              (norm_nonneg V)) (vecAbsSum_nonneg z)
        exact h1.trans h2
      have hm0_le : m 0 ≤ Mm_nn := (hm_u 0).trans (le_max_left _ _)
      have hE_lo : Real.exp (m 0 * C) * I_lo ≤ E := by
        dsimp only [I_lo, E]; rw [← integral_const_mul]
        refine integral_mono ((integrable_prodExpAbs _).const_mul _) hE_int fun z ↦ ?_
        rw [prodExpAbs_eq_exp, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 := neg_le_of_abs_le (hX_diff z)
        have h2 : -(Mm_nn * A) * vecAbsSum z ≤ -(m 0 * A) * vecAbsSum z := by
          have : m 0 * A * vecAbsSum z ≤ Mm_nn * A * vecAbsSum z :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm0_le (by positivity))
              (vecAbsSum_nonneg z)
          linarith
        nlinarith [hm_pos 0]
      have hE_hi : E ≤ Real.exp (m 0 * C) * I_hi := by
        dsimp only [I_hi, E]; rw [← integral_const_mul]
        refine integral_mono hE_int ((integrable_prodExpAbs _).const_mul _) fun z ↦ ?_
        rw [prodExpAbs_eq_exp, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 := (le_abs_self _).trans (hX_diff z)
        have h2 : m 0 * A * vecAbsSum z ≤ Mm_nn * A * vecAbsSum z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm0_le (by positivity))
            (vecAbsSum_nonneg z)
        nlinarith [hm_pos 0]
      have hF_diff : |liftedCascade N l β s V (r + 1) m σ D - C| ≤
          m_lo⁻¹ * max |Real.log I_lo| |Real.log I_hi| := by
        rw [liftedCascade_succ]
        have heq : (m 0)⁻¹ * Real.log E - C = (m 0)⁻¹ * (Real.log E - m 0 * C) := by
          field_simp [(hm_pos 0).ne']
        rw [heq, abs_mul, abs_of_pos (inv_pos.mpr (hm_pos 0))]
        refine mul_le_mul (inv_anti₀ hm_lo (hm_l 0)) (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg _)
          (inv_nonneg.mpr hm_lo.le)
        · have hl := Real.log_le_log (mul_pos (Real.exp_pos _) hI_lo_pos) hE_lo
          rw [Real.log_mul (Real.exp_ne_zero _) hI_lo_pos.ne', Real.log_exp] at hl
          linarith [neg_abs_le (Real.log I_lo), le_max_left |Real.log I_lo| |Real.log I_hi|]
        · have hu := Real.log_le_log hE_pos hE_hi
          rw [Real.log_mul (Real.exp_ne_zero _) hI_hi_pos.ne', Real.log_exp] at hu
          linarith [le_abs_self (Real.log I_hi), le_max_right |Real.log I_lo| |Real.log I_hi|]
      have hY_diff : |Y / E - C| ≤ A * I_vhi / I_lo := by
        have hYC : Y - C * E = ∫ z : Fin N → ℝ,
            (liftedCascade N l β s V r m' σ' (fun q ↦ D q + cascadeShift V (σ 0) z q) - C) *
              Real.exp (m 0 * liftedCascade N l β s V r m' σ'
                (fun q ↦ D q + cascadeShift V (σ 0) z q)) ∂gaussVecCascade N := by
          have hsub := integral_sub hY_int (hE_int.const_mul C)
          rw [integral_const_mul] at hsub; rw [← hsub]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only; ring
        have hnum : |Y - C * E| ≤ Real.exp (m 0 * C) * (A * I_vhi) := by
          rw [hYC, ← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          dsimp only [I_vhi]; rw [← integral_const_mul, ← integral_const_mul]
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (((integrable_vecAbsSum_mul_prodExpAbs _).const_mul _).const_mul _)
            (ae_of_all _ fun z ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), prodExpAbs_eq_exp]
          have hE_z : Real.exp (m 0 * liftedCascade N l β s V r m' σ'
              (fun q ↦ D q + cascadeShift V (σ 0) z q)) ≤
              Real.exp (m 0 * C) * Real.exp (Mm_nn * A * vecAbsSum z) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have h1 := (le_abs_self _).trans (hX_diff z)
            have h2 : m 0 * A * vecAbsSum z ≤ Mm_nn * A * vecAbsSum z :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm0_le (by positivity))
                (vecAbsSum_nonneg z)
            nlinarith [hm_pos 0]
          calc |liftedCascade N l β s V r m' σ'
                (fun q ↦ D q + cascadeShift V (σ 0) z q) - C| *
              Real.exp (m 0 * liftedCascade N l β s V r m' σ'
                (fun q ↦ D q + cascadeShift V (σ 0) z q))
              ≤ (A * vecAbsSum z) * (Real.exp (m 0 * C) * Real.exp (Mm_nn * A * vecAbsSum z)) :=
                mul_le_mul (hX_diff z) hE_z (Real.exp_pos _).le
                  (mul_nonneg (by dsimp only [A]; positivity) (vecAbsSum_nonneg z))
            _ = Real.exp (m 0 * C) * (A * (vecAbsSum z * Real.exp (Mm_nn * A * vecAbsSum z))) := by
                ring
        have heq_YC : Y / E - C = (Y - C * E) / E := by field_simp [hE_pos.ne']
        rw [heq_YC, abs_div, abs_of_pos hE_pos]
        calc |Y - C * E| / E
            ≤ (Real.exp (m 0 * C) * (A * I_vhi)) / (Real.exp (m 0 * C) * I_lo) :=
              div_le_div₀ (by positivity) hnum (mul_pos (Real.exp_pos _) hI_lo_pos) hE_lo
          _ = A * I_vhi / I_lo := by rw [mul_div_mul_left _ _ (Real.exp_ne_zero _)]
      have hsplit : -(m 0)⁻¹ * liftedCascade N l β s V (r + 1) m σ D + (m 0)⁻¹ * (Y / E) =
          (m 0)⁻¹ * ((Y / E - C) - (liftedCascade N l β s V (r + 1) m σ D - C)) := by ring
      rw [hsplit, abs_mul, abs_of_pos (inv_pos.mpr (hm_pos 0))]
      refine ((mul_le_mul (inv_anti₀ hm_lo (hm_l 0))
        ((abs_sub _ _).trans (add_le_add hY_diff hF_diff)) (abs_nonneg _)
        (inv_nonneg.mpr hm_lo.le)).trans_eq (by dsimp only [B₀]; ring)).trans (le_max_left _ _)
    · rw [liftedMDerivTerm_succ, Fin.cases_succ, liftedReweight_def]
      have hE_pos : 0 < ∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r m' σ'
          (fun q ↦ D q + cascadeShift V (σ 0) z q)) ∂gaussVecCascade N :=
        integral_exp_liftedCascade_pos β s V hm_pos σ D
      have hE_int : Integrable (fun z ↦ Real.exp (m 0 * liftedCascade N l β s V r m' σ'
          (fun q ↦ D q + cascadeShift V (σ 0) z q))) (gaussVecCascade N) :=
        integrable_exp_liftedCascade β s V hm_pos σ D
      have hnum_bnd : |∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r m' σ'
          (fun q ↦ D q + cascadeShift V (σ 0) z q)) *
          liftedMDerivTerm N l β s V r m' σ'
            (fun q ↦ D q + cascadeShift V (σ 0) z q) j ∂gaussVecCascade N| ≤
          B' * ∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r m' σ'
            (fun q ↦ D q + cascadeShift V (σ 0) z q)) ∂gaussVecCascade N := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hE_int.const_mul B') (ae_of_all _ fun z ↦ ?_)
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm B']
        exact mul_le_mul_of_nonneg_left
          (hB'_spec m' (fun i ↦ hm_l i.succ) (fun i ↦ hm_u i.succ) σ' hσ'_norm _ j)
          (Real.exp_pos _).le
      rw [abs_div, abs_of_pos hE_pos, div_le_iff₀ hE_pos]
      exact hnum_bnd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hE_pos.le)

/-- Continuity of `(σ, D) ↦ liftedMDerivTerm N l β s V r m σ D k` for fixed positive `m`. -/
lemma continuous_liftedMDerivTerm {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i) (k : Fin r) :
    Continuous (fun q : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedMDerivTerm N l β s V r m q.1 q.2 k) := by
  induction r with
  | zero => exact Fin.elim0 k
  | succ r ih =>
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · have hcont_Y : Continuous (fun q : (Fin (r + 1) → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
          ∫ z : Fin N → ℝ, liftedCascade N l β s V r m' (fun i ↦ q.1 i.succ)
            (fun p ↦ q.2 p + cascadeShift V (q.1 0) z p) *
            Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ q.1 i.succ)
              (fun p ↦ q.2 p + cascadeShift V (q.1 0) z p)) ∂gaussVecCascade N) := by
        rw [continuous_iff_continuousAt]; intro q₀
        set M : ℝ := ‖q₀.1‖ + 1
        set R : ℝ := ‖q₀.2‖ + 1
        obtain ⟨K, hK0, hKbnd⟩ :=
          exists_bound_liftedCascade_zero β s V hm' (by positivity : 0 ≤ M)
        set C₀ : ℝ := K + |s * β| * R
        set A : ℝ := |s * β| * M * ‖V‖
        have hX_cont := continuous_liftedCascade_shift β s V hm
        have hcont_z : ∀ z, ContinuousAt
            (fun q : (Fin (r + 1) → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
              liftedCascade N l β s V r m' (fun i ↦ q.1 i.succ)
                (fun p ↦ q.2 p + cascadeShift V (q.1 0) z p) *
              Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ q.1 i.succ)
                (fun p ↦ q.2 p + cascadeShift V (q.1 0) z p))) q₀ := fun z ↦ by
          have hz : Continuous (fun q : (Fin (r + 1) → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
              liftedCascade N l β s V r m' (fun i ↦ q.1 i.succ)
                (fun p ↦ q.2 p + cascadeShift V (q.1 0) z p)) :=
            hX_cont.comp (continuous_id.prodMk continuous_const)
          exact (hz.mul (Real.continuous_exp.comp (continuous_const.mul hz))).continuousAt
        have hdom_int : Integrable (fun z : Fin N → ℝ ↦
            Real.exp (m 0 * C₀) * (C₀ + A * vecAbsSum z) * prodExpAbs (m 0 * A) z)
            (gaussVecCascade N) := by
          have h1 : Integrable (fun z : Fin N → ℝ ↦
              Real.exp (m 0 * C₀) * C₀ * prodExpAbs (m 0 * A) z +
                Real.exp (m 0 * C₀) * A * (vecAbsSum z * prodExpAbs (m 0 * A) z))
              (gaussVecCascade N) :=
            ((integrable_prodExpAbs (m 0 * A)).const_mul (Real.exp (m 0 * C₀) * C₀)).add
              ((integrable_vecAbsSum_mul_prodExpAbs (m 0 * A)).const_mul (Real.exp (m 0 * C₀) * A))
          refine h1.congr (ae_of_all _ fun z ↦ ?_); ring
        refine continuousAt_of_dominated (bound := fun z ↦
            Real.exp (m 0 * C₀) * (C₀ + A * vecAbsSum z) * prodExpAbs (m 0 * A) z)
          (Eventually.of_forall fun q ↦ ?_) ?_ hdom_int (ae_of_all _ hcont_z)
        · have hz := hX_cont.comp ((continuous_const (y := q)).prodMk continuous_id)
          exact (hz.mul (Real.continuous_exp.comp (continuous_const.mul hz))).aestronglyMeasurable
        · filter_upwards [Metric.ball_mem_nhds q₀ zero_lt_one] with q hq
          rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff] at hq
          have hq1' : ‖q.1 - q₀.1‖ < 1 := hq.1
          have hq2' : ‖q.2 - q₀.2‖ < 1 := hq.2
          have hq1 : ‖q.1‖ ≤ M :=
            (norm_le_norm_sub_add q.1 q₀.1).trans (by dsimp only [M]; linarith)
          have hq2 : ‖q.2‖ ≤ R :=
            (norm_le_norm_sub_add q.2 q₀.2).trans (by dsimp only [R]; linarith)
          refine ae_of_all _ fun z ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hK' : |liftedCascade N l β s V r m' (fun i ↦ q.1 i.succ)
              (fun p ↦ q.2 p + cascadeShift V (q.1 0) z p)| ≤ C₀ + A * vecAbsSum z :=
            abs_shift_of_lip β s V (abs_liftedCascade_sub_le β s V hm' _)
              (hKbnd (fun i ↦ q.1 i.succ)
                ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
                  (norm_le_pi_norm q.1 i.succ).trans hq1))
              ((norm_le_pi_norm q.1 0).trans hq1) (D := q.2) hq2 z
          have hE := exp_liftedCascade_shift_le β s V hm (by positivity : 0 ≤ M)
            (fun σ'' hσ'' ↦ hKbnd σ'' hσ'') hq1 hq2 z
          have hC₀ : 0 ≤ C₀ := add_nonneg hK0 (by dsimp only [R]; positivity)
          dsimp only [A]
          calc |liftedCascade N l β s V r m' (fun i ↦ q.1 i.succ)
                (fun p ↦ q.2 p + cascadeShift V (q.1 0) z p)| *
              Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ q.1 i.succ)
                (fun p ↦ q.2 p + cascadeShift V (q.1 0) z p))
              ≤ (C₀ + |s * β| * M * ‖V‖ * vecAbsSum z) *
                  (Real.exp (m 0 * C₀) * prodExpAbs (m 0 * (|s * β| * M * ‖V‖)) z) :=
                mul_le_mul (by simpa only [A] using hK') (by simpa only [R, C₀] using hE)
                  (Real.exp_pos _).le
                  (add_nonneg hC₀ (mul_nonneg (by positivity) (vecAbsSum_nonneg z)))
            _ = Real.exp (m 0 * C₀) * (C₀ + |s * β| * M * ‖V‖ * vecAbsSum z) *
                  prodExpAbs (m 0 * (|s * β| * M * ‖V‖)) z := by ring
      have hcont_E := continuous_integral_exp_liftedCascade β s V hm
      have heq : (fun q : (Fin (r + 1) → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
          liftedMDerivTerm N l β s V (r + 1) m q.1 q.2 0) =
          fun q ↦ -(m 0)⁻¹ * liftedCascade N l β s V (r + 1) m q.1 q.2 +
            (m 0)⁻¹ * ((∫ z, liftedCascade N l β s V r m' (fun i ↦ q.1 i.succ)
              (fun p ↦ q.2 p + cascadeShift V (q.1 0) z p) *
              Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ q.1 i.succ)
                (fun p ↦ q.2 p + cascadeShift V (q.1 0) z p)) ∂gaussVecCascade N) /
              (∫ z, Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ q.1 i.succ)
                (fun p ↦ q.2 p + cascadeShift V (q.1 0) z p)) ∂gaussVecCascade N)) := by
        ext q; rw [liftedMDerivTerm_succ, Fin.cases_zero]
      rw [heq]
      refine (continuous_const.mul (continuous_liftedCascade β s V hm)).add
        (continuous_const.mul ?_)
      exact hcont_Y.div hcont_E fun q ↦ (integral_exp_liftedCascade_pos β s V hm q.1 q.2).ne'
    · rw [continuous_iff_continuousAt]; intro q₀
      set M : ℝ := ‖q₀.1‖ + 1; have hM : 0 ≤ M := by positivity
      have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨j, Finset.mem_univ j⟩
      set m_lo : ℝ := (Finset.univ : Finset (Fin r)).inf' hne m'
      set M_m : ℝ := (Finset.univ : Finset (Fin r)).sup' hne m'
      have hm_lo : 0 < m_lo := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hm' i
      have hm_l : ∀ i, m_lo ≤ m' i := fun i ↦ Finset.inf'_le m' (Finset.mem_univ i)
      have hm_u : ∀ i, m' i ≤ M_m := fun i ↦ Finset.le_sup' m' (Finset.mem_univ i)
      obtain ⟨B, _, hB⟩ := abs_liftedMDerivTerm_le (N := N) (l := l) (r := r) β s V hm_lo hM
      obtain ⟨K, _, hK⟩ := exists_bound_liftedCascade_zero β s V hm' hM
      set R₀ : ℝ := K + |s * β| * (‖q₀.2‖ + 1)
      have hX_cont := continuous_liftedCascade_shift β s V hm
      have hY_cont := continuous_comp_shift V
        (G := fun σ' D' ↦ liftedMDerivTerm N l β s V r m' σ' D' j) (ih hm' j)
      have hNum_cont : ContinuousAt
          (fun q : (Fin (r + 1) → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
            ∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ q.1 i.succ)
              (fun p ↦ q.2 p + cascadeShift V (q.1 0) z p)) *
            liftedMDerivTerm N l β s V r m' (fun i ↦ q.1 i.succ)
              (fun p ↦ q.2 p + cascadeShift V (q.1 0) z p) j ∂gaussVecCascade N) q₀ := by
        refine continuousAt_of_dominated
          (bound := fun z ↦ Real.exp (m 0 * R₀) * B * prodExpAbs (m 0 * (|s * β| * M * ‖V‖)) z)
          (Eventually.of_forall fun q ↦ ((Real.continuous_exp.comp (continuous_const.mul
            (hX_cont.comp ((continuous_const (y := q)).prodMk continuous_id)))).mul
            (hY_cont.comp ((continuous_const (y := q)).prodMk continuous_id))).aestronglyMeasurable)
          ?_ ((integrable_prodExpAbs _).const_mul _) (ae_of_all _ fun z ↦
            ((Real.continuous_exp.comp (continuous_const.mul
              (hX_cont.comp (continuous_id.prodMk continuous_const)))).mul
              (hY_cont.comp (continuous_id.prodMk continuous_const))).continuousAt)
        filter_upwards [Metric.ball_mem_nhds q₀ zero_lt_one] with q hq
        rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff] at hq
        have hq1' : ‖q.1 - q₀.1‖ < 1 := hq.1
        have hq2' : ‖q.2 - q₀.2‖ < 1 := hq.2
        have hσ : ‖q.1‖ ≤ M := (norm_le_norm_sub_add q.1 q₀.1).trans (by dsimp only [M]; linarith)
        have hD : ‖q.2‖ ≤ ‖q₀.2‖ + 1 := (norm_le_norm_sub_add q.2 q₀.2).trans (by linarith)
        have hσ' : ‖fun i : Fin r ↦ q.1 i.succ‖ ≤ M :=
          (pi_norm_le_iff_of_nonneg hM).mpr fun i ↦ (norm_le_pi_norm q.1 i.succ).trans hσ
        refine ae_of_all _ fun z ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (exp_liftedCascade_shift_le β s V hm hM hK hσ hD z)
          (hB m' hm_l hm_u _ hσ' _ j) (abs_nonneg _)
          (mul_pos (Real.exp_pos _) (prodExpAbs_pos _ z)).le).trans_eq (by ring)
      have heq : (fun q : (Fin (r + 1) → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
          liftedMDerivTerm N l β s V (r + 1) m q.1 q.2 j.succ) =
          fun q ↦ (∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r m'
              (fun i ↦ q.1 i.succ) (fun p ↦ q.2 p + cascadeShift V (q.1 0) z p)) *
            liftedMDerivTerm N l β s V r m' (fun i ↦ q.1 i.succ)
              (fun p ↦ q.2 p + cascadeShift V (q.1 0) z p) j ∂gaussVecCascade N) /
            (∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r m'
              (fun i ↦ q.1 i.succ) (fun p ↦ q.2 p + cascadeShift V (q.1 0) z p))
              ∂gaussVecCascade N) := by
        ext q; rw [liftedMDerivTerm_succ, Fin.cases_succ, liftedReweight_def]
      rw [heq]
      exact hNum_cont.div (continuous_integral_exp_liftedCascade β s V hm).continuousAt
        (integral_exp_liftedCascade_pos β s V hm q₀.1 q₀.2).ne'

end Papers.arxiv_2311_18106
