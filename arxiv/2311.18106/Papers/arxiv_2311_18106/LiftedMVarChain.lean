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

public import Papers.arxiv_2311_18106.LiftedParametricChain

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Parametric `m`-Chain Rule and Quenched Gaussian IBP for `liftedCascade`

Establishes the joint chain rule `hasDerivAt_liftedCascade_m_comp` when the Parisi exponent
vector `m`, Gaussian amplitudes `σ`, and base energy table `D` all vary differentiably on an open
ball, together with the coordinate derivative `hasDerivAt_liftedCascade_m_coord` and the outer
quenched Gaussian integration-by-parts formula `hasDerivAt_integral_liftedCascade_m_ibp`, all
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18106.hasDerivAt_liftedCascade_m_comp`: joint `(m, σ, D)` chain rule for
  `liftedCascade`.
- `Papers.arxiv_2311_18106.hasDerivAt_liftedCascade_m_coord`: partial derivative of
  `liftedCascade` with respect to `m k`.
- `Papers.arxiv_2311_18106.hasDerivAt_integral_liftedCascade_m_ibp`: outer quenched Gaussian
  IBP derivative when `(m, a, σ, D)` all vary differentiably.

## Source correspondence

Supports Section 3, stationarity system, and Theorem 3 of `genprovrsb.tex` (`arXiv:2311.18106v1`).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_18106

/-! ### 1. Local Uniform Bounds and Dominated Differentiation on Balls -/

private lemma prodExpAbs_zero_m {N : ℕ} (z : Fin N → ℝ) : prodExpAbs 0 z = 1 := by
  simp [prodExpAbs_eq_exp]

private lemma abs_le_of_hasDerivAt_ball_m {f f' : ℝ → ℝ} {t₀ η C : ℝ} (hη : 0 < η)
    (hf : ∀ t ∈ Metric.ball t₀ η, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Metric.ball t₀ η, |f' t| ≤ C) :
    ∀ t ∈ Metric.ball t₀ η, |f t| ≤ |f t₀| + η * C := by
  intro t ht
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hf' t₀ (Metric.mem_ball_self hη))
  have hMV := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hf s hs).hasDerivWithinAt)
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using hf' s hs)
    (convex_ball t₀ η) (Metric.mem_ball_self hη) ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hMV
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have hle : |f t - f t₀| ≤ η * C :=
    hMV.trans ((mul_le_mul_of_nonneg_left ht.le hC0).trans_eq (mul_comm C η))
  linarith [abs_sub_abs_le_abs_sub (f t) (f t₀)]

private lemma hasDerivAt_cascadeShift_m {N l : ℕ} (V : Fin N → Fin l × Fin l → ℝ)
    {a : ℝ → Fin N → ℝ} {a' : Fin N → ℝ} {t : ℝ} (z : Fin N → ℝ) (q : Fin l × Fin l)
    (ha : ∀ α, HasDerivAt (fun u ↦ a u α) (a' α) t) :
    HasDerivAt (fun u ↦ cascadeShift V (a u) z q) (cascadeShift V a' z q) t := by
  simp only [cascadeShift_def]
  exact HasDerivAt.fun_sum fun α _ ↦
    (((ha α).mul_const (V α q)).mul_const (z α)).congr_deriv (by ring)

private lemma integral_add₄_m {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ z, (f₁ z + f₂ z + f₃ z + f₄ z) ∂μ =
      (∫ z, f₁ z ∂μ) + (∫ z, f₂ z ∂μ) + (∫ z, f₃ z ∂μ) + ∫ z, f₄ z ∂μ := by
  rw [integral_add (f := fun z ↦ f₁ z + f₂ z + f₃ z) (g := f₄) ((h₁.add h₂).add h₃) h₄,
    integral_add (f := fun z ↦ f₁ z + f₂ z) (g := f₃) (h₁.add h₂) h₃,
    integral_add (f := f₁) (g := f₂) h₁ h₂]

private lemma abs_mPad_le {r : ℕ} {m : Fin r → ℝ} {m_lo M_m : ℝ} (hm_lo : 0 < m_lo)
    (hm_l : ∀ i, m_lo ≤ m i) (hm_u : ∀ i, m i ≤ M_m) (k : ℕ) :
    |mPad m k| ≤ max M_m 1 := by
  by_cases hk : k < r
  · rw [mPad_lt m hk]
    have hpos : 0 ≤ m ⟨k, hk⟩ := hm_lo.le.trans (hm_l _)
    rw [abs_of_nonneg hpos]
    exact (hm_u _).trans (le_max_left _ _)
  · rw [mPad_ge m (not_lt.mp hk), abs_one]
    exact le_max_right _ _

private lemma abs_parisiDeltaM_le {r : ℕ} {m : Fin r → ℝ} {m_lo M_m : ℝ} (hm_lo : 0 < m_lo)
    (hm_l : ∀ i, m_lo ≤ m i) (hm_u : ∀ i, m i ≤ M_m) (c : Fin (r + 1)) :
    |parisiDeltaM r m c| ≤ 2 * max M_m 1 := by
  rw [parisiDeltaM_def]
  split_ifs
  · rw [sub_zero]
    calc |mPad m c.val| ≤ max M_m 1 := abs_mPad_le hm_lo hm_l hm_u c.val
      _ ≤ 2 * max M_m 1 := by linarith [le_max_right M_m 1]
  · exact ((abs_sub _ _).trans (add_le_add (abs_mPad_le hm_lo hm_l hm_u c.val)
      (abs_mPad_le hm_lo hm_l hm_u (c.val - 1)))).trans_eq (by ring)

private lemma hasDerivAt_integral_gaussVecCascade_ball {N : ℕ}
    {F F' : ℝ → (Fin N → ℝ) → ℝ} {t₀ η t C c : ℝ} (ht : t ∈ Metric.ball t₀ η)
    (hF_cont : ∀ s ∈ Metric.ball t₀ η, Continuous (F s))
    (hFt_int : Integrable (F t) (gaussVecCascade N))
    (hF'_cont : Continuous (F' t))
    (h_diff : ∀ z, ∀ s ∈ Metric.ball t₀ η, HasDerivAt (fun u ↦ F u z) (F' s z) s)
    (h_bnd : ∀ z, ∀ s ∈ Metric.ball t₀ η,
      |F' s z| ≤ C * (1 + vecAbsSum z) * prodExpAbs c z) :
    HasDerivAt (fun s ↦ ∫ z, F s z ∂gaussVecCascade N)
      (∫ z, F' t z ∂gaussVecCascade N) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds ht)
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht)
      fun s hs ↦ (hF_cont s hs).aestronglyMeasurable)
    hFt_int hF'_cont.aestronglyMeasurable (ae_of_all _ fun z s hs ↦ ?_)
    (((integrable_prodExpAbs c).add (integrable_vecAbsSum_mul_prodExpAbs c)).const_mul C)
    (ae_of_all _ h_diff)).2
  rw [Real.norm_eq_abs]; exact (h_bnd z s hs).trans_eq (by dsimp only [Pi.add_apply]; ring)

/-! ### 2. Joint `(m, σ, D)` Chain Rule and Coordinate Derivative for `liftedCascade` -/

/-- Joint chain rule for `liftedCascade N l β s V r (m u) (σ u) (D u)` along differentiable
curves `(m, σ, D)` on `Metric.ball t₀ η` with uniform positive bounds `m_lo ≤ m u i ≤ M_m` and
uniform derivative bounds. -/
theorem hasDerivAt_liftedCascade_m_comp {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ)
    {m m' : ℝ → Fin r → ℝ} {σ σ' : ℝ → Fin r → Fin N → ℝ}
    {D D' : ℝ → Fin l × Fin l → ℝ} {t₀ η m_lo M_m : ℝ} (hη : 0 < η) (hm_lo : 0 < m_lo)
    (hm_lo_le : ∀ t ∈ Metric.ball t₀ η, ∀ i, m_lo ≤ m t i)
    (hm_le_M : ∀ t ∈ Metric.ball t₀ η, ∀ i, m t i ≤ M_m)
    (hm : ∀ i, ∀ t ∈ Metric.ball t₀ η, HasDerivAt (fun u ↦ m u i) (m' t i) t)
    (hσ : ∀ p α, ∀ t ∈ Metric.ball t₀ η, HasDerivAt (fun u ↦ σ u p α) (σ' t p α) t)
    (hD : ∀ q, ∀ t ∈ Metric.ball t₀ η, HasDerivAt (fun u ↦ D u q) (D' t q) t)
    (hm'_bnd : ∃ C, ∀ t ∈ Metric.ball t₀ η, ∀ i, |m' t i| ≤ C)
    (hσ'_bnd : ∃ C, ∀ t ∈ Metric.ball t₀ η, ∀ p α, |σ' t p α| ≤ C)
    (hD'_bnd : ∃ C, ∀ t ∈ Metric.ball t₀ η, ∀ q, |D' t q| ≤ C) :
    ∀ t ∈ Metric.ball t₀ η,
      HasDerivAt (fun u ↦ liftedCascade N l β s V r (m u) (σ u) (D u))
        (s * β * liftedExpect N l β s V r (m t) (σ t) (D t) (D' t) +
          (∑ p : Fin r, ∑ α : Fin N,
            σ' t p α * liftedZDerivTerm N l β s V r (m t) (σ t) (D t) p α) +
          (∑ k : Fin r, m' t k * liftedMDerivTerm N l β s V r (m t) (σ t) (D t) k)) t := by
  induction r generalizing D D' with
  | zero =>
    intro t ht
    simp only [liftedCascade_zero, liftedExpect_zero, Fin.sum_univ_zero, add_zero]
    exact hasDerivAt_liftedLogZ_comp β s fun q ↦ hD q t ht
  | succ r ih =>
    intro t ht
    obtain ⟨Cm', hCm'⟩ := hm'_bnd
    obtain ⟨Cσ', hCσ'⟩ := hσ'_bnd
    obtain ⟨CD', hCD'⟩ := hD'_bnd
    set Cm : ℝ := max Cm' 0
    set Cσ : ℝ := max Cσ' 0
    have hCm0 : 0 ≤ Cm := le_max_right _ _
    have hCσ0 : 0 ≤ Cσ := le_max_right _ _
    have hCm_le : ∀ u ∈ Metric.ball t₀ η, ∀ i, |m' u i| ≤ Cm :=
      fun u hu i ↦ (hCm' u hu i).trans (le_max_left _ _)
    have hCσ_le : ∀ u ∈ Metric.ball t₀ η, ∀ p α, |σ' u p α| ≤ Cσ :=
      fun u hu p α ↦ (hCσ' u hu p α).trans (le_max_left _ _)
    have hCD'0 : 0 ≤ CD' := (abs_nonneg _).trans
      (hCD' t₀ (Metric.mem_ball_self hη) (⟨0, NeZero.pos l⟩, ⟨0, NeZero.pos l⟩))
    have hm_pos : ∀ u ∈ Metric.ball t₀ η, ∀ i, 0 < m u i :=
      fun u hu i ↦ hm_lo.trans_le (hm_lo_le u hu i)
    have hmt_pos : ∀ i, 0 < m t i := hm_pos t ht
    set mt_sub : Fin r → ℝ := fun i ↦ m t i.succ
    have hmt_sub_pos : ∀ i, 0 < mt_sub i := fun i ↦ hmt_pos i.succ
    set Mσ : ℝ := ‖σ t₀‖ + η * Cσ
    set MD : ℝ := ‖D t₀‖ + η * CD'
    have hMσ : 0 ≤ Mσ := by positivity
    have hMD : 0 ≤ MD := by positivity
    have hσ_bnd : ∀ u ∈ Metric.ball t₀ η, ‖σ u‖ ≤ Mσ := fun u hu ↦
      (pi_norm_le_iff_of_nonneg hMσ).mpr fun p ↦
        (pi_norm_le_iff_of_nonneg hMσ).mpr fun α ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_le_of_hasDerivAt_ball_m hη (hσ p α) (fun v hv ↦ hCσ_le v hv p α) u hu).trans
            (add_le_add ((Real.norm_eq_abs (σ t₀ p α)) ▸
              (norm_le_pi_norm (σ t₀ p) α).trans (norm_le_pi_norm (σ t₀) p)) le_rfl)
    have hD_bnd : ∀ u ∈ Metric.ball t₀ η, ‖D u‖ ≤ MD := fun u hu ↦
      (pi_norm_le_iff_of_nonneg hMD).mpr fun q ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_le_of_hasDerivAt_ball_m hη (hD q) (fun v hv ↦ hCD' v hv q) u hu).trans
          (add_le_add ((Real.norm_eq_abs (D t₀ q)) ▸ norm_le_pi_norm (D t₀) q) le_rfl)
    obtain ⟨K, hK0, hK⟩ := exists_bound_liftedCascade_m_zero (N := N) (l := l) (r := r)
      β s V hm_lo hMσ
    obtain ⟨Bm, hBm0, hBm⟩ := abs_liftedMDerivTerm_le (N := N) (l := l) (r := r)
      β s V hm_lo hMσ
    set Mm_nn : ℝ := max M_m 0
    have hMm0 : 0 ≤ Mm_nn := le_max_right _ _
    set X : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦
      liftedCascade N l β s V r (fun i ↦ m u i.succ) (fun i ↦ σ u i.succ)
        (fun q ↦ D u q + cascadeShift V (σ u 0) z q)
    set E : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦ Real.exp (m u 0 * X u z)
    set YΔ : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦
      s * β * liftedExpect N l β s V r (fun i ↦ m u i.succ) (fun i ↦ σ u i.succ)
        (fun q ↦ D u q + cascadeShift V (σ u 0) z q)
        (fun q ↦ D' u q + cascadeShift V (σ' u 0) z q) +
      (∑ q : Fin r, ∑ α : Fin N, σ' u q.succ α * liftedZDerivTerm N l β s V r
        (fun i ↦ m u i.succ) (fun i ↦ σ u i.succ)
        (fun p ↦ D u p + cascadeShift V (σ u 0) z p) q α) +
      (∑ k : Fin r, m' u k.succ * liftedMDerivTerm N l β s V r (fun i ↦ m u i.succ)
        (fun i ↦ σ u i.succ) (fun p ↦ D u p + cascadeShift V (σ u 0) z p) k)
    set E' : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦ E u z * (m' u 0 * X u z + m u 0 * YΔ u z)
    set C₀ : ℝ := K + |s * β| * MD
    set A : ℝ := |s * β| * Mσ * ‖V‖
    set C_Z : ℝ := |s * β ^ 2| * Mσ * ‖V‖ ^ 2 *
      (1 + |s - 1| + |s| * ((r + 1 : ℕ) : ℝ) * (2 * max M_m 1))
    set C_Y : ℝ := |s * β| * (CD' + Cσ * ‖V‖) + (r : ℝ) * (N : ℝ) * (Cσ * C_Z) +
      (r : ℝ) * (Cm * Bm)
    set C_tot : ℝ := Cm * (C₀ + A) + Mm_nn * C_Y
    have hlin_split (z : Fin N → ℝ) (D₀ : Fin l × Fin l → ℝ) :
        liftedExpect N l β s V r mt_sub (fun i ↦ σ t i.succ) D₀
          (fun q ↦ cascadeShift V (σ' t 0) z q) =
        ∑ α : Fin N, σ' t 0 α * (z α *
          liftedExpect N l β s V r mt_sub (fun i ↦ σ t i.succ) D₀ (V α)) := by
      have harg : (fun q ↦ cascadeShift V (σ' t 0) z q) =
          fun q ↦ ∑ α : Fin N, (σ' t 0 α * z α) * V α q := by
        ext q; simp only [cascadeShift_def]; exact Finset.sum_congr rfl fun α _ ↦ by ring
      rw [harg, liftedExpect_finsetSum β s V hmt_sub_pos]
      exact Finset.sum_congr rfl fun α _ ↦ by rw [liftedExpect_smul]; ring
    have hE'_cont : Continuous (E' t) := by
      have hX_t : Continuous (X t) := continuous_z_shift V (σ t 0) (D t)
        ((continuous_liftedCascade β s V hmt_sub_pos).comp (continuous_const.prodMk continuous_id))
      have hE_t : Continuous (E t) := Real.continuous_exp.comp (continuous_const.mul hX_t)
      have hY1 : Continuous (fun z : Fin N → ℝ ↦
          s * β * liftedExpect N l β s V r mt_sub (fun i ↦ σ t i.succ)
            (fun q ↦ D t q + cascadeShift V (σ t 0) z q)
            (fun q ↦ D' t q + cascadeShift V (σ' t 0) z q)) := by
        have heq : (fun z : Fin N → ℝ ↦ liftedExpect N l β s V r mt_sub (fun i ↦ σ t i.succ)
            (fun q ↦ D t q + cascadeShift V (σ t 0) z q)
            (fun q ↦ D' t q + cascadeShift V (σ' t 0) z q)) =
            fun z ↦ liftedExpect N l β s V r mt_sub (fun i ↦ σ t i.succ)
              (fun q ↦ D t q + cascadeShift V (σ t 0) z q) (D' t) +
              ∑ α : Fin N, σ' t 0 α * (z α * liftedExpect N l β s V r mt_sub (fun i ↦ σ t i.succ)
                (fun q ↦ D t q + cascadeShift V (σ t 0) z q) (V α)) := by
          ext z; rw [liftedExpect_add β s V hmt_sub_pos, hlin_split]
        refine continuous_const.mul ?_
        rw [heq]
        exact (continuous_z_shift V (σ t 0) (D t)
          ((continuous_liftedExpect β s V hmt_sub_pos (D' t)).comp
            (continuous_const.prodMk continuous_id))).add
          (continuous_finsetSum _ fun α _ ↦ continuous_const.mul ((continuous_apply α).mul
            (continuous_z_shift V (σ t 0) (D t) ((continuous_liftedExpect β s V hmt_sub_pos
              (V α)).comp (continuous_const.prodMk continuous_id)))))
      have hY2 : Continuous (fun z : Fin N → ℝ ↦ ∑ q : Fin r, ∑ α : Fin N,
          σ' t q.succ α * liftedZDerivTerm N l β s V r mt_sub (fun i ↦ σ t i.succ)
            (fun p ↦ D t p + cascadeShift V (σ t 0) z p) q α) :=
        continuous_finsetSum _ fun q _ ↦ continuous_finsetSum _ fun α _ ↦
          continuous_const.mul (continuous_z_shift V (σ t 0) (D t)
            ((continuous_liftedZDerivTerm β s V hmt_sub_pos q α).comp
              (continuous_const.prodMk continuous_id)))
      have hY3 : Continuous (fun z : Fin N → ℝ ↦ ∑ k : Fin r, m' t k.succ *
          liftedMDerivTerm N l β s V r mt_sub (fun i ↦ σ t i.succ)
            (fun p ↦ D t p + cascadeShift V (σ t 0) z p) k) :=
        continuous_finsetSum _ fun k _ ↦ continuous_const.mul
          (continuous_z_shift V (σ t 0) (D t)
            ((continuous_liftedMDerivTerm β s V hmt_sub_pos k).comp
              (continuous_const.prodMk continuous_id)))
      exact hE_t.mul ((continuous_const.mul hX_t).add
        (continuous_const.mul ((hY1.add hY2).add hY3)))
    have hI_deriv : HasDerivAt (fun u ↦ ∫ z, E u z ∂gaussVecCascade N)
        (∫ z, E' t z ∂gaussVecCascade N) t := by
      refine hasDerivAt_integral_gaussVecCascade_ball ht
        (fun u hu ↦ Real.continuous_exp.comp (continuous_const.mul (continuous_z_shift V (σ u 0)
          (D u) ((continuous_liftedCascade β s V (fun i ↦ hm_pos u hu i.succ)).comp
            (continuous_const.prodMk continuous_id)))))
        (integrable_exp_liftedCascade β s V hmt_pos (σ t) (D t)) hE'_cont
        (fun z u hu ↦ ?_)
        (C := Real.exp (Mm_nn * C₀) * C_tot) (c := Mm_nn * A) (fun z u hu ↦ ?_)
      · have hih := ih (m := fun v i ↦ m v i.succ) (m' := fun v i ↦ m' v i.succ)
          (σ := fun v i ↦ σ v i.succ) (σ' := fun v i ↦ σ' v i.succ)
          (D := fun v q ↦ D v q + cascadeShift V (σ v 0) z q)
          (D' := fun v q ↦ D' v q + cascadeShift V (σ' v 0) z q)
          (fun v hv i ↦ hm_lo_le v hv i.succ) (fun v hv i ↦ hm_le_M v hv i.succ)
          (fun i v hv ↦ hm i.succ v hv) (fun q α v hv ↦ hσ q.succ α v hv)
          (fun q v hv ↦ (hD q v hv).add (hasDerivAt_cascadeShift_m V z q fun α ↦ hσ 0 α v hv))
          ⟨Cm, fun v hv i ↦ hCm_le v hv i.succ⟩
          ⟨Cσ, fun v hv q α ↦ hCσ_le v hv q.succ α⟩
          ⟨CD' + Cσ * ‖V‖ * vecAbsSum z, fun v hv q ↦ by
            refine (abs_add_le _ _).trans (add_le_add (hCD' v hv q) ?_)
            refine (abs_cascadeShift_le V (σ' v 0) z q).trans ?_
            have hnorm_σ' : ‖σ' v 0‖ ≤ Cσ :=
              (pi_norm_le_iff_of_nonneg hCσ0).mpr fun α ↦ by
                rw [Real.norm_eq_abs]; exact hCσ_le v hv 0 α
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnorm_σ' (norm_nonneg V)) (vecAbsSum_nonneg z)⟩
          u hu
        exact (((hm 0 u hu).fun_mul hih).exp).congr_deriv rfl
      · dsimp only [E']
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hve := vecAbsSum_nonneg z
        have hC₀_nn : 0 ≤ C₀ := add_nonneg hK0 (by positivity)
        have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
        have hσ_sub : ‖fun i : Fin r ↦ σ u i.succ‖ ≤ Mσ :=
          (pi_norm_le_iff_of_nonneg hMσ).mpr fun i ↦
            (norm_le_pi_norm (σ u) i.succ).trans (hσ_bnd u hu)
        have hσ0_le : ‖σ u 0‖ ≤ Mσ := (norm_le_pi_norm (σ u) 0).trans (hσ_bnd u hu)
        have hXu_abs : |X u z| ≤ C₀ + A * vecAbsSum z :=
          abs_shift_of_lip β s V
            (abs_liftedCascade_sub_le β s V (fun i ↦ hm_pos u hu i.succ) (fun i ↦ σ u i.succ))
            (hK (fun i ↦ m u i.succ) (fun i ↦ hm_lo_le u hu i.succ)
              (fun i ↦ hm_le_M u hu i.succ) (fun i ↦ σ u i.succ) hσ_sub)
            hσ0_le (hD_bnd u hu) z
        have hm0_le : m u 0 ≤ Mm_nn := (hm_le_M u hu 0).trans (le_max_left _ _)
        have hEu : E u z ≤ Real.exp (Mm_nn * C₀) * prodExpAbs (Mm_nn * A) z := by
          dsimp only [E]
          rw [prodExpAbs_eq_exp, ← Real.exp_add]
          have h1 : m u 0 * X u z ≤ m u 0 * (C₀ + A * vecAbsSum z) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans hXu_abs) (hm_pos u hu 0).le
          have h2 : m u 0 * (C₀ + A * vecAbsSum z) ≤ Mm_nn * (C₀ + A * vecAbsSum z) :=
            mul_le_mul_of_nonneg_right hm0_le (add_nonneg hC₀_nn (mul_nonneg hA_nn hve))
          exact Real.exp_le_exp.mpr (by linarith)
        have hXu_1 : |X u z| ≤ (C₀ + A) * (1 + vecAbsSum z) :=
          hXu_abs.trans (by nlinarith)
        have hYu : |YΔ u z| ≤ C_Y * (1 + vecAbsSum z) := by
          dsimp only [YΔ]
          have hnorm_σ'0 : ‖σ' u 0‖ ≤ Cσ :=
            (pi_norm_le_iff_of_nonneg hCσ0).mpr fun α ↦ by
              rw [Real.norm_eq_abs]; exact hCσ_le u hu 0 α
          have h1 : |s * β * liftedExpect N l β s V r (fun i ↦ m u i.succ) (fun i ↦ σ u i.succ)
              (fun q ↦ D u q + cascadeShift V (σ u 0) z q)
              (fun q ↦ D' u q + cascadeShift V (σ' u 0) z q)| ≤
              |s * β| * (CD' + Cσ * ‖V‖) * (1 + vecAbsSum z) := by
            rw [abs_mul]
            have hD'z : ‖fun q ↦ D' u q + cascadeShift V (σ' u 0) z q‖ ≤
                (CD' + Cσ * ‖V‖) * (1 + vecAbsSum z) := by
              refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun q ↦ ?_
              rw [Real.norm_eq_abs]
              have hcs := (abs_cascadeShift_le V (σ' u 0) z q).trans
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hnorm_σ'0 (norm_nonneg V)) hve)
              have hq := (abs_add_le _ _).trans (add_le_add (hCD' u hu q) hcs)
              exact hq.trans (by nlinarith [norm_nonneg V])
            exact (mul_le_mul_of_nonneg_left
              ((abs_liftedExpect_le β s V (fun i ↦ hm_pos u hu i.succ) _ _ _).trans hD'z)
              (abs_nonneg _)).trans_eq (by ring)
          have h2 : |∑ q : Fin r, ∑ α : Fin N, σ' u q.succ α * liftedZDerivTerm N l β s V r
              (fun i ↦ m u i.succ) (fun i ↦ σ u i.succ)
              (fun p ↦ D u p + cascadeShift V (σ u 0) z p) q α| ≤
              (r : ℝ) * (N : ℝ) * (Cσ * C_Z) := by
            have hterm (q : Fin r) (α : Fin N) :
                |σ' u q.succ α * liftedZDerivTerm N l β s V r (fun i ↦ m u i.succ)
                  (fun i ↦ σ u i.succ) (fun p ↦ D u p + cascadeShift V (σ u 0) z p) q α| ≤
                  Cσ * C_Z := by
              rw [abs_mul]
              have hσ_qa : |σ u q.succ α| ≤ Mσ :=
                (Real.norm_eq_abs (σ u q.succ α)) ▸
                  ((norm_le_pi_norm (σ u q.succ) α).trans
                    ((norm_le_pi_norm (σ u) q.succ).trans (hσ_bnd u hu)))
              have hsum_dm : ∑ c : Fin (r + 1), |parisiDeltaM r (fun i ↦ m u i.succ) c| ≤
                  ((r + 1 : ℕ) : ℝ) * (2 * max M_m 1) := by
                calc ∑ c : Fin (r + 1), |parisiDeltaM r (fun i ↦ m u i.succ) c|
                    ≤ ∑ _c : Fin (r + 1), (2 * max M_m 1) := Finset.sum_le_sum fun c _ ↦
                      abs_parisiDeltaM_le hm_lo (fun i ↦ hm_lo_le u hu i.succ)
                        (fun i ↦ hm_le_M u hu i.succ) c
                  _ = ((r + 1 : ℕ) : ℝ) * (2 * max M_m 1) := by
                      simp [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul (hCσ_le u hu q.succ α)
                ((abs_liftedZDerivTerm_le β s V (fun i ↦ hm_pos u hu i.succ) _ _ q α).trans ?_)
                (abs_nonneg _) hCσ0
              dsimp only [C_Z]
              refine mul_le_mul
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hσ_qa (abs_nonneg _)) (sq_nonneg ‖V‖))
                (add_le_add le_rfl
                  ((mul_le_mul_of_nonneg_left hsum_dm (abs_nonneg s)).trans_eq
                    (mul_assoc _ _ _).symm))
                (by positivity) (by positivity)
            calc |∑ q : Fin r, ∑ α : Fin N, σ' u q.succ α * liftedZDerivTerm N l β s V r
                  (fun i ↦ m u i.succ) (fun i ↦ σ u i.succ)
                  (fun p ↦ D u p + cascadeShift V (σ u 0) z p) q α|
                ≤ ∑ _q : Fin r, ∑ _α : Fin N, (Cσ * C_Z) :=
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦
                    (Finset.abs_sum_le_sum_abs _ _).trans
                      (Finset.sum_le_sum fun α _ ↦ hterm q α))
              _ = (r : ℝ) * (N : ℝ) * (Cσ * C_Z) := by
                  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          have h3 : |∑ k : Fin r, m' u k.succ * liftedMDerivTerm N l β s V r
              (fun i ↦ m u i.succ) (fun i ↦ σ u i.succ)
              (fun p ↦ D u p + cascadeShift V (σ u 0) z p) k| ≤
              (r : ℝ) * (Cm * Bm) := by
            have hterm (k : Fin r) :
                |m' u k.succ * liftedMDerivTerm N l β s V r (fun i ↦ m u i.succ)
                  (fun i ↦ σ u i.succ) (fun p ↦ D u p + cascadeShift V (σ u 0) z p) k| ≤
                  Cm * Bm := by
              rw [abs_mul]
              exact mul_le_mul (hCm_le u hu k.succ)
                (hBm _ (fun i ↦ hm_lo_le u hu i.succ) (fun i ↦ hm_le_M u hu i.succ) _ hσ_sub _ k)
                (abs_nonneg _) hCm0
            calc |∑ k : Fin r, m' u k.succ * liftedMDerivTerm N l β s V r (fun i ↦ m u i.succ)
                  (fun i ↦ σ u i.succ) (fun p ↦ D u p + cascadeShift V (σ u 0) z p) k|
                ≤ ∑ _k : Fin r, (Cm * Bm) :=
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm k)
              _ = (r : ℝ) * (Cm * Bm) := by simp [Finset.sum_const, nsmul_eq_mul]
          have h23 : ((r : ℝ) * (N : ℝ) * (Cσ * C_Z) + (r : ℝ) * (Cm * Bm)) ≤
              ((r : ℝ) * (N : ℝ) * (Cσ * C_Z) + (r : ℝ) * (Cm * Bm)) * (1 + vecAbsSum z) :=
            le_mul_of_one_le_right (by dsimp only [C_Z]; positivity) (by linarith)
          have h123 := ((abs_add_le _ _).trans
            (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3))
          dsimp only [C_Y]
          linarith [h123, h23]
        have htot_z : |m' u 0 * X u z + m u 0 * YΔ u z| ≤ C_tot * (1 + vecAbsSum z) := by
          have hm1 : |m' u 0 * X u z| ≤ Cm * ((C₀ + A) * (1 + vecAbsSum z)) := by
            rw [abs_mul]; exact mul_le_mul (hCm_le u hu 0) hXu_1 (abs_nonneg _) hCm0
          have hm2 : |m u 0 * YΔ u z| ≤ Mm_nn * (C_Y * (1 + vecAbsSum z)) := by
            rw [abs_mul, abs_of_pos (hm_pos u hu 0)]
            exact mul_le_mul hm0_le hYu (abs_nonneg _) hMm0
          exact ((abs_add_le _ _).trans (add_le_add hm1 hm2)).trans_eq
            (by dsimp only [C_tot]; ring)
        calc E u z * |m' u 0 * X u z + m u 0 * YΔ u z|
            ≤ (Real.exp (Mm_nn * C₀) * prodExpAbs (Mm_nn * A) z) *
                (C_tot * (1 + vecAbsSum z)) :=
              mul_le_mul hEu htot_z (abs_nonneg _)
                (mul_pos (Real.exp_pos _) (prodExpAbs_pos _ z)).le
          _ = Real.exp (Mm_nn * C₀) * C_tot * (1 + vecAbsSum z) *
                prodExpAbs (Mm_nn * A) z := by ring
    set I₀ : ℝ := ∫ z, E t z ∂gaussVecCascade N
    have hI₀_pos : 0 < I₀ := integral_exp_liftedCascade_pos β s V hmt_pos (σ t) (D t)
    have h_inv : HasDerivAt (fun u ↦ (m u 0)⁻¹) (-(m' t 0) / (m t 0) ^ 2) t :=
      (hm 0 t ht).inv (hmt_pos 0).ne'
    have h_log : HasDerivAt (fun u ↦ Real.log (∫ z, E u z ∂gaussVecCascade N))
        ((∫ z, E' t z ∂gaussVecCascade N) / I₀) t := hI_deriv.log hI₀_pos.ne'
    have h_prod := h_inv.fun_mul h_log
    have heq_f : (fun u ↦ liftedCascade N l β s V (r + 1) (m u) (σ u) (D u)) =
        fun u ↦ (m u 0)⁻¹ * Real.log (∫ z, E u z ∂gaussVecCascade N) := by
      ext u; rw [liftedCascade_succ]
    rw [heq_f]; refine h_prod.congr_deriv ?_
    have hInt0 : Integrable (fun z ↦ X t z * E t z) (gaussVecCascade N) :=
      integrable_cascade_mul_exp β s V hmt_pos (σ t) (D t)
    have hInt1 : Integrable (fun z ↦ E t z * liftedExpect N l β s V r mt_sub (fun i ↦ σ t i.succ)
        (fun q ↦ D t q + cascadeShift V (σ t 0) z q) (D' t)) (gaussVecCascade N) :=
      integrable_exp_liftedCascade_mul_bdd β s V hmt_pos (σ t) (D t)
        (continuous_z_shift V (σ t 0) (D t) ((continuous_liftedExpect β s V hmt_sub_pos
          (D' t)).comp (continuous_const.prodMk continuous_id)))
        fun _ ↦ abs_liftedExpect_le β s V hmt_sub_pos _ _ (D' t)
    have hInt2 (α : Fin N) : Integrable (fun z ↦ E t z * (z α * liftedExpect N l β s V r mt_sub
        (fun i ↦ σ t i.succ) (fun q ↦ D t q + cascadeShift V (σ t 0) z q) (V α)))
        (gaussVecCascade N) := by
      obtain ⟨K₀, _, hK₀⟩ := exists_bound_liftedCascade_zero β s V hmt_sub_pos (norm_nonneg (σ t))
      refine ((integrable_vecAbsSum_mul_prodExpAbs (m t 0 * (|s * β| * ‖σ t‖ * ‖V‖))).const_mul
        (Real.exp (m t 0 * (K₀ + |s * β| * ‖D t‖)) * ‖V α‖)).mono'
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_z_shift V (σ t 0) (D t)
          ((continuous_liftedCascade β s V hmt_sub_pos).comp
            (continuous_const.prodMk continuous_id))))).mul
          ((continuous_apply α).mul (continuous_z_shift V (σ t 0) (D t)
            ((continuous_liftedExpect β s V hmt_sub_pos (V α)).comp
              (continuous_const.prodMk continuous_id))))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
      have hEz := exp_liftedCascade_shift_le β s V hmt_pos (norm_nonneg (σ t)) hK₀
        (σ := σ t) (D := D t) le_rfl le_rfl z
      have hz : |z α| ≤ vecAbsSum z :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (z j)) (Finset.mem_univ α)
      have hne := abs_liftedExpect_le β s V hmt_sub_pos (fun i ↦ σ t i.succ)
        (fun q ↦ D t q + cascadeShift V (σ t 0) z q) (V α)
      calc E t z * (|z α| * |liftedExpect N l β s V r mt_sub _ _ (V α)|)
          ≤ (Real.exp (m t 0 * (K₀ + |s * β| * ‖D t‖)) *
              prodExpAbs (m t 0 * (|s * β| * ‖σ t‖ * ‖V‖)) z) * (vecAbsSum z * ‖V α‖) :=
            mul_le_mul hEz (mul_le_mul hz hne (abs_nonneg _) (vecAbsSum_nonneg z))
              (by positivity) (mul_pos (Real.exp_pos _) (prodExpAbs_pos _ z)).le
        _ = Real.exp (m t 0 * (K₀ + |s * β| * ‖D t‖)) * ‖V α‖ *
              (vecAbsSum z * prodExpAbs (m t 0 * (|s * β| * ‖σ t‖ * ‖V‖)) z) := by ring
    have hInt3 (q : Fin r) (α : Fin N) : Integrable (fun z ↦ E t z *
        liftedZDerivTerm N l β s V r mt_sub (fun i ↦ σ t i.succ)
          (fun p ↦ D t p + cascadeShift V (σ t 0) z p) q α) (gaussVecCascade N) :=
      integrable_exp_liftedCascade_mul_bdd β s V hmt_pos (σ t) (D t)
        (continuous_z_shift V (σ t 0) (D t)
          ((continuous_liftedZDerivTerm β s V hmt_sub_pos q α).comp
            (continuous_const.prodMk continuous_id)))
        fun _ ↦ abs_liftedZDerivTerm_le β s V hmt_sub_pos _ _ q α
    have hInt4 (k : Fin r) : Integrable (fun z ↦ E t z *
        liftedMDerivTerm N l β s V r mt_sub (fun i ↦ σ t i.succ)
          (fun p ↦ D t p + cascadeShift V (σ t 0) z p) k) (gaussVecCascade N) :=
      integrable_exp_liftedCascade_mul_bdd β s V hmt_pos (σ t) (D t)
        (continuous_z_shift V (σ t 0) (D t)
          ((continuous_liftedMDerivTerm β s V hmt_sub_pos k).comp
            (continuous_const.prodMk continuous_id)))
        fun _ ↦ hBm mt_sub (fun i ↦ hm_lo_le t ht i.succ) (fun i ↦ hm_le_M t ht i.succ)
          (fun i ↦ σ t i.succ)
          ((pi_norm_le_iff_of_nonneg hMσ).mpr fun i ↦
            (norm_le_pi_norm (σ t) i.succ).trans (hσ_bnd t ht)) _ k
    have hE'_eq : E' t = fun z ↦
        m' t 0 * (X t z * E t z) +
        m t 0 * (s * β * (E t z * liftedExpect N l β s V r mt_sub (fun i ↦ σ t i.succ)
            (fun q ↦ D t q + cascadeShift V (σ t 0) z q) (D' t)) +
          (∑ α : Fin N, (σ' t 0 α * (s * β)) * (E t z * (z α * liftedExpect N l β s V r mt_sub
            (fun i ↦ σ t i.succ) (fun q ↦ D t q + cascadeShift V (σ t 0) z q) (V α)))) +
          (∑ q : Fin r, ∑ α : Fin N, σ' t q.succ α * (E t z * liftedZDerivTerm N l β s V r mt_sub
            (fun i ↦ σ t i.succ) (fun p ↦ D t p + cascadeShift V (σ t 0) z p) q α)) +
          (∑ k : Fin r, m' t k.succ * (E t z * liftedMDerivTerm N l β s V r mt_sub
            (fun i ↦ σ t i.succ) (fun p ↦ D t p + cascadeShift V (σ t 0) z p) k))) := by
      ext z; dsimp only [E', YΔ]
      rw [liftedExpect_add β s V hmt_sub_pos, hlin_split]
      simp only [mul_add, Finset.mul_sum, mt_sub]
      ring_nf
    have hInt_Y : Integrable (fun z ↦
        s * β * (E t z * liftedExpect N l β s V r mt_sub (fun i ↦ σ t i.succ)
          (fun q ↦ D t q + cascadeShift V (σ t 0) z q) (D' t)) +
        (∑ α : Fin N, (σ' t 0 α * (s * β)) * (E t z * (z α * liftedExpect N l β s V r mt_sub
          (fun i ↦ σ t i.succ) (fun q ↦ D t q + cascadeShift V (σ t 0) z q) (V α)))) +
        (∑ q : Fin r, ∑ α : Fin N, σ' t q.succ α * (E t z * liftedZDerivTerm N l β s V r mt_sub
          (fun i ↦ σ t i.succ) (fun p ↦ D t p + cascadeShift V (σ t 0) z p) q α)) +
        (∑ k : Fin r, m' t k.succ * (E t z * liftedMDerivTerm N l β s V r mt_sub
          (fun i ↦ σ t i.succ) (fun p ↦ D t p + cascadeShift V (σ t 0) z p) k)))
        (gaussVecCascade N) :=
      (((hInt1.const_mul _).add
        (integrable_finsetSum Finset.univ fun α _ ↦ (hInt2 α).const_mul _)).add
        (integrable_finsetSum Finset.univ fun q _ ↦
          integrable_finsetSum Finset.univ fun α _ ↦ (hInt3 q α).const_mul _)).add
        (integrable_finsetSum Finset.univ fun k _ ↦ (hInt4 k).const_mul _)
    rw [hE'_eq, integral_add (hInt0.const_mul _) (hInt_Y.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_add₄_m (hInt1.const_mul _)
        (integrable_finsetSum Finset.univ fun α _ ↦ (hInt2 α).const_mul _)
        (integrable_finsetSum Finset.univ fun q _ ↦
          integrable_finsetSum Finset.univ fun α _ ↦ (hInt3 q α).const_mul _)
        (integrable_finsetSum Finset.univ fun k _ ↦ (hInt4 k).const_mul _),
      integral_const_mul,
      integral_finsetSum Finset.univ fun α _ ↦ (hInt2 α).const_mul _,
      integral_finsetSum Finset.univ fun q _ ↦
        integrable_finsetSum Finset.univ fun α _ ↦ (hInt3 q α).const_mul _,
      integral_finsetSum Finset.univ fun k _ ↦ (hInt4 k).const_mul _]
    have hm0_ne : m t 0 ≠ 0 := (hmt_pos 0).ne'
    have hI₀_ne : I₀ ≠ 0 := hI₀_pos.ne'
    set J₀ := ∫ z, X t z * E t z ∂gaussVecCascade N
    set J₁ := ∫ z, E t z * liftedExpect N l β s V r mt_sub (fun i ↦ σ t i.succ)
      (fun q ↦ D t q + cascadeShift V (σ t 0) z q) (D' t) ∂gaussVecCascade N
    set J₂ := ∑ α : Fin N, ∫ z, (σ' t 0 α * (s * β)) * (E t z * (z α *
      liftedExpect N l β s V r mt_sub (fun i ↦ σ t i.succ)
        (fun q ↦ D t q + cascadeShift V (σ t 0) z q) (V α))) ∂gaussVecCascade N
    set J₃ := ∑ q : Fin r, ∫ z, ∑ α : Fin N, σ' t q.succ α * (E t z *
      liftedZDerivTerm N l β s V r mt_sub (fun i ↦ σ t i.succ)
        (fun p ↦ D t p + cascadeShift V (σ t 0) z p) q α) ∂gaussVecCascade N
    set J₄ := ∑ k : Fin r, ∫ z, m' t k.succ * (E t z * liftedMDerivTerm N l β s V r mt_sub
      (fun i ↦ σ t i.succ) (fun p ↦ D t p + cascadeShift V (σ t 0) z p) k) ∂gaussVecCascade N
    have h_m0_term : -m' t 0 / m t 0 ^ 2 * Real.log I₀ + (m t 0)⁻¹ * (m' t 0 * J₀ / I₀) =
        m' t 0 * liftedMDerivTerm N l β s V (r + 1) (m t) (σ t) (D t) 0 := by
      rw [liftedMDerivTerm_succ, Fin.cases_zero, liftedCascade_succ]
      dsimp only [J₀, I₀, E, X, mt_sub]
      field_simp [hm0_ne, hI₀_ne]
    have h_D_term : s * β * J₁ / I₀ =
        s * β * liftedExpect N l β s V (r + 1) (m t) (σ t) (D t) (D' t) := by
      dsimp only [J₁]; rw [mul_div_assoc, liftedExpect_succ, liftedReweight_def]
    have h_Z0_term : J₂ / I₀ =
        ∑ α : Fin N, σ' t 0 α * liftedZDerivTerm N l β s V (r + 1) (m t) (σ t) (D t) 0 α := by
      dsimp only [J₂]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [integral_const_mul, mul_div_assoc, mul_assoc, liftedZDerivTerm_succ, Fin.cases_zero,
        ← mul_div_assoc]
    have h_Zs_term : J₃ / I₀ =
        ∑ q : Fin r, ∑ α : Fin N,
          σ' t q.succ α * liftedZDerivTerm N l β s V (r + 1) (m t) (σ t) (D t) q.succ α := by
      dsimp only [J₃]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun α _ ↦ (hInt3 q α).const_mul _, Finset.sum_div]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [integral_const_mul, mul_div_assoc, liftedZDerivTerm_succ, Fin.cases_succ]; rfl
    have h_Ms_term : J₄ / I₀ =
        ∑ k : Fin r,
          m' t k.succ * liftedMDerivTerm N l β s V (r + 1) (m t) (σ t) (D t) k.succ := by
      dsimp only [J₄]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, mul_div_assoc, liftedMDerivTerm_succ, Fin.cases_succ]; rfl
    have hsplit_div :
        -m' t 0 / m t 0 ^ 2 * Real.log I₀ +
          (m t 0)⁻¹ * ((m' t 0 * J₀ + m t 0 * (s * β * J₁ + J₂ + J₃ + J₄)) / I₀) =
        (-m' t 0 / m t 0 ^ 2 * Real.log I₀ + (m t 0)⁻¹ * (m' t 0 * J₀ / I₀)) +
        (s * β * J₁ / I₀) + (J₂ / I₀ + J₃ / I₀) + (J₄ / I₀) := by
      field_simp [hm0_ne, hI₀_ne]; ring
    rw [hsplit_div, h_m0_term, h_D_term, h_Z0_term, h_Zs_term, h_Ms_term,
      Fin.sum_univ_succ (f := fun p : Fin (r + 1) ↦
        ∑ α : Fin N, σ' t p α * liftedZDerivTerm N l β s V (r + 1) (m t) (σ t) (D t) p α),
      Fin.sum_univ_succ (f := fun k : Fin (r + 1) ↦
        m' t k * liftedMDerivTerm N l β s V (r + 1) (m t) (σ t) (D t) k)]
    ring

/-- Partial derivative of `liftedCascade` with respect to a single Parisi exponent coordinate
`m k` when `∀ i, 0 < m i`. -/
theorem hasDerivAt_liftedCascade_m_coord {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) (k : Fin r) :
    HasDerivAt (fun u ↦ liftedCascade N l β s V r (Function.update m k u) σ D)
      (liftedMDerivTerm N l β s V r m σ D k) (m k) := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨k, Finset.mem_univ k⟩
  set m_min : ℝ := (Finset.univ : Finset (Fin r)).inf' hne m
  have hm_min_pos : 0 < m_min := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hm i
  set η : ℝ := m_min / 2
  have hη : 0 < η := half_pos hm_min_pos
  set M_m : ℝ := (Finset.univ : Finset (Fin r)).sup' hne m + η
  have hcomp := hasDerivAt_liftedCascade_m_comp β s V (t₀ := m k) (η := η) (m_lo := η) (M_m := M_m)
    hη hη
    (m := fun u ↦ Function.update m k u) (m' := fun _ i ↦ if i = k then 1 else 0)
    (σ := fun _ ↦ σ) (σ' := fun _ _ _ ↦ 0) (D := fun _ ↦ D) (D' := fun _ _ ↦ 0)
    (fun u hu i ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hu
      have hm_le : m_min ≤ m i := Finset.inf'_le m (Finset.mem_univ i)
      rcases eq_or_ne i k with rfl | hik
      · rw [Function.update_self]
        have h1 : m i - u ≤ |u - m i| := (neg_sub u (m i)) ▸ neg_le_abs (u - m i)
        linarith [show η = m_min / 2 from rfl]
      · rw [Function.update_of_ne hik]; linarith [show η = m_min / 2 from rfl])
    (fun u hu i ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hu
      have hm_hi : m i ≤ (Finset.univ : Finset (Fin r)).sup' hne m :=
        Finset.le_sup' m (Finset.mem_univ i)
      rcases eq_or_ne i k with rfl | hik
      · rw [Function.update_self]
        have h1 : u - m i ≤ |u - m i| := le_abs_self (u - m i)
        dsimp only [M_m]; linarith
      · rw [Function.update_of_ne hik]; dsimp only [M_m]; linarith)
    (fun i u _ ↦ by
      rcases eq_or_ne i k with rfl | hik
      · simp only [↓reduceIte, Function.update_self]; exact hasDerivAt_id u
      · simp only [hik, ↓reduceIte, Function.update_of_ne hik]; exact hasDerivAt_const u _)
    (fun _ _ u _ ↦ hasDerivAt_const u _)
    (fun _ u _ ↦ hasDerivAt_const u _)
    ⟨1, fun _ _ _ ↦ by split_ifs <;> norm_num⟩
    ⟨0, fun _ _ _ _ ↦ by simp⟩
    ⟨0, fun _ _ _ ↦ by simp⟩
    (m k) (Metric.mem_ball_self hη)
  refine hcomp.congr_deriv ?_
  rw [Function.update_eq_self, liftedExpect_const β s V hm σ D 0, mul_zero, zero_add]
  simp

/-! ### 3. Outer Quenched Gaussian Integration by Parts with Varying `m` -/

/-- Parametric derivative of the outer quenched Gaussian expectation of `liftedCascade` when
`(m, a, σ, D)` all vary differentiably on `Metric.ball t₀ η`. -/
theorem hasDerivAt_integral_liftedCascade_m_ibp {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ)
    {m m' : ℝ → Fin r → ℝ} {a a' : ℝ → Fin N → ℝ} {σ σ' : ℝ → Fin r → Fin N → ℝ}
    {D D' : ℝ → Fin l × Fin l → ℝ} {t₀ η m_lo M_m : ℝ} (hη : 0 < η) (hm_lo : 0 < m_lo)
    (hm_lo_le : ∀ t ∈ Metric.ball t₀ η, ∀ i, m_lo ≤ m t i)
    (hm_le_M : ∀ t ∈ Metric.ball t₀ η, ∀ i, m t i ≤ M_m)
    (hm : ∀ i, ∀ t ∈ Metric.ball t₀ η, HasDerivAt (fun u ↦ m u i) (m' t i) t)
    (ha : ∀ α, ∀ t ∈ Metric.ball t₀ η, HasDerivAt (fun u ↦ a u α) (a' t α) t)
    (hσ : ∀ p α, ∀ t ∈ Metric.ball t₀ η, HasDerivAt (fun u ↦ σ u p α) (σ' t p α) t)
    (hD : ∀ q, ∀ t ∈ Metric.ball t₀ η, HasDerivAt (fun u ↦ D u q) (D' t q) t)
    (hm'_bnd : ∃ C, ∀ t ∈ Metric.ball t₀ η, ∀ i, |m' t i| ≤ C)
    (ha'_bnd : ∃ C, ∀ t ∈ Metric.ball t₀ η, ∀ α, |a' t α| ≤ C)
    (hσ'_bnd : ∃ C, ∀ t ∈ Metric.ball t₀ η, ∀ p α, |σ' t p α| ≤ C)
    (hD'_bnd : ∃ C, ∀ t ∈ Metric.ball t₀ η, ∀ q, |D' t q| ≤ C) :
    HasDerivAt (fun u ↦ ∫ z : Fin N → ℝ,
      liftedCascade N l β s V r (m u) (σ u) (fun q ↦ D u q + cascadeShift V (a u) z q)
        ∂gaussVecCascade N)
      (((s * β * ∫ z : Fin N → ℝ,
          liftedExpect N l β s V r (m t₀) (σ t₀) (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
            (D' t₀) ∂gaussVecCascade N) +
        (∑ α : Fin N, s * β ^ 2 * a' t₀ α * a t₀ α * ∫ z : Fin N → ℝ,
          (liftedExpect N l β s V r (m t₀) (σ t₀) (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
            (fun q ↦ V α q * V α q) +
          (s - 1) * liftedExpectSameRow N l β s V r (m t₀) (σ t₀)
            (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
            (fun i₁ i₂ p₂ ↦ V α (i₁, i₂) * V α (i₁, p₂)) -
          s * ∑ c : Fin (r + 1), parisiDeltaM r (m t₀) c *
            liftedExpect2 N l β s V r c (m t₀) (σ t₀)
              (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
              (fun q₁ q₂ ↦ V α q₁ * V α q₂)) ∂gaussVecCascade N) +
        (∑ p : Fin r, ∑ α : Fin N, s * β ^ 2 * σ' t₀ p α * σ t₀ p α * ∫ z : Fin N → ℝ,
          (liftedExpect N l β s V r (m t₀) (σ t₀) (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
            (fun q ↦ V α q * V α q) +
          (s - 1) * liftedExpectSameRow N l β s V r (m t₀) (σ t₀)
            (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
            (fun i₁ i₂ p₂ ↦ V α (i₁, i₂) * V α (i₁, p₂)) -
          s * ∑ c : Fin (r + 1), if (p : ℕ) < (c : ℕ) then
            parisiDeltaM r (m t₀) c *
              liftedExpect2 N l β s V r c (m t₀) (σ t₀)
                (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
                (fun q₁ q₂ ↦ V α q₁ * V α q₂)
          else 0) ∂gaussVecCascade N)) +
        (∑ k : Fin r, m' t₀ k * ∫ z : Fin N → ℝ,
          liftedMDerivTerm N l β s V r (m t₀) (σ t₀)
            (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) k ∂gaussVecCascade N)) t₀ := by
  obtain ⟨Cm', hCm'⟩ := hm'_bnd
  obtain ⟨Ca', hCa'⟩ := ha'_bnd
  obtain ⟨Cσ', hCσ'⟩ := hσ'_bnd
  obtain ⟨CD', hCD'⟩ := hD'_bnd
  set Cm : ℝ := max Cm' 0
  set Ca : ℝ := max Ca' 0
  set Cσ : ℝ := max Cσ' 0
  have hCm0 : 0 ≤ Cm := le_max_right _ _
  have hCa0 : 0 ≤ Ca := le_max_right _ _
  have hCσ0 : 0 ≤ Cσ := le_max_right _ _
  have hCm_le : ∀ t ∈ Metric.ball t₀ η, ∀ i, |m' t i| ≤ Cm :=
    fun t ht i ↦ (hCm' t ht i).trans (le_max_left _ _)
  have hCa_le : ∀ t ∈ Metric.ball t₀ η, ∀ α, |a' t α| ≤ Ca :=
    fun t ht α ↦ (hCa' t ht α).trans (le_max_left _ _)
  have hCσ_le : ∀ t ∈ Metric.ball t₀ η, ∀ p α, |σ' t p α| ≤ Cσ :=
    fun t ht p α ↦ (hCσ' t ht p α).trans (le_max_left _ _)
  have hm_pos : ∀ u ∈ Metric.ball t₀ η, ∀ i, 0 < m u i :=
    fun u hu i ↦ hm_lo.trans_le (hm_lo_le u hu i)
  have hm0_pos : ∀ i, 0 < m t₀ i := hm_pos t₀ (Metric.mem_ball_self hη)
  set Mσ : ℝ := ‖σ t₀‖ + η * Cσ
  have hMσ : 0 ≤ Mσ := by positivity
  have hσ_bnd : ∀ u ∈ Metric.ball t₀ η, ‖σ u‖ ≤ Mσ := fun u hu ↦
    (pi_norm_le_iff_of_nonneg hMσ).mpr fun p ↦
      (pi_norm_le_iff_of_nonneg hMσ).mpr fun α ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_le_of_hasDerivAt_ball_m hη (hσ p α) (fun v hv ↦ hCσ_le v hv p α) u hu).trans
          (add_le_add ((Real.norm_eq_abs (σ t₀ p α)) ▸
            (norm_le_pi_norm (σ t₀ p) α).trans (norm_le_pi_norm (σ t₀) p)) le_rfl)
  obtain ⟨Bm, hBm0, hBm⟩ := abs_liftedMDerivTerm_le (N := N) (l := l) (r := r) β s V hm_lo hMσ
  set F : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦
    liftedCascade N l β s V r (m u) (σ u) (fun q ↦ D u q + cascadeShift V (a u) z q)
  set F₁ : (Fin N → ℝ) → ℝ := fun z ↦
    s * β * liftedExpect N l β s V r (m t₀) (σ t₀) (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
      (fun q ↦ D' t₀ q + cascadeShift V (a' t₀) z q) +
    ∑ p : Fin r, ∑ α : Fin N, σ' t₀ p α * liftedZDerivTerm N l β s V r (m t₀) (σ t₀)
      (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) p α
  set F' : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦
    s * β * liftedExpect N l β s V r (m u) (σ u) (fun q ↦ D u q + cascadeShift V (a u) z q)
      (fun q ↦ D' u q + cascadeShift V (a' u) z q) +
    (∑ p : Fin r, ∑ α : Fin N, σ' u p α * liftedZDerivTerm N l β s V r (m u) (σ u)
      (fun q ↦ D u q + cascadeShift V (a u) z q) p α) +
    (∑ k : Fin r, m' u k * liftedMDerivTerm N l β s V r (m u) (σ u)
      (fun q ↦ D u q + cascadeShift V (a u) z q) k)
  set C_Z : ℝ := |s * β ^ 2| * Mσ * ‖V‖ ^ 2 *
    (1 + |s - 1| + |s| * ((r + 1 : ℕ) : ℝ) * (2 * max M_m 1))
  set C_F : ℝ := |s * β| * (CD' + Ca * ‖V‖) + (r : ℝ) * (N : ℝ) * (Cσ * C_Z) +
    (r : ℝ) * (Cm * Bm)
  have hlin_split (z : Fin N → ℝ) :
      liftedExpect N l β s V r (m t₀) (σ t₀) (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
        (fun q ↦ cascadeShift V (a' t₀) z q) =
      ∑ α : Fin N, a' t₀ α * (z α * liftedExpect N l β s V r (m t₀) (σ t₀)
        (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) (V α)) := by
    have harg : (fun q ↦ cascadeShift V (a' t₀) z q) =
        fun q ↦ ∑ α : Fin N, (a' t₀ α * z α) * V α q := by
      ext q; simp only [cascadeShift_def]; exact Finset.sum_congr rfl fun α _ ↦ by ring
    rw [harg, liftedExpect_finsetSum β s V hm0_pos]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [liftedExpect_smul]; ring
  have hF0_int : Integrable (F t₀) (gaussVecCascade N) := by
    obtain ⟨K₀, _, hK₀⟩ := exists_bound_liftedCascade_zero β s V hm0_pos (norm_nonneg (σ t₀))
    refine (((integrable_prodExpAbs 0).const_mul (K₀ + |s * β| * ‖D t₀‖)).add
      ((integrable_vecAbsSum_mul_prodExpAbs 0).const_mul (|s * β| * ‖a t₀‖ * ‖V‖))).mono'
      (continuous_z_shift V (a t₀) (D t₀)
        ((continuous_liftedCascade β s V hm0_pos).comp
          (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, prodExpAbs_zero_m, mul_one, mul_one]
    exact abs_shift_of_lip β s V (abs_liftedCascade_sub_le β s V hm0_pos (σ t₀))
      (hK₀ (σ t₀) le_rfl) le_rfl le_rfl z
  have hF1_cont : Continuous F₁ := by
    have h1 : Continuous (fun z : Fin N → ℝ ↦
        s * β * liftedExpect N l β s V r (m t₀) (σ t₀)
          (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
          (fun q ↦ D' t₀ q + cascadeShift V (a' t₀) z q)) := by
      have heq : (fun z : Fin N → ℝ ↦ liftedExpect N l β s V r (m t₀) (σ t₀)
          (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
          (fun q ↦ D' t₀ q + cascadeShift V (a' t₀) z q)) =
          fun z ↦ liftedExpect N l β s V r (m t₀) (σ t₀)
            (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) (D' t₀) +
            ∑ α : Fin N, a' t₀ α * (z α * liftedExpect N l β s V r (m t₀) (σ t₀)
              (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) (V α)) := by
        ext z; rw [liftedExpect_add β s V hm0_pos, hlin_split]
      refine continuous_const.mul ?_
      rw [heq]
      exact (continuous_z_shift V (a t₀) (D t₀)
        ((continuous_liftedExpect β s V hm0_pos (D' t₀)).comp
          (continuous_const.prodMk continuous_id))).add
        (continuous_finsetSum _ fun α _ ↦ continuous_const.mul ((continuous_apply α).mul
          (continuous_z_shift V (a t₀) (D t₀) ((continuous_liftedExpect β s V hm0_pos (V α)).comp
            (continuous_const.prodMk continuous_id)))))
    have h2 : Continuous (fun z : Fin N → ℝ ↦ ∑ p : Fin r, ∑ α : Fin N,
        σ' t₀ p α * liftedZDerivTerm N l β s V r (m t₀) (σ t₀)
          (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) p α) :=
      continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun α _ ↦
        continuous_const.mul (continuous_z_shift V (a t₀) (D t₀)
          ((continuous_liftedZDerivTerm β s V hm0_pos p α).comp
            (continuous_const.prodMk continuous_id)))
    exact h1.add h2
  have hF'_cont : Continuous (F' t₀) :=
    hF1_cont.add (continuous_finsetSum _ fun k _ ↦ continuous_const.mul
      (continuous_z_shift V (a t₀) (D t₀)
        ((continuous_liftedMDerivTerm β s V hm0_pos k).comp
          (continuous_const.prodMk continuous_id))))
  have hI_deriv : HasDerivAt (fun u ↦ ∫ z, F u z ∂gaussVecCascade N)
      (∫ z, F' t₀ z ∂gaussVecCascade N) t₀ := by
    refine hasDerivAt_integral_gaussVecCascade_ball (Metric.mem_ball_self hη)
      (fun u hu ↦ continuous_z_shift V (a u) (D u)
        ((continuous_liftedCascade β s V (hm_pos u hu)).comp
          (continuous_const.prodMk continuous_id)))
      hF0_int hF'_cont (fun z u hu ↦ ?_) (C := C_F) (c := 0) (fun z u hu ↦ ?_)
    · exact hasDerivAt_liftedCascade_m_comp β s V hη hm_lo hm_lo_le hm_le_M hm hσ
        (fun q v hv ↦ (hD q v hv).add (hasDerivAt_cascadeShift_m V z q fun α ↦ ha α v hv))
        ⟨Cm, hCm_le⟩ ⟨Cσ, hCσ_le⟩
        ⟨CD' + Ca * ‖V‖ * vecAbsSum z, fun v hv q ↦ by
          refine (abs_add_le _ _).trans (add_le_add (hCD' v hv q) ?_)
          refine (abs_cascadeShift_le V (a' v) z q).trans ?_
          have hnorm_a' : ‖a' v‖ ≤ Ca :=
            (pi_norm_le_iff_of_nonneg hCa0).mpr fun α ↦ by
              rw [Real.norm_eq_abs]; exact hCa_le v hv α
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hnorm_a' (norm_nonneg V)) (vecAbsSum_nonneg z)⟩
        u hu
    · rw [prodExpAbs_zero_m, mul_one]; dsimp only [F']
      have hve := vecAbsSum_nonneg z
      have hnorm_a' : ‖a' u‖ ≤ Ca :=
        (pi_norm_le_iff_of_nonneg hCa0).mpr fun α ↦ by
          rw [Real.norm_eq_abs]; exact hCa_le u hu α
      have h1 : |s * β * liftedExpect N l β s V r (m u) (σ u)
          (fun q ↦ D u q + cascadeShift V (a u) z q)
          (fun q ↦ D' u q + cascadeShift V (a' u) z q)| ≤
          |s * β| * (CD' + Ca * ‖V‖) * (1 + vecAbsSum z) := by
        rw [abs_mul]
        have hD'z : ‖fun q ↦ D' u q + cascadeShift V (a' u) z q‖ ≤
            (CD' + Ca * ‖V‖) * (1 + vecAbsSum z) := by
          have hCD'0 : 0 ≤ CD' := (abs_nonneg _).trans
            (hCD' t₀ (Metric.mem_ball_self hη) (⟨0, NeZero.pos l⟩, ⟨0, NeZero.pos l⟩))
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun q ↦ ?_
          rw [Real.norm_eq_abs]
          have hcs := (abs_cascadeShift_le V (a' u) z q).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnorm_a' (norm_nonneg V)) hve)
          have hq := (abs_add_le _ _).trans (add_le_add (hCD' u hu q) hcs)
          exact hq.trans (by nlinarith [norm_nonneg V])
        exact (mul_le_mul_of_nonneg_left
          ((abs_liftedExpect_le β s V (hm_pos u hu) _ _ _).trans hD'z)
          (abs_nonneg _)).trans_eq (by ring)
      have h2 : |∑ p : Fin r, ∑ α : Fin N, σ' u p α * liftedZDerivTerm N l β s V r (m u) (σ u)
          (fun q ↦ D u q + cascadeShift V (a u) z q) p α| ≤
          (r : ℝ) * (N : ℝ) * (Cσ * C_Z) := by
        have hterm (p : Fin r) (α : Fin N) :
            |σ' u p α * liftedZDerivTerm N l β s V r (m u) (σ u)
              (fun q ↦ D u q + cascadeShift V (a u) z q) p α| ≤ Cσ * C_Z := by
          rw [abs_mul]
          have hσ_pa : |σ u p α| ≤ Mσ :=
            (Real.norm_eq_abs (σ u p α)) ▸
              ((norm_le_pi_norm (σ u p) α).trans ((norm_le_pi_norm (σ u) p).trans (hσ_bnd u hu)))
          have hsum_dm : ∑ c : Fin (r + 1), |parisiDeltaM r (m u) c| ≤
              ((r + 1 : ℕ) : ℝ) * (2 * max M_m 1) := by
            calc ∑ c : Fin (r + 1), |parisiDeltaM r (m u) c|
                ≤ ∑ _c : Fin (r + 1), (2 * max M_m 1) := Finset.sum_le_sum fun c _ ↦
                  abs_parisiDeltaM_le hm_lo (hm_lo_le u hu) (hm_le_M u hu) c
              _ = ((r + 1 : ℕ) : ℝ) * (2 * max M_m 1) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul (hCσ_le u hu p α)
            ((abs_liftedZDerivTerm_le β s V (hm_pos u hu) _ _ p α).trans ?_) (abs_nonneg _) hCσ0
          dsimp only [C_Z]
          refine mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hσ_pa (abs_nonneg _)) (sq_nonneg ‖V‖))
            (add_le_add le_rfl
              ((mul_le_mul_of_nonneg_left hsum_dm (abs_nonneg s)).trans_eq
                (mul_assoc _ _ _).symm))
            (by positivity) (by positivity)
        calc |∑ p : Fin r, ∑ α : Fin N, σ' u p α * liftedZDerivTerm N l β s V r (m u) (σ u)
              (fun q ↦ D u q + cascadeShift V (a u) z q) p α|
            ≤ ∑ _p : Fin r, ∑ _α : Fin N, (Cσ * C_Z) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ hterm p α))
          _ = (r : ℝ) * (N : ℝ) * (Cσ * C_Z) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      have h3 : |∑ k : Fin r, m' u k * liftedMDerivTerm N l β s V r (m u) (σ u)
          (fun q ↦ D u q + cascadeShift V (a u) z q) k| ≤ (r : ℝ) * (Cm * Bm) := by
        have hterm (k : Fin r) :
            |m' u k * liftedMDerivTerm N l β s V r (m u) (σ u)
              (fun q ↦ D u q + cascadeShift V (a u) z q) k| ≤ Cm * Bm := by
          rw [abs_mul]
          exact mul_le_mul (hCm_le u hu k)
            (hBm (m u) (hm_lo_le u hu) (hm_le_M u hu) (σ u) (hσ_bnd u hu) _ k)
            (abs_nonneg _) hCm0
        calc |∑ k : Fin r, m' u k * liftedMDerivTerm N l β s V r (m u) (σ u)
              (fun q ↦ D u q + cascadeShift V (a u) z q) k|
            ≤ ∑ _k : Fin r, (Cm * Bm) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm k)
          _ = (r : ℝ) * (Cm * Bm) := by simp [Finset.sum_const, nsmul_eq_mul]
      have h23 : ((r : ℝ) * (N : ℝ) * (Cσ * C_Z) + (r : ℝ) * (Cm * Bm)) ≤
          ((r : ℝ) * (N : ℝ) * (Cσ * C_Z) + (r : ℝ) * (Cm * Bm)) * (1 + vecAbsSum z) :=
        le_mul_of_one_le_right (by dsimp only [C_Z]; positivity) (by linarith)
      have h123 := ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3))
      dsimp only [C_F]
      linarith [h123, h23]
  have hfixed_ibp := hasDerivAt_integral_liftedCascade_ibp β s V hm0_pos hη ha hσ hD
    ⟨Ca, hCa_le⟩ ⟨Cσ, hCσ_le⟩ ⟨CD', hCD'⟩
  have hfixed_raw : HasDerivAt (fun u ↦ ∫ z : Fin N → ℝ,
      liftedCascade N l β s V r (m t₀) (σ u) (fun q ↦ D u q + cascadeShift V (a u) z q)
        ∂gaussVecCascade N) (∫ z, F₁ z ∂gaussVecCascade N) t₀ := by
    refine hasDerivAt_integral_gaussVecCascade_ball (Metric.mem_ball_self hη)
      (fun u _ ↦ continuous_z_shift V (a u) (D u)
        ((continuous_liftedCascade β s V hm0_pos).comp (continuous_const.prodMk continuous_id)))
      hF0_int hF1_cont
      (fun z u hu ↦ hasDerivAt_liftedCascade_comp β s V hm0_pos hη hσ
        (fun q v hv ↦ (hD q v hv).add (hasDerivAt_cascadeShift_m V z q fun α ↦ ha α v hv))
        ⟨Cσ, hCσ_le⟩ ⟨CD' + Ca * ‖V‖ * vecAbsSum z, fun v hv q ↦ by
          refine (abs_add_le _ _).trans (add_le_add (hCD' v hv q) ?_)
          refine (abs_cascadeShift_le V (a' v) z q).trans ?_
          have hnorm_a' : ‖a' v‖ ≤ Ca :=
            (pi_norm_le_iff_of_nonneg hCa0).mpr fun α ↦ by
              rw [Real.norm_eq_abs]; exact hCa_le v hv α
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hnorm_a' (norm_nonneg V)) (vecAbsSum_nonneg z)⟩
        u hu)
      (C := C_F) (c := 0) (fun z u hu ↦ ?_)
    rw [prodExpAbs_zero_m, mul_one]
    have hve := vecAbsSum_nonneg z
    have hnorm_a' : ‖a' u‖ ≤ Ca :=
      (pi_norm_le_iff_of_nonneg hCa0).mpr fun α ↦ by
        rw [Real.norm_eq_abs]; exact hCa_le u hu α
    have h1 : |s * β * liftedExpect N l β s V r (m t₀) (σ u)
        (fun q ↦ D u q + cascadeShift V (a u) z q)
        (fun q ↦ D' u q + cascadeShift V (a' u) z q)| ≤
        |s * β| * (CD' + Ca * ‖V‖) * (1 + vecAbsSum z) := by
      rw [abs_mul]
      have hD'z : ‖fun q ↦ D' u q + cascadeShift V (a' u) z q‖ ≤
          (CD' + Ca * ‖V‖) * (1 + vecAbsSum z) := by
        have hCD'0 : 0 ≤ CD' := (abs_nonneg _).trans
          (hCD' t₀ (Metric.mem_ball_self hη) (⟨0, NeZero.pos l⟩, ⟨0, NeZero.pos l⟩))
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun q ↦ ?_
        rw [Real.norm_eq_abs]
        have hcs := (abs_cascadeShift_le V (a' u) z q).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hnorm_a' (norm_nonneg V)) hve)
        have hq := (abs_add_le _ _).trans (add_le_add (hCD' u hu q) hcs)
        exact hq.trans (by nlinarith [norm_nonneg V])
      exact (mul_le_mul_of_nonneg_left
        ((abs_liftedExpect_le β s V hm0_pos _ _ _).trans hD'z)
        (abs_nonneg _)).trans_eq (by ring)
    have h2 : |∑ p : Fin r, ∑ α : Fin N, σ' u p α * liftedZDerivTerm N l β s V r (m t₀) (σ u)
        (fun q ↦ D u q + cascadeShift V (a u) z q) p α| ≤
        (r : ℝ) * (N : ℝ) * (Cσ * C_Z) := by
      have hterm (p : Fin r) (α : Fin N) :
          |σ' u p α * liftedZDerivTerm N l β s V r (m t₀) (σ u)
            (fun q ↦ D u q + cascadeShift V (a u) z q) p α| ≤ Cσ * C_Z := by
        rw [abs_mul]
        have hσ_pa : |σ u p α| ≤ Mσ :=
          (Real.norm_eq_abs (σ u p α)) ▸
            ((norm_le_pi_norm (σ u p) α).trans ((norm_le_pi_norm (σ u) p).trans (hσ_bnd u hu)))
        have hsum_dm : ∑ c : Fin (r + 1), |parisiDeltaM r (m t₀) c| ≤
            ((r + 1 : ℕ) : ℝ) * (2 * max M_m 1) := by
          calc ∑ c : Fin (r + 1), |parisiDeltaM r (m t₀) c|
              ≤ ∑ _c : Fin (r + 1), (2 * max M_m 1) := Finset.sum_le_sum fun c _ ↦
                abs_parisiDeltaM_le hm_lo (hm_lo_le t₀ (Metric.mem_ball_self hη))
                  (hm_le_M t₀ (Metric.mem_ball_self hη)) c
            _ = ((r + 1 : ℕ) : ℝ) * (2 * max M_m 1) := by
                simp [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul (hCσ_le u hu p α)
          ((abs_liftedZDerivTerm_le β s V hm0_pos _ _ p α).trans ?_) (abs_nonneg _) hCσ0
        dsimp only [C_Z]
        refine mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hσ_pa (abs_nonneg _)) (sq_nonneg ‖V‖))
          (add_le_add le_rfl
            ((mul_le_mul_of_nonneg_left hsum_dm (abs_nonneg s)).trans_eq
              (mul_assoc _ _ _).symm))
          (by positivity) (by positivity)
      calc |∑ p : Fin r, ∑ α : Fin N, σ' u p α * liftedZDerivTerm N l β s V r (m t₀) (σ u)
            (fun q ↦ D u q + cascadeShift V (a u) z q) p α|
          ≤ ∑ _p : Fin r, ∑ _α : Fin N, (Cσ * C_Z) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ hterm p α))
        _ = (r : ℝ) * (N : ℝ) * (Cσ * C_Z) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have h2' : (r : ℝ) * (N : ℝ) * (Cσ * C_Z) ≤
        ((r : ℝ) * (N : ℝ) * (Cσ * C_Z) + (r : ℝ) * (Cm * Bm)) * (1 + vecAbsSum z) :=
      (le_add_of_nonneg_right (by positivity)).trans
        (le_mul_of_one_le_right (by dsimp only [C_Z]; positivity) (by linarith))
    exact (((abs_add_le _ _).trans (add_le_add h1 h2)).trans
      (add_le_add le_rfl h2')).trans_eq (by dsimp only [C_F]; ring)
  have hF1_eq := hfixed_raw.unique hfixed_ibp
  have hInt_F1 : Integrable F₁ (gaussVecCascade N) := by
    have h1 : Integrable (fun z ↦ s * β * liftedExpect N l β s V r (m t₀) (σ t₀)
        (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) (D' t₀)) (gaussVecCascade N) := by
      refine ((integrable_prodExpAbs 0).const_mul (|s * β| * ‖D' t₀‖)).mono'
        (continuous_const.mul (continuous_z_shift V (a t₀) (D t₀)
          ((continuous_liftedExpect β s V hm0_pos (D' t₀)).comp
            (continuous_const.prodMk continuous_id)))).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, prodExpAbs_zero_m, mul_one]
      exact mul_le_mul_of_nonneg_left (abs_liftedExpect_le β s V hm0_pos _ _ _) (abs_nonneg _)
    have h2 (α : Fin N) : Integrable (fun z ↦ a' t₀ α * (z α * liftedExpect N l β s V r (m t₀)
        (σ t₀) (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) (V α))) (gaussVecCascade N) := by
      refine ((integrable_vecAbsSum_mul_prodExpAbs 0).const_mul (|a' t₀ α| * ‖V α‖)).mono'
        (continuous_const.mul ((continuous_apply α).mul (continuous_z_shift V (a t₀) (D t₀)
          ((continuous_liftedExpect β s V hm0_pos (V α)).comp
            (continuous_const.prodMk continuous_id))))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, prodExpAbs_zero_m, mul_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul (Finset.single_le_sum (fun j _ ↦ abs_nonneg (z j)) (Finset.mem_univ α))
          (abs_liftedExpect_le β s V hm0_pos _ _ (V α)) (abs_nonneg _)
          (vecAbsSum_nonneg z)).trans_eq (mul_comm _ _)) (abs_nonneg _)
    have h3 (p : Fin r) (α : Fin N) : Integrable (fun z ↦ σ' t₀ p α *
        liftedZDerivTerm N l β s V r (m t₀) (σ t₀)
          (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) p α) (gaussVecCascade N) := by
      set B_pa : ℝ := |σ' t₀ p α| * (|s * β ^ 2| * |σ t₀ p α| * ‖V‖ ^ 2 *
        (1 + |s - 1| + |s| * ∑ c : Fin (r + 1), |parisiDeltaM r (m t₀) c|))
      refine ((integrable_prodExpAbs 0).const_mul B_pa).mono'
        (continuous_const.mul (continuous_z_shift V (a t₀) (D t₀)
          ((continuous_liftedZDerivTerm β s V hm0_pos p α).comp
            (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, prodExpAbs_zero_m, mul_one]
      exact mul_le_mul_of_nonneg_left
        (abs_liftedZDerivTerm_le β s V hm0_pos _ _ p α) (abs_nonneg _)
    have hF1_split : F₁ = fun z ↦
        (s * β * liftedExpect N l β s V r (m t₀) (σ t₀)
          (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) (D' t₀) +
          (s * β) * ∑ α : Fin N, a' t₀ α * (z α * liftedExpect N l β s V r (m t₀) (σ t₀)
            (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) (V α))) +
        ∑ p : Fin r, ∑ α : Fin N, σ' t₀ p α * liftedZDerivTerm N l β s V r (m t₀) (σ t₀)
          (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) p α := by
      ext z; dsimp only [F₁]; rw [liftedExpect_add β s V hm0_pos, hlin_split, mul_add]
    rw [hF1_split]
    exact (h1.add ((integrable_finsetSum Finset.univ fun α _ ↦ h2 α).const_mul _)).add
      (integrable_finsetSum Finset.univ fun p _ ↦
        integrable_finsetSum Finset.univ fun α _ ↦ h3 p α)
  have hInt_M (k : Fin r) : Integrable (fun z ↦ liftedMDerivTerm N l β s V r (m t₀) (σ t₀)
      (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) k) (gaussVecCascade N) := by
    refine ((integrable_prodExpAbs 0).const_mul Bm).mono'
      (continuous_z_shift V (a t₀) (D t₀)
        ((continuous_liftedMDerivTerm β s V hm0_pos k).comp
          (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, prodExpAbs_zero_m, mul_one]
    exact hBm (m t₀) (hm_lo_le t₀ (Metric.mem_ball_self hη))
      (hm_le_M t₀ (Metric.mem_ball_self hη)) (σ t₀) (hσ_bnd t₀ (Metric.mem_ball_self hη)) _ k
  refine hI_deriv.congr_deriv ?_
  have hF'_split : F' t₀ = fun z ↦ F₁ z + ∑ k : Fin r, m' t₀ k *
      liftedMDerivTerm N l β s V r (m t₀) (σ t₀)
        (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) k := rfl
  rw [hF'_split, integral_add hInt_F1
    (integrable_finsetSum Finset.univ fun k _ ↦ (hInt_M k).const_mul _),
    hF1_eq, integral_finsetSum Finset.univ fun k _ ↦ (hInt_M k).const_mul _]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

end Papers.arxiv_2311_18106
