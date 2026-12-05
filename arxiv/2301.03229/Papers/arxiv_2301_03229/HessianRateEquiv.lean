module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Roy, Amit Mitra, and N K Archak,
   "On Strong Consistency and Asymptotic Normality of Least Absolute Deviation Estimators for
   2-dimensional Sinusoidal Model", arXiv:2301.03229 (v1), https://arxiv.org/abs/2301.03229.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2301_03229.HessianAvgConcentration

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Density

/-!
# Uniform Rescaled Hessian Convergence and Asymptotic Rate Equivalence

Uniform convergence in probability of the rescaled smoothed Hessian
$Z_{T,S}(\theta) = (TS)\, D_{T,S}^{-1} \nabla^2 Q^*_{T,S}(\theta) D_{T,S}^{-1}$ to
$2 g(0) \Sigma(\theta_0)$ on shrinking frequency-scaled neighborhoods of $\theta_0$, explicit
coercivity of $\Sigma(\theta_0)$, and joint asymptotic rate equivalence
$D_{T,S}(\tilde{\theta}_{T,S} - \theta'_{T,S}) = o_p(1)$ (`arXiv:2301.03229v1`, Appendix,
Equations `(6)`–`(12)`).

## Main declarations

* `exists_delta_tendsto_measureReal_sup_rescaledSmoothHessian_sub`: uniform convergence in
  probability of `rescaledSmoothHessian` to `(2 * g 0) • infoMatrix θ₀` over shrinking
  `freqScale` balls around $\theta_0$.
* `exists_pos_dotProduct_mulVec_infoMatrix_le`: explicit coercivity lower bound
  $c_\Sigma \|v\|^2 \le v^\top \Sigma(\theta_0) v$ when every component has nonzero amplitude.
* `tendsto_measureReal_rateScale_sub_smoothMinimizer`: joint asymptotic rate equivalence
  $D_{T,S}(\tilde{\theta}_{T,S} - \theta'_{T,S}) \xrightarrow{p} 0$ as $\min\{T, S\} \to \infty$.

## Source correspondence

* `appendix.tex` (`\label{Appendix:2}`, L119–165, Eq. `(6)`–`(12)`):
  all declarations above.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2301_03229

private lemma cont_finset_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_amp_bound_of_isInteriorParam {p : ℕ} {K : Set ℝ} {θ₀ : Param p}
    (hK : IsInteriorParam K θ₀) :
    ∃ M > 0, ∀ k : Fin p, |ampA θ₀ k| ≤ M ∧ |ampB θ₀ k| ≤ M := by
  obtain ⟨R, hR, hball⟩ := hK.1.isBounded.exists_pos_norm_le
  refine ⟨R, hR, fun k ↦ ⟨?_, ?_⟩⟩
  · simpa [ampA_eq, Real.norm_eq_abs] using hball (ampA θ₀ k) (hK.mem_paramBox k).1
  · simpa [ampB_eq, Real.norm_eq_abs] using hball (ampB θ₀ k) (hK.mem_paramBox k).2.1

private lemma unitPartial_prod_bounds {p : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {θ₀ θ : Param p} (hθ₀ : ∀ k, |ampA θ₀ k| ≤ M ∧ |ampB θ₀ k| ≤ M)
    {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S)
    {δ : ℝ} (hδ1 : δ ≤ 1) (hδ : ‖freqScale T S (θ - θ₀)‖ ≤ δ)
    {t s : ℕ} (ht : t ∈ Finset.Icc 1 T) (hs : s ∈ Finset.Icc 1 S)
    (x₁ x₂ : Fin p × Fin 4) :
    |unitPartial θ₀ x₁.1 x₁.2 t s * unitPartial θ₀ x₂.1 x₂.2 t s| ≤ (4 + 6 * M) ^ 2 ∧
    |unitPartial θ x₁.1 x₁.2 t s * unitPartial θ x₂.1 x₂.2 t s -
      unitPartial θ₀ x₁.1 x₁.2 t s * unitPartial θ₀ x₂.1 x₂.2 t s| ≤
      2 * (4 + 6 * M) * (2 + 4 * M) * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hb0 := (unitPartial_and_second_bounds hM hθ₀ hT hS zero_le_one
    (by rw [sub_self, map_zero, norm_zero]) ht hs).1
  have hb := (unitPartial_and_second_bounds hM hθ₀ hT hS hδ1 hδ ht hs).1
  have h01 := (hb0 x₁.1 x₁.2).1
  have h02 := (hb0 x₂.1 x₂.2).1
  have h1 := hb x₁.1 x₁.2
  have h2 := hb x₂.1 x₂.2
  refine ⟨?_, ?_⟩
  · rw [abs_mul, sq]
    exact mul_le_mul h01 h02 (abs_nonneg _) (by positivity)
  · have hrew : unitPartial θ x₁.1 x₁.2 t s * unitPartial θ x₂.1 x₂.2 t s -
        unitPartial θ₀ x₁.1 x₁.2 t s * unitPartial θ₀ x₂.1 x₂.2 t s =
        (unitPartial θ x₁.1 x₁.2 t s - unitPartial θ₀ x₁.1 x₁.2 t s) *
          unitPartial θ x₂.1 x₂.2 t s +
        unitPartial θ₀ x₁.1 x₁.2 t s *
          (unitPartial θ x₂.1 x₂.2 t s - unitPartial θ₀ x₂.1 x₂.2 t s) := by ring
    rw [hrew]
    calc |(_ - _) * _ + _ * (_ - _)|
        ≤ |unitPartial θ x₁.1 x₁.2 t s - unitPartial θ₀ x₁.1 x₁.2 t s| *
            |unitPartial θ x₂.1 x₂.2 t s| +
          |unitPartial θ₀ x₁.1 x₁.2 t s| *
            |unitPartial θ x₂.1 x₂.2 t s - unitPartial θ₀ x₂.1 x₂.2 t s| := by
          simpa [abs_mul] using abs_add_le
            ((unitPartial θ x₁.1 x₁.2 t s - unitPartial θ₀ x₁.1 x₁.2 t s) *
              unitPartial θ x₂.1 x₂.2 t s)
            (unitPartial θ₀ x₁.1 x₁.2 t s *
              (unitPartial θ x₂.1 x₂.2 t s - unitPartial θ₀ x₂.1 x₂.2 t s))
      _ ≤ ((2 + 4 * M) * δ) * (4 + 6 * M) + (4 + 6 * M) * ((2 + 4 * M) * δ) :=
          add_le_add (mul_le_mul h1.2 h2.1 (abs_nonneg _) (by positivity))
            (mul_le_mul h01 h2.2 (abs_nonneg _) (by positivity))
      _ = 2 * (4 + 6 * M) * (2 + 4 * M) * δ := by ring

private lemma exists_delta_tendsto_measureReal_sup_rescaledSmoothHessian_entry_sub
    {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {K : Set ℝ} {θ₀ : Param p} (hK : IsInteriorParam K θ₀)
    (hid : IsIdentifiableMultiParam θ₀) (x₁ x₂ : Fin p × Fin 4)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, Tendsto
      (fun q : ℕ × ℕ ↦
        P.real {ω | ∃ θ : Param p, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ δ ∧
          η ≤ |rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ x₁ x₂ -
            (2 * g 0) * infoMatrix θ₀ x₁ x₂|})
      (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨M, hM, hθ₀⟩ := exists_amp_bound_of_isInteriorParam hK
  obtain ⟨M_g', hMg'⟩ := bddAbove_range_of_isLADNoise hnoise
  let M_g : ℝ := max M_g' 1
  have hMg : ∀ x, g x ≤ M_g := fun x ↦ (hMg' ⟨x, rfl⟩).trans (le_max_left _ _)
  let C_U : ℝ := (4 + 6 * M) ^ 2
  let C_diff : ℝ := 2 * (4 + 6 * M) * (2 + 4 * M)
  have hCU : 0 < C_U := by positivity
  have hCdiff : 0 < C_diff := by positivity
  let g0_bd : ℝ := 2 * g 0 + 1
  have hg0_bd : 0 < g0_bd := by linarith [hnoise.nonneg 0]
  let η₁ : ℝ := η / 6
  have hη₁ : 0 < η₁ := by positivity
  let W : ℕ → ℕ → ℕ → ℕ → ℝ := fun T S t s ↦ wScale T S t s x₁.2 * wScale T S t s x₂.2
  let U₀ : ℕ → ℕ → ℝ := fun t s ↦ unitPartial θ₀ x₁.1 x₁.2 t s * unitPartial θ₀ x₂.1 x₂.2 t s
  have hW_nn : ∀ T S t s, 0 ≤ W T S t s := fun T S t s ↦
    mul_nonneg (wScale_nonneg T S t s x₁.2) (wScale_nonneg T S t s x₂.2)
  have hW_le1 : ∀ {T S t s}, 1 ≤ T → 1 ≤ S → t ∈ Finset.Icc 1 T → s ∈ Finset.Icc 1 S →
      W T S t s ≤ 1 := fun {T S t s} hT hS ht hs ↦
    (mul_le_mul (wScale_le_one hT hS ht hs x₁.2) (wScale_le_one hT hS ht hs x₂.2)
      (wScale_nonneg T S t s x₂.2) zero_le_one).trans_eq (one_mul 1)
  let a₁ : ℕ → ℕ → ℕ → ℕ → ℝ := fun T S t s ↦
    if t ∈ Finset.Icc 1 T ∧ s ∈ Finset.Icc 1 S then W T S t s * U₀ t s else 0
  let a₂ : ℕ → ℕ → ℕ → ℕ → ℝ := fun T S t s ↦
    if t ∈ Finset.Icc 1 T ∧ s ∈ Finset.Icc 1 S then W T S t s else 0
  have ha₁_bd : ∀ T S t s, |a₁ T S t s| ≤ C_U := fun T S t s ↦ by
    dsimp only [a₁]; split_ifs with h
    · have ht := Finset.mem_Icc.mp h.1
      have hs := Finset.mem_Icc.mp h.2
      have hT : 1 ≤ T := by omega
      have hS : 1 ≤ S := by omega
      have hb0 := (unitPartial_and_second_bounds hM.le hθ₀ hT hS zero_le_one
        (by rw [sub_self, map_zero, norm_zero]) h.1 h.2).1
      have hU0 : |U₀ t s| ≤ C_U := by
        dsimp only [U₀, C_U]; rw [abs_mul, sq]
        exact mul_le_mul (hb0 x₁.1 x₁.2).1 (hb0 x₂.1 x₂.2).1 (abs_nonneg _) (by positivity)
      rw [abs_mul, abs_of_nonneg (hW_nn T S t s)]
      calc W T S t s * |U₀ t s| ≤ 1 * C_U :=
            mul_le_mul (hW_le1 hT hS h.1 h.2) hU0 (abs_nonneg _) zero_le_one
        _ = C_U := one_mul _
    · rw [abs_zero]; positivity
  have ha₂_bd : ∀ T S t s, |a₂ T S t s| ≤ 1 := fun T S t s ↦ by
    dsimp only [a₂]; split_ifs with h
    · rw [abs_of_nonneg (hW_nn T S t s)]
      have ht := Finset.mem_Icc.mp h.1
      have hs := Finset.mem_Icc.mp h.2
      exact hW_le1 (by omega) (by omega) h.1 h.2
    · rw [abs_zero]; exact zero_le_one
  obtain ⟨δ₁, hδ₁, hA₁_tend⟩ := exists_delta_tendsto_measureReal_sup_avg_smoothAbsDeriv2
    hnoise hM.le hθ₀ a₁ hCU ha₁_bd (η₀ := η₁) hη₁
  obtain ⟨δ₂, hδ₂, hA₂_tend⟩ := exists_delta_tendsto_measureReal_sup_avg_smoothAbsDeriv2
    hnoise hM.le hθ₀ a₂ zero_lt_one ha₂_bd (η₀ := 1) zero_lt_one
  obtain ⟨δ₃, hδ₃, hA₅_tend⟩ := exists_delta_tendsto_measureReal_sup_hessian_secondPart
    hnoise hM.le hθ₀ x₁ x₂ (η := η₁) hη₁
  let δ : ℝ := min 1 (min δ₁ (min δ₂ (min δ₃ (η₁ / (C_diff * (1 + g0_bd) + 1)))))
  have hδ : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le_δ₁ : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_δ₂ : δ ≤ δ₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_δ₃ : δ ≤ δ₃ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_mul : C_diff * δ * (1 + g0_bd) ≤ η₁ := by
    have hδ_bound : δ ≤ η₁ / (C_diff * (1 + g0_bd) + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    calc C_diff * δ * (1 + g0_bd)
        = (C_diff * (1 + g0_bd)) * δ := by ring
      _ ≤ (C_diff * (1 + g0_bd) + 1) * (η₁ / (C_diff * (1 + g0_bd) + 1)) :=
          mul_le_mul (by linarith) hδ_bound hδ.le (by positivity)
      _ = η₁ := mul_div_cancel₀ _ (by positivity)
  refine ⟨δ, hδ, ?_⟩
  let A₁ : ℕ × ℕ → Set Ω := fun q ↦
    {ω | ∃ θ : Param p, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ δ₁ ∧
      η₁ ≤ |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
        a₁ q.1 q.2 t s * (smoothAbsDeriv2 (smoothRate q.1 q.2)
            (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
          smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω))|}
  let A₂ : ℕ × ℕ → Set Ω := fun q ↦
    {ω | ∃ θ : Param p, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ δ₂ ∧
      1 ≤ |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
        a₂ q.1 q.2 t s * (smoothAbsDeriv2 (smoothRate q.1 q.2)
            (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
          smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω))|}
  let A₃ : ℕ × ℕ → Set Ω := fun q ↦
    {ω | 1 ≤ |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
      smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω) - 2 * g 0|}
  let A₄ : ℕ × ℕ → Set Ω := fun q ↦
    {ω | η₁ / 2 ≤ |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
      a₁ q.1 q.2 t s * (smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω) -
        ∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω') ∂P)|}
  let A₅ : ℕ × ℕ → Set Ω := fun q ↦
    {ω | ∃ θ : Param p, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ δ₃ ∧
      η₁ ≤ |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
        (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2) *
          smoothAbsDeriv (smoothRate q.1 q.2)
            (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
          (if x₁.1 = x₂.1 then unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s else 0)|}
  have hA₃_tend : Tendsto (fun q ↦ P.real (A₃ q)) (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_measureReal_avg_smoothAbsDeriv2_sub hnoise zero_lt_one
  have hA₄_tend : Tendsto (fun q ↦ P.real (A₄ q)) (atTop ×ˢ atTop) (𝓝 0) := by
    have hmul_prod : Tendsto (fun q : ℕ × ℕ ↦ (q.1 : ℝ) * q.2) (atTop ×ˢ atTop) atTop :=
      Filter.Tendsto.atTop_mul_atTop₀
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_fst)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_snd)
    let c₄ : ℝ := ((η₁ / 2) / 2) * min (1 / (4 * C_U)) ((η₁ / 2) / (16 * C_U ^ 2 * M_g))
    have hc₄ : 0 < c₄ := by positivity
    have hdom : Tendsto (fun q : ℕ × ℕ ↦
        2 * Real.exp (-c₄ * ((q.1 : ℝ) * q.2) ^ ((1 : ℝ) / 4))) (atTop ×ˢ atTop) (𝓝 0) := by
      simpa [Function.comp_def] using
        ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc₄)).comp
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)).comp
            hmul_prod)).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [(Filter.eventually_ge_atTop (1 : ℕ)).prod_mk
        (Filter.eventually_ge_atTop (1 : ℕ))] with q ⟨hT, hS⟩
    have hβ : 0 < smoothRate q.1 q.2 := smoothRate_pos hT hS
    have hTS_pos : (0 : ℝ) < (q.1 : ℝ) * q.2 := by
      have : (0 : ℝ) < q.1 := Nat.cast_pos.mpr hT
      have : (0 : ℝ) < q.2 := Nat.cast_pos.mpr hS
      positivity
    have hcont_d2 : Continuous (smoothAbsDeriv2 (smoothRate q.1 q.2)) := by
      rw [funext (smoothAbsDeriv2_eq_max hβ)]; fun_prop
    have hb := prob_abs_avg_weighted_centered_var_ge_le hnoise.1 hnoise.2.1
      (fun u ↦ a₁ q.1 q.2 u.1 u.2) hCU (fun u ↦ ha₁_bd q.1 q.2 u.1 u.2)
      (fun _ x ↦ smoothAbsDeriv2 (smoothRate q.1 q.2) x)
      (fun _ ↦ hcont_d2.measurable) (fun _ x ↦ smoothAbsDeriv2_nonneg hβ x)
      (by positivity : 0 < 2 * smoothRate q.1 q.2)
      (by positivity : 0 < 4 * M_g * smoothRate q.1 q.2)
      (fun _ x ↦ smoothAbsDeriv2_le_two_mul hβ x)
      (fun u ↦ variance_smoothAbsDeriv2_le hnoise hMg hβ u.1 u.2)
      hT hS (η := η₁ / 2) (by positivity)
    have hb' : P.real (A₄ q) ≤
        2 * Real.exp (-((η₁ / 2 / 2) * min (1 / (2 * C_U * (2 * smoothRate q.1 q.2)))
            (η₁ / 2 / (4 * C_U ^ 2 * (4 * M_g * smoothRate q.1 q.2)))) *
          ((q.1 : ℝ) * q.2)) := hb
    refine hb'.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_eq ?_)) zero_le_two
    have hβ_div : (((q.1 : ℝ) * q.2) / smoothRate q.1 q.2) = ((q.1 : ℝ) * q.2) ^ ((1 : ℝ) / 4) := by
      rw [smoothRate_def, div_eq_mul_inv, ← Real.rpow_neg hTS_pos.le,
        ← Real.rpow_one_add' hTS_pos.le (by norm_num)]
      norm_num
    have hmin_eq : min (1 / (2 * C_U * (2 * smoothRate q.1 q.2)))
        (η₁ / 2 / (4 * C_U ^ 2 * (4 * M_g * smoothRate q.1 q.2))) =
        (smoothRate q.1 q.2)⁻¹ * min (1 / (4 * C_U)) ((η₁ / 2) / (16 * C_U ^ 2 * M_g)) := by
      rw [mul_min_of_nonneg _ _ (inv_nonneg.mpr hβ.le)]
      congr 1 <;> (field_simp [hCU.ne', hβ.ne']; ring)
    rw [hmin_eq]
    calc -((η₁ / 2 / 2) * ((smoothRate q.1 q.2)⁻¹ * min (1 / (4 * C_U))
            ((η₁ / 2) / (16 * C_U ^ 2 * M_g)))) * ((q.1 : ℝ) * q.2)
        = -c₄ * (((q.1 : ℝ) * q.2) / smoothRate q.1 q.2) := by
          dsimp only [c₄]; simp only [div_eq_mul_inv]; ring
      _ = -c₄ * ((q.1 : ℝ) * q.2) ^ ((1 : ℝ) / 4) := by rw [hβ_div]
  have hsum_tend : Tendsto
      (fun q ↦ P.real (A₁ q) + (P.real (A₂ q) + (P.real (A₃ q) + (P.real (A₄ q) + P.real (A₅ q)))))
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [add_zero] using
      hA₁_tend.add (hA₂_tend.add (hA₃_tend.add (hA₄_tend.add hA₅_tend)))
  have h_avg_u0 := tendsto_avg_wScale_unitPartial hK hid x₁ x₂
  have h_avg_u0_ev : ∀ᶠ q : ℕ × ℕ in atTop ×ˢ atTop,
      |(2 * g 0) * (((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          W q.1 q.2 t s * U₀ t s) - (2 * g 0) * infoMatrix θ₀ x₁ x₂| ≤ η₁ := by
    have hlim := ((tendsto_const_nhds (x := 2 * g 0)).mul h_avg_u0)
    have hnorm := Metric.tendsto_nhds.mp hlim (η₁ / 2) (half_pos hη₁)
    filter_upwards [hnorm] with q hq
    rw [Real.dist_eq] at hq
    exact hq.le.trans (by linarith)
  have h_g_cont : ContinuousAt g 0 := hnoise.continuous.continuousAt
  obtain ⟨r_g, hr_g, hg_close⟩ :=
    Metric.continuousAt_iff.mp h_g_cont (η₁ / (4 * C_U)) (by positivity)
  have hmul_prod : Tendsto (fun q : ℕ × ℕ ↦ (q.1 : ℝ) * q.2) (atTop ×ˢ atTop) atTop :=
    Filter.Tendsto.atTop_mul_atTop₀
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_fst)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_snd)
  have hβ_tend : Tendsto (fun q : ℕ × ℕ ↦ smoothRate q.1 q.2) (atTop ×ˢ atTop) atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 : ℝ) / 4)).comp hmul_prod
  have h_beta_ev : ∀ᶠ q : ℕ × ℕ in atTop ×ˢ atTop, (smoothRate q.1 q.2)⁻¹ < r_g :=
    (tendsto_inv_atTop_zero.comp hβ_tend).eventually (eventually_lt_nhds hr_g)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [(Filter.eventually_ge_atTop (1 : ℕ)).prod_mk (Filter.eventually_ge_atTop (1 : ℕ)),
    h_avg_u0_ev, h_beta_ev] with q ⟨hT, hS⟩ h_u0_close hβ_inv_lt
  have hβ : 0 < smoothRate q.1 q.2 := smoothRate_pos hT hS
  have hts_nn : (0 : ℝ) ≤ ((q.1 * q.2 : ℝ)⁻¹) := by positivity
  have hTS_pos : (0 : ℝ) < (q.1 : ℝ) * q.2 := by
    have : (0 : ℝ) < q.1 := Nat.cast_pos.mpr hT
    have : (0 : ℝ) < q.2 := Nat.cast_pos.mpr hS
    positivity
  have hts_eq : ((q.1 * q.2 : ℝ)⁻¹) * ((q.1 : ℝ) * q.2) = 1 := inv_mul_cancel₀ hTS_pos.ne'
  have hg_bias : ∀ t s,
      |(∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω') ∂P) - 2 * g 0| ≤
        η₁ / (2 * C_U) := fun t s ↦ by
    have hclose : ∀ x ∈ Set.Icc (-(smoothRate q.1 q.2)⁻¹) (smoothRate q.1 q.2)⁻¹,
        |g x - g 0| ≤ η₁ / (4 * C_U) := fun x hx ↦ by
      have hdist : dist x 0 < r_g := by
        rw [Real.dist_eq, sub_zero]
        exact (abs_le.mpr hx).trans_lt hβ_inv_lt
      exact (hg_close hdist).le
    have h1 := abs_expectation_smoothAbsDeriv2_sub_le hnoise hβ hclose t s
    exact h1.trans_eq (by field_simp [hCU.ne']; ring)
  have hsub : {ω | ∃ θ : Param p, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ δ ∧
      η ≤ |rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ x₁ x₂ -
        (2 * g 0) * infoMatrix θ₀ x₁ x₂|} ⊆
      A₁ q ∪ (A₂ q ∪ (A₃ q ∪ (A₄ q ∪ A₅ q))) := by
    intro ω ⟨θ, hθ_ball, hge⟩
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨h1, h2, h3, h4, h5⟩
    have hnot1 : |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
        a₁ q.1 q.2 t s * (smoothAbsDeriv2 (smoothRate q.1 q.2)
            (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
          smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω))| < η₁ := by
      rw [Set.mem_ofPred_eq] at h1; push Not at h1
      exact h1 θ (hθ_ball.trans hδ_le_δ₁)
    have hnot2 : |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
        a₂ q.1 q.2 t s * (smoothAbsDeriv2 (smoothRate q.1 q.2)
            (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
          smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω))| < 1 := by
      rw [Set.mem_ofPred_eq] at h2; push Not at h2
      exact h2 θ (hθ_ball.trans hδ_le_δ₂)
    have hnot3 : |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
        smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω) - 2 * g 0| < 1 := by
      rw [Set.mem_ofPred_eq] at h3; exact not_le.mp h3
    have hnot4 : |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
        a₁ q.1 q.2 t s * (smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω) -
          ∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω') ∂P)| < η₁ / 2 := by
      rw [Set.mem_ofPred_eq] at h4; exact not_le.mp h4
    have hnot5 : |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
        W q.1 q.2 t s * smoothAbsDeriv (smoothRate q.1 q.2)
            (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
          (if x₁.1 = x₂.1 then unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s else 0)| < η₁ := by
      rw [Set.mem_ofPred_eq] at h5; push Not at h5
      exact h5 θ (hθ_ball.trans hδ_le_δ₃)
    have havg_d2_eps : ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
        smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω) ≤ g0_bd := by
      have := (abs_le.mp hnot3.le).2
      dsimp only [g0_bd]; linarith
    have havg_d2_theta : ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
        W q.1 q.2 t s * smoothAbsDeriv2 (smoothRate q.1 q.2)
          (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) ≤ 1 + g0_bd := by
      have ha₂_eq : ∀ t ∈ Finset.Icc 1 q.1, ∀ s ∈ Finset.Icc 1 q.2,
          a₂ q.1 q.2 t s = W q.1 q.2 t s := fun _ ht _ hs ↦ by
        simp only [a₂, ht, hs, and_self, ↓reduceIte]
      have hdiff_le : ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          W q.1 q.2 t s * (smoothAbsDeriv2 (smoothRate q.1 q.2)
              (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
            smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω)) ≤ 1 := by
        have heq : ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
              W q.1 q.2 t s * (smoothAbsDeriv2 (smoothRate q.1 q.2)
                  (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
                smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω)) =
            ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
              a₂ q.1 q.2 t s * (smoothAbsDeriv2 (smoothRate q.1 q.2)
                  (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
                smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω)) :=
          Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun s hs ↦ by
            rw [ha₂_eq t ht s hs]
        rw [heq]; exact (abs_le.mp hnot2.le).2
      have hW_eps : ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          W q.1 q.2 t s * smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω) ≤ g0_bd := by
        refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦
          Finset.sum_le_sum fun s hs ↦ mul_le_of_le_one_left (smoothAbsDeriv2_nonneg hβ _)
            (hW_le1 hT hS ht hs)) hts_nn) havg_d2_eps
      have hsum_add : ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          W q.1 q.2 t s * smoothAbsDeriv2 (smoothRate q.1 q.2)
            (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) =
          (((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            W q.1 q.2 t s * (smoothAbsDeriv2 (smoothRate q.1 q.2)
                (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
              smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω))) +
          (((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            W q.1 q.2 t s * smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω)) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      linarith
    let S_main : ℝ := ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
      W q.1 q.2 t s * smoothAbsDeriv2 (smoothRate q.1 q.2)
          (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
        (unitPartial θ x₁.1 x₁.2 t s * unitPartial θ x₂.1 x₂.2 t s)
    let S_U0 : ℝ := ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
      W q.1 q.2 t s * smoothAbsDeriv2 (smoothRate q.1 q.2)
          (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) * U₀ t s
    let S_eps : ℝ := ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
      W q.1 q.2 t s * smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω) * U₀ t s
    let S_exp : ℝ := ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
      W q.1 q.2 t s * (∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω') ∂P) * U₀ t s
    let S_det : ℝ := (2 * g 0) * (((q.1 * q.2 : ℝ)⁻¹) *
      ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2, W q.1 q.2 t s * U₀ t s)
    let S_sec : ℝ := ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
      W q.1 q.2 t s * smoothAbsDeriv (smoothRate q.1 q.2)
          (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
        (if x₁.1 = x₂.1 then unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s else 0)
    have hT1 : |S_main - S_U0| ≤ η₁ := by
      have hsub_eq : S_main - S_U0 = ((q.1 * q.2 : ℝ)⁻¹) *
          ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            W q.1 q.2 t s * smoothAbsDeriv2 (smoothRate q.1 q.2)
                (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
              (unitPartial θ x₁.1 x₁.2 t s * unitPartial θ x₂.1 x₂.2 t s - U₀ t s) := by
        dsimp only [S_main, S_U0]; rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hsub_eq, abs_mul, abs_of_nonneg hts_nn]
      calc ((q.1 * q.2 : ℝ)⁻¹) * |∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2, _|
          ≤ ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
              (W q.1 q.2 t s * smoothAbsDeriv2 (smoothRate q.1 q.2)
                  (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
                (C_diff * δ)) := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun t ht ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun s hs ↦ ?_))) hts_nn
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hW_nn q.1 q.2 t s)
              (smoothAbsDeriv2_nonneg hβ _))]
            exact mul_le_mul_of_nonneg_left
              (unitPartial_prod_bounds hM.le hθ₀ hT hS hδ_le1 hθ_ball ht hs x₁ x₂).2
              (mul_nonneg (hW_nn q.1 q.2 t s) (smoothAbsDeriv2_nonneg hβ _))
        _ = (C_diff * δ) * (((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
              W q.1 q.2 t s * smoothAbsDeriv2 (smoothRate q.1 q.2)
                (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω)) := by
            simp_rw [← Finset.sum_mul]; ring
        _ ≤ (C_diff * δ) * (1 + g0_bd) := mul_le_mul_of_nonneg_left havg_d2_theta (by positivity)
        _ ≤ η₁ := by nlinarith [hδ_mul]
    have hT2 : |S_U0 - S_eps| ≤ η₁ := by
      have ha₁_eq : ∀ t ∈ Finset.Icc 1 q.1, ∀ s ∈ Finset.Icc 1 q.2,
          a₁ q.1 q.2 t s = W q.1 q.2 t s * U₀ t s := fun _ ht _ hs ↦ by
        simp only [a₁, ht, hs, and_self, ↓reduceIte]
      have heq : S_U0 - S_eps = ((q.1 * q.2 : ℝ)⁻¹) *
          ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            a₁ q.1 q.2 t s * (smoothAbsDeriv2 (smoothRate q.1 q.2)
                (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
              smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω)) := by
        dsimp only [S_U0, S_eps]; rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [ha₁_eq t ht s hs]; ring
      rw [heq]; exact hnot1.le
    have hT3 : |S_eps - S_exp| ≤ η₁ / 2 := by
      have ha₁_eq : ∀ t ∈ Finset.Icc 1 q.1, ∀ s ∈ Finset.Icc 1 q.2,
          a₁ q.1 q.2 t s = W q.1 q.2 t s * U₀ t s := fun _ ht _ hs ↦ by
        simp only [a₁, ht, hs, and_self, ↓reduceIte]
      have heq : S_eps - S_exp = ((q.1 * q.2 : ℝ)⁻¹) *
          ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            a₁ q.1 q.2 t s * (smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω) -
              ∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω') ∂P) := by
        dsimp only [S_eps, S_exp]; rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [ha₁_eq t ht s hs]; ring
      rw [heq]; exact hnot4.le
    have hT4 : |S_exp - S_det| ≤ η₁ / 2 := by
      have ha₁_eq : ∀ t ∈ Finset.Icc 1 q.1, ∀ s ∈ Finset.Icc 1 q.2,
          a₁ q.1 q.2 t s = W q.1 q.2 t s * U₀ t s := fun _ ht _ hs ↦ by
        simp only [a₁, ht, hs, and_self, ↓reduceIte]
      have heq : S_exp - S_det = ((q.1 * q.2 : ℝ)⁻¹) *
          ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            a₁ q.1 q.2 t s *
              ((∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω') ∂P) - 2 * g 0) := by
        dsimp only [S_exp, S_det]
        rw [mul_left_comm (2 * g 0), ← mul_sub]
        congr 1; simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [ha₁_eq t ht s hs]; ring
      rw [heq, abs_mul, abs_of_nonneg hts_nn]
      calc ((q.1 * q.2 : ℝ)⁻¹) * |∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2, _|
          ≤ ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
              (C_U * (η₁ / (2 * C_U))) := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun t _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun s _ ↦ ?_))) hts_nn
            rw [abs_mul]
            exact mul_le_mul (ha₁_bd q.1 q.2 t s) (hg_bias t s) (abs_nonneg _) hCU.le
        _ = η₁ / 2 := by
            simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
            calc ((q.1 * q.2 : ℝ)⁻¹) * ((q.1 : ℝ) * ((q.2 : ℝ) * (C_U * (η₁ / (2 * C_U)))))
                = (((q.1 * q.2 : ℝ)⁻¹) * ((q.1 : ℝ) * q.2)) * (C_U * (η₁ / (2 * C_U))) := by ring
              _ = η₁ / 2 := by rw [hts_eq, one_mul]; field_simp [hCU.ne']
    have hH_eq :
        rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ x₁ x₂ = S_main - S_sec := by
      rw [rescaledSmoothHessian_observedSignal_eq θ₀ ε hT hS ω θ x₁ x₂]
      dsimp only [S_main, S_sec]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    have h_tri : |rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ x₁ x₂ -
          (2 * g 0) * infoMatrix θ₀ x₁ x₂| ≤
        |S_main - S_U0| + |S_U0 - S_eps| + |S_eps - S_exp| +
          |S_exp - S_det| + |S_det - (2 * g 0) * infoMatrix θ₀ x₁ x₂| + |S_sec| := by
      have hdecomp : rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ x₁ x₂ -
            (2 * g 0) * infoMatrix θ₀ x₁ x₂ =
          ((S_main - S_U0) + (S_U0 - S_eps) + (S_eps - S_exp) +
            (S_exp - S_det) + (S_det - (2 * g 0) * infoMatrix θ₀ x₁ x₂)) + (-S_sec) := by
        rw [hH_eq]; ring
      rw [hdecomp]
      have ha := abs_add_le
        ((S_main - S_U0) + (S_U0 - S_eps) + (S_eps - S_exp) +
          (S_exp - S_det) + (S_det - (2 * g 0) * infoMatrix θ₀ x₁ x₂)) (-S_sec)
      rw [abs_neg] at ha
      linarith [abs_add_le ((S_main - S_U0) + (S_U0 - S_eps) + (S_eps - S_exp) + (S_exp - S_det))
          (S_det - (2 * g 0) * infoMatrix θ₀ x₁ x₂),
        abs_add_le ((S_main - S_U0) + (S_U0 - S_eps) + (S_eps - S_exp)) (S_exp - S_det),
        abs_add_le ((S_main - S_U0) + (S_U0 - S_eps)) (S_eps - S_exp),
        abs_add_le (S_main - S_U0) (S_U0 - S_eps)]
    have hS_sec_lt : |S_sec| < η₁ := hnot5
    have hsum_lt : |S_main - S_U0| + |S_U0 - S_eps| + |S_eps - S_exp| +
        |S_exp - S_det| + |S_det - (2 * g 0) * infoMatrix θ₀ x₁ x₂| + |S_sec| < 5 * η₁ := by
      linarith [hT1, hT2, hT3, hT4, h_u0_close, hS_sec_lt]
    have h5eta : 5 * η₁ < η := by dsimp only [η₁]; linarith
    linarith [hge, h_tri, hsum_lt, h5eta]
  have hunion : P.real (A₁ q ∪ (A₂ q ∪ (A₃ q ∪ (A₄ q ∪ A₅ q)))) ≤
      P.real (A₁ q) + (P.real (A₂ q) + (P.real (A₃ q) + (P.real (A₄ q) + P.real (A₅ q)))) := by
    refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
    refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
    refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
    exact measureReal_union_le _ _
  exact (measureReal_mono hsub).trans hunion

/-- Uniform convergence in probability of the rescaled smoothed Hessian
$Z_{T,S}(\theta) = (TS)\, D_{T,S}^{-1} \nabla^2 Q^*_{T,S}(\theta) D_{T,S}^{-1}$ to
$2 g(0) \Sigma(\theta_0)$ over `{θ | ‖freqScale T S (θ - θ₀)‖ ≤ δ}` (`appendix.tex` Eq. `(12)`). -/
theorem exists_delta_tendsto_measureReal_sup_rescaledSmoothHessian_sub
    {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {K : Set ℝ} {θ₀ : Param p} (hK : IsInteriorParam K θ₀) (hid : IsIdentifiableMultiParam θ₀)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, Tendsto
      (fun q : ℕ × ℕ ↦
        P.real {ω | ∃ θ : Param p, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ δ ∧
          η ≤ ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
            |rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ x₁ x₂ -
              (2 * g 0) * infoMatrix θ₀ x₁ x₂|})
      (atTop ×ˢ atTop) (𝓝 0) := by
  by_cases hp0 : p = 0
  · subst hp0
    refine ⟨1, zero_lt_one, ?_⟩
    have hemp : ∀ q : ℕ × ℕ,
        {ω : Ω | ∃ θ : Param 0, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ 1 ∧
          η ≤ ∑ x₁ : Fin 0 × Fin 4, ∑ x₂ : Fin 0 × Fin 4,
            |rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ x₁ x₂ -
              (2 * g 0) * infoMatrix θ₀ x₁ x₂|} = ∅ := fun q ↦ by
      ext ω; simp only [Finset.univ_eq_empty, Finset.sum_empty, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_le]
      exact fun _ _ ↦ hη
    simp only [hemp, measureReal_empty, tendsto_const_nhds]
  have : Nonempty (Fin p) := ⟨⟨0, Nat.pos_of_ne_zero hp0⟩⟩
  have hn_pos : 0 < (Fintype.card ((Fin p × Fin 4) × (Fin p × Fin 4)) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
    positivity
  let N : ℝ := Fintype.card ((Fin p × Fin 4) × (Fin p × Fin 4))
  have hentry : ∀ z : (Fin p × Fin 4) × (Fin p × Fin 4),
      ∃ δ_z > 0, Tendsto
        (fun q : ℕ × ℕ ↦
          P.real {ω | ∃ θ : Param p, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ δ_z ∧
            η / N ≤ |rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ z.1 z.2 -
              (2 * g 0) * infoMatrix θ₀ z.1 z.2|})
        (atTop ×ˢ atTop) (𝓝 0) := fun z ↦
    exists_delta_tendsto_measureReal_sup_rescaledSmoothHessian_entry_sub
      hnoise hK hid z.1 z.2 (div_pos hη hn_pos)
  choose δ_z hδ_z h_tend using hentry
  let δ₀ : ℝ := (Finset.univ : Finset ((Fin p × Fin 4) × (Fin p × Fin 4))).inf'
    Finset.univ_nonempty δ_z
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun z _ ↦ hδ_z z
  have hδ₀_le : ∀ z, δ₀ ≤ δ_z z := fun z ↦ Finset.inf'_le δ_z (Finset.mem_univ z)
  refine ⟨δ₀, hδ₀, ?_⟩
  let E : ((Fin p × Fin 4) × (Fin p × Fin 4)) → ℕ × ℕ → Set Ω := fun z q ↦
    {ω | ∃ θ : Param p, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ δ_z z ∧
      η / N ≤ |rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ z.1 z.2 -
        (2 * g 0) * infoMatrix θ₀ z.1 z.2|}
  have hsum_tend : Tendsto (fun q : ℕ × ℕ ↦ ∑ z, P.real (E z q)) (atTop ×ˢ atTop) (𝓝 0) := by
    have hstep : ∀ s : Finset ((Fin p × Fin 4) × (Fin p × Fin 4)),
        Tendsto (fun q : ℕ × ℕ ↦ ∑ z ∈ s, P.real (E z q)) (atTop ×ˢ atTop) (𝓝 0) := by
      classical
      intro s; induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | @insert a s ha ih =>
        simpa only [Finset.sum_insert ha, add_zero] using (h_tend a).add ih
    exact hstep Finset.univ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun q ↦ ?_)
  have hsub : {ω | ∃ θ : Param p, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ δ₀ ∧
      η ≤ ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
        |rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ x₁ x₂ -
          (2 * g 0) * infoMatrix θ₀ x₁ x₂|} ⊆
      ⋃ z : (Fin p × Fin 4) × (Fin p × Fin 4), E z q := by
    intro ω ⟨θ, hθ_ball, hge⟩
    rw [Set.mem_iUnion]
    by_contra hall; push Not at hall
    have hsmall : ∀ z : (Fin p × Fin 4) × (Fin p × Fin 4),
        |rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ z.1 z.2 -
          (2 * g 0) * infoMatrix θ₀ z.1 z.2| < η / N := fun z ↦ by
      have hz := hall z
      simp only [E, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hz
      exact hz θ (hθ_ball.trans (hδ₀_le z))
    have hsum_lt : ∑ z : (Fin p × Fin 4) × (Fin p × Fin 4),
        |rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ z.1 z.2 -
          (2 * g 0) * infoMatrix θ₀ z.1 z.2| < η := by
      calc ∑ z : (Fin p × Fin 4) × (Fin p × Fin 4),
              |rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ z.1 z.2 -
                (2 * g 0) * infoMatrix θ₀ z.1 z.2|
          < ∑ _z : (Fin p × Fin 4) × (Fin p × Fin 4), (η / N) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ ↦ hsmall z
        _ = η := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
            exact mul_div_cancel₀ _ hn_pos.ne'
    have hsum_eq : ∑ z : (Fin p × Fin 4) × (Fin p × Fin 4),
        |rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ z.1 z.2 -
          (2 * g 0) * infoMatrix θ₀ z.1 z.2| =
        ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
          |rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ x₁ x₂ -
            (2 * g 0) * infoMatrix θ₀ x₁ x₂| := Fintype.sum_prod_type _
    linarith
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le fun z ↦ E z q)

/-- Explicit coercivity lower bound $c_\Sigma \|v\|^2 \le v^\top \Sigma(\theta_0) v$ whenever every
harmonic component of $\theta_0$ has nonzero amplitude $(A_k^0, B_k^0) \neq (0, 0)$. -/
theorem exists_pos_dotProduct_mulVec_infoMatrix_le {p : ℕ} {θ₀ : Param p}
    (hamp : ∀ k : Fin p, (ampA θ₀ k, ampB θ₀ k) ≠ (0, 0)) :
    ∃ c > 0, ∀ v : Param p,
      c * ‖v‖ ^ 2 ≤ (v : Fin p × Fin 4 → ℝ) ⬝ᵥ infoMatrix θ₀ *ᵥ (v : Fin p × Fin 4 → ℝ) := by
  have hblock : ∀ A B : ℝ, (A, B) ≠ (0, 0) → ∃ c_k > 0, ∀ x : Fin 4 → ℝ,
      c_k * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ≤ x ⬝ᵥ infoBlock A B *ᵥ x := by
    intro A B hAB
    have hR_pos : 0 < A ^ 2 + B ^ 2 := by
      by_contra hle
      have hzero : A ^ 2 + B ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
      exact hAB (Prod.ext (by nlinarith [sq_nonneg A, sq_nonneg B])
        (by nlinarith [sq_nonneg A, sq_nonneg B]))
    let R2 : ℝ := A ^ 2 + B ^ 2
    let m : ℝ := 1 / (24 * (R2 + 1))
    let c_k : ℝ := min (m / 2) (R2 / 48)
    have hm_pos : 0 < m := by positivity
    have hck_pos : 0 < c_k := by positivity
    refine ⟨c_k, hck_pos, fun x ↦ ?_⟩
    rw [dotProduct_mulVec_infoBlock_eq]
    have hx0 : x 0 ^ 2 / 2 ≤ (x 0 + B * (x 2 + x 3) / 2) ^ 2 +
        (B * (x 2 + x 3) / 2) ^ 2 := by
      nlinarith [sq_nonneg ((x 0 + B * (x 2 + x 3) / 2) + B * (x 2 + x 3) / 2)]
    have hx1 : x 1 ^ 2 / 2 ≤ (x 1 - A * (x 2 + x 3) / 2) ^ 2 +
        (A * (x 2 + x 3) / 2) ^ 2 := by
      nlinarith [sq_nonneg ((x 1 - A * (x 2 + x 3) / 2) - A * (x 2 + x 3) / 2)]
    have hx23 : (B * (x 2 + x 3) / 2) ^ 2 + (A * (x 2 + x 3) / 2) ^ 2 ≤
        R2 * (x 2 ^ 2 + x 3 ^ 2) / 2 := by
      have hsq : (x 2 + x 3) ^ 2 ≤ 2 * (x 2 ^ 2 + x 3 ^ 2) := by
        nlinarith [sq_nonneg (x 2 - x 3)]
      dsimp only [R2]
      calc (B * (x 2 + x 3) / 2) ^ 2 + (A * (x 2 + x 3) / 2) ^ 2
          = (A ^ 2 + B ^ 2) * (x 2 + x 3) ^ 2 / 4 := by ring
        _ ≤ (A ^ 2 + B ^ 2) * (2 * (x 2 ^ 2 + x 3 ^ 2)) / 4 := by gcongr
        _ = (A ^ 2 + B ^ 2) * (x 2 ^ 2 + x 3 ^ 2) / 2 := by ring
    have hm_le_half : m ≤ 1 / 2 := by
      dsimp only [m]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hm_R2 : m * (R2 / 2) ≤ R2 / 48 := by
      dsimp only [m]
      calc (1 / (24 * (R2 + 1))) * (R2 / 2)
          = R2 / (48 * (R2 + 1)) := by field_simp [(by positivity : R2 + 1 ≠ 0)]; ring
        _ ≤ R2 / 48 := div_le_div_of_nonneg_left hR_pos.le (by norm_num) (by nlinarith)
    have hsum01 : (m / 2) * (x 0 ^ 2 + x 1 ^ 2) ≤
        m * ((x 0 + B * (x 2 + x 3) / 2) ^ 2 + (x 1 - A * (x 2 + x 3) / 2) ^ 2) +
          (R2 / 48) * (x 2 ^ 2 + x 3 ^ 2) := by
      calc (m / 2) * (x 0 ^ 2 + x 1 ^ 2)
          = m * (x 0 ^ 2 / 2 + x 1 ^ 2 / 2) := by ring
        _ ≤ m * ((x 0 + B * (x 2 + x 3) / 2) ^ 2 + (x 1 - A * (x 2 + x 3) / 2) ^ 2 +
              R2 * (x 2 ^ 2 + x 3 ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
        _ = m * ((x 0 + B * (x 2 + x 3) / 2) ^ 2 + (x 1 - A * (x 2 + x 3) / 2) ^ 2) +
              (m * (R2 / 2)) * (x 2 ^ 2 + x 3 ^ 2) := by ring
        _ ≤ m * ((x 0 + B * (x 2 + x 3) / 2) ^ 2 + (x 1 - A * (x 2 + x 3) / 2) ^ 2) +
              (R2 / 48) * (x 2 ^ 2 + x 3 ^ 2) := by
            gcongr
    have hck_01 : c_k * (x 0 ^ 2 + x 1 ^ 2) ≤
        (x 0 + B * (x 2 + x 3) / 2) ^ 2 / 2 + (x 1 - A * (x 2 + x 3) / 2) ^ 2 / 2 +
          (R2 / 48) * (x 2 ^ 2 + x 3 ^ 2) := by
      calc c_k * (x 0 ^ 2 + x 1 ^ 2)
          ≤ (m / 2) * (x 0 ^ 2 + x 1 ^ 2) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ m * ((x 0 + B * (x 2 + x 3) / 2) ^ 2 + (x 1 - A * (x 2 + x 3) / 2) ^ 2) +
              (R2 / 48) * (x 2 ^ 2 + x 3 ^ 2) := hsum01
        _ ≤ (1 / 2) * ((x 0 + B * (x 2 + x 3) / 2) ^ 2 + (x 1 - A * (x 2 + x 3) / 2) ^ 2) +
              (R2 / 48) * (x 2 ^ 2 + x 3 ^ 2) := by gcongr
        _ = (x 0 + B * (x 2 + x 3) / 2) ^ 2 / 2 + (x 1 - A * (x 2 + x 3) / 2) ^ 2 / 2 +
              (R2 / 48) * (x 2 ^ 2 + x 3 ^ 2) := by ring
    have hck_23 : c_k * (x 2 ^ 2 + x 3 ^ 2) ≤ (R2 / 48) * (x 2 ^ 2 + x 3 ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    linarith
  by_cases hp0 : p = 0
  · subst hp0
    refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    have hv0 : v = 0 := by ext ⟨k, _⟩; exact Fin.elim0 k
    subst hv0; simp
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
  have hcomp : ∀ k : Fin p, ∃ c_k > 0, ∀ x : Fin 4 → ℝ,
      c_k * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ≤
        x ⬝ᵥ infoBlock (ampA θ₀ k) (ampB θ₀ k) *ᵥ x :=
    fun k ↦ hblock (ampA θ₀ k) (ampB θ₀ k) (hamp k)
  choose c_k hc_k hc_le using hcomp
  have hne : (Finset.univ : Finset (Fin p)).Nonempty :=
    ⟨⟨0, hp_pos⟩, Finset.mem_univ _⟩
  let c : ℝ := (Finset.univ : Finset (Fin p)).inf' hne c_k
  have hc : 0 < c := (Finset.lt_inf'_iff hne).mpr fun k _ ↦ hc_k k
  refine ⟨c, hc, fun v ↦ ?_⟩
  rw [dotProduct_mulVec_infoMatrix_eq, EuclideanSpace.norm_sq_eq]
  have hsum_eq : ∑ x : Fin p × Fin 4, ‖v x‖ ^ 2 =
      ∑ k : Fin p, ((v (k, 0)) ^ 2 + (v (k, 1)) ^ 2 + (v (k, 2)) ^ 2 + (v (k, 3)) ^ 2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  rw [hsum_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  calc c * ((v (k, 0)) ^ 2 + (v (k, 1)) ^ 2 + (v (k, 2)) ^ 2 + (v (k, 3)) ^ 2)
      ≤ c_k k * ((v (k, 0)) ^ 2 + (v (k, 1)) ^ 2 + (v (k, 2)) ^ 2 + (v (k, 3)) ^ 2) :=
        mul_le_mul_of_nonneg_right (Finset.inf'_le c_k (Finset.mem_univ k)) (by positivity)
    _ ≤ (fun j ↦ v (k, j)) ⬝ᵥ infoBlock (ampA θ₀ k) (ampB θ₀ k) *ᵥ (fun j ↦ v (k, j)) :=
        hc_le k (fun j ↦ v (k, j))

private lemma abs_sum_prod_le_norm_sq {p : ℕ} (M : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ)
    (v : Param p) :
    |∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, v x₁ * (M x₁ x₂ * v x₂)| ≤
      (∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, |M x₁ x₂|) * ‖v‖ ^ 2 := by
  calc |∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, v x₁ * (M x₁ x₂ * v x₂)|
      ≤ ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, |v x₁ * (M x₁ x₂ * v x₂)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x₁ _ ↦
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, |M x₁ x₂| * ‖v‖ ^ 2 := by
        refine Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun x₂ _ ↦ ?_
        have h1 : |v x₁| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v x₁
        have h2 : |v x₂| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v x₂
        rw [abs_mul, abs_mul]
        calc |v x₁| * (|M x₁ x₂| * |v x₂|)
            = |M x₁ x₂| * (|v x₁| * |v x₂|) := by ring
          _ ≤ |M x₁ x₂| * (‖v‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _))
                (abs_nonneg _)
          _ = |M x₁ x₂| * ‖v‖ ^ 2 := by ring
    _ = (∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, |M x₁ x₂|) * ‖v‖ ^ 2 := by
        simp_rw [← Finset.sum_mul]

/-- Joint asymptotic rate equivalence $D_{T,S}(\tilde{\theta}_{T,S} - \theta'_{T,S}) = o_p(1)$ as
$\min\{T, S\} \to \infty$ (`appendix.tex` L119–165). -/
theorem tendsto_measureReal_rateScale_sub_smoothMinimizer {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) (hg0 : 0 < g 0) {K : Set ℝ} {θ₀ : Param p}
    (hint : IsInteriorParam K θ₀) (hid : IsIdentifiableMultiParam θ₀)
    {θ_hat θ_smooth : ℕ → ℕ → Ω → Param p}
    (hmeas_lad : ∀ T S, Measurable (θ_hat T S))
    (hmin_lad : ∀ T S ω, θ_hat T S ω ∈ paramBox K p ∧
      IsMinOn (ladObjective (observedSignal θ₀ ε) T S ω) (paramBox K p) (θ_hat T S ω))
    (hmeas_smooth : ∀ T S, Measurable (θ_smooth T S))
    (hmin_smooth : ∀ T S ω, θ_smooth T S ω ∈ paramBox K p ∧
      IsMinOn (smoothLADObj (observedSignal θ₀ ε) T S ω) (paramBox K p) (θ_smooth T S ω))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Tendsto
      (fun q : ℕ × ℕ ↦
        P.real {ω | ε₀ ≤ ‖rateScale q.1 q.2
          (permuteParam (alignPerm θ₀ (θ_hat q.1 q.2 ω)) (θ_hat q.1 q.2 ω) -
            permuteParam (alignPerm θ₀ (θ_smooth q.1 q.2 ω)) (θ_smooth q.1 q.2 ω))‖})
      (atTop ×ˢ atTop) (𝓝 0) := by
  by_cases hp0 : p = 0
  · subst hp0
    have hemp : ∀ q : ℕ × ℕ,
        {ω : Ω | ε₀ ≤ ‖rateScale q.1 q.2
          (permuteParam (alignPerm θ₀ (θ_hat q.1 q.2 ω)) (θ_hat q.1 q.2 ω) -
            permuteParam (alignPerm θ₀ (θ_smooth q.1 q.2 ω)) (θ_smooth q.1 q.2 ω))‖} = ∅ := by
      intro q; ext ω
      have h0 : rateScale q.1 q.2
          (permuteParam (alignPerm θ₀ (θ_hat q.1 q.2 ω)) (θ_hat q.1 q.2 ω) -
            permuteParam (alignPerm θ₀ (θ_smooth q.1 q.2 ω)) (θ_smooth q.1 q.2 ω)) = 0 := by
        ext ⟨k, _⟩; exact Fin.elim0 k
      simp only [h0, norm_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hε₀
    simp only [hemp, measureReal_empty, tendsto_const_nhds]
  obtain ⟨c_sig, hc_sig, hcoerc⟩ := exists_pos_dotProduct_mulVec_infoMatrix_le hid.1
  let c₀ : ℝ := g 0 * c_sig
  have hc₀ : 0 < c₀ := mul_pos hg0 hc_sig
  obtain ⟨δ, hδ, hH_tend⟩ := exists_delta_tendsto_measureReal_sup_rescaledSmoothHessian_sub
    hnoise hint hid (η := c₀) hc₀
  have hfreq_scale_cont : ∀ T S : ℕ, Continuous (fun v : Param p ↦ freqScale T S v) := fun T S ↦ by
    change Continuous (fun v : Param p ↦
      (WithLp.linearEquiv 2 ℝ (Fin p × Fin 4 → ℝ)).symm
        (fun x ↦ freqFactor T S x.2 * v x))
    refine (WithLp.linearEquiv 2 ℝ (Fin p × Fin 4 → ℝ)).symm.toContinuousLinearEquiv.continuous
      |>.comp (continuous_pi fun x ↦ continuous_const.mul (PiLp.continuous_apply 2 _ x))
  let θ_hat_al : ℕ → ℕ → Ω → Param p := fun T S ω ↦
    permuteParam (alignPerm θ₀ (θ_hat T S ω)) (θ_hat T S ω)
  let θ_smooth_al : ℕ → ℕ → Ω → Param p := fun T S ω ↦
    permuteParam (alignPerm θ₀ (θ_smooth T S ω)) (θ_smooth T S ω)
  have hmeas_hat_al : ∀ T S, Measurable (θ_hat_al T S) := fun T S ↦
    (measurable_permuteParam_alignPerm θ₀).comp (hmeas_lad T S)
  have hmeas_smooth_al : ∀ T S, Measurable (θ_smooth_al T S) := fun T S ↦
    (measurable_permuteParam_alignPerm θ₀).comp (hmeas_smooth T S)
  have hfreq_hat_meas : ∀ q : ℕ × ℕ,
      MeasurableSet {ω | ‖freqScale q.1 q.2 (θ_hat_al q.1 q.2 ω - θ₀)‖ ≤ δ} := fun q ↦
    (isClosed_le ((hfreq_scale_cont q.1 q.2).comp (continuous_id.sub continuous_const)).norm
      continuous_const).measurableSet.preimage (hmeas_hat_al q.1 q.2)
  have hfreq_smooth_meas : ∀ q : ℕ × ℕ,
      MeasurableSet {ω | ‖freqScale q.1 q.2 (θ_smooth_al q.1 q.2 ω - θ₀)‖ ≤ δ} := fun q ↦
    (isClosed_le ((hfreq_scale_cont q.1 q.2).comp (continuous_id.sub continuous_const)).norm
      continuous_const).measurableSet.preimage (hmeas_smooth_al q.1 q.2)
  have hgrad_meas : ∀ q : ℕ × ℕ,
      MeasurableSet
        {ω | smoothLADGrad (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth_al q.1 q.2 ω) = 0} :=
    fun q ↦ by
    let F : Ω → Param p := fun ω ↦
      smoothLADGrad (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth_al q.1 q.2 ω)
    have hF_meas : Measurable F := by
      refine (WithLp.linearEquiv 2 ℝ (Fin p × Fin 4 → ℝ)).symm.toContinuousLinearEquiv.continuous
        |>.measurable.comp (measurable_pi_iff.mpr fun x ↦ ?_)
      have hmeas_d1 : Measurable (smoothAbsDeriv (smoothRate q.1 q.2)) := by
        have h1 : MeasurableSet {x : ℝ | |x| ≤ (smoothRate q.1 q.2)⁻¹} :=
          (isClosed_le continuous_abs continuous_const).measurableSet
        have h2 : MeasurableSet {x : ℝ | (0 : ℝ) < x} :=
          (isOpen_lt continuous_const continuous_id).measurableSet
        have hf1 : Measurable (fun x : ℝ ↦
            (-(smoothRate q.1 q.2) ^ 2 * |x| + 2 * smoothRate q.1 q.2) * x) := by fun_prop
        exact Measurable.ite h1 hf1 (Measurable.ite h2 measurable_const measurable_const)
      have hsum : Measurable (fun ω ↦ ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          smoothAbsDeriv (smoothRate q.1 q.2)
              (observedSignal θ₀ ε t s ω - sinusoidSignal (θ_smooth_al q.1 q.2 ω) t s) *
            signalPartial (θ_smooth_al q.1 q.2 ω) x t s) := by
        refine Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun s _ ↦ ?_
        have hsig_m : Measurable (fun ω ↦ sinusoidSignal (θ_smooth_al q.1 q.2 ω) t s) :=
          (continuous_sinusoidSignal t s).measurable.comp (hmeas_smooth_al q.1 q.2)
        have hpart_cont : Continuous (fun θ : Param p ↦ signalPartial θ x t s) := by
          simp only [signalPartial_def]
          refine continuous_const.mul ?_
          rcases x with ⟨k, j⟩
          have hφ : Continuous (fun θ : Param p ↦ freqL θ k * t + freqM θ k * s) :=
            ((continuous_freqL k).mul continuous_const).add
              ((continuous_freqM k).mul continuous_const)
          fin_cases j
          · exact Real.continuous_cos.comp hφ
          · exact Real.continuous_sin.comp hφ
          · exact (((continuous_ampA k).neg.mul (Real.continuous_sin.comp hφ)).add
              ((continuous_ampB k).mul (Real.continuous_cos.comp hφ)))
          · exact (((continuous_ampA k).neg.mul (Real.continuous_sin.comp hφ)).add
              ((continuous_ampB k).mul (Real.continuous_cos.comp hφ)))
        have hobs_m : Measurable (fun ω ↦ observedSignal θ₀ ε t s ω) :=
          measurable_const.add (hnoise.measurable t s)
        exact (hmeas_d1.comp (hobs_m.sub hsig_m)).mul
          (hpart_cont.measurable.comp (hmeas_smooth_al q.1 q.2))
      simpa only [F, smoothLADGrad_apply] using hsum.const_mul (-((q.1 * q.2 : ℝ)⁻¹))
    exact (measurableSet_singleton (0 : Param p)).preimage hF_meas
  let η_diff : ℝ := min 1 (c₀ * ε₀ ^ 2 / 4)
  have hη_diff : 0 < η_diff := by positivity
  have hE1 : Tendsto (fun q : ℕ × ℕ ↦
      P.real {ω | ¬ (‖freqScale q.1 q.2 (θ_hat_al q.1 q.2 ω - θ₀)‖ ≤ δ)})
      (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_measureReal_compl_of_ae_eventually hfreq_hat_meas (by
      filter_upwards [ae_tendsto_freqScale_sub_zero_of_ladMinimizer hnoise hint hid hmin_lad]
        with ω hω
      exact (tendsto_zero_iff_norm_tendsto_zero.mp hω).eventually (eventually_le_nhds hδ))
  have hE2 : Tendsto (fun q : ℕ × ℕ ↦
      P.real {ω | ¬ (‖freqScale q.1 q.2 (θ_smooth_al q.1 q.2 ω - θ₀)‖ ≤ δ)})
      (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_measureReal_compl_of_ae_eventually hfreq_smooth_meas (by
      filter_upwards [ae_tendsto_freqScale_sub_zero_of_smoothMinimizer hnoise hint hid hmin_smooth]
        with ω hω
      exact (tendsto_zero_iff_norm_tendsto_zero.mp hω).eventually (eventually_le_nhds hδ))
  have hE3 : Tendsto (fun q : ℕ × ℕ ↦
      P.real {ω | ¬ (smoothLADGrad (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth_al q.1 q.2 ω) = 0)})
      (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_measureReal_compl_of_ae_eventually hgrad_meas
      (ae_eventually_smoothLADGrad_eq_zero hnoise hint hid hmin_smooth)
  have hE4 := tendsto_measureReal_ts_sup_smoothLADObj_sub_ladObjective hint hnoise hη_diff
  let E_hess : ℕ × ℕ → Set Ω := fun q ↦
    {ω | ∃ θ : Param p, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ δ ∧
      c₀ ≤ ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
        |rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ x₁ x₂ -
          (2 * g 0) * infoMatrix θ₀ x₁ x₂|}
  let E_diff : ℕ × ℕ → Set Ω := fun q ↦
    {ω | η_diff ≤ sSup ((fun θ ↦
      (q.1 * q.2 : ℝ) *
        |smoothLADObj (observedSignal θ₀ ε) q.1 q.2 ω θ -
          ladObjective (observedSignal θ₀ ε) q.1 q.2 ω θ|) '' paramBox K p)}
  have hsum_tend : Tendsto (fun q : ℕ × ℕ ↦
      P.real {ω | ¬ (‖freqScale q.1 q.2 (θ_hat_al q.1 q.2 ω - θ₀)‖ ≤ δ)} +
      (P.real {ω | ¬ (‖freqScale q.1 q.2 (θ_smooth_al q.1 q.2 ω - θ₀)‖ ≤ δ)} +
      (P.real {ω | ¬ (smoothLADGrad (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth_al q.1 q.2 ω) = 0)} +
      (P.real (E_hess q) + P.real (E_diff q)))))
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [add_zero] using hE1.add (hE2.add (hE3.add (hH_tend.add hE4)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [(Filter.eventually_ge_atTop (1 : ℕ)).prod_mk (Filter.eventually_ge_atTop (1 : ℕ))]
    with q ⟨hT, hS⟩
  have hsub : {ω | ε₀ ≤ ‖rateScale q.1 q.2 (θ_hat_al q.1 q.2 ω - θ_smooth_al q.1 q.2 ω)‖} ⊆
      {ω | ¬ (‖freqScale q.1 q.2 (θ_hat_al q.1 q.2 ω - θ₀)‖ ≤ δ)} ∪
      ({ω | ¬ (‖freqScale q.1 q.2 (θ_smooth_al q.1 q.2 ω - θ₀)‖ ≤ δ)} ∪
      ({ω | ¬ (smoothLADGrad (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth_al q.1 q.2 ω) = 0)} ∪
      (E_hess q ∪ E_diff q))) := by
    intro ω hω_ge
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨h1, h2, h3, h4, h5⟩
    have hhat_ball : ‖freqScale q.1 q.2 (θ_hat_al q.1 q.2 ω - θ₀)‖ ≤ δ := by
      simpa only [Set.mem_ofPred_eq, not_not] using h1
    have hsm_ball : ‖freqScale q.1 q.2 (θ_smooth_al q.1 q.2 ω - θ₀)‖ ≤ δ := by
      simpa only [Set.mem_ofPred_eq, not_not] using h2
    have hstat : smoothLADGrad (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth_al q.1 q.2 ω) = 0 := by
      simpa only [Set.mem_ofPred_eq, not_not] using h3
    have hH_small : ∀ θ : Param p, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ δ →
        ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
          |rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω θ x₁ x₂ -
            (2 * g 0) * infoMatrix θ₀ x₁ x₂| < c₀ := by
      intro θ hθ
      simp only [E_hess, Set.mem_ofPred_eq, not_exists, not_and, not_le] at h4
      exact h4 θ hθ
    have hsup_lt : sSup ((fun θ ↦ (q.1 * q.2 : ℝ) *
          |smoothLADObj (observedSignal θ₀ ε) q.1 q.2 ω θ -
            ladObjective (observedSignal θ₀ ε) q.1 q.2 ω θ|) '' paramBox K p) < η_diff := by
      simpa only [E_diff, Set.mem_ofPred_eq, not_le] using h5
    have hdiff_bdd : BddAbove ((fun θ ↦ (q.1 * q.2 : ℝ) *
          |smoothLADObj (observedSignal θ₀ ε) q.1 q.2 ω θ -
            ladObjective (observedSignal θ₀ ε) q.1 q.2 ω θ|) '' paramBox K p) := by
      have hcont : Continuous (fun θ : Param p ↦ (q.1 * q.2 : ℝ) *
          |smoothLADObj (observedSignal θ₀ ε) q.1 q.2 ω θ -
            ladObjective (observedSignal θ₀ ε) q.1 q.2 ω θ|) :=
        continuous_const.mul (continuous_abs.comp ((continuous_smoothLADObj _ q.1 q.2 ω).sub
          (continuous_ladObjective _ q.1 q.2 ω)))
      exact ((isCompact_paramBox hint.isCompact).image hcont).bddAbove
    have hhat_mem : θ_hat_al q.1 q.2 ω ∈ paramBox K p :=
      permuteParam_alignPerm_mem_paramBox_iff.mpr (hmin_lad q.1 q.2 ω).1
    have hsm_mem : θ_smooth_al q.1 q.2 ω ∈ paramBox K p :=
      permuteParam_alignPerm_mem_paramBox_iff.mpr (hmin_smooth q.1 q.2 ω).1
    have hhat_diff : (q.1 * q.2 : ℝ) *
        |smoothLADObj (observedSignal θ₀ ε) q.1 q.2 ω (θ_hat_al q.1 q.2 ω) -
          ladObjective (observedSignal θ₀ ε) q.1 q.2 ω (θ_hat_al q.1 q.2 ω)| < η_diff :=
      (le_csSup hdiff_bdd ⟨θ_hat_al q.1 q.2 ω, hhat_mem, rfl⟩).trans_lt hsup_lt
    have hsm_diff : (q.1 * q.2 : ℝ) *
        |smoothLADObj (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth_al q.1 q.2 ω) -
          ladObjective (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth_al q.1 q.2 ω)| < η_diff :=
      (le_csSup hdiff_bdd ⟨θ_smooth_al q.1 q.2 ω, hsm_mem, rfl⟩).trans_lt hsup_lt
    have hlad_hat_le : ladObjective (observedSignal θ₀ ε) q.1 q.2 ω (θ_hat_al q.1 q.2 ω) ≤
        ladObjective (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth_al q.1 q.2 ω) := by
      let σ := alignPerm θ₀ (θ_hat q.1 q.2 ω)
      have h1 := (hmin_lad q.1 q.2 ω).2
        ((permuteParam_mem_paramBox_iff (σ := σ⁻¹)).mpr hsm_mem)
      simpa [θ_hat_al, σ, ← permuteParam_mul_apply] using h1
    have hts_nn : (0 : ℝ) ≤ (q.1 * q.2 : ℝ) := by positivity
    have hobj_upper : (q.1 * q.2 : ℝ) *
        (smoothLADObj (observedSignal θ₀ ε) q.1 q.2 ω (θ_hat_al q.1 q.2 ω) -
          smoothLADObj (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth_al q.1 q.2 ω)) < 2 * η_diff := by
      have h1 : (q.1 * q.2 : ℝ) *
          (smoothLADObj (observedSignal θ₀ ε) q.1 q.2 ω (θ_hat_al q.1 q.2 ω) -
            ladObjective (observedSignal θ₀ ε) q.1 q.2 ω (θ_hat_al q.1 q.2 ω)) < η_diff :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) hts_nn).trans_lt hhat_diff
      have h2 : (q.1 * q.2 : ℝ) *
          (ladObjective (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth_al q.1 q.2 ω) -
            smoothLADObj (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth_al q.1 q.2 ω)) < η_diff := by
        rw [← neg_sub, abs_neg] at hsm_diff
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) hts_nn).trans_lt hsm_diff
      have h3 : (q.1 * q.2 : ℝ) *
          (ladObjective (observedSignal θ₀ ε) q.1 q.2 ω (θ_hat_al q.1 q.2 ω) -
            ladObjective (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth_al q.1 q.2 ω)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hts_nn (sub_nonpos.mpr hlad_hat_le)
      linarith
    let d : Param p := θ_hat_al q.1 q.2 ω - θ_smooth_al q.1 q.2 ω
    let v : Param p := rateScale q.1 q.2 d
    have hline_ball : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ‖freqScale q.1 q.2 ((θ_smooth_al q.1 q.2 ω + u • d) - θ₀)‖ ≤ δ := fun u hu ↦ by
      have hfs_line : freqScale q.1 q.2 ((θ_smooth_al q.1 q.2 ω + u • d) - θ₀) =
          (1 - u) • freqScale q.1 q.2 (θ_smooth_al q.1 q.2 ω - θ₀) +
          u • freqScale q.1 q.2 (θ_hat_al q.1 q.2 ω - θ₀) := by
        ext x
        simp only [freqScale_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.sub_apply, d]
        ring
      rw [hfs_line]
      calc ‖(1 - u) • freqScale q.1 q.2 (θ_smooth_al q.1 q.2 ω - θ₀) +
            u • freqScale q.1 q.2 (θ_hat_al q.1 q.2 ω - θ₀)‖
          ≤ ‖(1 - u) • freqScale q.1 q.2 (θ_smooth_al q.1 q.2 ω - θ₀)‖ +
            ‖u • freqScale q.1 q.2 (θ_hat_al q.1 q.2 ω - θ₀)‖ := norm_add_le _ _
        _ = (1 - u) * ‖freqScale q.1 q.2 (θ_smooth_al q.1 q.2 ω - θ₀)‖ +
            u * ‖freqScale q.1 q.2 (θ_hat_al q.1 q.2 ω - θ₀)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu.2),
            Real.norm_of_nonneg hu.1]
        _ ≤ (1 - u) * δ + u * δ := by
          exact add_le_add (mul_le_mul_of_nonneg_left hsm_ball (sub_nonneg.mpr hu.2))
            (mul_le_mul_of_nonneg_left hhat_ball hu.1)
        _ = δ := by ring
    have hcoerc_v : (2 * g 0) * c_sig * ‖v‖ ^ 2 ≤
        ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
          v x₁ * (((2 * g 0) * infoMatrix θ₀ x₁ x₂) * v x₂) := by
      have h1 := mul_le_mul_of_nonneg_left (hcoerc v) (mul_nonneg zero_le_two hg0.le)
      have hdot : (v : Fin p × Fin 4 → ℝ) ⬝ᵥ infoMatrix θ₀ *ᵥ (v : Fin p × Fin 4 → ℝ) =
          ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, v x₁ * (infoMatrix θ₀ x₁ x₂ * v x₂) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [hdot, Finset.mul_sum, ← mul_assoc] at h1
      refine h1.trans_eq (Finset.sum_congr rfl fun x₁ _ ↦ ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x₂ _ ↦ by ring
    have hquad_lower : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        c₀ * ‖v‖ ^ 2 ≤
          ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
            v x₁ * (rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω
              (θ_smooth_al q.1 q.2 ω + u • d) x₁ x₂ * v x₂) := fun u hu ↦ by
      let ΔM : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ := Matrix.of fun x₁ x₂ ↦
        rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω
          (θ_smooth_al q.1 q.2 ω + u • d) x₁ x₂ - (2 * g 0) * infoMatrix θ₀ x₁ x₂
      have hsplit : (∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
            v x₁ * (rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω
              (θ_smooth_al q.1 q.2 ω + u • d) x₁ x₂ * v x₂)) =
          (∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
            v x₁ * (((2 * g 0) * infoMatrix θ₀ x₁ x₂) * v x₂)) +
          (∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, v x₁ * (ΔM x₁ x₂ * v x₂)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x₂ _ ↦ by dsimp only [ΔM, Matrix.of_apply]; ring
      have hΔ : |∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, v x₁ * (ΔM x₁ x₂ * v x₂)| ≤
          c₀ * ‖v‖ ^ 2 := by
        calc |∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, v x₁ * (ΔM x₁ x₂ * v x₂)|
            ≤ (∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4, |ΔM x₁ x₂|) * ‖v‖ ^ 2 :=
              abs_sum_prod_le_norm_sq ΔM v
          _ ≤ c₀ * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (hH_small _ (hline_ball u hu)).le (sq_nonneg _)
      have h2g0 : 2 * g 0 * c_sig = 2 * c₀ := by dsimp only [c₀]; ring
      linarith [(abs_le.mp hΔ).1]
    have htaylor := ts_smoothLADObj_sub_eq_integral_hessian (observedSignal θ₀ ε) hT hS ω
      (θ_smooth_al q.1 q.2 ω) (θ_hat_al q.1 q.2 ω) hstat
    have hcont_line : Continuous (fun u : ℝ ↦ θ_smooth_al q.1 q.2 ω + u • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hcont_hess : ∀ x₁ x₂, Continuous (fun u : ℝ ↦
        rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω
          (θ_smooth_al q.1 q.2 ω + u • d) x₁ x₂) := fun x₁ x₂ ↦ by
      simp only [rescaledSmoothHessian_apply, smoothLADHessian_apply]
      have hd1 : Continuous (smoothAbsDeriv (smoothRate q.1 q.2)) :=
        Differentiable.continuous
          (fun z ↦ (hasDerivAt_smoothAbsDeriv (smoothRate_pos hT hS) z).differentiableAt)
      have hd2 : Continuous (smoothAbsDeriv2 (smoothRate q.1 q.2)) := by
        rw [funext (smoothAbsDeriv2_eq_max (smoothRate_pos hT hS))]; fun_prop
      have hpart_cont : ∀ x : Fin p × Fin 4, ∀ t s,
          Continuous (fun θ : Param p ↦ signalPartial θ x t s) := fun ⟨k, j⟩ t s ↦ by
        simp only [signalPartial_def]; refine continuous_const.mul ?_
        have hφ : Continuous (fun θ : Param p ↦ freqL θ k * t + freqM θ k * s) :=
          ((continuous_freqL k).mul continuous_const).add
            ((continuous_freqM k).mul continuous_const)
        fin_cases j <;>
          [exact Real.continuous_cos.comp hφ; exact Real.continuous_sin.comp hφ;
            exact ((continuous_ampA k).neg.mul (Real.continuous_sin.comp hφ)).add
              ((continuous_ampB k).mul (Real.continuous_cos.comp hφ));
            exact ((continuous_ampA k).neg.mul (Real.continuous_sin.comp hφ)).add
              ((continuous_ampB k).mul (Real.continuous_cos.comp hφ))]
      have hsec_cont : ∀ t s, Continuous (fun θ : Param p ↦ signalSecondPartial θ x₁ x₂ t s) :=
        fun t s ↦ by
        rcases x₁ with ⟨k₁, j₁⟩; rcases x₂ with ⟨k₂, j₂⟩
        by_cases hk : k₁ = k₂
        · subst hk
          have hφ : Continuous (fun θ : Param p ↦ freqL θ k₁ * t + freqM θ k₁ * s) :=
            ((continuous_freqL k₁).mul continuous_const).add
              ((continuous_freqM k₁).mul continuous_const)
          fin_cases j₁ <;> fin_cases j₂ <;>
            simp only [signalSecondPartial_def, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
              Fin.reduceFinMk, Fin.isValue]
          all_goals first
            | exact continuous_const
            | exact continuous_const.mul (Real.continuous_sin.comp hφ).neg
            | exact continuous_const.mul (Real.continuous_cos.comp hφ)
            | exact continuous_const.mul
                (((continuous_ampA k₁).neg.mul (Real.continuous_cos.comp hφ)).sub
                  ((continuous_ampB k₁).mul (Real.continuous_sin.comp hφ)))
        · simp only [signalSecondPartial_def, hk, ↓reduceIte]; exact continuous_const
      refine continuous_const.mul (continuous_const.mul
        (cont_finset_sum _ _ fun t _ ↦ cont_finset_sum _ _ fun s _ ↦ ?_))
      have hres : Continuous (fun u : ℝ ↦
          observedSignal θ₀ ε t s ω - sinusoidSignal (θ_smooth_al q.1 q.2 ω + u • d) t s) :=
        continuous_const.sub ((continuous_sinusoidSignal t s).comp hcont_line)
      exact ((hd2.comp hres).mul
          (((hpart_cont x₁ t s).comp hcont_line).mul ((hpart_cont x₂ t s).comp hcont_line))).sub
        ((hd1.comp hres).mul ((hsec_cont t s).comp hcont_line))
    have hcont_integrand : Continuous (fun u : ℝ ↦ (1 - u) *
        ∑ x₁ : Fin p × Fin 4, ∑ x₂ : Fin p × Fin 4,
          v x₁ * (rescaledSmoothHessian (observedSignal θ₀ ε) q.1 q.2 ω
            (θ_smooth_al q.1 q.2 ω + u • d) x₁ x₂ * v x₂)) :=
      (continuous_const.sub continuous_id).mul
        (cont_finset_sum _ _ fun x₁ _ ↦ cont_finset_sum _ _ fun x₂ _ ↦
          continuous_const.mul ((hcont_hess x₁ x₂).mul continuous_const))
    have hcont_lhs : Continuous (fun u : ℝ ↦ (1 - u) * (c₀ * ‖v‖ ^ 2)) :=
      (continuous_const.sub continuous_id).mul continuous_const
    have hint_mono := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
      (hcont_lhs.intervalIntegrable (0 : ℝ) 1) (hcont_integrand.intervalIntegrable (0 : ℝ) 1)
      fun u hu ↦ mul_le_mul_of_nonneg_left (hquad_lower u hu) (sub_nonneg.mpr hu.2)
    have hlhs_val : ∫ u in (0 : ℝ)..1, (1 - u) * (c₀ * ‖v‖ ^ 2) = (1 / 2) * (c₀ * ‖v‖ ^ 2) := by
      rw [intervalIntegral.integral_mul_const]
      have hhalf : ∫ u in (0 : ℝ)..1, (1 - u) = (1 / 2 : ℝ) := by
        have hswap : ∫ u in (0 : ℝ)..1, (1 - u) = ∫ u in (0 : ℝ)..1, u := by
          simpa using intervalIntegral.integral_comp_sub_left (a := (0 : ℝ))
            (b := (1 : ℝ)) (f := fun u : ℝ ↦ u) 1
        have hadd := intervalIntegral.integral_add (μ := volume)
          (f := fun u : ℝ ↦ (1 - u)) (g := fun u : ℝ ↦ u)
          ((continuous_const.sub continuous_id).intervalIntegrable (0 : ℝ) 1)
          (continuous_id.intervalIntegrable (0 : ℝ) 1)
        have h1 : ∫ u in (0 : ℝ)..1, ((1 - u) + u) ∂volume = 1 := by
          simp only [sub_add_cancel, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
            mul_one]
        rw [h1, ← hswap] at hadd
        linarith
      rw [hhalf]
    have h_v_sq_le : c₀ * ‖v‖ ^ 2 / 2 < 2 * η_diff := by
      rw [hlhs_val] at hint_mono
      have h_eq : c₀ * ‖v‖ ^ 2 / 2 = (1 / 2) * (c₀ * ‖v‖ ^ 2) := by ring
      rw [h_eq]
      exact (hint_mono.trans_eq htaylor.symm).trans_lt hobj_upper
    have h_eps_sq : ε₀ ^ 2 ≤ ‖v‖ ^ 2 := by
      have hnorm_v : ε₀ ≤ ‖v‖ := by
        simpa only [Set.mem_ofPred_eq, v, d] using hω_ge
      exact pow_le_pow_left₀ hε₀.le hnorm_v 2
    have h_contra1 : c₀ * ε₀ ^ 2 / 2 ≤ c₀ * ‖v‖ ^ 2 / 2 := by nlinarith
    have h_contra2 : 2 * η_diff ≤ c₀ * ε₀ ^ 2 / 2 := by
      have h1 : η_diff ≤ c₀ * ε₀ ^ 2 / 4 := min_le_right _ _
      linarith
    linarith [h_v_sq_le, h_contra1, h_contra2]
  have hunion : P.real
      ({ω | ¬ (‖freqScale q.1 q.2 (θ_hat_al q.1 q.2 ω - θ₀)‖ ≤ δ)} ∪
      ({ω | ¬ (‖freqScale q.1 q.2 (θ_smooth_al q.1 q.2 ω - θ₀)‖ ≤ δ)} ∪
      ({ω | ¬ (smoothLADGrad (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth_al q.1 q.2 ω) = 0)} ∪
      (E_hess q ∪ E_diff q)))) ≤
      P.real {ω | ¬ (‖freqScale q.1 q.2 (θ_hat_al q.1 q.2 ω - θ₀)‖ ≤ δ)} +
      (P.real {ω | ¬ (‖freqScale q.1 q.2 (θ_smooth_al q.1 q.2 ω - θ₀)‖ ≤ δ)} +
      (P.real {ω | ¬ (smoothLADGrad (observedSignal θ₀ ε) q.1 q.2 ω (θ_smooth_al q.1 q.2 ω) = 0)} +
      (P.real (E_hess q) + P.real (E_diff q)))) := by
    refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
    refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
    refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
    exact measureReal_union_le _ _
  exact (measureReal_mono hsub).trans hunion

end Papers.arxiv_2301_03229

end
