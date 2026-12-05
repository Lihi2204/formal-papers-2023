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

public import Papers.arxiv_2301_03229.HessianUniform

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Density

/-!
# Uniform Concentration and Expectation Bias for Smoothed Second Derivatives

Grid-covering uniform concentration in probability for weighted sample averages of
`smoothAbsDeriv2` over shrinking `freqScale` neighborhoods of $\theta_0$, together with the
uniform expectation bias bound $|\mathbb{E}[\delta''_{\beta}(\varepsilon(t,s))] - 2g(0)| \le 2\eta$
(`arXiv:2301.03229v1`, Appendix, Equations `(9)`–`(12)`).

## Main declarations

* `exists_delta_tendsto_measureReal_sup_avg_smoothAbsDeriv2`: uniform concentration in
  probability of weighted sample averages of `smoothAbsDeriv2` over shrinking `freqScale` balls.
* `abs_expectation_smoothAbsDeriv2_sub_le`: uniform bound on
  $|\mathbb{E}[\delta''_{\beta}(\varepsilon(t,s))] - 2g(0)|$ from local continuity of $g$ at $0$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2301_03229

private lemma abs_coord_le_norm {p : ℕ} (v : Param p) (x : Fin p × Fin 4) : |v x| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v x

private lemma tendsto_mul_atTop_prod :
    Tendsto (fun q : ℕ × ℕ ↦ (q.1 : ℝ) * q.2) (atTop ×ˢ atTop) atTop :=
  Filter.Tendsto.atTop_mul_atTop₀
    (tendsto_natCast_atTop_atTop.comp tendsto_fst)
    (tendsto_natCast_atTop_atTop.comp tendsto_snd)

private lemma rpow_poly_mul_exp_neg_rpow_tendsto_zero (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-c * x ^ ((1 : ℝ) / 4))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ (1 / c) ^ (4 * k) * ((c * y) ^ (4 * k) * Real.exp (-(c * y))))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4 * k)).comp
        (tendsto_id.const_mul_atTop hc)).const_mul ((1 / c) ^ (4 * k))
  have h2 := h1.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦
      mul_nonneg (pow_nonneg hx k) (Real.exp_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hpow : (x ^ ((1 : ℝ) / 4)) ^ (4 * k) = x ^ k := by
    rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 4)) (4 * k), ← Real.rpow_mul hx,
      show ((1 : ℝ) / 4) * ((4 * k : ℕ) : ℝ) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hcoeff : (1 / c) ^ (4 * k) * (c * x ^ ((1 : ℝ) / 4)) ^ (4 * k) =
      (x ^ ((1 : ℝ) / 4)) ^ (4 * k) := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, one_div_mul_cancel hc.ne', one_pow, one_mul]
  dsimp only [Function.comp_def]
  have hmul_eq : x ^ k * Real.exp (-c * x ^ ((1 : ℝ) / 4)) =
      (1 / c) ^ (4 * k) * ((c * x ^ ((1 : ℝ) / 4)) ^ (4 * k) *
        Real.exp (-(c * x ^ ((1 : ℝ) / 4)))) := by
    rw [← mul_assoc ((1 / c) ^ (4 * k)), hcoeff, hpow, neg_mul]
  rw [hmul_eq]

private lemma mul_min_one_div_add_le {A B η : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hη : 0 ≤ η) :
    A * min 1 (η / (A + B)) ≤ η := by
  have h1 : A * min 1 (η / (A + B)) ≤ (A + B) * (η / (A + B)) :=
    mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
  rwa [mul_div_cancel₀ _ (by positivity)] at h1

private noncomputable def invFreqScale {p : ℕ} (T S : ℕ) (v : Param p) : Param p :=
  WithLp.toLp 2 (fun x ↦ (freqFactor T S x.2)⁻¹ * v x)

private lemma freqScale_invFreqScale {p : ℕ} {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S)
    (v : Param p) : freqScale T S (invFreqScale T S v) = v := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  ext x
  change freqFactor T S x.2 * ((freqFactor T S x.2)⁻¹ * v x) = v x
  rcases x with ⟨_, j⟩
  fin_cases j
  · simp only [freqFactor_def, inv_one, one_mul]
  · simp only [freqFactor_def, inv_one, one_mul]
  · simp only [freqFactor_def, mul_inv_cancel_left₀ hT_pos.ne']
  · simp only [freqFactor_def, mul_inv_cancel_left₀ hS_pos.ne']

/-- Finite grid covering of `{θ | ‖freqScale T S (θ - θ₀)‖ ≤ δ}` with cardinality at most
`((C_grid + 2) * (T * S) ^ 2) ^ (4 * p)` and mesh bound `4 * (p + 1) * δ / N_g`. -/
private lemma exists_gridParam_covering {p : ℕ} {M : ℝ} {θ₀ : Param p}
    (hθ₀ : ∀ k, |ampA θ₀ k| ≤ M ∧ |ampB θ₀ k| ≤ M)
    {C_grid δ : ℝ} (hC_grid : 0 ≤ C_grid) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) :
    ∃ (N_g : ℕ) (gridParam : ((Fin p × Fin 4) → Fin N_g) → Param p),
      0 < N_g ∧
      C_grid * (smoothRate T S) ^ 2 ≤ (N_g : ℝ) ∧
      (Fintype.card ((Fin p × Fin 4) → Fin N_g) : ℝ) ≤
        (C_grid + 2) ^ (4 * p) * ((T : ℝ) * S) ^ (8 * p) ∧
      (∀ idx k, |ampA (gridParam idx) k| ≤ M + 1 ∧ |ampB (gridParam idx) k| ≤ M + 1) ∧
      (∀ θ : Param p, ‖freqScale T S (θ - θ₀)‖ ≤ δ →
        ∃ idx, ‖freqScale T S (θ - gridParam idx)‖ ≤ 4 * ((p : ℝ) + 1) * δ / (N_g : ℝ)) := by
  have hβ : 0 < smoothRate T S := smoothRate_pos hT hS
  have hTS_ge1 : (1 : ℝ) ≤ (T : ℝ) * S := by
    have : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have : (1 : ℝ) ≤ S := by exact_mod_cast hS
    nlinarith
  have hTS_pos : (0 : ℝ) < (T : ℝ) * S := by linarith
  let N_g : ℕ := Nat.ceil (C_grid * (smoothRate T S) ^ 2) + 1
  have hNg_pos : 0 < N_g := Nat.succ_pos _
  have hNg_real_pos : (0 : ℝ) < N_g := Nat.cast_pos.mpr hNg_pos
  have hNg_ge : C_grid * (smoothRate T S) ^ 2 ≤ (N_g : ℝ) := by
    have h1 : (Nat.ceil (C_grid * (smoothRate T S) ^ 2) : ℝ) ≤ (N_g : ℝ) := by
      dsimp only [N_g]; push_cast; linarith
    exact (Nat.le_ceil _).trans h1
  have hβ2_le : (smoothRate T S) ^ 2 ≤ ((T : ℝ) * S) ^ 2 := by
    rw [smoothRate_def, ← Real.rpow_natCast (((T : ℝ) * S) ^ ((3 : ℝ) / 4)) 2,
      ← Real.rpow_mul hTS_pos.le, ← Real.rpow_natCast ((T : ℝ) * S) 2]
    exact Real.rpow_le_rpow_of_exponent_le hTS_ge1 (by norm_num)
  have hNg_le : (N_g : ℝ) ≤ (C_grid + 2) * ((T : ℝ) * S) ^ 2 := by
    have h1 : (N_g : ℝ) ≤ C_grid * (smoothRate T S) ^ 2 + 2 := by
      dsimp only [N_g]; push_cast
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ C_grid * (smoothRate T S) ^ 2)]
    have hsq1 : (1 : ℝ) ≤ ((T : ℝ) * S) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hβ2_le hC_grid]
  let gridU : ((Fin p × Fin 4) → Fin N_g) → Param p := fun idx ↦
    WithLp.toLp 2 (fun x ↦ -δ + (2 * (idx x : ℝ) + 1) * (δ / N_g))
  let gridParam : ((Fin p × Fin 4) → Fin N_g) → Param p := fun idx ↦
    θ₀ + invFreqScale T S (gridU idx)
  refine ⟨N_g, gridParam, hNg_pos, hNg_ge, ?_, ?_, ?_⟩
  · have hcard_nat : Fintype.card ((Fin p × Fin 4) → Fin N_g) = N_g ^ (4 * p) := by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
        mul_comm]
    have hcard : (Fintype.card ((Fin p × Fin 4) → Fin N_g) : ℝ) = (N_g : ℝ) ^ (4 * p) := by
      exact_mod_cast hcard_nat
    rw [hcard]
    calc (N_g : ℝ) ^ (4 * p)
        ≤ ((C_grid + 2) * ((T : ℝ) * S) ^ 2) ^ (4 * p) :=
          pow_le_pow_left₀ hNg_real_pos.le hNg_le (4 * p)
      _ = (C_grid + 2) ^ (4 * p) * ((T : ℝ) * S) ^ (8 * p) := by
          rw [mul_pow, ← pow_mul, show 2 * (4 * p) = 8 * p by ring]
  · intro idx k
    have hcoord_le : ∀ x, |gridU idx x| ≤ δ := fun x ↦ by
      have hgx : gridU idx x = -δ + (2 * (idx x : ℝ) + 1) * (δ / N_g) := rfl
      rw [hgx]
      have hidx0 : (0 : ℝ) ≤ idx x := Nat.cast_nonneg _
      have hidx1 : (idx x : ℝ) + 1 ≤ N_g := by exact_mod_cast Nat.succ_le_of_lt (idx x).2
      have hpos1 : 0 ≤ (2 * (idx x : ℝ) + 1) * (δ / N_g) := by positivity
      have hle2 : (2 * (idx x : ℝ) + 1) * (δ / N_g) ≤ 2 * δ := by
        rw [mul_div_assoc', div_le_iff₀ hNg_real_pos]
        calc (2 * (idx x : ℝ) + 1) * δ ≤ (2 * (N_g : ℝ)) * δ :=
              mul_le_mul_of_nonneg_right (by linarith only [hidx1]) hδ.le
          _ = 2 * δ * (N_g : ℝ) := by ring
      exact abs_le.mpr ⟨by linarith only [hpos1], by linarith only [hle2]⟩
    have hA : ampA (gridParam idx) k = ampA θ₀ k + gridU idx (k, 0) := by
      simp [ampA_eq, gridParam, invFreqScale, freqFactor_def]
    have hB : ampB (gridParam idx) k = ampB θ₀ k + gridU idx (k, 1) := by
      simp [ampB_eq, gridParam, invFreqScale, freqFactor_def]
    refine ⟨?_, ?_⟩
    · rw [hA]
      linarith only [abs_add_le (ampA θ₀ k) (gridU idx (k, 0)), (hθ₀ k).1, hcoord_le (k, 0), hδ1]
    · rw [hB]
      linarith only [abs_add_le (ampB θ₀ k) (gridU idx (k, 1)), (hθ₀ k).2, hcoord_le (k, 1), hδ1]
  · intro θ hθ_ball
    let u : Param p := freqScale T S (θ - θ₀)
    have hu_coord : ∀ x, |u x| ≤ δ := fun x ↦ (abs_coord_le_norm u x).trans hθ_ball
    let idx : (Fin p × Fin 4) → Fin N_g := fun x ↦
      ⟨min (Nat.floor (((u x : ℝ) + δ) * (N_g : ℝ) / (2 * δ))) (N_g - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hNg_pos zero_lt_one)⟩
    refine ⟨idx, ?_⟩
    have hu_grid : ∀ x, |u x - gridU idx x| ≤ δ / N_g := fun x ↦ by
      let y : ℝ := ((u x : ℝ) + δ) * (N_g : ℝ) / (2 * δ)
      have hux_nn : 0 ≤ (u x : ℝ) + δ := by linarith [(abs_le.mp (hu_coord x)).1]
      have hy_nn : 0 ≤ y := by dsimp only [y]; positivity
      have hy_le : y ≤ N_g := by
        have := (abs_le.mp (hu_coord x)).2
        dsimp only [y]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hidx_val : (idx x : ℝ) = ((min (Nat.floor y) (N_g - 1) : ℕ) : ℝ) := rfl
      have hmid : |y - ((idx x : ℝ) + 1 / 2)| ≤ 1 / 2 := by
        rw [hidx_val]
        by_cases hfl : Nat.floor y ≤ N_g - 1
        · rw [min_eq_left hfl]
          have h1 : ((Nat.floor y : ℕ) : ℝ) ≤ y := Nat.floor_le hy_nn
          have h2 : y < ((Nat.floor y : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one y
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · push Not at hfl
          have hfl_ge : N_g ≤ Nat.floor y := Nat.succ_le_iff.mp (by omega)
          have hfl_eq : Nat.floor y = N_g := le_antisymm (Nat.floor_le_of_le hy_le) hfl_ge
          have hfl_le : (N_g : ℝ) ≤ (Nat.floor y : ℕ) := by exact_mod_cast hfl_ge
          have hy_eq : y = N_g := le_antisymm hy_le (hfl_le.trans (Nat.floor_le hy_nn))
          rw [min_eq_right (by omega), hy_eq, Nat.cast_sub (Nat.succ_le_of_lt hNg_pos),
            Nat.cast_one]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hrew : u x - gridU idx x = (2 * δ / N_g) * (y - ((idx x : ℝ) + 1 / 2)) := by
        have hgrid_x : gridU idx x = -δ + (2 * (idx x : ℝ) + 1) * (δ / N_g) := rfl
        rw [hgrid_x]; dsimp only [y]; field_simp [hδ.ne', hNg_real_pos.ne']; ring
      rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 2 * δ / N_g)]
      calc (2 * δ / N_g) * |y - ((idx x : ℝ) + 1 / 2)|
          ≤ (2 * δ / N_g) * (1 / 2) := mul_le_mul_of_nonneg_left hmid (by positivity)
        _ = δ / N_g := by ring
    have hfs_eq : freqScale T S (θ - gridParam idx) = u - gridU idx := by
      have hsub_eq : θ - gridParam idx = (θ - θ₀) - invFreqScale T S (gridU idx) := by
        dsimp only [gridParam]; abel
      ext x
      have h1 : freqScale T S (θ - gridParam idx) x =
          freqScale T S (θ - θ₀) x - freqScale T S (invFreqScale T S (gridU idx)) x := by
        rw [hsub_eq]; simp [freqScale_apply]
      rw [h1, freqScale_invFreqScale hT hS]; rfl
    rw [hfs_eq]
    calc ‖u - gridU idx‖
        = Real.sqrt (∑ x : Fin p × Fin 4, ‖(u - gridU idx) x‖ ^ 2) := EuclideanSpace.norm_eq _
      _ ≤ Real.sqrt (∑ _x : Fin p × Fin 4, (δ / N_g) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ ↦ ?_)
          exact pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [Real.norm_eq_abs] using hu_grid x) 2
      _ = Real.sqrt ((4 * (p : ℝ)) * (δ / N_g) ^ 2) := by
          congr 1
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
          ring
      _ ≤ Real.sqrt ((4 * ((p : ℝ) + 1)) ^ 2 * (δ / N_g) ^ 2) := by
          refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          nlinarith
      _ = 4 * ((p : ℝ) + 1) * δ / N_g := by
          rw [← mul_pow, Real.sqrt_sq (by positivity), mul_div_assoc']

private lemma integral_smoothAbsDeriv2 {β : ℝ} (hβ : 0 < β) :
    ∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x = 2 := by
  have hcont : Continuous (smoothAbsDeriv2 β) := by
    rw [funext (smoothAbsDeriv2_eq_max hβ)]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_smoothAbsDeriv hβ x) (hcont.intervalIntegrable _ _)]
  have hpos : smoothAbsDeriv β β⁻¹ = 1 := by
    rw [smoothAbsDeriv_def, abs_of_pos (inv_pos.mpr hβ)]
    simp only [le_refl, ↓reduceIte]
    field_simp [hβ.ne']; ring
  have hneg : smoothAbsDeriv β (-β⁻¹) = -1 := by rw [smoothAbsDeriv_neg hβ, hpos]
  linarith

private lemma integral_smoothAbsDeriv2_mul_eq {β : ℝ} (hβ : 0 < β) (f : ℝ → ℝ) :
    ∫ x, smoothAbsDeriv2 β x * f x = ∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * f x := by
  have hind : (fun x ↦ smoothAbsDeriv2 β x * f x) =
      Set.indicator (Set.Ioc (-β⁻¹) β⁻¹) (fun x ↦ smoothAbsDeriv2 β x * f x) := by
    ext x; simp only [Set.indicator_apply, Set.mem_Ioc]
    split_ifs with hx
    · rfl
    · push Not at hx
      by_cases hle : x ≤ -β⁻¹
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · rw [smoothAbsDeriv2_def]
          simp only [abs_neg, abs_of_pos (inv_pos.mpr hβ), le_rfl, ↓reduceIte]
          rw [show -2 * β ^ 2 * β⁻¹ + 2 * β = 0 by field_simp [hβ.ne']; ring, zero_mul]
        · rw [smoothAbsDeriv2_def]
          have hnot : ¬ |x| ≤ β⁻¹ := not_le.mpr (by
            rw [abs_of_neg (hlt.trans (neg_lt_zero.mpr (inv_pos.mpr hβ)))]; linarith)
          simp [hnot]
      · rw [smoothAbsDeriv2_def]
        simp [not_le.mpr ((hx (not_le.mp hle)).trans_le (le_abs_self x))]
  conv_lhs => rw [hind]
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le (by linarith [inv_pos.mpr hβ])]

theorem prob_abs_avg_weighted_centered_var_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ}
    (hindep : iIndepFun ε P) (hmeas : ∀ t s, Measurable (ε (t, s)))
    (a : ℕ × ℕ → ℝ) {B₀ : ℝ} (hB₀ : 0 < B₀) (ha : ∀ u, |a u| ≤ B₀)
    (φ : ℕ × ℕ → ℝ → ℝ) (hφ_meas : ∀ u, Measurable (φ u))
    (hφ_nn : ∀ u x, 0 ≤ φ u x) {M₀ V₀ : ℝ} (hM₀ : 0 < M₀) (hV₀ : 0 < V₀)
    (hφ_le : ∀ u x, φ u x ≤ M₀)
    (hφ_var : ∀ u, ∫ ω, (φ u (ε u ω) - ∫ ω', φ u (ε u ω') ∂P) ^ 2 ∂P ≤ V₀)
    {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) {η : ℝ} (hη : 0 < η) :
    P.real {ω | η ≤ |((T * S : ℝ)⁻¹) *
      ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        a (t, s) * (φ (t, s) (ε (t, s) ω) - ∫ ω', φ (t, s) (ε (t, s) ω') ∂P)|} ≤
      2 * Real.exp (-((η / 2) * min (1 / (2 * B₀ * M₀)) (η / (4 * B₀ ^ 2 * V₀))) *
        ((T : ℝ) * S)) := by
  let Y : ℕ × ℕ → Ω → ℝ := fun u ω ↦
    a u * (φ u (ε u ω) - ∫ ω', φ u (ε u ω') ∂P)
  have hY_meas : ∀ u, Measurable (Y u) := fun u ↦
    measurable_const.mul (((hφ_meas u).comp (hmeas u.1 u.2)).sub measurable_const)
  have hY_ind : iIndepFun Y P :=
    hindep.comp (fun u x ↦ a u * (φ u x - ∫ ω', φ u (ε u ω') ∂P))
      fun u ↦ measurable_const.mul ((hφ_meas u).sub measurable_const)
  have hint_nn : ∀ u, 0 ≤ ∫ ω', φ u (ε u ω') ∂P := fun u ↦
    integral_nonneg fun ω' ↦ hφ_nn u (ε u ω')
  have hint_le : ∀ u, ∫ ω', φ u (ε u ω') ∂P ≤ M₀ := fun u ↦ by
    calc ∫ ω', φ u (ε u ω') ∂P ≤ ∫ _ω', M₀ ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun ω' ↦ hφ_nn u (ε u ω'))
            (integrable_const M₀) (ae_of_all _ fun ω' ↦ hφ_le u (ε u ω'))
      _ = M₀ := by simp
  have hY_bd : ∀ u ω, |Y u ω| ≤ B₀ * M₀ := fun u ω ↦ by
    have hdiff : |φ u (ε u ω) - ∫ ω', φ u (ε u ω') ∂P| ≤ M₀ :=
      abs_le.mpr ⟨by linarith [hφ_nn u (ε u ω), hint_le u],
        by linarith [hφ_le u (ε u ω), hint_nn u]⟩
    calc |Y u ω| = |a u| * |φ u (ε u ω) - ∫ ω', φ u (ε u ω') ∂P| := abs_mul _ _
      _ ≤ B₀ * M₀ := mul_le_mul (ha u) hdiff (abs_nonneg _) hB₀.le
  have hY_mean : ∀ u ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 S, ∫ ω, Y u ω ∂P = 0 := fun u _ ↦ by
    have hint1 : Integrable (fun ω ↦ φ u (ε u ω)) P :=
      Integrable.of_bound ((hφ_meas u).comp (hmeas u.1 u.2)).aestronglyMeasurable M₀
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn u (ε u ω))]
          exact hφ_le u (ε u ω))
    simp only [Y, integral_const_mul, integral_sub hint1 (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hY_var : ∀ u ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 S,
      ∫ ω, (Y u ω) ^ 2 ∂P ≤ B₀ ^ 2 * V₀ := fun u _ ↦ by
    have hsq : ∀ ω, (Y u ω) ^ 2 ≤ B₀ ^ 2 * (φ u (ε u ω) - ∫ ω', φ u (ε u ω') ∂P) ^ 2 := fun ω ↦ by
      have ha2 : (a u) ^ 2 ≤ B₀ ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha u) 2
      calc (Y u ω) ^ 2 = (a u) ^ 2 * (φ u (ε u ω) - ∫ ω', φ u (ε u ω') ∂P) ^ 2 := by
            dsimp only [Y]; ring
        _ ≤ B₀ ^ 2 * (φ u (ε u ω) - ∫ ω', φ u (ε u ω') ∂P) ^ 2 :=
            mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)
    have hint_v : Integrable (fun ω ↦ (φ u (ε u ω) - ∫ ω', φ u (ε u ω') ∂P) ^ 2) P :=
      Integrable.of_bound
        ((((hφ_meas u).comp (hmeas u.1 u.2)).sub measurable_const).aestronglyMeasurable.pow 2)
        (M₀ ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          have hdiff : |φ u (ε u ω) - ∫ ω', φ u (ε u ω') ∂P| ≤ M₀ :=
            abs_le.mpr ⟨by linarith [hφ_nn u (ε u ω), hint_le u],
              by linarith [hφ_le u (ε u ω), hint_nn u]⟩
          exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2)
    calc ∫ ω, (Y u ω) ^ 2 ∂P
        ≤ ∫ ω, B₀ ^ 2 * (φ u (ε u ω) - ∫ ω', φ u (ε u ω') ∂P) ^ 2 ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            (hint_v.const_mul _) (ae_of_all _ hsq)
      _ = B₀ ^ 2 * ∫ ω, (φ u (ε u ω) - ∫ ω', φ u (ε u ω') ∂P) ^ 2 ∂P := integral_const_mul _ _
      _ ≤ B₀ ^ 2 * V₀ := mul_le_mul_of_nonneg_left (hφ_var u) (sq_nonneg _)
  let lam : ℝ := min (1 / (2 * B₀ * M₀)) (η / (4 * B₀ ^ 2 * V₀))
  have hlam : 0 < lam := by positivity
  have hlamB : lam * (B₀ * M₀) ≤ 1 / 2 := by
    calc lam * (B₀ * M₀)
        ≤ (1 / (2 * B₀ * M₀)) * (B₀ * M₀) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = 1 / 2 := by field_simp [hB₀.ne', hM₀.ne']
  have hTS : (0 : ℝ) < (T : ℝ) * S := mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hS)
  have hbnd := prob_abs_avg_bernstein_ge_le hY_ind hY_meas hY_bd
    (Finset.Icc 1 T ×ˢ Finset.Icc 1 S) hY_mean hY_var hlam hlamB hTS (η := η)
  simp only [Finset.sum_product] at hbnd
  refine hbnd.trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  have hcard : (((Finset.Icc 1 T ×ˢ Finset.Icc 1 S).card : ℕ) : ℝ) = (T : ℝ) * S := by
    simp [Finset.card_product, Nat.card_Icc]
  have hlamV : 2 * lam * (B₀ ^ 2 * V₀) ≤ η / 2 := by
    calc 2 * lam * (B₀ ^ 2 * V₀)
        ≤ 2 * (η / (4 * B₀ ^ 2 * V₀)) * (B₀ ^ 2 * V₀) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two) (by positivity)
      _ = η / 2 := by field_simp [hB₀.ne', hV₀.ne']; norm_num
  rw [hcard]
  have hexp_eq : ((T : ℝ) * S) * 2 * lam ^ 2 * (B₀ ^ 2 * V₀) - lam * ((T : ℝ) * S) * η =
      lam * ((T : ℝ) * S) * (2 * lam * (B₀ ^ 2 * V₀) - η) := by ring
  rw [hexp_eq]
  have hneg : 2 * lam * (B₀ ^ 2 * V₀) - η ≤ -(η / 2) := by linarith
  calc lam * ((T : ℝ) * S) * (2 * lam * (B₀ ^ 2 * V₀) - η)
      ≤ lam * ((T : ℝ) * S) * (-(η / 2)) :=
        mul_le_mul_of_nonneg_left hneg (by positivity)
    _ = -((η / 2) * min (1 / (2 * B₀ * M₀)) (η / (4 * B₀ ^ 2 * V₀))) * ((T : ℝ) * S) := by
        dsimp only [lam]; ring

/-- Uniform concentration in probability of weighted sample averages of `smoothAbsDeriv2` over
`{θ | ‖freqScale T S (θ - θ₀)‖ ≤ δ}` for small `δ > 0`. -/
theorem exists_delta_tendsto_measureReal_sup_avg_smoothAbsDeriv2
    {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {M : ℝ} (hM : 0 ≤ M) {θ₀ : Param p} (hθ₀ : ∀ k, |ampA θ₀ k| ≤ M ∧ |ampB θ₀ k| ≤ M)
    (a : ℕ → ℕ → ℕ → ℕ → ℝ) {B₀ : ℝ} (hB₀ : 0 < B₀)
    (ha : ∀ T S t s, |a T S t s| ≤ B₀) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ δ > 0, Tendsto
      (fun q : ℕ × ℕ ↦
        P.real {ω | ∃ θ : Param p, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ δ ∧
          η₀ ≤ |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            a q.1 q.2 t s * (smoothAbsDeriv2 (smoothRate q.1 q.2)
                (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
              smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω))|})
      (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨M_g', hMg'⟩ := bddAbove_range_of_isLADNoise hnoise
  let M_g : ℝ := max M_g' 1
  have hMg : ∀ x, g x ≤ M_g := fun x ↦ (hMg' ⟨x, rfl⟩).trans (le_max_left _ _)
  obtain ⟨g', hg', hCg'bdd⟩ := hnoise.exists_hasDerivAt
  obtain ⟨C_g'₀, hCg'₀⟩ := hCg'bdd
  let C_g' : ℝ := max C_g'₀ 1
  have hCg' : ∀ z, ‖deriv g z‖ ≤ C_g' := fun z ↦ by
    rw [(hg' z).deriv, Real.norm_eq_abs]
    exact (hCg'₀ ⟨z, rfl⟩).trans (le_max_left _ _)
  let C_sig : ℝ := 4 * (p : ℝ) * (1 + 2 * M)
  let δ : ℝ := min 1 (η₀ / (6 * B₀ * C_g' * C_sig + 1))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  refine ⟨δ, hδ, ?_⟩
  let c₀ : ℝ := ((η₀ / 3) / 2) * min (1 / (4 * B₀)) ((η₀ / 3) / (16 * B₀ ^ 2 * M_g))
  let c₁ : ℝ := ((η₀ / 12) / 2) * min (1 / (4 * B₀)) ((η₀ / 12) / (16 * B₀ ^ 2 * M_g))
  have hc₀ : 0 < c₀ := by positivity
  have hc₁ : 0 < c₁ := by positivity
  let C_grid : ℝ := 384 * ((p : ℝ) + 1) * C_sig * B₀ * δ / η₀
  have hC_grid : 0 ≤ C_grid := by positivity
  have hdom0 : Tendsto (fun q : ℕ × ℕ ↦ 2 * Real.exp (-c₀ * ((q.1 : ℝ) * q.2) ^ ((1 : ℝ) / 4)))
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa [Function.comp_def] using
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc₀)).comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)).comp
          tendsto_mul_atTop_prod)).const_mul 2
  have hdom1 : Tendsto (fun q : ℕ × ℕ ↦
      2 * (C_grid + 2) ^ (4 * p) *
        (((q.1 : ℝ) * q.2) ^ (8 * p) * Real.exp (-c₁ * ((q.1 : ℝ) * q.2) ^ ((1 : ℝ) / 4))))
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa [Function.comp_def] using
      ((rpow_poly_mul_exp_neg_rpow_tendsto_zero (8 * p) hc₁).comp
        tendsto_mul_atTop_prod).const_mul (2 * (C_grid + 2) ^ (4 * p))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hdom0.add hdom1)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [(Filter.eventually_ge_atTop (1 : ℕ)).prod_mk
      (Filter.eventually_ge_atTop (1 : ℕ))] with q ⟨hT, hS⟩
  have hβ : 0 < smoothRate q.1 q.2 := smoothRate_pos hT hS
  have hTS_pos : (0 : ℝ) < (q.1 : ℝ) * q.2 := by
    have : (0 : ℝ) < q.1 := Nat.cast_pos.mpr hT
    have : (0 : ℝ) < q.2 := Nat.cast_pos.mpr hS
    positivity
  have hts_nn : (0 : ℝ) ≤ ((q.1 * q.2 : ℝ)⁻¹) := by positivity
  have hts_eq : ((q.1 * q.2 : ℝ)⁻¹) * ((q.1 : ℝ) * q.2) = 1 := inv_mul_cancel₀ hTS_pos.ne'
  have hβ_div : (((q.1 : ℝ) * q.2) / smoothRate q.1 q.2) = ((q.1 : ℝ) * q.2) ^ ((1 : ℝ) / 4) := by
    rw [smoothRate_def, div_eq_mul_inv, ← Real.rpow_neg hTS_pos.le,
      ← Real.rpow_one_add' hTS_pos.le (by norm_num)]
    norm_num
  have hcont_d2 : Continuous (smoothAbsDeriv2 (smoothRate q.1 q.2)) := by
    rw [funext (smoothAbsDeriv2_eq_max hβ)]; fun_prop
  let a_pad : ℕ × ℕ → ℝ := fun u ↦
    if u.1 ∈ Finset.Icc 1 q.1 ∧ u.2 ∈ Finset.Icc 1 q.2 then a q.1 q.2 u.1 u.2 else 0
  have ha_pad : ∀ u, |a_pad u| ≤ B₀ := fun u ↦ by
    dsimp only [a_pad]; split_ifs
    · exact ha q.1 q.2 u.1 u.2
    · rw [abs_zero]; exact hB₀.le
  obtain ⟨N_g, gridParam, hNg_pos, hNg_ge, hcard_le, hgrid_amp, hcover⟩ :=
    exists_gridParam_covering hθ₀ hC_grid hδ hδ1 hT hS
  have hNg_real_pos : (0 : ℝ) < N_g := Nat.cast_pos.mpr hNg_pos
  let E_θ₀ : Set Ω :=
    {ω | η₀ / 3 ≤ |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
      a_pad (t, s) * (smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω) -
        ∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω') ∂P)|}
  let E_grid : ((Fin p × Fin 4) → Fin N_g) → Set Ω := fun idx ↦
    {ω | η₀ / 12 ≤ |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
      a_pad (t, s) * (smoothAbsDeriv2 (smoothRate q.1 q.2)
          (sinusoidSignal θ₀ t s - sinusoidSignal (gridParam idx) t s + ε (t, s) ω) -
        ∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2)
          (sinusoidSignal θ₀ t s - sinusoidSignal (gridParam idx) t s + ε (t, s) ω') ∂P)|}
  have hsub : {ω | ∃ θ : Param p, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ δ ∧
      η₀ ≤ |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
        a q.1 q.2 t s * (smoothAbsDeriv2 (smoothRate q.1 q.2)
            (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
          smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω))|} ⊆
      E_θ₀ ∪ ⋃ idx : (Fin p × Fin 4) → Fin N_g, E_grid idx := by
    intro ω ⟨θ, hθ_ball, hge⟩
    obtain ⟨idx, hnorm_grid⟩ := hcover θ hθ_ball
    let θ_g : Param p := gridParam idx
    have hpt_grid : ∀ (ω' : Ω), ∀ t ∈ Finset.Icc 1 q.1, ∀ s ∈ Finset.Icc 1 q.2,
        |smoothAbsDeriv2 (smoothRate q.1 q.2)
            (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω') -
          smoothAbsDeriv2 (smoothRate q.1 q.2)
            (sinusoidSignal θ₀ t s - sinusoidSignal θ_g t s + ε (t, s) ω')| ≤
          η₀ / (12 * B₀) := by
      intro ω' t ht s hs
      have hsig_g : |sinusoidSignal θ t s - sinusoidSignal θ_g t s| ≤
          4 * (p : ℝ) * (1 + 2 * (M + 1)) * (4 * ((p : ℝ) + 1) * δ / N_g) :=
        abs_sinusoidSignal_sub_le_of_freqScale (by positivity) (hgrid_amp idx) hT hS
          hnorm_grid ht hs
      let dθ : ℝ := sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω'
      let dg : ℝ := sinusoidSignal θ₀ t s - sinusoidSignal θ_g t s + ε (t, s) ω'
      have hd_sub : dθ - dg = -(sinusoidSignal θ t s - sinusoidSignal θ_g t s) := by
        dsimp only [dθ, dg]; ring
      change |smoothAbsDeriv2 (smoothRate q.1 q.2) dθ - smoothAbsDeriv2 (smoothRate q.1 q.2) dg| ≤ _
      calc |smoothAbsDeriv2 (smoothRate q.1 q.2) dθ - smoothAbsDeriv2 (smoothRate q.1 q.2) dg|
          ≤ 2 * (smoothRate q.1 q.2) ^ 2 * |dθ - dg| :=
            abs_smoothAbsDeriv2_sub_le hβ dθ dg
        _ = 2 * (smoothRate q.1 q.2) ^ 2 *
              |sinusoidSignal θ t s - sinusoidSignal θ_g t s| := by
            rw [hd_sub, abs_neg]
        _ ≤ 2 * (smoothRate q.1 q.2) ^ 2 *
              (4 * (p : ℝ) * (1 + 2 * (M + 1)) * (4 * ((p : ℝ) + 1) * δ / N_g)) :=
            mul_le_mul_of_nonneg_left hsig_g (by positivity)
        _ ≤ η₀ / (12 * B₀) := by
            have hM_le : 4 * (p : ℝ) * (1 + 2 * (M + 1)) ≤ 4 * C_sig := by
              dsimp only [C_sig]; nlinarith
            have hstep : 2 * (smoothRate q.1 q.2) ^ 2 *
                  (4 * (p : ℝ) * (1 + 2 * (M + 1)) * (4 * ((p : ℝ) + 1) * δ / N_g)) ≤
                2 * (smoothRate q.1 q.2) ^ 2 * (4 * C_sig * (4 * ((p : ℝ) + 1) * δ / N_g)) := by
              gcongr
            refine hstep.trans ?_
            rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ hNg_real_pos,
              div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 12 * B₀)]
            have h1 : 384 * ((p : ℝ) + 1) * C_sig * B₀ * δ * (smoothRate q.1 q.2) ^ 2 ≤
                η₀ * (N_g : ℝ) := by
              have hmul := mul_le_mul_of_nonneg_left hNg_ge hη₀.le
              dsimp only [C_grid] at hmul
              rw [← mul_assoc, mul_div_cancel₀ _ hη₀.ne'] at hmul
              exact hmul
            have h2 : 2 * (smoothRate q.1 q.2) ^ 2 *
                  (4 * C_sig * (4 * ((p : ℝ) + 1) * δ)) * (12 * B₀) =
                384 * ((p : ℝ) + 1) * C_sig * B₀ * δ * (smoothRate q.1 q.2) ^ 2 := by ring
            rw [h2]; exact h1
    have hint_grid : ∀ t ∈ Finset.Icc 1 q.1, ∀ s ∈ Finset.Icc 1 q.2,
        |(∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2)
            (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω') ∂P) -
          (∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2)
            (sinusoidSignal θ₀ t s - sinusoidSignal θ_g t s + ε (t, s) ω') ∂P)| ≤
          η₀ / (12 * B₀) := by
      intro t ht s hs
      let c_θ : ℝ := sinusoidSignal θ₀ t s - sinusoidSignal θ t s
      let c_g : ℝ := sinusoidSignal θ₀ t s - sinusoidSignal θ_g t s
      have hint1 : Integrable (fun ω' ↦ smoothAbsDeriv2 (smoothRate q.1 q.2)
          (c_θ + ε (t, s) ω')) P :=
        Integrable.of_bound (hcont_d2.measurable.comp
          ((hnoise.measurable t s).const_add c_θ)).aestronglyMeasurable (2 * smoothRate q.1 q.2)
          (ae_of_all _ fun ω' ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (smoothAbsDeriv2_nonneg hβ _)]
            exact smoothAbsDeriv2_le_two_mul hβ _)
      have hint2 : Integrable (fun ω' ↦ smoothAbsDeriv2 (smoothRate q.1 q.2)
          (c_g + ε (t, s) ω')) P :=
        Integrable.of_bound (hcont_d2.measurable.comp
          ((hnoise.measurable t s).const_add c_g)).aestronglyMeasurable (2 * smoothRate q.1 q.2)
          (ae_of_all _ fun ω' ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (smoothAbsDeriv2_nonneg hβ _)]
            exact smoothAbsDeriv2_le_two_mul hβ _)
      change |(∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2) (c_θ + ε (t, s) ω') ∂P) -
            (∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2) (c_g + ε (t, s) ω') ∂P)| ≤ _
      rw [← integral_sub hint1 hint2]
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ ω', |smoothAbsDeriv2 (smoothRate q.1 q.2) (c_θ + ε (t, s) ω') -
            smoothAbsDeriv2 (smoothRate q.1 q.2) (c_g + ε (t, s) ω')| ∂P
          ≤ ∫ _ω', (η₀ / (12 * B₀)) ∂P :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
              (ae_of_all _ fun ω' ↦ hpt_grid ω' t ht s hs)
        _ = η₀ / (12 * B₀) := by simp
    let diff_int : ℕ → ℕ → ℝ := fun t s ↦
      (∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2)
          (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω') ∂P) -
        (∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω') ∂P)
    have hbias_θ : |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
        a q.1 q.2 t s * diff_int t s| ≤ η₀ / 3 := by
      rw [abs_mul, abs_of_nonneg hts_nn]
      calc ((q.1 * q.2 : ℝ)⁻¹) *
              |∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2, a q.1 q.2 t s * diff_int t s|
          ≤ ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
              (B₀ * (2 * C_g' * (C_sig * δ))) := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun t ht ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun s hs ↦ ?_))) hts_nn
            rw [abs_mul]
            refine mul_le_mul (ha q.1 q.2 t s) ?_ (abs_nonneg _) hB₀.le
            let h_ts : ℝ := sinusoidSignal θ₀ t s - sinusoidSignal θ t s
            have hsig_bd : |h_ts| ≤ C_sig * δ := by
              dsimp only [h_ts]; rw [abs_sub_comm]
              exact abs_sinusoidSignal_sub_le_of_freqScale hM hθ₀ hT hS hθ_ball ht hs
            have hshift := abs_expectation_smoothAbsDeriv2_shift_sub_le hnoise hCg' hβ h_ts t s
            have h_int_eq : |diff_int t s| =
                |(∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2) (h_ts + ε (t, s) ω') ∂P) -
                  (∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω') ∂P)| := rfl
            rw [h_int_eq]
            exact hshift.trans (mul_le_mul_of_nonneg_left hsig_bd (by positivity))
        _ = B₀ * (2 * C_g' * (C_sig * δ)) := by
            simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
            calc ((q.1 * q.2 : ℝ)⁻¹) *
                  ((q.1 : ℝ) * ((q.2 : ℝ) * (B₀ * (2 * C_g' * (C_sig * δ)))))
                = (((q.1 * q.2 : ℝ)⁻¹) * ((q.1 : ℝ) * q.2)) *
                    (B₀ * (2 * C_g' * (C_sig * δ))) := by ring
              _ = B₀ * (2 * C_g' * (C_sig * δ)) := by rw [hts_eq, one_mul]
        _ ≤ η₀ / 3 := by
            have h1 : (6 * B₀ * C_g' * C_sig) * δ ≤ η₀ :=
              mul_min_one_div_add_le (by positivity) zero_lt_one hη₀.le
            linarith
    by_contra hnot
    rw [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨hnot0, hnotg⟩ := hnot
    have hnot_idx := hnotg idx
    simp only [E_θ₀, E_grid, Set.mem_ofPred_eq, not_le] at hnot0 hnot_idx
    have hgrid_diff : |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          a_pad (t, s) * (smoothAbsDeriv2 (smoothRate q.1 q.2)
              (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
            ∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2)
              (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω') ∂P) -
        ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          a_pad (t, s) * (smoothAbsDeriv2 (smoothRate q.1 q.2)
              (sinusoidSignal θ₀ t s - sinusoidSignal θ_g t s + ε (t, s) ω) -
            ∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2)
              (sinusoidSignal θ₀ t s - sinusoidSignal θ_g t s + ε (t, s) ω') ∂P)| ≤
        η₀ / 6 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hts_nn, ← Finset.sum_sub_distrib]
      calc ((q.1 * q.2 : ℝ)⁻¹) * |∑ t ∈ Finset.Icc 1 q.1, (_ - _)|
          ≤ ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
              (B₀ * (η₀ / (12 * B₀) + η₀ / (12 * B₀))) := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun t ht ↦ ?_)) hts_nn
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
            rw [← mul_sub, abs_mul]
            refine mul_le_mul (ha_pad (t, s)) ?_ (abs_nonneg _) hB₀.le
            have hrew : (smoothAbsDeriv2 (smoothRate q.1 q.2)
                  (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
                ∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2)
                  (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω') ∂P) -
              (smoothAbsDeriv2 (smoothRate q.1 q.2)
                  (sinusoidSignal θ₀ t s - sinusoidSignal θ_g t s + ε (t, s) ω) -
                ∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2)
                  (sinusoidSignal θ₀ t s - sinusoidSignal θ_g t s + ε (t, s) ω') ∂P) =
              (smoothAbsDeriv2 (smoothRate q.1 q.2)
                  (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
                smoothAbsDeriv2 (smoothRate q.1 q.2)
                  (sinusoidSignal θ₀ t s - sinusoidSignal θ_g t s + ε (t, s) ω)) -
              ((∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2)
                  (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω') ∂P) -
                (∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2)
                  (sinusoidSignal θ₀ t s - sinusoidSignal θ_g t s + ε (t, s) ω') ∂P)) := by
              ring
            rw [hrew]
            exact (abs_sub _ _).trans (add_le_add (hpt_grid ω t ht s hs) (hint_grid t ht s hs))
        _ = η₀ / 6 := by
            simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
            calc ((q.1 * q.2 : ℝ)⁻¹) *
                  ((q.1 : ℝ) * ((q.2 : ℝ) * (B₀ * (η₀ / (12 * B₀) + η₀ / (12 * B₀)))))
                = (((q.1 * q.2 : ℝ)⁻¹) * ((q.1 : ℝ) * q.2)) *
                    (B₀ * (η₀ / (12 * B₀) + η₀ / (12 * B₀))) := by ring
              _ = η₀ / 6 := by rw [hts_eq, one_mul]; field_simp [hB₀.ne']; ring
    have hdecomp : ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          a q.1 q.2 t s * (smoothAbsDeriv2 (smoothRate q.1 q.2)
              (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
            smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω)) =
        (((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          a_pad (t, s) * (smoothAbsDeriv2 (smoothRate q.1 q.2)
              (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
            ∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2)
              (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω') ∂P)) +
        (((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          a q.1 q.2 t s * ((∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2)
              (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω') ∂P) -
            (∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω') ∂P))) -
        (((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          a_pad (t, s) * (smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω) -
            ∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω') ∂P)) := by
      rw [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have ha_eq : a_pad (t, s) = a q.1 q.2 t s := by
        dsimp only [a_pad]; split_ifs with h
        · rfl
        · exact absurd ⟨ht, hs⟩ h
      rw [ha_eq]
      ring
    rw [hdecomp] at hge
    let T1 : ℝ := ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
      a_pad (t, s) * (smoothAbsDeriv2 (smoothRate q.1 q.2)
          (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
        ∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2)
          (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω') ∂P)
    let T2 : ℝ := ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
      a q.1 q.2 t s * ((∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2)
          (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω') ∂P) -
        (∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω') ∂P))
    let T3 : ℝ := ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
      a_pad (t, s) * (smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω) -
        ∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω') ∂P)
    let G1 : ℝ := ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
      a_pad (t, s) * (smoothAbsDeriv2 (smoothRate q.1 q.2)
          (sinusoidSignal θ₀ t s - sinusoidSignal θ_g t s + ε (t, s) ω) -
        ∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2)
          (sinusoidSignal θ₀ t s - sinusoidSignal θ_g t s + ε (t, s) ω') ∂P)
    have htri1 : |T1 + T2 - T3| ≤ |T1| + |T2| + |T3| :=
      (abs_sub (T1 + T2) T3).trans (add_le_add_left (abs_add_le T1 T2) |T3|)
    have htri3 : |T1| - |G1| ≤ |T1 - G1| := abs_sub_abs_le_abs_sub T1 G1
    change η₀ ≤ |T1 + T2 - T3| at hge
    change |T3| < η₀ / 3 at hnot0
    change |G1| < η₀ / 12 at hnot_idx
    change |T1 - G1| ≤ η₀ / 6 at hgrid_diff
    change |T2| ≤ η₀ / 3 at hbias_θ
    linarith only [hη₀, hge, htri1, htri3, hnot0, hnot_idx, hgrid_diff, hbias_θ]
  have hvar_shift : ∀ (h : ℝ) (t s : ℕ),
      ∫ ω, (smoothAbsDeriv2 (smoothRate q.1 q.2) (h + ε (t, s) ω) -
        ∫ ω', smoothAbsDeriv2 (smoothRate q.1 q.2) (h + ε (t, s) ω') ∂P) ^ 2 ∂P ≤
        4 * M_g * smoothRate q.1 q.2 := fun h t s ↦ by
    let Z : Ω → ℝ := fun ω ↦ smoothAbsDeriv2 (smoothRate q.1 q.2) (h + ε (t, s) ω)
    have hZ_meas : Measurable Z :=
      hcont_d2.measurable.comp (measurable_const.add (hnoise.measurable t s))
    have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦ smoothAbsDeriv2_nonneg hβ _
    have hZ_le : ∀ ω, Z ω ≤ 2 * smoothRate q.1 q.2 := fun ω ↦ smoothAbsDeriv2_le_two_mul hβ _
    have hZ_int : Integrable Z P := Integrable.of_bound hZ_meas.aestronglyMeasurable
      (2 * smoothRate q.1 q.2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn ω)]; exact hZ_le ω)
    have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) P := Integrable.of_bound
      (hZ_meas.aestronglyMeasurable.pow 2) ((2 * smoothRate q.1 q.2) ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_nonneg (hZ_nn ω)]; exact hZ_le ω) 2)
    have hvar_le_sq : ∫ ω, (Z ω - ∫ ω', Z ω' ∂P) ^ 2 ∂P ≤ ∫ ω, Z ω ^ 2 ∂P := by
      let μ : ℝ := ∫ ω', Z ω' ∂P
      have hsub1 : (fun ω ↦ (Z ω - μ) ^ 2) = fun ω ↦ Z ω ^ 2 - (2 * μ * Z ω - μ ^ 2) :=
        funext fun ω ↦ by ring
      have hlin_int : Integrable (fun ω ↦ 2 * μ * Z ω - μ ^ 2) P :=
        (hZ_int.const_mul (2 * μ)).sub (integrable_const (μ ^ 2))
      have h1 := integral_sub hZ2_int hlin_int
      have h2 := integral_sub (hZ_int.const_mul (2 * μ)) (integrable_const (μ ^ 2))
      rw [hsub1, h1, h2, integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      nlinarith [sq_nonneg μ]
    have hsq_le_mean : ∫ ω, Z ω ^ 2 ∂P ≤ (2 * smoothRate q.1 q.2) * ∫ ω, Z ω ∂P := by
      rw [← integral_const_mul]
      exact integral_mono hZ2_int (hZ_int.const_mul _) fun ω ↦ by
        rw [sq, mul_comm (2 * smoothRate q.1 q.2)]
        exact mul_le_mul_of_nonneg_left (hZ_le ω) (hZ_nn ω)
    have hmean_le : ∫ ω, Z ω ∂P ≤ 2 * M_g := by
      have hmap : P.map (ε (t, s)) = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
        (hnoise.identDistrib t s).map_eq.trans hnoise.map_eq
      have hint_eq : ∫ ω, Z ω ∂P = ∫ x, smoothAbsDeriv2 (smoothRate q.1 q.2) (h + x) * g x := by
        have hm := MeasureTheory.integral_map (μ := P) (hnoise.measurable t s).aemeasurable
          (f := fun x ↦ smoothAbsDeriv2 (smoothRate q.1 q.2) (h + x))
          (hcont_d2.comp (continuous_const.add continuous_id)).aestronglyMeasurable
        rw [← hm, hmap, TauCeti.Probability.integral_withDensity_ofReal
          hnoise.continuous.aemeasurable (ae_of_all _ hnoise.nonneg)]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm])
      rw [hint_eq]
      have hint_shift_eq :
          ∫ x, smoothAbsDeriv2 (smoothRate q.1 q.2) (h + x) * g x =
            ∫ x in (-h - (smoothRate q.1 q.2)⁻¹)..(-h + (smoothRate q.1 q.2)⁻¹),
              smoothAbsDeriv2 (smoothRate q.1 q.2) (h + x) * g x := by
        have hind : (fun x ↦ smoothAbsDeriv2 (smoothRate q.1 q.2) (h + x) * g x) =
            Set.indicator (Set.Ioc (-h - (smoothRate q.1 q.2)⁻¹) (-h + (smoothRate q.1 q.2)⁻¹))
              (fun x ↦ smoothAbsDeriv2 (smoothRate q.1 q.2) (h + x) * g x) := by
          ext x; simp only [Set.indicator_apply, Set.mem_Ioc]
          split_ifs with hx
          · rfl
          · push Not at hx
            by_cases hle : x ≤ -h - (smoothRate q.1 q.2)⁻¹
            · rcases eq_or_lt_of_le hle with rfl | hlt
              · rw [smoothAbsDeriv2_def]
                have hhx : h + (-h - (smoothRate q.1 q.2)⁻¹) = -(smoothRate q.1 q.2)⁻¹ := by ring
                rw [hhx, abs_neg, abs_of_pos (inv_pos.mpr hβ)]
                simp only [le_refl, ↓reduceIte]
                rw [show -2 * (smoothRate q.1 q.2) ^ 2 * (smoothRate q.1 q.2)⁻¹ +
                  2 * smoothRate q.1 q.2 = 0 by field_simp [hβ.ne']; ring, zero_mul]
              · rw [smoothAbsDeriv2_def]
                have hnot : ¬ |h + x| ≤ (smoothRate q.1 q.2)⁻¹ := not_le.mpr (by
                  rw [abs_of_neg (by linarith [inv_pos.mpr hβ])]; linarith)
                simp [hnot]
            · rw [smoothAbsDeriv2_def]
              simp [not_le.mpr ((by linarith [hx (not_le.mp hle)] :
                (smoothRate q.1 q.2)⁻¹ < h + x).trans_le (le_abs_self _))]
        conv_lhs => rw [hind]
        rw [MeasureTheory.integral_indicator measurableSet_Ioc,
          intervalIntegral.integral_of_le (by linarith [inv_pos.mpr hβ])]
      rw [hint_shift_eq]
      have hint_g : Continuous (fun x ↦ smoothAbsDeriv2 (smoothRate q.1 q.2) (h + x) * g x) :=
        (hcont_d2.comp (continuous_const.add continuous_id)).mul hnoise.continuous
      have hint_M : Continuous (fun x ↦ smoothAbsDeriv2 (smoothRate q.1 q.2) (h + x) * M_g) :=
        (hcont_d2.comp (continuous_const.add continuous_id)).mul continuous_const
      calc ∫ x in (-h - (smoothRate q.1 q.2)⁻¹)..(-h + (smoothRate q.1 q.2)⁻¹),
            smoothAbsDeriv2 (smoothRate q.1 q.2) (h + x) * g x
          ≤ ∫ x in (-h - (smoothRate q.1 q.2)⁻¹)..(-h + (smoothRate q.1 q.2)⁻¹),
              smoothAbsDeriv2 (smoothRate q.1 q.2) (h + x) * M_g := by
            refine intervalIntegral.integral_mono_on (by linarith [inv_pos.mpr hβ])
              (hint_g.intervalIntegrable _ _) (hint_M.intervalIntegrable _ _) fun x _ ↦
                mul_le_mul_of_nonneg_left (hMg x) (smoothAbsDeriv2_nonneg hβ _)
        _ = (∫ x in (-h - (smoothRate q.1 q.2)⁻¹)..(-h + (smoothRate q.1 q.2)⁻¹),
              smoothAbsDeriv2 (smoothRate q.1 q.2) (h + x)) * M_g :=
            intervalIntegral.integral_mul_const _ _
        _ = (∫ y in (-(smoothRate q.1 q.2)⁻¹)..(smoothRate q.1 q.2)⁻¹,
              smoothAbsDeriv2 (smoothRate q.1 q.2) y) * M_g := by
            have hcomp :
                ∫ x in (-h - (smoothRate q.1 q.2)⁻¹)..(-h + (smoothRate q.1 q.2)⁻¹),
                  smoothAbsDeriv2 (smoothRate q.1 q.2) (x + h) =
                  ∫ y in ((-h - (smoothRate q.1 q.2)⁻¹) + h)..((-h + (smoothRate q.1 q.2)⁻¹) + h),
                    smoothAbsDeriv2 (smoothRate q.1 q.2) y :=
              intervalIntegral.integral_comp_add_right (smoothAbsDeriv2 (smoothRate q.1 q.2)) h
            have hadd_eq :
                (fun x : ℝ ↦ smoothAbsDeriv2 (smoothRate q.1 q.2) (h + x)) =
                  fun x : ℝ ↦ smoothAbsDeriv2 (smoothRate q.1 q.2) (x + h) := by
              ext x; rw [add_comm]
            rw [hadd_eq, hcomp,
              show (-h - (smoothRate q.1 q.2)⁻¹) + h = -(smoothRate q.1 q.2)⁻¹ by ring,
              show (-h + (smoothRate q.1 q.2)⁻¹) + h = (smoothRate q.1 q.2)⁻¹ by ring]
        _ = 2 * M_g := by rw [integral_smoothAbsDeriv2 hβ]
    calc ∫ ω, (Z ω - ∫ ω', Z ω' ∂P) ^ 2 ∂P
        ≤ ∫ ω, Z ω ^ 2 ∂P := hvar_le_sq
      _ ≤ (2 * smoothRate q.1 q.2) * ∫ ω, Z ω ∂P := hsq_le_mean
      _ ≤ (2 * smoothRate q.1 q.2) * (2 * M_g) :=
          mul_le_mul_of_nonneg_left hmean_le (by positivity)
      _ = 4 * M_g * smoothRate q.1 q.2 := by ring
  have hE₀_le : P.real E_θ₀ ≤
      2 * Real.exp (-c₀ * ((q.1 : ℝ) * q.2) ^ ((1 : ℝ) / 4)) := by
    have hb := prob_abs_avg_weighted_centered_var_ge_le hnoise.1 hnoise.2.1
      a_pad hB₀ ha_pad (fun _ x ↦ smoothAbsDeriv2 (smoothRate q.1 q.2) x)
      (fun _ ↦ hcont_d2.measurable) (fun _ x ↦ smoothAbsDeriv2_nonneg hβ x)
      (by positivity : 0 < 2 * smoothRate q.1 q.2)
      (by positivity : 0 < 4 * M_g * smoothRate q.1 q.2)
      (fun _ x ↦ smoothAbsDeriv2_le_two_mul hβ x)
      (fun u ↦ by simpa using hvar_shift 0 u.1 u.2)
      hT hS (η := η₀ / 3) (by positivity)
    have hb' : P.real E_θ₀ ≤
        2 * Real.exp (-((η₀ / 3 / 2) * min (1 / (2 * B₀ * (2 * smoothRate q.1 q.2)))
            (η₀ / 3 / (4 * B₀ ^ 2 * (4 * M_g * smoothRate q.1 q.2)))) *
          ((q.1 : ℝ) * q.2)) := hb
    refine hb'.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_eq ?_)) zero_le_two
    have hmin_eq : min (1 / (2 * B₀ * (2 * smoothRate q.1 q.2)))
        (η₀ / 3 / (4 * B₀ ^ 2 * (4 * M_g * smoothRate q.1 q.2))) =
        (smoothRate q.1 q.2)⁻¹ * min (1 / (4 * B₀)) ((η₀ / 3) / (16 * B₀ ^ 2 * M_g)) := by
      rw [mul_min_of_nonneg _ _ (inv_nonneg.mpr hβ.le)]
      congr 1 <;> (field_simp [hB₀.ne', hβ.ne']; ring)
    rw [hmin_eq]
    calc -((η₀ / 3 / 2) * ((smoothRate q.1 q.2)⁻¹ * min (1 / (4 * B₀))
            ((η₀ / 3) / (16 * B₀ ^ 2 * M_g)))) * ((q.1 : ℝ) * q.2)
        = -c₀ * (((q.1 : ℝ) * q.2) / smoothRate q.1 q.2) := by
          dsimp only [c₀]; simp only [div_eq_mul_inv]; ring
      _ = -c₀ * ((q.1 : ℝ) * q.2) ^ ((1 : ℝ) / 4) := by rw [hβ_div]
  have hEgrid_le : ∀ idx : (Fin p × Fin 4) → Fin N_g,
      P.real (E_grid idx) ≤
        2 * Real.exp (-c₁ * ((q.1 : ℝ) * q.2) ^ ((1 : ℝ) / 4)) := fun idx ↦ by
    have hb := prob_abs_avg_weighted_centered_var_ge_le hnoise.1 hnoise.2.1
      a_pad hB₀ ha_pad
      (fun u x ↦ smoothAbsDeriv2 (smoothRate q.1 q.2)
        (sinusoidSignal θ₀ u.1 u.2 - sinusoidSignal (gridParam idx) u.1 u.2 + x))
      (fun _ ↦ hcont_d2.measurable.comp (measurable_const.add measurable_id))
      (fun _ x ↦ smoothAbsDeriv2_nonneg hβ _)
      (by positivity : 0 < 2 * smoothRate q.1 q.2)
      (by positivity : 0 < 4 * M_g * smoothRate q.1 q.2)
      (fun _ x ↦ smoothAbsDeriv2_le_two_mul hβ _)
      (fun u ↦ hvar_shift (sinusoidSignal θ₀ u.1 u.2 - sinusoidSignal (gridParam idx) u.1 u.2)
        u.1 u.2)
      hT hS (η := η₀ / 12) (by positivity)
    have hb' : P.real (E_grid idx) ≤
        2 * Real.exp (-((η₀ / 12 / 2) * min (1 / (2 * B₀ * (2 * smoothRate q.1 q.2)))
            (η₀ / 12 / (4 * B₀ ^ 2 * (4 * M_g * smoothRate q.1 q.2)))) *
          ((q.1 : ℝ) * q.2)) := hb
    refine hb'.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_eq ?_)) zero_le_two
    have hmin_eq : min (1 / (2 * B₀ * (2 * smoothRate q.1 q.2)))
        (η₀ / 12 / (4 * B₀ ^ 2 * (4 * M_g * smoothRate q.1 q.2))) =
        (smoothRate q.1 q.2)⁻¹ * min (1 / (4 * B₀)) ((η₀ / 12) / (16 * B₀ ^ 2 * M_g)) := by
      rw [mul_min_of_nonneg _ _ (inv_nonneg.mpr hβ.le)]
      congr 1 <;> (field_simp [hB₀.ne', hβ.ne']; ring)
    rw [hmin_eq]
    calc -((η₀ / 12 / 2) * ((smoothRate q.1 q.2)⁻¹ * min (1 / (4 * B₀))
            ((η₀ / 12) / (16 * B₀ ^ 2 * M_g)))) * ((q.1 : ℝ) * q.2)
        = -c₁ * (((q.1 : ℝ) * q.2) / smoothRate q.1 q.2) := by
          dsimp only [c₁]; simp only [div_eq_mul_inv]; ring
      _ = -c₁ * ((q.1 : ℝ) * q.2) ^ ((1 : ℝ) / 4) := by rw [hβ_div]
  have hunion_le : P.real (⋃ idx : (Fin p × Fin 4) → Fin N_g, E_grid idx) ≤
      2 * (C_grid + 2) ^ (4 * p) *
        (((q.1 : ℝ) * q.2) ^ (8 * p) * Real.exp (-c₁ * ((q.1 : ℝ) * q.2) ^ ((1 : ℝ) / 4))) := by
    calc P.real (⋃ idx, E_grid idx)
        ≤ ∑ idx : (Fin p × Fin 4) → Fin N_g, P.real (E_grid idx) :=
          measureReal_iUnion_fintype_le E_grid
      _ ≤ ∑ _idx : (Fin p × Fin 4) → Fin N_g,
            (2 * Real.exp (-c₁ * ((q.1 : ℝ) * q.2) ^ ((1 : ℝ) / 4))) :=
          Finset.sum_le_sum fun idx _ ↦ hEgrid_le idx
      _ = (Fintype.card ((Fin p × Fin 4) → Fin N_g) : ℝ) *
            (2 * Real.exp (-c₁ * ((q.1 : ℝ) * q.2) ^ ((1 : ℝ) / 4))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((C_grid + 2) ^ (4 * p) * ((q.1 : ℝ) * q.2) ^ (8 * p)) *
            (2 * Real.exp (-c₁ * ((q.1 : ℝ) * q.2) ^ ((1 : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = _ := by ring
  have hsub_meas := measureReal_mono (μ := P) hsub
  have hunion2 := measureReal_union_le (μ := P) E_θ₀ (⋃ idx : (Fin p × Fin 4) → Fin N_g, E_grid idx)
  exact hsub_meas.trans (hunion2.trans (add_le_add hE₀_le hunion_le))

/-- Uniform bound on $|\mathbb{E}[\delta''_{\beta}(\varepsilon(t,s))] - 2g(0)|$ whenever
$|g(x) - g(0)| \le \eta$ on $[-\beta^{-1}, \beta^{-1}]$ (`appendix.tex` Eq. `(9)`). -/
theorem abs_expectation_smoothAbsDeriv2_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {β η : ℝ} (hβ : 0 < β)
    (hg_close : ∀ x ∈ Set.Icc (-β⁻¹) β⁻¹, |g x - g 0| ≤ η) (t s : ℕ) :
    |(∫ ω, smoothAbsDeriv2 β (ε (t, s) ω) ∂P) - 2 * g 0| ≤ 2 * η := by
  have hcont_d2 : Continuous (smoothAbsDeriv2 β) := by
    rw [funext (smoothAbsDeriv2_eq_max hβ)]; fun_prop
  have hmap : P.map (ε (t, s)) = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
    (hnoise.identDistrib t s).map_eq.trans hnoise.map_eq
  have hint_eq : ∫ ω, smoothAbsDeriv2 β (ε (t, s) ω) ∂P = ∫ x, smoothAbsDeriv2 β x * g x := by
    rw [← MeasureTheory.integral_map (hnoise.measurable t s).aemeasurable
      hcont_d2.aestronglyMeasurable, hmap,
      TauCeti.Probability.integral_withDensity_ofReal hnoise.continuous.aemeasurable
        (ae_of_all _ hnoise.nonneg)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm])
  have h2g0 : 2 * g 0 = ∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * g 0 := by
    rw [intervalIntegral.integral_mul_const, integral_smoothAbsDeriv2 hβ]
  have hint_sub : (∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * g x) -
      (∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * g 0) =
      ∫ x in (-β⁻¹)..β⁻¹, (smoothAbsDeriv2 β x * g x - smoothAbsDeriv2 β x * g 0) :=
    (intervalIntegral.integral_sub ((hcont_d2.mul hnoise.continuous).intervalIntegrable _ _)
      ((hcont_d2.mul continuous_const).intervalIntegrable _ _)).symm
  rw [hint_eq, integral_smoothAbsDeriv2_mul_eq hβ g, h2g0, hint_sub]
  calc |∫ x in (-β⁻¹)..β⁻¹, (smoothAbsDeriv2 β x * g x - smoothAbsDeriv2 β x * g 0)|
      ≤ ∫ x in (-β⁻¹)..β⁻¹, ‖smoothAbsDeriv2 β x * g x - smoothAbsDeriv2 β x * g 0‖ :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith [inv_pos.mpr hβ])
    _ ≤ ∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * η := by
        refine intervalIntegral.integral_mono_on (by linarith [inv_pos.mpr hβ])
          (((hcont_d2.mul hnoise.continuous).sub
            (hcont_d2.mul continuous_const)).norm.intervalIntegrable _ _)
          ((hcont_d2.mul continuous_const).intervalIntegrable _ _) fun x hx ↦ ?_
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul,
          abs_of_nonneg (smoothAbsDeriv2_nonneg hβ x)]
        exact mul_le_mul_of_nonneg_left (hg_close x hx) (smoothAbsDeriv2_nonneg hβ x)
    _ = 2 * η := by
        rw [intervalIntegral.integral_mul_const, integral_smoothAbsDeriv2 hβ]

/-- Second-moment / variance bound
$\mathrm{Var}(\delta''_\beta(\varepsilon(t,s))) \le 4 M_g \beta$
when the density $g$ is bounded above by $M_g$. -/
theorem variance_smoothAbsDeriv2_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {M_g β : ℝ} (hMg : ∀ x, g x ≤ M_g) (hβ : 0 < β) (t s : ℕ) :
    ∫ ω, (smoothAbsDeriv2 β (ε (t, s) ω) -
        ∫ ω', smoothAbsDeriv2 β (ε (t, s) ω') ∂P) ^ 2 ∂P ≤ 4 * M_g * β := by
  have hcont_d2 : Continuous (smoothAbsDeriv2 β) := by
    rw [funext (smoothAbsDeriv2_eq_max hβ)]; fun_prop
  let Z : Ω → ℝ := fun ω ↦ smoothAbsDeriv2 β (ε (t, s) ω)
  have hZ_meas : Measurable Z := hcont_d2.measurable.comp (hnoise.measurable t s)
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦ smoothAbsDeriv2_nonneg hβ _
  have hZ_le : ∀ ω, Z ω ≤ 2 * β := fun ω ↦ smoothAbsDeriv2_le_two_mul hβ _
  have hZ_int : Integrable Z P := Integrable.of_bound hZ_meas.aestronglyMeasurable (2 * β)
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn ω)]; exact hZ_le ω)
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) P := Integrable.of_bound
    (hZ_meas.aestronglyMeasurable.pow 2) ((2 * β) ^ 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_nonneg (hZ_nn ω)]; exact hZ_le ω) 2)
  have hvar_le_sq : ∫ ω, (Z ω - ∫ ω', Z ω' ∂P) ^ 2 ∂P ≤ ∫ ω, Z ω ^ 2 ∂P := by
    let μ : ℝ := ∫ ω', Z ω' ∂P
    have hsub1 : (fun ω ↦ (Z ω - μ) ^ 2) = fun ω ↦ Z ω ^ 2 - (2 * μ * Z ω - μ ^ 2) :=
      funext fun ω ↦ by ring
    have hlin_int : Integrable (fun ω ↦ 2 * μ * Z ω - μ ^ 2) P :=
      (hZ_int.const_mul (2 * μ)).sub (integrable_const (μ ^ 2))
    rw [hsub1, integral_sub hZ2_int hlin_int,
      integral_sub (hZ_int.const_mul (2 * μ)) (integrable_const (μ ^ 2)), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    nlinarith [sq_nonneg μ]
  have hsq_le_mean : ∫ ω, Z ω ^ 2 ∂P ≤ (2 * β) * ∫ ω, Z ω ∂P := by
    rw [← integral_const_mul]
    exact integral_mono hZ2_int (hZ_int.const_mul _) fun ω ↦ by
      rw [sq, mul_comm (2 * β)]; exact mul_le_mul_of_nonneg_left (hZ_le ω) (hZ_nn ω)
  have hmean_le : ∫ ω, Z ω ∂P ≤ 2 * M_g := by
    have hmap : P.map (ε (t, s)) = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
      (hnoise.identDistrib t s).map_eq.trans hnoise.map_eq
    have hint_eq : ∫ ω, Z ω ∂P = ∫ x, smoothAbsDeriv2 β x * g x := by
      rw [← MeasureTheory.integral_map (hnoise.measurable t s).aemeasurable
        hcont_d2.aestronglyMeasurable, hmap,
        TauCeti.Probability.integral_withDensity_ofReal hnoise.continuous.aemeasurable
          (ae_of_all _ hnoise.nonneg)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm])
    rw [hint_eq, integral_smoothAbsDeriv2_mul_eq hβ g]
    have hint_M : Continuous (fun x ↦ smoothAbsDeriv2 β x * M_g) := hcont_d2.mul continuous_const
    calc ∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * g x
        ≤ ∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * M_g :=
          intervalIntegral.integral_mono_on (by linarith [inv_pos.mpr hβ])
            ((hcont_d2.mul hnoise.continuous).intervalIntegrable _ _)
            (hint_M.intervalIntegrable _ _)
            fun x _ ↦ mul_le_mul_of_nonneg_left (hMg x) (smoothAbsDeriv2_nonneg hβ x)
      _ = 2 * M_g := by rw [intervalIntegral.integral_mul_const, integral_smoothAbsDeriv2 hβ]
  calc ∫ ω, (Z ω - ∫ ω', Z ω' ∂P) ^ 2 ∂P
      ≤ ∫ ω, Z ω ^ 2 ∂P := hvar_le_sq
    _ ≤ (2 * β) * ∫ ω, Z ω ∂P := hsq_le_mean
    _ ≤ (2 * β) * (2 * M_g) := mul_le_mul_of_nonneg_left hmean_le (by positivity)
    _ = 4 * M_g * β := by ring

end Papers.arxiv_2301_03229

end
