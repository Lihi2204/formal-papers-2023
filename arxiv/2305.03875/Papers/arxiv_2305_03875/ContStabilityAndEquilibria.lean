module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pickard, Can Chen, Cooper Stansbury,
   Amit Surana, Anthony M. Bloch, Indika Rajapakse, "Kronecker Product of Tensors and
   Hypergraphs: Structure and Dynamics", arXiv:2305.03875v4, https://arxiv.org/abs/2305.03875,
   DOI: https://doi.org/10.1137/23m1592547. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03875.OdecoAndContDynamics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Continuous-Time Stability, Blow-Up, and Equilibrium Inheritance for `odeco` Dynamics

Formalization of Property 3.1 (`main.tex`, lines 659–670,
`\label{property: C stability}`, Section 3.1.2) and the linear (`k = 2`) hypergraph reduction
(`main.tex:685`) from Pickard, Chen, Stansbury, Surana, Bloch, and Rajapakse, *Kronecker Product
of Tensors and Hypergraphs: Structure and Dynamics* (`arXiv:2305.03875v4`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Trajectory existence, boundedness, blow-up, and convergence**: `scalar_blowUp_of_pos`,
  `exists_globalForwardODESol_odecoTensor_iff`,
  `exists_unrestricted_globalForwardODESol_odecoTensor_iff`, `isBounded_odecoContSol_two_iff`,
  `tendsto_norm_atTop_odecoContSol_two_iff`, `exists_blowUp_odecoTensor_of_pos`,
  `exists_tendsto_zero_odecoTensor_iff`, `exists_tendsto_zero_odecoTensor_iff_of_active`.
- **Even-order and odd-order classical Lyapunov stability**:
  `isLyapunovStable_contDynRHS_odecoTensor_even_iff`,
  `not_isLyapunovStable_contDynRHS_odecoTensor_even_of_pos`,
  `isGloballyAsymptoticallyStableIn_contDynRHS_odecoTensor_even_of_neg`,
  `isLocallyAsymptoticallyStable_contDynRHS_odecoTensor_even_iff`,
  `isLocallyAsymptoticallyStable_contDynEuclideanRHS_odecoTensor_even_iff`,
  `isLyapunovStable_contDynRHS_odecoTensor_odd_iff`,
  `not_isLocallyAsymptoticallyStable_contDynRHS_odecoTensor_odd`,
  `erratum3b_cont_zero_mode_counterexample`.
- **Equilibrium classification, shift invariance, and hypergraph corollaries**:
  `contDynRHS_odecoTensor_eq_zero_iff`, `contDynRHS_odecoTensor_sub_eq`,
  `contDynRHS_odecoTensor_add_eq`, `equilibrium_inheritance_odecoTensor`,
  `isLyapunovStable_hypergraphContRHS_two_iff`,
  `isLocallyAsymptoticallyStable_hypergraphContRHS_two_iff`.

## Source correspondence

- `main.tex`, Section 3.1.2, lines 659–670
  (`\label{property: C stability}`) and line 685 (`k = 2` linear graph stability). See `README.md`
  (`## Formalization Notes`) for statement precision notes and counterexamples.
-/

public section

open Filter Metric Set Topology Hypermatrix Hypergraph
open scoped Finset Matrix NNReal

namespace Papers.arxiv_2305_03875

/-! ### Scalar Flow Global Existence (`2 ≤ k`) and Finite-Time Blow-Up (`3 ≤ k`) -/

private lemma cast_sub_two_pos {k : ℕ} (hk : 3 ≤ k) : (0 : ℝ) < (k : ℝ) - 2 := by
  linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk]
private lemma scalarFlow_global_and_bound {k : ℕ} (hk : 2 ≤ k) {lam α₀ : ℝ}
    (hle : α₀ = 0 ∨ lam * α₀ ^ (k - 2) ≤ 0) :
    ODE.IsGlobalForwardODESol (fun z : ℝ ↦ lam * z ^ (k - 1)) Set.univ α₀
      (odecoScalarFlow k lam α₀) ∧ ∀ t ≥ 0, |odecoScalarFlow k lam α₀ t| ≤ |α₀| := by
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨⟨odecoScalarFlow_zero_time 2 lam α₀, fun _ _ ↦ trivial, fun t _ ↦
      (hasDerivAt_odecoScalarFlow_two lam α₀ t).hasDerivWithinAt⟩, fun t ht ↦ ?_⟩
    rcases hle with rfl | hlam
    · simp
    · simp only [Nat.sub_self, pow_zero, mul_one] at hlam
      rw [odecoScalarFlow_two, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hlam ht))
  · have hk3 : 3 ≤ k := by omega
    have hle' : lam * α₀ ^ (k - 2) ≤ 0 := hle.elim
      (fun h0 ↦ by rw [h0, zero_pow (by omega : k - 2 ≠ 0), mul_zero]) id
    have hkm2_pos := cast_sub_two_pos hk3
    have hrad (t : ℝ) (ht : 0 ≤ t) : 1 ≤ 1 - ((k : ℝ) - 2) * lam * α₀ ^ (k - 2) * t := by
      linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hkm2_pos.le hle') ht]
    refine ⟨⟨odecoScalarFlow_zero_time k lam α₀, fun _ _ ↦ trivial, fun t ht ↦
      (hasDerivAt_odecoScalarFlow hk3 lam α₀
        (lt_of_lt_of_le zero_lt_one (hrad t ht))).hasDerivWithinAt⟩, fun t ht ↦ ?_⟩
    have hr1 := hrad t ht
    have hr_pos : 0 < 1 - ((k : ℝ) - 2) * lam * α₀ ^ (k - 2) * t := lt_of_lt_of_le zero_lt_one hr1
    simp only [odecoScalarFlow_def, hk2, hr_pos, ↓reduceIte, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]; rw [Real.rpow_neg hr_pos.le]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (inv_le_one_of_one_le₀ (Real.one_le_rpow hr1 (one_div_pos.mpr hkm2_pos).le))
private lemma tendsto_odecoScalarFlow_zero_of_neg {k : ℕ} (hk : 3 ≤ k) {lam α₀ : ℝ}
    (hneg : lam * α₀ ^ (k - 2) < 0) : Tendsto (odecoScalarFlow k lam α₀) atTop (𝓝 0) := by
  have hk2 : k ≠ 2 := by omega
  have hkm2_pos := cast_sub_two_pos hk
  set c : ℝ := -(((k : ℝ) - 2) * (lam * α₀ ^ (k - 2)))
  have hc_pos : 0 < c := neg_pos.mpr (mul_neg_of_pos_of_neg hkm2_pos hneg)
  have hrpow_lim : Tendsto (fun t : ℝ ↦ (1 + c * t) ^ (-(1 / ((k : ℝ) - 2)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (one_div_pos.mpr hkm2_pos)).comp
      (tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop hc_pos))
  refine (by simpa using hrpow_lim.const_mul α₀ :
      Tendsto (fun t : ℝ ↦ α₀ * (1 + c * t) ^ (-(1 / ((k : ℝ) - 2)))) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hr_eq : 1 - ((k : ℝ) - 2) * lam * α₀ ^ (k - 2) * t = 1 + c * t := by dsimp [c]; ring
  have hr_pos : 0 < 1 + c * t := by nlinarith [mul_nonneg hc_pos.le ht]
  simp only [odecoScalarFlow_def, hk2, ↓reduceIte, hr_eq, hr_pos]

/-- For order `3 ≤ k` and `0 < lam * α₀ ^ (k - 2)`, `odecoScalarFlow k lam α₀` solves
`z' = lam * z ^ (k - 1)` on `[0, t_star)`, diverges in magnitude as `t → t_star⁻` where
`t_star = 1 / ((k - 2) * lam * α₀ ^ (k - 2))`, and admits no forward continuation past `t_star`. -/
theorem scalar_blowUp_of_pos {k : ℕ} (hk : 3 ≤ k) {lam α₀ : ℝ}
    (hpos : 0 < lam * α₀ ^ (k - 2)) :
    let t_star := 1 / (((k : ℝ) - 2) * lam * α₀ ^ (k - 2))
    0 < t_star ∧
      ODE.IsForwardODESolIco (fun z : ℝ ↦ lam * z ^ (k - 1)) Set.univ α₀ t_star
        (odecoScalarFlow k lam α₀) ∧
      Tendsto (fun t ↦ |odecoScalarFlow k lam α₀ t|) (𝓝[<] t_star) atTop ∧
      ∀ T ≥ t_star, ¬ ∃ y : ℝ → ℝ,
        ODE.IsLocalForwardODESol (fun z : ℝ ↦ lam * z ^ (k - 1)) Set.univ α₀ T y := by
  have hk2 : k ≠ 2 := by omega
  have hkm2_pos := cast_sub_two_pos hk
  have hα_ne : α₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega : k - 2 ≠ 0), mul_zero] at hpos; exact lt_irrefl 0 hpos
  set c : ℝ := ((k : ℝ) - 2) * lam * α₀ ^ (k - 2)
  have hc_pos : 0 < c := by
    rw [show c = ((k : ℝ) - 2) * (lam * α₀ ^ (k - 2)) by dsimp [c]; ring]
    exact mul_pos hkm2_pos hpos
  set t_star : ℝ := 1 / c
  have ht_pos : 0 < t_star := one_div_pos.mpr hc_pos
  have hrad_pos (t : ℝ) (ht : t < t_star) : 0 < 1 - c * t := by
    have hct := mul_lt_mul_of_pos_left ht hc_pos
    rw [mul_one_div_cancel hc_pos.ne'] at hct; linarith
  have hsol : ODE.IsForwardODESolIco (fun z : ℝ ↦ lam * z ^ (k - 1)) Set.univ α₀ t_star
      (odecoScalarFlow k lam α₀) :=
    ⟨ht_pos, odecoScalarFlow_zero_time k lam α₀, fun _ _ ↦ trivial, fun t ht ↦
      (hasDerivAt_odecoScalarFlow hk lam α₀ (hrad_pos t ht.2)).hasDerivWithinAt⟩
  have hblow : Tendsto (fun t ↦ |odecoScalarFlow k lam α₀ t|) (𝓝[<] t_star) atTop := by
    have hsub_gt : Tendsto (fun t : ℝ ↦ 1 - c * t) (𝓝[<] t_star) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by have hc_lim : Tendsto (fun t : ℝ ↦ 1 - c * t) (𝓝 t_star) (𝓝 (1 - c * t_star)) :=
              tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)
            rw [mul_one_div_cancel hc_pos.ne', sub_self] at hc_lim
            exact hc_lim.mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with t ht; exact hrad_pos t ht⟩
    have hrpow_atTop : Tendsto (fun t : ℝ ↦ (1 - c * t) ^ (-(1 / ((k : ℝ) - 2))))
        (𝓝[<] t_star) atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (neg_neg_iff_pos.mpr (one_div_pos.mpr hkm2_pos))).comp hsub_gt
    refine (hrpow_atTop.const_mul_atTop' (abs_pos.mpr hα_ne)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hr : 0 < 1 - ((k : ℝ) - 2) * lam * α₀ ^ (k - 2) * t := hrad_pos t ht
    simp only [odecoScalarFlow_def, hk2, hr, ↓reduceIte, abs_mul]
    rw [abs_of_pos (Real.rpow_pos_of_pos hr _)]
  refine ⟨ht_pos, hsol, hblow, fun T hT ⟨y, hy⟩ ↦ ?_⟩
  have hy_star := hy.restrict_Icc ht_pos.le hT
  have heq : EqOn y (odecoScalarFlow k lam α₀) (Ico 0 t_star) := fun t ht ↦
    ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_scalarPoly k lam)
      (hy_star.restrict_Icc ht.1 ht.2.le) (hsol.restrict_Icc ht.1 ht.2) ⟨ht.1, le_rfl⟩
  have hlim_y : Tendsto (fun t ↦ |y t|) (𝓝[Ioo 0 t_star] t_star) (𝓝 |y t_star|) :=
    (continuous_abs.continuousAt.tendsto.comp
      (hy_star.continuousOn t_star ⟨ht_pos.le, le_rfl⟩)).mono_left
      (nhdsWithin_mono t_star Ioo_subset_Icc_self)
  have hsub_nhds : Ioo 0 t_star ⊆ Iio t_star := fun _ hs ↦ hs.2
  have hblow_ioo : Tendsto (fun t ↦ |y t|) (𝓝[Ioo 0 t_star] t_star) atTop :=
    (hblow.mono_left (nhdsWithin_mono t_star hsub_nhds)).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact congrArg abs (heq (Ioo_subset_Ico_self ht)).symm
  have : (𝓝[Ioo 0 t_star] t_star).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT ht_pos]; infer_instance
  exact not_tendsto_atTop_of_tendsto_nhds hlim_y hblow_ioo

private lemma odecoContSol_global_and_norm_le {V : Type*} [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u) {lam : V → ℝ} {x₀ : V → ℝ}
    (hall : ∀ j : V, (∑ v : V, u j v * x₀ v) = 0 ∨ lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2) ≤ 0) :
    ODE.IsGlobalForwardODESol (contDynRHS (odecoTensor (k := k) lam u)) Set.univ x₀
      (odecoContSol k lam u x₀) ∧
      ∀ t ≥ 0, ‖odecoContSol k lam u x₀ t‖ ^ 2 ≤ ∑ v : V, (x₀ v) ^ 2 := by
  refine ⟨(isGlobalForwardODESol_contDynRHS_odecoTensor_iff (by omega) hu lam x₀ _).mpr fun j ↦
    (scalarFlow_global_and_bound hk (hall j)).1.congr
      (fun t _ ↦ modal_odecoContSol k lam hu x₀ t j), fun t ht ↦ ?_⟩
  calc ‖odecoContSol k lam u x₀ t‖ ^ 2
      ≤ ∑ v : V, (odecoContSol k lam u x₀ t v) ^ 2 := norm_pi_sq_le_sum_sq _
    _ = ∑ j : V, (odecoScalarFlow k (lam j) (∑ v : V, u j v * x₀ v) t) ^ 2 :=
          norm_odecoContSol_sq k lam hu x₀ t
    _ ≤ ∑ j : V, (∑ v : V, u j v * x₀ v) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            ((scalarFlow_global_and_bound hk (hall j)).2 t ht) 2
    _ = ∑ v : V, (x₀ v) ^ 2 := (hu.parseval x₀).symm

/-! ### Continuous-Time Trajectory Stability and Blow-Up (`Property 3.1`, `main.tex:659–670`) -/

section ContDynStability
variable {k : ℕ} {V : Type*} [Fintype V]

/-- For order `3 ≤ k` and orthonormal `u`, a bounded global forward solution of
`ẋ = contDynRHS (odecoTensor lam u) x` from `x₀` exists iff
`lam j * (∑ v, u j v * x₀ v) ^ (k - 2) ≤ 0` for all `j`. -/
theorem exists_globalForwardODESol_odecoTensor_iff (hk : 3 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x₀ : V → ℝ) :
    (∃ x : ℝ → V → ℝ,
      ODE.IsGlobalForwardODESol (contDynRHS (odecoTensor (k := k) lam u)) Set.univ x₀ x ∧
        Bornology.IsBounded (x '' Set.Ici 0)) ↔
      ∀ j : V, lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2) ≤ 0 := by
  refine ⟨fun ⟨x, hx, _⟩ j ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hgt; push Not at hgt
    obtain ⟨ht_pos, -, -, hno⟩ := scalar_blowUp_of_pos hk hgt
    exact hno _ le_rfl ⟨_, ((isGlobalForwardODESol_contDynRHS_odecoTensor_iff (by omega)
      hu lam x₀ x).mp hx j).restrict_Icc ht_pos.le⟩
  · obtain ⟨hsol, hsq⟩ := odecoContSol_global_and_norm_le (by omega) hu fun j ↦ Or.inr (hall j)
    refine ⟨odecoContSol k lam u x₀, hsol, (Metric.isBounded_iff_subset_closedBall 0).mpr
      ⟨Real.sqrt (∑ v : V, (x₀ v) ^ 2), ?_⟩⟩
    rintro _ ⟨t, ht, rfl⟩; rw [mem_closedBall_zero_iff]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (hsq t ht))

/-- For order `3 ≤ k` and orthonormal `u`, an unrestricted global forward solution of
`ẋ = contDynRHS (odecoTensor lam u) x` from `x₀` exists iff
`lam j * (∑ v, u j v * x₀ v) ^ (k - 2) ≤ 0` for all `j`. -/
theorem exists_unrestricted_globalForwardODESol_odecoTensor_iff (hk : 3 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x₀ : V → ℝ) :
    (∃ x : ℝ → V → ℝ,
      ODE.IsGlobalForwardODESol (contDynRHS (odecoTensor (k := k) lam u)) Set.univ x₀ x) ↔
      ∀ j : V, lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2) ≤ 0 :=
  ⟨fun ⟨x, hx⟩ j ↦ by
      by_contra hgt; push Not at hgt
      obtain ⟨ht_pos, -, -, hno⟩ := scalar_blowUp_of_pos hk hgt
      exact hno _ le_rfl ⟨_, ((isGlobalForwardODESol_contDynRHS_odecoTensor_iff (by omega)
        hu lam x₀ x).mp hx j).restrict_Icc ht_pos.le⟩,
    fun hall ↦ let ⟨x, hx, _⟩ := (exists_globalForwardODESol_odecoTensor_iff hk hu lam x₀).mpr hall
      ⟨x, hx⟩⟩

private lemma tendsto_norm_atTop_odecoContSol_two_of_pos {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) {lam : V → ℝ} {x₀ : V → ℝ} {j : V}
    (hα : ∑ v : V, u j v * x₀ v ≠ 0) (hlam : 0 < lam j) :
    Tendsto (fun t ↦ ‖odecoContSol 2 lam u x₀ t‖) atTop atTop := by
  have hlim : Tendsto (fun t : ℝ ↦ |∑ v : V, u j v * x₀ v| * Real.exp (lam j * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlam)).const_mul_atTop'
      (abs_pos.mpr hα)
  refine Filter.tendsto_atTop.mpr fun R ↦ ?_
  filter_upwards [Filter.tendsto_atTop.mp hlim (max R 0 * ∑ v : V, |u j v|)] with t ht
  have hmod := abs_modal_le_sum_abs_mul_norm (u j) (odecoContSol 2 lam u x₀ t)
  rw [modal_odecoContSol 2 lam hu, odecoScalarFlow_two, abs_mul, abs_of_pos (Real.exp_pos _)]
    at hmod
  exact (le_max_left R 0).trans (le_of_mul_le_mul_left
    ((mul_comm _ _).trans_le (ht.trans hmod)) (hu.sum_abs_pos j))

/-- For linear (`k = 2`) orthogonally decomposable dynamics, `odecoContSol 2 lam u x₀` is a global
forward solution on `[0, ∞)`, and its forward orbit is bounded iff every mode satisfies
`∑ v, u j v * x₀ v = 0 ∨ lam j ≤ 0`. -/
theorem isBounded_odecoContSol_two_iff {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u)
    (lam : V → ℝ) (x₀ : V → ℝ) :
    ODE.IsGlobalForwardODESol (contDynRHS (odecoTensor (k := 2) lam u)) Set.univ x₀
        (odecoContSol 2 lam u x₀) ∧
      (Bornology.IsBounded (odecoContSol 2 lam u x₀ '' Set.Ici 0) ↔
        ∀ j : V, (∑ v : V, u j v * x₀ v) = 0 ∨ lam j ≤ 0) := by
  have hsol : ODE.IsGlobalForwardODESol (contDynRHS (odecoTensor (k := 2) lam u)) Set.univ x₀
      (odecoContSol 2 lam u x₀) :=
    (isGlobalForwardODESol_contDynRHS_odecoTensor_iff (by decide) hu lam x₀ _).mpr fun j ↦
      ODE.IsGlobalForwardODESol.congr
        ⟨odecoScalarFlow_zero_time 2 _ _, fun _ _ ↦ trivial, fun t _ ↦
          (hasDerivAt_odecoScalarFlow_two (lam j) _ t).hasDerivWithinAt⟩
        fun t _ ↦ modal_odecoContSol 2 lam hu x₀ t j
  refine ⟨hsol, ⟨fun hbdd j ↦ ?_, fun hall ↦ ?_⟩⟩
  · by_contra hnot; push Not at hnot; rcases hnot with ⟨hα, hlam⟩
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
    obtain ⟨t, htbig, ht0⟩ := ((Filter.tendsto_atTop.mp
      (tendsto_norm_atTop_odecoContSol_two_of_pos hu hα hlam) (max R 0 + 1)).and
      (eventually_ge_atTop (0 : ℝ))).exists
    linarith [mem_closedBall_zero_iff.mp (hR ⟨t, ht0, rfl⟩), le_max_left R 0]
  · have hsq := (odecoContSol_global_and_norm_le (k := 2) le_rfl hu fun j ↦ by
      simpa using hall j).2
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨Real.sqrt (∑ v : V, (x₀ v) ^ 2), ?_⟩
    rintro _ ⟨t, ht, rfl⟩; rw [mem_closedBall_zero_iff]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (hsq t ht))

/-- For linear (`k = 2`) orthogonally decomposable dynamics, `‖odecoContSol 2 lam u x₀ t‖` diverges
to `+∞` as `t → +∞` iff some eigenmode has nonzero initial projection and `0 < lam j`. -/
theorem tendsto_norm_atTop_odecoContSol_two_iff {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u)
    (lam : V → ℝ) (x₀ : V → ℝ) :
    Tendsto (fun t ↦ ‖odecoContSol 2 lam u x₀ t‖) atTop atTop ↔
      ∃ j : V, ∑ v : V, u j v * x₀ v ≠ 0 ∧ 0 < lam j := by
  refine ⟨fun htop ↦ ?_, fun ⟨j, hα, hlam⟩ ↦
    tendsto_norm_atTop_odecoContSol_two_of_pos hu hα hlam⟩
  by_contra hnot; push Not at hnot
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    ((isBounded_odecoContSol_two_iff hu lam x₀).2.mpr fun j ↦ or_iff_not_imp_left.mpr (hnot j))
  obtain ⟨t, htbig, ht0⟩ := ((Filter.tendsto_atTop.mp htop (max R 0 + 1)).and
    (eventually_ge_atTop (0 : ℝ))).exists
  linarith [mem_closedBall_zero_iff.mp (hR ⟨t, ht0, rfl⟩), le_max_left R 0]

/-- For order `3 ≤ k` and orthonormal `u`, if `0 < lam j * (∑ v, u j v * x₀ v) ^ (k - 2)` for some
`j`, no global forward solution exists and `odecoContSol k lam u x₀` blows up at `t_star > 0`. -/
theorem exists_blowUp_odecoTensor_of_pos (hk : 3 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) {lam : V → ℝ} {x₀ : V → ℝ}
    (hpos : ∃ j : V, 0 < lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2)) :
    (¬ ∃ x : ℝ → V → ℝ,
      ODE.IsGlobalForwardODESol (contDynRHS (odecoTensor (k := k) lam u)) Set.univ x₀ x) ∧
    ∃ t_star > (0 : ℝ),
      (∀ j : V, 0 < lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2) →
        t_star ≤ 1 / (((k : ℝ) - 2) * lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2))) ∧
      ODE.IsForwardODESolIco (contDynRHS (odecoTensor (k := k) lam u)) Set.univ x₀ t_star
        (odecoContSol k lam u x₀) ∧
      Tendsto (fun t ↦ ‖odecoContSol k lam u x₀ t‖) (𝓝[<] t_star) atTop := by
  classical
  have hno : ¬ ∃ x : ℝ → V → ℝ,
      ODE.IsGlobalForwardODESol (contDynRHS (odecoTensor (k := k) lam u)) Set.univ x₀ x := by
    rw [exists_unrestricted_globalForwardODESol_odecoTensor_iff hk hu lam x₀]
    rcases hpos with ⟨j, hj⟩; exact fun hall ↦ not_lt_of_ge (hall j) hj
  have hkm2_pos := cast_sub_two_pos hk
  let S : Finset V :=
    Finset.univ.filter fun j : V ↦ 0 < lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2)
  have hS_ne : S.Nonempty :=
    let ⟨j, hj⟩ := hpos; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let τ : V → ℝ := fun j ↦ 1 / (((k : ℝ) - 2) * lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2))
  obtain ⟨j₀, hj₀S, hj₀_min⟩ := Finset.exists_min_image S τ hS_ne
  have hj₀_pos : 0 < lam j₀ * (∑ v : V, u j₀ v * x₀ v) ^ (k - 2) := (Finset.mem_filter.mp hj₀S).2
  let t_star : ℝ := τ j₀
  have ht_pos : 0 < t_star := by
    dsimp [t_star, τ]
    rw [show ((k : ℝ) - 2) * lam j₀ * (∑ v : V, u j₀ v * x₀ v) ^ (k - 2) =
      ((k : ℝ) - 2) * (lam j₀ * (∑ v : V, u j₀ v * x₀ v) ^ (k - 2)) by ring]
    exact one_div_pos.mpr (mul_pos hkm2_pos hj₀_pos)
  have hle_all (j : V) (hj : 0 < lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2)) : t_star ≤ τ j :=
    hj₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  have hsol : ODE.IsForwardODESolIco (contDynRHS (odecoTensor (k := k) lam u)) Set.univ x₀ t_star
      (odecoContSol k lam u x₀) := by
    rw [isForwardODESolIco_contDynRHS_odecoTensor_iff (by omega) hu lam]
    refine ⟨ht_pos, fun j ↦ ODE.IsForwardODESolIco.congr
      ⟨ht_pos, odecoScalarFlow_zero_time k (lam j) _, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩
      fun t _ ↦ modal_odecoContSol k lam hu x₀ t j⟩
    have hrad : 0 < 1 - ((k : ℝ) - 2) * lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2) * t := by
      by_cases hjp : 0 < lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2)
      · have hc : 0 < ((k : ℝ) - 2) * lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2) := by
          rw [show ((k : ℝ) - 2) * lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2) =
            ((k : ℝ) - 2) * (lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2)) by ring]
          exact mul_pos hkm2_pos hjp
        have hmul := mul_lt_mul_of_pos_left (ht.2.trans_le (hle_all j hjp)) hc
        rw [mul_one_div_cancel hc.ne'] at hmul; linarith
      · push Not at hjp
        linarith [mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hkm2_pos.le hjp) ht.1]
    exact (hasDerivAt_odecoScalarFlow hk (lam j) _ hrad).hasDerivWithinAt
  have hblow_j₀ := (scalar_blowUp_of_pos hk hj₀_pos).2.2.1
  refine ⟨hno, t_star, ht_pos, hle_all, hsol, Filter.tendsto_atTop.mpr fun R ↦ ?_⟩
  filter_upwards [Filter.tendsto_atTop.mp hblow_j₀ (max R 0 * ∑ v : V, |u j₀ v|)] with t ht
  have hmod := abs_modal_le_sum_abs_mul_norm (u j₀) (odecoContSol k lam u x₀ t)
  rw [modal_odecoContSol k lam hu] at hmod
  exact (le_max_left R 0).trans (le_of_mul_le_mul_left
    ((mul_comm _ _).trans_le (ht.trans hmod)) (hu.sum_abs_pos j₀))

/-- For order `2 ≤ k` and orthonormal `u`, a global forward solution of
`ẋ = contDynRHS (odecoTensor lam u) x` from `x₀` exists and converges to `0` iff every mode
satisfies `∑ v, u j v * x₀ v = 0 ∨ lam j * (∑ v, u j v * x₀ v) ^ (k - 2) < 0`. -/
theorem exists_tendsto_zero_odecoTensor_iff (hk : 2 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x₀ : V → ℝ) :
    (∃ x : ℝ → V → ℝ,
      ODE.IsGlobalForwardODESol (contDynRHS (odecoTensor (k := k) lam u)) Set.univ x₀ x ∧
        Tendsto x atTop (𝓝 0)) ↔
      ∀ j : V, (∑ v : V, u j v * x₀ v) = 0 ∨ lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2) < 0 := by
  refine ⟨fun ⟨x, hx, hlim⟩ j ↦ ?_, fun hall ↦ ?_⟩
  · have hmod_lim : Tendsto (fun t ↦ ∑ v : V, u j v * x t v) atTop (𝓝 0) := by
      have hc : Continuous (fun y : V → ℝ ↦ ∑ v : V, u j v * y v) := by fun_prop
      simpa only [Function.comp_def, Pi.zero_apply, mul_zero, Finset.sum_const_zero] using
        (hc.tendsto 0).comp hlim
    have hj_glob :=
      (isGlobalForwardODESol_contDynRHS_odecoTensor_iff (by omega) hu lam x₀ x).mp hx j
    by_cases hα0 : (∑ v : V, u j v * x₀ v) = 0
    · exact Or.inl hα0
    · right
      by_cases hk2 : k = 2
      · subst hk2; simp only [Nat.sub_self, pow_zero, mul_one]
        have heq (t : ℝ) (ht : 0 ≤ t) :
            (∑ v : V, u j v * x t v) = (∑ v : V, u j v * x₀ v) * Real.exp (lam j * t) := by
          have hd : ∀ s ≥ (0 : ℝ), HasDerivWithinAt (fun τ ↦ ∑ v : V, u j v * x τ v)
              (lam j * (∑ v : V, u j v * x s v)) (Ici 0) s := fun s hs ↦ by
            simpa using hj_glob.hasDerivWithinAt hs
          rw [ODE.eq_mul_exp_of_hasDerivWithinAt_mul hd t ht, hj_glob.apply_zero]
        by_contra hge; push Not at hge
        have habs_lim : Tendsto (fun t ↦ |∑ v : V, u j v * x t v|) atTop (𝓝 0) := by
          simpa only [Function.comp_def, abs_zero] using
            continuous_abs.continuousAt.tendsto.comp hmod_lim
        obtain ⟨t, hlt, ht0⟩ := ((Metric.tendsto_nhds.mp habs_lim _
          (half_pos (abs_pos.mpr hα0))).and (eventually_ge_atTop (0 : ℝ))).exists
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hlt
        have hlow : |∑ v : V, u j v * x₀ v| ≤ |∑ v : V, u j v * x t v| := by
          rw [heq t ht0, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hge ht0))
        linarith [abs_pos.mpr hα0]
      · rcases lt_or_eq_of_le ((exists_unrestricted_globalForwardODESol_odecoTensor_iff (by omega)
          hu lam x₀).mp ⟨x, hx⟩ j) with hlt | heq0
        · exact hlt
        · have hlam0 : lam j = 0 :=
            (mul_eq_zero.mp heq0).elim id fun h ↦ absurd (eq_zero_of_pow_eq_zero h) hα0
          have hconst : ODE.IsGlobalForwardODESol (fun z : ℝ ↦ lam j * z ^ (k - 1)) Set.univ
              (∑ v : V, u j v * x₀ v) (fun _ ↦ ∑ v : V, u j v * x₀ v) :=
            ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦ by
              simpa [hlam0] using hasDerivWithinAt_const t (Ici 0) (∑ v : V, u j v * x₀ v)⟩
          have heq_t := ODE.eqOn_Ici_of_locallyLipschitzOn
            (locallyLipschitzOn_scalarPoly k (lam j)) hj_glob hconst
          have hlim_c : Tendsto (fun τ ↦ ∑ v : V, u j v * x τ v) atTop
              (𝓝 (∑ v : V, u j v * x₀ v)) :=
            tendsto_const_nhds.congr' <| by
              filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (heq_t ht).symm
          exact absurd (tendsto_nhds_unique hlim_c hmod_lim) hα0
  · refine ⟨odecoContSol k lam u x₀, (odecoContSol_global_and_norm_le hk hu fun j ↦
      (hall j).imp id le_of_lt).1, tendsto_pi_nhds.mpr fun v ↦ ?_⟩
    have hmod_zero : Tendsto (fun t : ℝ ↦ fun j : V ↦
        odecoScalarFlow k (lam j) (∑ w : V, u j w * x₀ w) t) atTop (𝓝 0) :=
      tendsto_pi_nhds.mpr fun j ↦ by
        rcases hall j with h0 | hlt
        · simp_rw [h0, odecoScalarFlow_zero_init hk]; exact tendsto_const_nhds
        · by_cases hk2 : k = 2
          · subst hk2; simp only [Nat.sub_self, pow_zero, mul_one] at hlt
            simp_rw [odecoScalarFlow_two]
            simpa using (Real.tendsto_exp_atBot.comp
              (tendsto_id.const_mul_atTop_of_neg hlt)).const_mul (∑ w : V, u j w * x₀ w)
          · exact tendsto_odecoScalarFlow_zero_of_neg (by omega) hlt
    have hlin_cont : Continuous (fun y : V → ℝ ↦ ∑ j : V, y j * u j v) := by fun_prop
    simpa only [Function.comp_def, odecoContSol_apply, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero] using (hlin_cont.tendsto 0).comp hmod_zero

/-- When every modal projection `∑ v, u j v * x₀ v` is nonzero (`2 ≤ k`), global forward existence
and convergence to `0` hold iff `lam j * (∑ v, u j v * x₀ v) ^ (k - 2) < 0` for all `j`. -/
theorem exists_tendsto_zero_odecoTensor_iff_of_active (hk : 2 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) {x₀ : V → ℝ}
    (hact : ∀ j : V, ∑ v : V, u j v * x₀ v ≠ 0) :
    (∃ x : ℝ → V → ℝ,
      ODE.IsGlobalForwardODESol (contDynRHS (odecoTensor (k := k) lam u)) Set.univ x₀ x ∧
        Tendsto x atTop (𝓝 0)) ↔
      ∀ j : V, lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2) < 0 :=
  (exists_tendsto_zero_odecoTensor_iff hk hu lam x₀).trans
    (forall_congr' fun j ↦ or_iff_right (hact j))

/-! ### Even-Order (`k = 2 * m + 2`) and Odd-Order (`k = 2 * m + 3`) Lyapunov Stability -/

private lemma modal_smul_self {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u) (s : ℝ) (j : V) :
    ∑ v : V, u j v * (s • u j) v = s := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ s, ← Finset.mul_sum, hu.sum_mul_self j,
    mul_one]
private lemma not_isLyapunovStable_of_blowUp_ray (hk3 : 3 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) {lam : V → ℝ} (j : V)
    (hray : ∀ c > 0, ∃ s : ℝ, |s| = c ∧ 0 < lam j * s ^ (k - 2)) :
    ¬ ODE.IsLyapunovStable (contDynRHS (odecoTensor (k := k) lam u)) 0 := by
  intro hstab
  have hunz : ‖u j‖ ≠ 0 := norm_ne_zero_iff.mpr (hu.vec_ne_zero j)
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 1 zero_lt_one
  let c : ℝ := δ / (2 * ‖u j‖)
  obtain ⟨s, hs_abs, hmode⟩ := hray c (div_pos hδ (by positivity))
  let x₀ : V → ℝ := s • u j
  have hx₀_norm : ‖x₀ - 0‖ < δ := by
    rw [sub_zero, norm_smul, Real.norm_eq_abs, hs_abs]; dsimp [c]; field_simp [hunz]; linarith
  obtain ⟨-, t_star, ht_pos, -, hsol_ico, hblow⟩ := exists_blowUp_odecoTensor_of_pos hk3 hu
    ⟨j, by rwa [modal_smul_self hu s j]⟩
  have hev : ∀ᶠ t in 𝓝[<] t_star, 1 ≤ ‖odecoContSol k lam u x₀ t‖ ∧ t ∈ Ioo 0 t_star :=
    (Filter.tendsto_atTop.mp hblow 1).and (Ioo_mem_nhdsLT ht_pos)
  have : (𝓝[<] t_star).NeBot := inferInstance
  obtain ⟨T, hge1, hT0, hTt⟩ := hev.exists
  have hloc : ODE.IsLocalForwardODESol (contDynRHS (odecoTensor (k := k) lam u)) Set.univ
      (odecoContSol k lam u x₀ 0) T (odecoContSol k lam u x₀) := by
    rw [odecoContSol_zero_time k lam hu]; exact hsol_ico.restrict_Icc hT0.le hTt
  have hlt1 := hδ_stab T hT0.le (odecoContSol k lam u x₀) hloc
    (by rwa [odecoContSol_zero_time k lam hu]) T ⟨hT0.le, le_rfl⟩
  rw [sub_zero] at hlt1; linarith
private lemma not_attr_of_equilibrium {f : (V → ℝ) → V → ℝ} {δ : ℝ}
    (hattr : ∀ x : ℝ → V → ℝ, ODE.IsGlobalForwardODESol f Set.univ (x 0) x →
      ‖x 0 - 0‖ < δ → Tendsto x atTop (𝓝 0))
    {x₀ : V → ℝ} (hne : x₀ ≠ 0) (hf0 : f x₀ = 0) (hnorm : ‖x₀‖ < δ) : False :=
  hne <| tendsto_nhds_unique tendsto_const_nhds <| hattr (fun _ ↦ x₀)
    ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦ hf0 ▸ hasDerivWithinAt_const t (Ici 0) x₀⟩
    (by simpa only [sub_zero] using hnorm)

/-- For even order `k = 2 * m + 2` and orthonormal `u`, the origin `0` is Lyapunov stable for
`contDynRHS (odecoTensor lam u)` iff `lam j ≤ 0` for every mode `j`. -/
theorem isLyapunovStable_contDynRHS_odecoTensor_even_iff (m : ℕ) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) :
    ODE.IsLyapunovStable (contDynRHS (odecoTensor (k := 2 * m + 2) lam u)) 0 ↔
      ∀ j : V, lam j ≤ 0 := by
  set k := 2 * m + 2
  have hk2 : 2 ≤ k := by omega
  refine ⟨fun hstab j ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hpos; push Not at hpos
    rcases m with _ | m'
    · have hunz : ‖u j‖ ≠ 0 := norm_ne_zero_iff.mpr (hu.vec_ne_zero j)
      obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 1 zero_lt_one
      let c : ℝ := δ / (2 * ‖u j‖)
      have hc_pos : 0 < c := div_pos hδ (by positivity)
      let x₀ : V → ℝ := c • u j
      have hx₀_norm : ‖x₀ - 0‖ < δ := by
        rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
        dsimp [c]; field_simp [hunz]; linarith
      have hsol := (isBounded_odecoContSol_two_iff hu lam x₀).1
      have htop := tendsto_norm_atTop_odecoContSol_two_of_pos hu
        (by rw [modal_smul_self hu c j]; exact hc_pos.ne') hpos
      obtain ⟨T, hTbig, hT0⟩ := ((Filter.tendsto_atTop.mp htop 1).and
        (eventually_ge_atTop (0 : ℝ))).exists
      have hloc : ODE.IsLocalForwardODESol (contDynRHS (odecoTensor (k := 2) lam u)) Set.univ
          (odecoContSol 2 lam u x₀ 0) T (odecoContSol 2 lam u x₀) := by
        rw [odecoContSol_zero_time 2 lam hu]; exact hsol.restrict_Icc hT0
      have hlt1 := hδ_stab T hT0 (odecoContSol 2 lam u x₀) hloc
        (by rwa [odecoContSol_zero_time 2 lam hu]) T ⟨hT0, le_rfl⟩
      rw [sub_zero] at hlt1; linarith
    · exact not_isLyapunovStable_of_blowUp_ray (by dsimp [k]; omega) hu j
        (fun c hc ↦ ⟨c, abs_of_pos hc, mul_pos hpos (pow_pos hc _)⟩) hstab
  · refine ⟨contDynRHS_zero_right hk2 _, fun ε hε ↦ ?_⟩
    let C : ℝ := Real.sqrt (Fintype.card V : ℝ) + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨ε / C, div_pos hε hC_pos, fun T hT x hx hinit t ht ↦ ?_⟩
    have hall_x0 (j : V) : (∑ v : V, u j v * x 0 v) = 0 ∨
        lam j * (∑ v : V, u j v * x 0 v) ^ (k - 2) ≤ 0 := Or.inr <| by
      rw [show k - 2 = 2 * m by dsimp [k]; omega, pow_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (hall j) (pow_nonneg (sq_nonneg _) m)
    obtain ⟨hglob, hsq_bound⟩ := odecoContSol_global_and_norm_le hk2 hu hall_x0
    rw [sub_zero, ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_contDynRHS _)
      hx (hglob.restrict_Icc hT) ht]
    have hcard_le : ∑ v : V, (x 0 v) ^ 2 ≤ (C * ‖x 0‖) ^ 2 := by
      calc ∑ v : V, (x 0 v) ^ 2 ≤ Fintype.card V * ‖x 0‖ ^ 2 := sum_sq_le_card_mul_norm_pi_sq _
        _ = (Real.sqrt (Fintype.card V : ℝ) * ‖x 0‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        _ ≤ (C * ‖x 0‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by dsimp [C]; nlinarith [norm_nonneg (x 0)]) 2
    have h2 := Real.sqrt_le_sqrt ((hsq_bound t ht.1).trans hcard_le)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h2
    rw [sub_zero] at hinit
    exact h2.trans_lt ((mul_lt_mul_of_pos_left hinit hC_pos).trans_eq
      (mul_div_cancel₀ ε hC_pos.ne'))

/-- For even order `k = 2 * m + 2` and orthonormal `u`, any `0 < lam j` makes `0` Lyapunov
unstable. -/
theorem not_isLyapunovStable_contDynRHS_odecoTensor_even_of_pos (m : ℕ) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) {lam : V → ℝ} (hpos : ∃ j : V, 0 < lam j) :
    ¬ ODE.IsLyapunovStable (contDynRHS (odecoTensor (k := 2 * m + 2) lam u)) 0 := by
  rw [isLyapunovStable_contDynRHS_odecoTensor_even_iff m hu lam]
  rcases hpos with ⟨j, hj⟩; exact fun hall ↦ not_lt_of_ge (hall j) hj

/-- For even order `k = 2 * m + 2` and orthonormal `u` with `∀ j, lam j < 0`, the origin `0` is
globally asymptotically stable in `Set.univ`. -/
theorem isGloballyAsymptoticallyStableIn_contDynRHS_odecoTensor_even_of_neg (m : ℕ)
    {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u) {lam : V → ℝ} (hneg : ∀ j : V, lam j < 0) :
    ODE.IsGloballyAsymptoticallyStableIn
      (contDynRHS (odecoTensor (k := 2 * m + 2) lam u)) Set.univ 0 := by
  refine ⟨mem_univ 0, (isLyapunovStable_contDynRHS_odecoTensor_even_iff m hu lam).mpr
    fun j ↦ (hneg j).le, fun x hx _ ↦ ?_⟩
  set k := 2 * m + 2
  have hcond (j : V) : (∑ v : V, u j v * x 0 v) = 0 ∨
      lam j * (∑ v : V, u j v * x 0 v) ^ (k - 2) < 0 := by
    by_cases h0 : (∑ v : V, u j v * x 0 v) = 0
    · exact Or.inl h0
    · right; rw [show k - 2 = 2 * m by dsimp [k]; omega, pow_mul]
      exact mul_neg_of_neg_of_pos (hneg j) (pow_pos (sq_pos_of_ne_zero h0) m)
  obtain ⟨y, hy, hylim⟩ :=
    (exists_tendsto_zero_odecoTensor_iff (by dsimp [k]; omega) hu lam (x 0)).mpr hcond
  have heq := ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_contDynRHS _) hx hy
  exact hylim.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (heq ht).symm)

/-- For even order `k = 2 * m + 2` and orthonormal `u`, the origin `0` is locally asymptotically
stable for `contDynRHS (odecoTensor lam u)` iff `lam j < 0` for every mode `j`. -/
theorem isLocallyAsymptoticallyStable_contDynRHS_odecoTensor_even_iff (m : ℕ) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) :
    ODE.IsLocallyAsymptoticallyStable (contDynRHS (odecoTensor (k := 2 * m + 2) lam u)) 0 ↔
      ∀ j : V, lam j < 0 := by
  set k := 2 * m + 2
  refine ⟨fun hlas j ↦ ?_, fun hneg ↦
    (isGloballyAsymptoticallyStableIn_contDynRHS_odecoTensor_even_of_neg m hu hneg)
      |>.isLocallyAsymptoticallyStable univ_mem⟩
  rcases lt_or_eq_of_le ((isLyapunovStable_contDynRHS_odecoTensor_even_iff m hu lam).mp hlas.1 j)
    with hlt | heq0
  · exact hlt
  · exfalso
    obtain ⟨δ, hδ, hattr⟩ := hlas.2
    let c : ℝ := δ / (2 * (‖u j‖ + 1))
    have hc_pos : 0 < c := div_pos hδ (by positivity)
    let x₀ : V → ℝ := c • u j
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦
      hu.vec_ne_zero j ((smul_eq_zero.mp h0).resolve_left hc_pos.ne')
    have hx₀_eq : contDynRHS (odecoTensor (k := k) lam u) x₀ = 0 := by
      rw [hu.eq_zero_iff]; intro l
      rw [contDynRHS_def, modal_contract_odecoTensor (by dsimp [k]; omega) hu]
      by_cases hlj : l = j
      · subst hlj; simp [heq0]
      · simp only [x₀, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum,
          hu.sum_mul_of_ne hlj, mul_zero, zero_pow (by dsimp [k]; omega : k - 1 ≠ 0)]
    have hnorm : ‖x₀‖ < δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
        show c * ‖u j‖ = δ * ‖u j‖ / (2 * (‖u j‖ + 1)) by dsimp [c]; ring,
        div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (u j)]
    exact not_attr_of_equilibrium hattr hx₀_ne hx₀_eq hnorm

/-- Euclidean-space (`EuclideanSpace ℝ V`) characterization of Lyapunov and local asymptotic
stability for even-order orthogonally decomposable dynamics (`k = 2 * m + 2`). -/
theorem isLocallyAsymptoticallyStable_contDynEuclideanRHS_odecoTensor_even_iff (m : ℕ)
    {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) :
    (ODE.IsLyapunovStable (contDynEuclideanRHS (odecoTensor (k := 2 * m + 2) lam u)) 0 ↔
      ∀ j : V, lam j ≤ 0) ∧
    (ODE.IsLocallyAsymptoticallyStable
        (contDynEuclideanRHS (odecoTensor (k := 2 * m + 2) lam u)) 0 ↔
      ∀ j : V, lam j < 0) := by
  rw [contDynEuclideanRHS_eq]
  have h1 := ODE.isLyapunovStable_conj_iff (EuclideanSpace.equiv V ℝ).symm
    (contDynRHS (odecoTensor (k := 2 * m + 2) lam u)) 0
  have h2 := ODE.isLocallyAsymptoticallyStable_conj_iff (EuclideanSpace.equiv V ℝ).symm
    (contDynRHS (odecoTensor (k := 2 * m + 2) lam u)) 0
  simp only [map_zero] at h1 h2
  exact ⟨h1.trans (isLyapunovStable_contDynRHS_odecoTensor_even_iff m hu lam),
    h2.trans (isLocallyAsymptoticallyStable_contDynRHS_odecoTensor_even_iff m hu lam)⟩

/-- For odd order `k = 2 * m + 3` and orthonormal `u`, the origin `0` is Lyapunov stable for
`contDynRHS (odecoTensor lam u)` iff `∀ j, lam j = 0`, since any `lam j ≠ 0` blows up on `± u j`. -/
theorem isLyapunovStable_contDynRHS_odecoTensor_odd_iff (m : ℕ) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) :
    ODE.IsLyapunovStable (contDynRHS (odecoTensor (k := 2 * m + 3) lam u)) 0 ↔
      ∀ j : V, lam j = 0 := by
  set k := 2 * m + 3
  refine ⟨fun hstab j ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hlam
    refine not_isLyapunovStable_of_blowUp_ray (by dsimp [k]; omega) hu j (fun c hc ↦ ?_) hstab
    by_cases hpos : 0 < lam j
    · exact ⟨c, abs_of_pos hc, mul_pos hpos (pow_pos hc _)⟩
    · refine ⟨-c, by simp [abs_of_pos hc], ?_⟩
      have hneg : lam j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hlam
      rw [show k - 2 = 2 * m + 1 by dsimp [k]; omega, Odd.neg_pow ⟨m, rfl⟩ c]
      exact mul_pos_of_neg_of_neg hneg (neg_lt_zero.mpr (pow_pos hc _))
  · have hf0 (z : V → ℝ) : contDynRHS (odecoTensor (k := k) lam u) z = 0 := by
      rw [contDynRHS_def, contract_odecoTensor (by omega)]; simp [hall]
    refine ⟨hf0 0, fun ε hε ↦ ⟨ε, hε, fun T hT x hx hinit t ht ↦ ?_⟩⟩
    have hconst : ODE.IsLocalForwardODESol (contDynRHS (odecoTensor (k := k) lam u)) Set.univ
        (x 0) T (fun _ ↦ x 0) :=
      ⟨hT, rfl, fun _ _ ↦ trivial, fun s _ ↦ hf0 _ ▸ hasDerivWithinAt_const s (Icc 0 T) (x 0)⟩
    rwa [ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_contDynRHS _) hx hconst ht]

/-- On any nonempty finite index type `V`, odd-order (`k = 2 * m + 3`) orthogonally decomposable
continuous-time dynamics can never have `0` as a locally asymptotically stable equilibrium. -/
theorem not_isLocallyAsymptoticallyStable_contDynRHS_odecoTensor_odd [Nonempty V] (m : ℕ)
    {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) :
    ¬ ODE.IsLocallyAsymptoticallyStable
      (contDynRHS (odecoTensor (k := 2 * m + 3) lam u)) 0 := by
  intro hlas
  have hall := (isLyapunovStable_contDynRHS_odecoTensor_odd_iff m hu lam).mp hlas.1
  obtain ⟨j₀⟩ := ‹Nonempty V›
  obtain ⟨δ, hδ, hattr⟩ := hlas.2
  refine not_attr_of_equilibrium hattr (x₀ := fun _ ↦ δ / 2)
    (fun h0 ↦ (half_pos hδ).ne' (congrFun h0 j₀))
    (by rw [contDynRHS_def, contract_odecoTensor (by omega)]; simp [hall]) ?_
  exact (pi_norm_lt_iff hδ).mpr fun _ ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ

/- Concrete counterexample for `main.tex:665` (Erratum 3b): vanishing modal projection. -/
/-- On `Fin 2` at order `k = 4` with eigenvalues `-1`, `0` is globally asymptotically stable and
the trajectory from `x₀ = (1, 0)` converges to `0`, yet mode `1` has `lam 1 * α₀_1 ^ 2 = 0`. -/
theorem erratum3b_cont_zero_mode_counterexample :
    let lam : Fin 2 → ℝ := fun _ ↦ -1
    let u : Fin 2 → Fin 2 → ℝ := stdVecBasis (Fin 2)
    let T : Hypermatrix 4 (Fin 2) ℝ := odecoTensor lam u
    let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    IsOrthonormalVecBasis u ∧
      ODE.IsGloballyAsymptoticallyStableIn (contDynRHS T) Set.univ 0 ∧
      ODE.IsLocallyAsymptoticallyStable (contDynRHS T) 0 ∧
      (∃ x : ℝ → Fin 2 → ℝ, ODE.IsGlobalForwardODESol (contDynRHS T) Set.univ x₀ x ∧
        Tendsto x atTop (𝓝 0)) ∧
      ¬ ∀ j : Fin 2, lam j * (∑ v : Fin 2, u j v * x₀ v) ^ (4 - 2) < 0 := by
  intro lam u T x₀
  have hu : IsOrthonormalVecBasis u := isOrthonormalVecBasis_stdVecBasis
  have hgas := isGloballyAsymptoticallyStableIn_contDynRHS_odecoTensor_even_of_neg 1 hu
    (lam := lam) fun _ ↦ by norm_num
  have hconv : ∃ x : ℝ → Fin 2 → ℝ, ODE.IsGlobalForwardODESol (contDynRHS T) Set.univ x₀ x ∧
      Tendsto x atTop (𝓝 0) := by
    rw [exists_tendsto_zero_odecoTensor_iff (by decide) hu lam x₀]
    intro j; fin_cases j <;> [right; left] <;> simp [lam, u, x₀]
  refine ⟨hu, hgas, hgas.isLocallyAsymptoticallyStable univ_mem, hconv, fun hall ↦ ?_⟩
  have h1 := hall 1; simp [lam, u, x₀] at h1

/-! ### Equilibrium Classification, Shift Invariance, and Hypergraph Corollaries (`2 ≤ k`) -/

/-- For order `2 ≤ k` and orthonormal `u`, `contDynRHS (odecoTensor lam u) x_e = 0` iff every mode
satisfies `lam j = 0 ∨ ∑ v, u j v * x_e v = 0`. -/
theorem contDynRHS_odecoTensor_eq_zero_iff (hk : 2 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x_e : V → ℝ) :
    contDynRHS (odecoTensor (k := k) lam u) x_e = 0 ↔
      ∀ j : V, lam j = 0 ∨ ∑ v : V, u j v * x_e v = 0 :=
  hu.eq_zero_iff.trans <| forall_congr' fun j ↦ by
    rw [contDynRHS_def, modal_contract_odecoTensor (by omega) hu, mul_eq_zero,
      pow_eq_zero_iff (by omega : k - 1 ≠ 0)]

/-- Exact subtraction shift invariance along continuous-time equilibria (`2 ≤ k`). -/
theorem contDynRHS_odecoTensor_sub_eq (hk : 2 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) {lam : V → ℝ} {x_e : V → ℝ}
    (he : contDynRHS (odecoTensor (k := k) lam u) x_e = 0) (x : V → ℝ) :
    contDynRHS (odecoTensor (k := k) lam u) (x - x_e) =
      contDynRHS (odecoTensor (k := k) lam u) x := by
  have hker := (contDynRHS_odecoTensor_eq_zero_iff hk hu lam x_e).mp he
  rw [contDynRHS_def, contDynRHS_def, contract_odecoTensor (by omega),
    contract_odecoTensor (by omega)]
  refine Finset.sum_congr rfl fun j _ ↦ (hker j).elim (fun h ↦ by simp [h]) fun hmod ↦ ?_
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hmod, sub_zero]

/-- Exact addition shift invariance along continuous-time equilibria (`2 ≤ k`). -/
theorem contDynRHS_odecoTensor_add_eq (hk : 2 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) {lam : V → ℝ} {x_e : V → ℝ}
    (he : contDynRHS (odecoTensor (k := k) lam u) x_e = 0) (x : V → ℝ) :
    contDynRHS (odecoTensor (k := k) lam u) (x + x_e) =
      contDynRHS (odecoTensor (k := k) lam u) x := by
  simpa only [add_sub_cancel_right] using
    (contDynRHS_odecoTensor_sub_eq hk hu he (x + x_e)).symm

/-- Every continuous-time equilibrium `x_e` of `T = odecoTensor lam u` (`2 ≤ k`, orthonormal `u`)
inherits global forward solutions, convergence, Lyapunov stability, and local asymptotic stability
from `0` via translation `x ↦ x - x_e`. -/
theorem equilibrium_inheritance_odecoTensor (hk : 2 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) {lam : V → ℝ} {x_e : V → ℝ}
    (he : contDynRHS (odecoTensor (k := k) lam u) x_e = 0) :
    let T := odecoTensor (k := k) lam u
    (∀ (x₀ : V → ℝ) (x : ℝ → V → ℝ),
      ODE.IsGlobalForwardODESol (contDynRHS T) Set.univ x₀ x ↔
        ODE.IsGlobalForwardODESol (contDynRHS T) Set.univ (x₀ - x_e) (fun t ↦ x t - x_e)) ∧
    (∀ x : ℝ → V → ℝ,
      Tendsto x atTop (𝓝 x_e) ↔ Tendsto (fun t ↦ x t - x_e) atTop (𝓝 0)) ∧
    (ODE.IsLyapunovStable (contDynRHS T) x_e ↔ ODE.IsLyapunovStable (contDynRHS T) 0) ∧
    (ODE.IsLocallyAsymptoticallyStable (contDynRHS T) x_e ↔
      ODE.IsLocallyAsymptoticallyStable (contDynRHS T) 0) := by
  intro T
  have hsub := contDynRHS_odecoTensor_sub_eq hk hu he
  have hadd := contDynRHS_odecoTensor_add_eq hk hu he
  have hglob (x₀ : V → ℝ) (x : ℝ → V → ℝ) :
      ODE.IsGlobalForwardODESol (contDynRHS T) Set.univ x₀ x ↔
        ODE.IsGlobalForwardODESol (contDynRHS T) Set.univ (x₀ - x_e) (fun t ↦ x t - x_e) :=
    ⟨fun hx ↦ ⟨congrArg (· - x_e) hx.apply_zero, fun _ _ ↦ trivial, fun t ht ↦
        hsub (x t) ▸ (hx.hasDerivWithinAt ht).sub_const x_e⟩,
     fun hy ↦ ⟨sub_left_inj.mp hy.apply_zero, fun _ _ ↦ trivial, fun t ht ↦ by
        have hd := (hy.hasDerivWithinAt ht).add_const x_e
        rw [hsub (x t)] at hd; simpa only [sub_add_cancel] using hd⟩⟩
  have hlim (x : ℝ → V → ℝ) :
      Tendsto x atTop (𝓝 x_e) ↔ Tendsto (fun t ↦ x t - x_e) atTop (𝓝 0) :=
    ⟨fun h ↦ by simpa only [sub_self] using h.sub (tendsto_const_nhds (x := x_e)),
     fun h ↦ by simpa only [sub_add_cancel, zero_add] using h.add (tendsto_const_nhds (x := x_e))⟩
  have hloc (T' : ℝ) (x : ℝ → V → ℝ)
      (hx : ODE.IsLocalForwardODESol (contDynRHS T) Set.univ (x 0) T' x) :
      ODE.IsLocalForwardODESol (contDynRHS T) Set.univ (x 0 - x_e) T' (fun t ↦ x t - x_e) :=
    ⟨hx.nonneg, rfl, fun _ _ ↦ trivial, fun t ht ↦
      hsub (x t) ▸ (hx.hasDerivWithinAt ht).sub_const x_e⟩
  have hloc_add (T' : ℝ) (y : ℝ → V → ℝ)
      (hy : ODE.IsLocalForwardODESol (contDynRHS T) Set.univ (y 0) T' y) :
      ODE.IsLocalForwardODESol (contDynRHS T) Set.univ (y 0 + x_e) T' (fun t ↦ y t + x_e) :=
    ⟨hy.nonneg, rfl, fun _ _ ↦ trivial, fun t ht ↦
      hadd (y t) ▸ (hy.hasDerivWithinAt ht).add_const x_e⟩
  have hlyap : ODE.IsLyapunovStable (contDynRHS T) x_e ↔ ODE.IsLyapunovStable (contDynRHS T) 0 := by
    refine ⟨fun hs ↦ ⟨contDynRHS_zero_right hk T, fun ε hε ↦ ?_⟩, fun hs ↦ ⟨he, fun ε hε ↦ ?_⟩⟩
    · obtain ⟨δ, hδ, hstab⟩ := hs.2 ε hε
      exact ⟨δ, hδ, fun T' hT' y hy hinit t ht ↦ by
        simpa only [add_sub_cancel_right, sub_zero] using hstab T' hT' (fun s ↦ y s + x_e)
          (hloc_add T' y hy) (by simpa only [add_sub_cancel_right, sub_zero] using hinit) t ht⟩
    · obtain ⟨δ, hδ, hstab⟩ := hs.2 ε hε
      exact ⟨δ, hδ, fun T' hT' x hx hinit t ht ↦ by
        simpa only [sub_zero] using hstab T' hT' (fun s ↦ x s - x_e) (hloc T' x hx)
          (by simpa only [sub_zero] using hinit) t ht⟩
  refine ⟨hglob, hlim, hlyap, ⟨fun ⟨hs, δ, hδ, hattr⟩ ↦ ⟨hlyap.mp hs, δ, hδ, fun y hy hinit ↦ ?_⟩,
    fun ⟨hs, δ, hδ, hattr⟩ ↦ ⟨hlyap.mpr hs, δ, hδ, fun x hx hinit ↦ ?_⟩⟩⟩
  · simpa only [add_sub_cancel_right] using (hlim (fun s ↦ y s + x_e)).mp
      (hattr (fun s ↦ y s + x_e) ((hglob _ _).mpr (by simpa only [add_sub_cancel_right] using hy))
        (by simpa only [add_sub_cancel_right, sub_zero] using hinit))
  · exact (hlim x).mpr (hattr (fun s ↦ x s - x_e) ((hglob (x 0) x).mp hx)
      (by simpa only [sub_zero] using hinit))

/-- Linear Lyapunov stability criterion for `hypergraphContRHS 2 H` when
`H.adjTensor 2 = odecoTensor lam u`. -/
theorem isLyapunovStable_hypergraphContRHS_two_iff {H : Hypergraph V} {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) {lam : V → ℝ}
    (hH : H.adjTensor 2 = odecoTensor (k := 2) lam u) :
    ODE.IsLyapunovStable (hypergraphContRHS 2 H) 0 ↔ ∀ j : V, lam j ≤ 0 := by
  have heq : hypergraphContRHS 2 H = contDynRHS (odecoTensor (k := 2) lam u) :=
    funext fun x ↦ by rw [hypergraphContRHS_def, hH]
  rw [heq]; exact isLyapunovStable_contDynRHS_odecoTensor_even_iff 0 hu lam

/-- Linear local asymptotic stability criterion for `hypergraphContRHS 2 H` when
`H.adjTensor 2 = odecoTensor lam u`. -/
theorem isLocallyAsymptoticallyStable_hypergraphContRHS_two_iff {H : Hypergraph V}
    {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u) {lam : V → ℝ}
    (hH : H.adjTensor 2 = odecoTensor (k := 2) lam u) :
    ODE.IsLocallyAsymptoticallyStable (hypergraphContRHS 2 H) 0 ↔ ∀ j : V, lam j < 0 := by
  have heq : hypergraphContRHS 2 H = contDynRHS (odecoTensor (k := 2) lam u) :=
    funext fun x ↦ by rw [hypergraphContRHS_def, hH]
  rw [heq]; exact isLocallyAsymptoticallyStable_contDynRHS_odecoTensor_even_iff 0 hu lam

end ContDynStability

end Papers.arxiv_2305_03875
