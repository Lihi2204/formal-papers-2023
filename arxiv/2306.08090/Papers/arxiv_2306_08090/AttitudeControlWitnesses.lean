module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningshan Wang, Reza Hamrah, Amit K. Sanyal,
   Mark N. Glauser, "Geometric Active Disturbance Rejection Control of Rotorcraft on $SE(3)$
   with Fast Finite-Time Stability", arXiv:2306.08090, https://arxiv.org/abs/2306.08090v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08090.AttitudeControl

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rotational ADRC Global Eq. (79) and Line-1108/1129 Counterexamples and Witness (Section VI-B)

Under standard Lean axioms, this module formalizes the Section VI-B / Section VII-B counterexamples
and joint non-vacuity witness for the rotational ADRC of Wang, Hamrah, Sanyal, and Glauser
(`arXiv:2306.08090v1`):

* `Papers.arxiv_2306_08090.counterexample_global_attAdrc_lyapunov_ineq`:
  stationary counterexample to global `\eqref{eqn:Attitude ADRC Lyapunov Derivative 2}`.
* `Papers.arxiv_2306_08090.counterexample_attAdrc_paper_gamma2`:
  Section VII-B LGVI counterexample to verbatim `attAdrcPaperGamma2` ($k_{AP}^{(p-1)/p}$ vs.
  $k_{AI}^{(p-1)/p}$ at lines 1108 and 1129).
* `Papers.arxiv_2306_08090.benchmark_attitude_adrc_nonvacuous`:
  joint Section VII-B LGVI non-vacuity witness on `benchmarkRotorcraftParams`.
-/

public section

open Set Filter Topology Real Matrix

namespace Papers.arxiv_2306_08090

private noncomputable def rotZCtrl (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

private theorem rotZCtrl_mem_SO3 (θ : ℝ) :
    rotZCtrl θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hsc := Real.cos_sq_add_sin_sq θ
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, by rw [Matrix.det_fin_three]; simp [rotZCtrl]; nlinarith [hsc]⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotZCtrl, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hsc]

/-! ### 4. Global Eq. (79) Counterexample, Line-1108/1129 Counterexample, and Joint Witness -/

section AttitudeAdrcCounterexamplesAndWitness

/-- **Stationary counterexample to global `\eqref{eqn:Attitude ADRC Lyapunov Derivative 2}`**:
hover plant $R \equiv I$ paired with desired attitude $R^d \equiv \mathrm{diag}(1, -1, -1) \in C$,
observer $\widehat{R} \equiv \mathrm{diag}(1, -1, -1) \in C$, and zero velocities/integral state
satisfies the full closed-loop rotorcraft, ESO, and Proposition 4 ADRC equations everywhere,
yet $V_A(t) = (1 + k_{AP}) \cdot 2(K_2 + K_3) > 0$ and
$\dot{V}_A(t) = 0 > -\Gamma_{A1} V_A(t) - \Gamma_{A2} V_A(t)^{1/p}$. -/
theorem counterexample_global_attAdrc_lyapunov_ineq {P : RotorcraftParams}
    {p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A : ℝ}
    {K : Fin 3 → ℝ} {Q_a : Matrix (Fin 2) (Fin 2) ℝ} {L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAttitudeAdrcGains P p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A K Q_a L_A) :
    let R_c : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, -1];
    let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun _ => 1;
    let R_d : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun _ => R_c;
    let RHat : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun _ => R_c;
    let z3 : ℝ → Fin 3 → ℝ := fun _ => 0;
    let V_A : ℝ → ℝ := fun t => attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia
      (lyapunovSol2 k_a1 k_a2 Q_a) (attTrackingErr (R_d t) (R t))
      (angVelTrackingErr (R_d t) (R t) (z3 t) (z3 t)) (z3 t)
      (attEsoErr (RHat t) (R t)) (angVelEsoErr (RHat t) (R t) (z3 t) (z3 t))
      (torqueDistEsoErr (z3 t) (z3 t));
    IsRotorcraftMotion P R z3 z3 z3 z3 (fun _ => P.mass * P.gravity) z3 z3 z3 ∧
      (∀ t, HasAttitudeEsoAt P p k_a1 k_a2 k_a3 κ_a K RHat R z3 z3 z3 z3 t) ∧
      (∀ t, HasAttitudeAdrcControlAt P p k_AD k_AP k_AI κ_A L_A K R_d R z3 z3 z3 z3 z3 0 t) ∧
      (∀ t, V_A t = (1 + k_AP) * (2 * (K 1 + K 2)) ∧ 0 < V_A t ∧ HasDerivAt V_A 0 t ∧
        -attAdrcGamma1 k_a3 κ_a k_AD κ_A hg.esoGains.posDef_P.isHermitian
            hg.esoGains.posDef_Q.isHermitian hg.inertia_posDef.isHermitian
            hg.posDef_LA.isHermitian * V_A t -
          attAdrcGamma2 p κ_a k_AD k_AP k_AI κ_A hg.esoGains.posDef_P.isHermitian
            hg.esoGains.posDef_Q.isHermitian hg.inertia_posDef.isHermitian
            hg.posDef_LA.isHermitian * V_A t ^ (1 / p) < 0) := by
  have heso_raw := (IsAttitudeEsoGains_def p k_a1 k_a2 k_a3 κ_a K Q_a).1 hg.esoGains
  have hK := heso_raw.2.2.1; have hp₁ := heso_raw.1
  let R_c : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, -1]
  have hRc_mem : R_c ∈ morseCriticalSet := by simp [R_c, mem_morseCriticalSet_iff]
  have hRc_SO : R_c ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := morseCriticalSet_subset_SO3 hRc_mem
  have hER : attEsoErr R_c 1 = R_c := by
    rw [attEsoErr_def, Matrix.mul_one, Matrix.diagonal_transpose]
  have hQ : attTrackingErr R_c 1 = R_c := hER
  have hs0 : morseGradVec K R_c = 0 :=
    (morseGradVec_eq_zero_iff_mem_morseCriticalSet (hK.pos 2) hK.2.1 hK.2.2 hRc_SO).2 hRc_mem
  have heΩ0 : angVelEsoErr R_c 1 0 0 = 0 := by simp [angVelEsoErr_def]
  have hω0 : angVelTrackingErr R_c 1 0 0 = 0 := by simp [angVelTrackingErr_def]
  have hψa0 : attEsoPsi p κ_a K R_c 0 = 0 := attEsoPsi_of_morseGradVec_eq_zero p κ_a hs0 0
  have hψA0 : attTrackPsi p κ_A K R_c 0 = 0 := attTrackPsi_of_morseGradVec_eq_zero p κ_A hs0 0
  have hcross0 : TauCeti.crossProductMatrix ℝ (0 : Fin 3 → ℝ) = 0 := map_zero _
  refine ⟨fun t => ⟨0, 0, ?_⟩, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · rw [HasRotorcraftDerivAt_def, HasSE3KinematicsAt_def]
    refine ⟨⟨Submonoid.one_mem _, by simp, hasDerivAt_const t (0 : Fin 3 → ℝ), ?_⟩,
      hasDerivAt_const t (0 : Fin 3 → ℝ), hasDerivAt_const t (0 : Fin 3 → ℝ), by simp,
      by simp [crossProduct]⟩
    rw [hcross0, Matrix.mul_zero]; exact hasDerivAt_matrix_iff.2 fun _ _ => hasDerivAt_const t _
  · rw [HasAttitudeEsoAt_def]; refine ⟨hRc_SO, ?_, ?_, ?_⟩
    · rw [hcross0, Matrix.mul_zero]; exact hasDerivAt_matrix_iff.2 fun _ _ => hasDerivAt_const t _
    · have hrhs : attEsoAngVelRhs P p k_a1 k_a3 κ_a K R_c 1 0 0 0 0 = 0 := by
        rw [attEsoAngVelRhs_def]; dsimp only
        rw [hER, heΩ0, hs0, morseGradDerivVec_zero_right, hψa0, holderPhi1_zero, hcross0]
        simp [crossProduct]
      rw [hrhs]; exact hasDerivAt_const t (0 : Fin 3 → ℝ)
    · rw [hER, heΩ0, hψa0, holderPhi2_zero, smul_zero, Matrix.mulVec_zero]
      exact hasDerivAt_const t (0 : Fin 3 → ℝ)
  · rw [HasAttitudeAdrcControlAt_def]; refine ⟨?_, ?_⟩
    · rw [attControlTorque_def]; dsimp only
      rw [hQ, hω0, hs0, morseGradDerivVec_zero_right, hψA0]; simp [crossProduct]
    · rw [hQ, hω0, hψA0, attIntegralRhs_zero]; exact hasDerivAt_const t (0 : Fin 3 → ℝ)
  · have hVt : ∀ _ : ℝ, attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia
        (lyapunovSol2 k_a1 k_a2 Q_a) (attTrackingErr R_c 1)
        (angVelTrackingErr R_c 1 0 0) 0 (attEsoErr R_c 1)
        (angVelEsoErr R_c 1 0 0) (torqueDistEsoErr 0 0) =
        (1 + k_AP) * (2 * (K 1 + K 2)) := fun _ => by
      rw [attAdrcLyapunov_def, attEsoLyapunov_def, hQ, hER, hω0, heΩ0, torqueDistEsoErr_def,
        sub_self, Matrix.mulVec_zero, hψa0, hψA0, diffLyapunov_zero, dotProduct_zero,
        morseFunction_diag_one_neg_neg]
      simp [dotProduct_zero]; ring
    have hVpos : 0 < (1 + k_AP) * (2 * (K 1 + K 2)) :=
      mul_pos (by linarith [hg.k_AP_pos]) (by have := hK.pos 1; have := hK.pos 2; linarith)
    have hg1 := attAdrcGamma1_pos hg; have hg2 := attAdrcGamma2_pos hg
    have hrpos := Real.rpow_pos_of_pos hVpos (1 / p)
    exact ⟨hVt t, by dsimp; rw [hVt t]; exact hVpos,
      (hasDerivAt_const t ((1 + k_AP) * (2 * (K 1 + K 2)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hVt),
      by dsimp; rw [hVt t]; nlinarith⟩

/-- Section VII-B LGVI gain verification on `benchmarkRotorcraftParams` (`J = diag(0.0820, 0.0845,
0.1377)`) with `Q_a = 10000 • 1`, `L_A = (1/2) • 1`, and spectral bounds `1000 ≤ λ_min(P_a) ≤
λ_max(P_a) ≤ 12000`, `λ_max(J) = 0.1377`. -/
private theorem benchmark_att_adrc_gains_valid :
    ∃ (hg : IsAttitudeAdrcGains benchmarkRotorcraftParams (6 / 5) 5 6 3 (3 / 2) 3 3 (1 / 10) 2
      benchmarkMorseWeights ((10000 : ℝ) • 1) ((1 / 2 : ℝ) • 1)),
      1000 ≤ hg.esoGains.posDef_P.isHermitian.minEigenvalue ∧
      hg.esoGains.posDef_P.isHermitian.maxEigenvalue ≤ 12000 ∧
      hg.inertia_posDef.isHermitian.maxEigenvalue = 0.1377 ∧
      hg.posDef_LA.isHermitian.minEigenvalue = 1 / 2 ∧
      0.99 ≤ attAdrcGamma1 3 (3 / 2) 3 2 hg.esoGains.posDef_P.isHermitian
        hg.esoGains.posDef_Q.isHermitian hg.inertia_posDef.isHermitian hg.posDef_LA.isHermitian ∧
      1 < attAdrcPaperGamma2 (6 / 5) (3 / 2) 3 3 2 hg.esoGains.posDef_P.isHermitian
        hg.esoGains.posDef_Q.isHermitian hg.inertia_posDef.isHermitian
        hg.posDef_LA.isHermitian := by
  have hQ_herm : (((10000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.2 (Matrix.isSymm_one.smul 10000)
  have hQ_pd : (((10000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosDef :=
    posDef_of_rayleigh_pos hQ_herm (by norm_num : (0 : ℝ) < 10000) fun v => by
      simp [Matrix.smul_mulVec, dotProduct_smul]
  have hQ_min : hQ_herm.minEigenvalue = 10000 :=
    minEigenvalue_eq_of_rayleigh hQ_herm (fun v => by simp [Matrix.smul_mulVec, dotProduct_smul])
      ⟨![1, 0], by intro h; have := congrFun h 0; norm_num at this, by simp [Matrix.smul_mulVec]⟩
  have hHurw : (companionMatrix2 (5 : ℝ) 6).IsHurwitzStable :=
    (isHurwitzStable_companionMatrix2_iff 5 6).2 ⟨by norm_num, by norm_num⟩
  let hP_pd := posDef_lyapunovSol2 (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 6) hQ_pd
  have hP_eval : ∀ v : Fin 2 → ℝ, dotProduct v (lyapunovSol2 5 6 ((10000 : ℝ) • 1) *ᵥ v) =
      7000 * v 0 ^ 2 - 10000 * v 0 * v 1 + (16000 / 3) * v 1 ^ 2 := fun v => by
    simp only [lyapunovSol2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    norm_num; ring
  have hdot2 : ∀ v : Fin 2 → ℝ, dotProduct v v = v 0 ^ 2 + v 1 ^ 2 := fun v => by
    simp [dotProduct, Fin.sum_univ_two, sq]
  have hP_min : 1000 ≤ hP_pd.isHermitian.minEigenvalue :=
    le_minEigenvalue_of_rayleigh hP_pd.isHermitian fun v => by
      rw [hP_eval v, hdot2 v]; nlinarith [sq_nonneg (v 0 - (5 / 6) * v 1), sq_nonneg (v 1)]
  have hP_max : hP_pd.isHermitian.maxEigenvalue ≤ 12000 :=
    maxEigenvalue_le_of_rayleigh hP_pd.isHermitian fun v => by
      rw [hP_eval v, hdot2 v]; nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
  have hP_max_pos := lt_of_lt_of_le hP_pd.minEigenvalue_pos
    hP_pd.isHermitian.minEigenvalue_le_maxEigenvalue
  have hJ_pd := isPhysicalRotorcraft_benchmark.inertia_posDef
  have hJ_eq : benchmarkRotorcraftParams.inertia = Matrix.diagonal ![0.0820, 0.0845, 0.1377] := rfl
  have hvJ : ∀ v : Fin 3 → ℝ, dotProduct v (benchmarkRotorcraftParams.inertia *ᵥ v) =
      0.0820 * v 0 ^ 2 + 0.0845 * v 1 ^ 2 + 0.1377 * v 2 ^ 2 := fun v => by
    simp only [hJ_eq, dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal]; norm_num; ring
  have hJ_max : hJ_pd.isHermitian.maxEigenvalue = 0.1377 := by
    refine maxEigenvalue_eq_of_rayleigh hJ_pd.isHermitian (fun v => ?_) ⟨e3Vec,
      by intro h; simpa [e3Vec_def] using congrFun h 2, ?_⟩
    · rw [hvJ v]; simp only [dotProduct, Fin.sum_univ_three]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    · rw [hvJ e3Vec]; simp only [e3Vec_def, dotProduct, Fin.sum_univ_three]; norm_num
  have hL_herm : (((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.2 (Matrix.isSymm_one.smul (1 / 2))
  have hL_pd : (((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))).PosDef :=
    posDef_of_rayleigh_pos hL_herm (by norm_num : (0 : ℝ) < 1 / 2) fun v => by
      simp [Matrix.smul_mulVec, dotProduct_smul]
  have hL_min : hL_pd.isHermitian.minEigenvalue = 1 / 2 :=
    minEigenvalue_eq_of_rayleigh hL_pd.isHermitian
      (fun v => by simp [Matrix.smul_mulVec, dotProduct_smul])
      ⟨e3Vec, by intro h; simpa [e3Vec_def] using congrFun h 2,
        by simp [Matrix.smul_mulVec]⟩
  have hγ1_ge : 5 / 2 ≤ diffGamma1 3 hP_pd.isHermitian hQ_pd.isHermitian := by
    rw [diffGamma1_def, show hQ_pd.isHermitian.minEigenvalue = 10000 from hQ_min]
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 10000) hP_max_pos hP_max
    linarith
  have hinv_le : 1 / (2 * (3 : ℝ) ^ 2 * hP_pd.isHermitian.minEigenvalue) ≤ 1 / 18000 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have heso : IsAttitudeEsoGains (6 / 5) 5 6 3 (3 / 2) benchmarkMorseWeights ((10000 : ℝ) • 1) :=
    (IsAttitudeEsoGains_def ..).2 ⟨by norm_num, by norm_num, isMorseWeightVec_benchmark, hHurw,
      by norm_num, by norm_num, hQ_pd, hP_pd, by linarith⟩
  have hP_heq : heso.posDef_P = hP_pd := Subsingleton.elim _ _
  have hQ_heq : heso.posDef_Q = hQ_pd := Subsingleton.elim _ _
  have hcoup_le : (1 / 2) * (isHermitian_inv_mul_inv hJ_pd.isHermitian).minEigenvalue⁻¹ *
      heso.posDef_P.isHermitian.minEigenvalue⁻¹ ≤ 1 / 100000 := by
    rw [inv_minEigenvalue_inv_mul_inv hJ_pd, hJ_max, hP_heq]
    have hPin : hP_pd.isHermitian.minEigenvalue⁻¹ ≤ 1 / 1000 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hP_min
    nlinarith
  have hΓa1_eq :
      attEsoGamma1 3 (3 / 2) heso.posDef_P.isHermitian heso.posDef_Q.isHermitian = 1 := by
    have hle : (3 / 2 - 1 / 2 : ℝ) ≤ diffGamma1 3 hP_pd.isHermitian hQ_pd.isHermitian -
        1 / (2 * (3 : ℝ) ^ 2 * hP_pd.isHermitian.minEigenvalue) := by linarith
    rw [attEsoGamma1_def, hP_heq, hQ_heq, min_eq_right hle]
    norm_num
  have hg : IsAttitudeAdrcGains benchmarkRotorcraftParams (6 / 5) 5 6 3 (3 / 2) 3 3 (1 / 10) 2
      benchmarkMorseWeights ((10000 : ℝ) • 1) ((1 / 2 : ℝ) • 1) :=
    ⟨hJ_pd, heso, by norm_num, by norm_num, by norm_num, by norm_num, hL_pd,
      by rw [hL_min]; norm_num, by rw [hΓa1_eq]; linarith⟩
  refine ⟨hg, hP_min, hP_max, hJ_max, hL_min, ?_, ?_⟩
  · rw [attAdrcGamma1_def, hΓa1_eq, hL_min, hJ_max]
    exact le_min (by linarith) (le_min (le_min (by norm_num) (by norm_num)) (by norm_num))
  · have hPmin_rpow :
        (3 : ℝ) ≤ heso.posDef_P.isHermitian.minEigenvalue ^ (((6 / 5 : ℝ) - 1) / (6 / 5)) := by
      have h3 : (3 : ℝ) ^ (6 : ℝ) ≤ heso.posDef_P.isHermitian.minEigenvalue := by
        rw [hP_heq]; norm_num; linarith
      have hr := Real.rpow_le_rpow (by positivity) h3 (by positivity : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_mul (by norm_num)] at hr
      simpa [show (6 : ℝ) * (1 / 6) = 1 by norm_num,
        show ((6 / 5 : ℝ) - 1) / (6 / 5) = 1 / 6 by norm_num] using hr
    have hdiff2 :
        15 / 8 ≤ diffGamma2 (6 / 5) heso.posDef_P.isHermitian heso.posDef_Q.isHermitian := by
      rw [diffGamma2_def, hQ_heq, show hQ_pd.isHermitian.minEigenvalue = 10000 from hQ_min,
        show (6 / 5 : ℝ) / (3 * (6 / 5) - 2) = 3 / 4 by norm_num]
      have h1 : 30000 ≤
          10000 * heso.posDef_P.isHermitian.minEigenvalue ^ (((6 / 5 : ℝ) - 1) / (6 / 5)) := by
        linarith
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 12000)
      have hP_heso_max_pos : 0 < heso.posDef_P.isHermitian.maxEigenvalue := hP_heq ▸ hP_max_pos
      have hP_heso_max : heso.posDef_P.isHermitian.maxEigenvalue ≤ 12000 := hP_heq ▸ hP_max
      have h3 : (30000 : ℝ) / 12000 ≤
          (10000 * heso.posDef_P.isHermitian.minEigenvalue ^ (((6 / 5 : ℝ) - 1) / (6 / 5))) /
            heso.posDef_P.isHermitian.maxEigenvalue :=
        (div_le_div_of_nonneg_left (by positivity) hP_heso_max_pos hP_heso_max).trans' h2
      linarith
    have h_two : (1 : ℝ) < (2 : ℝ) ^ (1 / (6 / 5 : ℝ)) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    have h_j : (1 : ℝ) < (0.1377 : ℝ) ^ (-(1 / (6 / 5 : ℝ))) := by
      rw [Real.rpow_neg (by norm_num), one_lt_inv₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    have h_kap : (1 : ℝ) < (3 : ℝ) ^ (((6 / 5 : ℝ) - 1) / (6 / 5)) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    have h_pair : (1 : ℝ) < (2 : ℝ) ^ (1 / (6 / 5 : ℝ)) *
        (3 : ℝ) ^ (((6 / 5 : ℝ) - 1) / (6 / 5)) * (1 / 2) := by
      have h32 : (1 : ℝ) < (3 / 2 : ℝ) ^ (1 / 6 : ℝ) :=
        Real.one_lt_rpow (by norm_num) (by norm_num)
      have hid : (2 : ℝ) ^ (1 / (6 / 5 : ℝ)) * (3 : ℝ) ^ (((6 / 5 : ℝ) - 1) / (6 / 5)) * (1 / 2) =
          (3 / 2 : ℝ) ^ (1 / 6 : ℝ) := by
        rw [show (1 / (6 / 5 : ℝ)) = 5 / 6 by norm_num,
          show ((6 / 5 : ℝ) - 1) / (6 / 5) = 1 / 6 by norm_num,
          Real.div_rpow (by norm_num) (by norm_num), mul_right_comm,
          show (2 : ℝ) ^ (5 / 6 : ℝ) * (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 / 6 : ℝ)) by
            rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add two_pos]
            ring_nf,
          Real.rpow_neg zero_le_two, div_eq_mul_inv]; ring
      rwa [hid]
    rw [attAdrcPaperGamma2_def, attEsoGamma2_def, hL_min, hJ_max]
    exact lt_min (lt_min (by linarith) (by norm_num))
      (lt_min (lt_min (by nlinarith) (by nlinarith)) h_pair)

/-- **Section VII-B LGVI counterexample to verbatim `attAdrcPaperGamma2` (lines 1108 & 1129)**:
with `benchmarkRotorcraftParams`, `benchmarkMorseWeights`, and the exact Section VII-B LGVI gains
($p = 6/5, k_{a1} = 5, k_{a2} = 6, k_{a3} = 3, \kappa_a = 3/2, k_{AD} = 3, L_A = 0.5 I,
k_{AP} = 3, k_{AI} = 0.1, \kappa_A = 2$, $\mathcal{Q}_a = 10000 I$), a smooth rotorcraft
trajectory tracking stationary $R^d \equiv I, \Omega^d \equiv 0$ with $\tau_D = 0$, exact ESO
state, $Q(0) = E_R(0) = I$, and Proposition 4 control satisfies $V_A(0) = 1/20$, the repaired
bound $\dot{V}_A(0) = -1/10 \le -\Gamma_{A1} V_A(0) - \Gamma_{A2} V_A(0)^{1/p}$, and the strict
violation $\dot{V}_A(0) > -\Gamma_{A1} V_A(0) - \Gamma_{A2}^{\mathrm{paper}} V_A(0)^{1/p}$. -/
theorem counterexample_attAdrc_paper_gamma2 :
    ∃ (p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A V_A_deriv₀ : ℝ) (K : Fin 3 → ℝ)
      (Q_a : Matrix (Fin 2) (Fin 2) ℝ) (L_A : Matrix (Fin 3) (Fin 3) ℝ)
      (hg : IsAttitudeAdrcGains benchmarkRotorcraftParams
        p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A K Q_a L_A)
      (R_d R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (b v ν Ω_d Ω : ℝ → Fin 3 → ℝ) (f : ℝ → ℝ)
      (τ φ_D τ_D : ℝ → Fin 3 → ℝ) (RHat : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (ΩHat τHat_D ψ_AI : ℝ → Fin 3 → ℝ),
      let V_A := fun t => attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K
        benchmarkRotorcraftParams.inertia (lyapunovSol2 k_a1 k_a2 Q_a)
        (attTrackingErr (R_d t) (R t)) (angVelTrackingErr (R_d t) (R t) (Ω_d t) (Ω t))
        (ψ_AI t) (attEsoErr (RHat t) (R t)) (angVelEsoErr (RHat t) (R t) (ΩHat t) (Ω t))
        (torqueDistEsoErr (τ_D t) (τHat_D t));
      (∃ d : Fin 3 → ℝ, (∀ i, 0 < d i) ∧ L_A = Matrix.diagonal d) ∧
      IsRotorcraftMotion benchmarkRotorcraftParams R b v ν Ω f τ φ_D τ_D ∧
      (∀ t, τ_D t = 0) ∧
      (∀ t, R_d t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
        HasDerivAt R_d (R_d t * TauCeti.crossProductMatrix ℝ (Ω_d t)) t) ∧
      (∀ t, Ω_d t = 0) ∧ HasDerivAt Ω_d 0 0 ∧
      (∀ t, HasAttitudeEsoAt benchmarkRotorcraftParams p k_a1 k_a2 k_a3 κ_a K
        RHat R ΩHat Ω τHat_D τ t) ∧
      HasAttitudeAdrcControlAt benchmarkRotorcraftParams p k_AD k_AP k_AI κ_A L_A K
        R_d R Ω_d Ω τ τHat_D ψ_AI 0 0 ∧
      attTrackingErr (R_d 0) (R 0) = 1 ∧
      attEsoErr (RHat 0) (R 0) = 1 ∧
      HasDerivAt V_A V_A_deriv₀ 0 ∧
      V_A_deriv₀ ≤
        -attAdrcGamma1 k_a3 κ_a k_AD κ_A hg.esoGains.posDef_P.isHermitian
            hg.esoGains.posDef_Q.isHermitian hg.inertia_posDef.isHermitian
            hg.posDef_LA.isHermitian * V_A 0 -
          attAdrcGamma2 p κ_a k_AD k_AP k_AI κ_A hg.esoGains.posDef_P.isHermitian
            hg.esoGains.posDef_Q.isHermitian hg.inertia_posDef.isHermitian
            hg.posDef_LA.isHermitian * (V_A 0) ^ (1 / p) ∧
      -attAdrcGamma1 k_a3 κ_a k_AD κ_A hg.esoGains.posDef_P.isHermitian
          hg.esoGains.posDef_Q.isHermitian hg.inertia_posDef.isHermitian
          hg.posDef_LA.isHermitian * V_A 0 -
        attAdrcPaperGamma2 p κ_a k_AD k_AP κ_A hg.esoGains.posDef_P.isHermitian
          hg.esoGains.posDef_Q.isHermitian hg.inertia_posDef.isHermitian
          hg.posDef_LA.isHermitian * (V_A 0) ^ (1 / p) < V_A_deriv₀ := by
  obtain ⟨hg, _, _, hJ_max, hL_min, hΓ1_ge, hΓ2p_gt⟩ := benchmark_att_adrc_gains_valid
  let P := benchmarkRotorcraftParams
  let α : ℝ := (1 / 10 : ℝ) / (2 * 0.1377)
  let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t => rotZCtrl (-α * t ^ 2)
  let Ω : ℝ → Fin 3 → ℝ := fun t => (-2 * α * t) • e3Vec
  let τ : ℝ → Fin 3 → ℝ := fun _ => -(1 / 10 : ℝ) • e3Vec
  let ψ_AI : ℝ → Fin 3 → ℝ := fun t => (1 - t) • e3Vec
  have hR_deriv : ∀ t, HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) t := fun t => by
    have hθ : HasDerivAt (fun s : ℝ => -α * s ^ 2) (-2 * α * t) t :=
      ((hasDerivAt_pow 2 t).const_mul (-α)).congr_deriv (by ring)
    refine hasDerivAt_matrix_iff.2 fun i j => ?_
    fin_cases i <;> fin_cases j <;> dsimp [R, rotZCtrl]
    · exact ((Real.hasDerivAt_cos _).comp t hθ).congr_deriv (by
        simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
          e3Vec_def, Ω])
    · exact ((Real.hasDerivAt_sin _).comp t hθ).neg.congr_deriv (by
        simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
          e3Vec_def, Ω])
    · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by
        simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
          e3Vec_def, Ω])
    · exact ((Real.hasDerivAt_sin _).comp t hθ).congr_deriv (by
        simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
          e3Vec_def, Ω])
    · exact ((Real.hasDerivAt_cos _).comp t hθ).congr_deriv (by
        simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
          e3Vec_def, Ω])
    · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by
        simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
          e3Vec_def, Ω])
    · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by
        simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
          e3Vec_def, Ω])
    · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by
        simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
          e3Vec_def, Ω])
    · exact (hasDerivAt_const t (1 : ℝ)).congr_deriv (by
        simp [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
          e3Vec_def, Ω])
  have hΩ_deriv : ∀ t, HasDerivAt Ω ((-2 * α) • e3Vec) t := fun t =>
    (((hasDerivAt_id t).const_mul (-2 * α)).smul_const e3Vec).congr_deriv (by simp)
  have hJ_eq : P.inertia = Matrix.diagonal ![0.0820, 0.0845, 0.1377] := rfl
  have hJ_e3 : P.inertia *ᵥ ((-2 * α) • e3Vec) = -(1 / 10 : ℝ) • e3Vec := by
    ext i; fin_cases i <;>
      simp [hJ_eq, α, e3Vec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hmotion : IsRotorcraftMotion P R (fun _ => 0) (fun _ => 0) (fun _ => 0) Ω
      (fun _ => P.mass * P.gravity) τ (fun _ => 0) (fun _ => 0) := fun t => by
    refine ⟨0, (-2 * α) • e3Vec, ⟨⟨rotZCtrl_mem_SO3 _, ?_, hasDerivAt_const t 0, hR_deriv t⟩,
      hasDerivAt_const t 0, hΩ_deriv t, ?_, ?_⟩⟩
    · simp
    · have hRe3 : R t *ᵥ e3Vec = e3Vec := by
        ext i; fin_cases i <;>
          simp [R, rotZCtrl, Matrix.mulVec, dotProduct, Fin.sum_univ_three, e3Vec_def]
      rw [hRe3, smul_zero, sub_self, zero_add]
    · have hcross : (P.inertia *ᵥ Ω t) ⨯₃ Ω t = 0 := by
        ext i; fin_cases i <;>
          simp [hJ_eq, Ω, e3Vec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hcross, zero_add, add_zero, hJ_e3]
  have heso_all : ∀ t, HasAttitudeEsoAt P (6 / 5) 5 6 3 (3 / 2) benchmarkMorseWeights
      R R Ω Ω (fun _ => 0) τ t := fun t => by
    have hE : attEsoErr (R t) (R t) = 1 := by
      rw [attEsoErr_def]; exact (Matrix.mem_orthogonalGroup_iff' _ _).1 (rotZCtrl_mem_SO3 _).1
    have heΩ : angVelEsoErr (R t) (R t) (Ω t) (Ω t) = 0 := by
      simp [angVelEsoErr_def, hE]
    rw [HasAttitudeEsoAt_def]; refine ⟨rotZCtrl_mem_SO3 _, hR_deriv t, ?_, ?_⟩
    · rw [attEsoAngVelRhs_def]; dsimp only
      rw [hE, heΩ, morseGradVec_one_mat, morseGradDerivVec_zero_right, attEsoPsi_one_zero,
        holderPhi1_zero]
      have hcross : (P.inertia *ᵥ Ω t) ⨯₃ Ω t = 0 := by
        ext i; fin_cases i <;>
          simp [hJ_eq, Ω, e3Vec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hτ_eq : τ t = -(1 / 10 : ℝ) • e3Vec := rfl
      simp only [hcross, zero_add, add_zero, Matrix.mulVec_zero, smul_zero, map_zero,
        Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.zero_mulVec]
      rw [hτ_eq, ← hJ_e3, mulVec_inv_mulVec_of_posDef hg.inertia_posDef]
      exact hΩ_deriv t
    · rw [hE, heΩ, attEsoPsi_one_zero, holderPhi2_zero, smul_zero, Matrix.mulVec_zero]
      exact hasDerivAt_const t 0
  have hQ0 : attTrackingErr 1 (R 0) = 1 := by
    rw [attTrackingErr_def, Matrix.transpose_one, Matrix.one_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, rotZCtrl]
  have hω0 : angVelTrackingErr 1 (R 0) 0 (Ω 0) = 0 := by
    simp [angVelTrackingErr_def, Ω]
  have hctrl0 : HasAttitudeAdrcControlAt P (6 / 5) 3 3 (1 / 10) 2 ((1 / 2 : ℝ) • 1)
      benchmarkMorseWeights (fun _ => 1) R (fun _ => 0) Ω τ (fun _ => 0) ψ_AI 0 0 := by
    rw [HasAttitudeAdrcControlAt_def]; refine ⟨?_, ?_⟩
    · rw [attControlTorque_def]; dsimp only
      rw [hQ0, hω0, morseGradVec_one_mat, morseGradDerivVec_zero_right, attTrackPsi_one_zero]
      have hψ0 : ψ_AI 0 = e3Vec := by simp [ψ_AI]
      simp [hψ0, τ, Ω, crossProduct]
    · have hrhs : attIntegralRhs ((1 / 2 : ℝ) • 1) (6 / 5) (ψ_AI 0)
          (attTrackPsi (6 / 5) 2 benchmarkMorseWeights (attTrackingErr 1 (R 0))
            (angVelTrackingErr 1 (R 0) 0 (Ω 0))) = -e3Vec := by
        rw [attIntegralRhs_def, hQ0, hω0, attTrackPsi_one_zero]
        have hψ0 : ψ_AI 0 = e3Vec := by simp [ψ_AI]
        have he3_dot : dotProduct e3Vec e3Vec = 1 := by
          simp [e3Vec_def, dotProduct, Fin.sum_univ_three]
        rw [hψ0, he3_dot, Real.one_rpow, one_smul, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec]
        ext i; fin_cases i <;> simp [e3Vec_def]; ring
      rw [hrhs]
      exact (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).smul_const e3Vec)
        |>.congr_deriv (by simp)
  let V_A := fun t => attAdrcLyapunov (6 / 5) 3 (3 / 2) 3 (1 / 10) 2 benchmarkMorseWeights
    P.inertia (lyapunovSol2 5 6 ((10000 : ℝ) • 1))
    (attTrackingErr 1 (R t)) (angVelTrackingErr 1 (R t) 0 (Ω t)) (ψ_AI t)
    (attEsoErr (R t) (R t)) (angVelEsoErr (R t) (R t) (Ω t) (Ω t))
    (torqueDistEsoErr 0 0)
  have hVA_eq : ∀ t, V_A t =
      (1 / 2) * dotProduct (attTrackPsi (6 / 5) 2 benchmarkMorseWeights (R t) (Ω t))
          (P.inertia *ᵥ attTrackPsi (6 / 5) 2 benchmarkMorseWeights (R t) (Ω t)) +
        3 * morseFunction benchmarkMorseWeights (R t) +
        (1 / 20) * (1 - t) ^ 2 := fun t => by
    have hE : attEsoErr (R t) (R t) = 1 := by
      rw [attEsoErr_def]; exact (Matrix.mem_orthogonalGroup_iff' _ _).1 (rotZCtrl_mem_SO3 _).1
    have heΩ : angVelEsoErr (R t) (R t) (Ω t) (Ω t) = 0 := by simp [angVelEsoErr_def, hE]
    have hQ : attTrackingErr 1 (R t) = R t := by
      rw [attTrackingErr_def, Matrix.transpose_one, Matrix.one_mul]
    have hω : angVelTrackingErr 1 (R t) 0 (Ω t) = Ω t := by simp [angVelTrackingErr_def, hQ]
    have he3_dot : dotProduct e3Vec e3Vec = 1 := by
      simp [e3Vec_def, dotProduct, Fin.sum_univ_three]
    have hdot_ai : dotProduct (ψ_AI t) (ψ_AI t) = (1 - t) ^ 2 := by
      dsimp [ψ_AI]; rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, he3_dot]; ring
    dsimp [V_A]; rw [attAdrcLyapunov_def, hE, heΩ, hQ, hω, torqueDistEsoErr_def, sub_self,
      attEsoLyapunov_origin, hdot_ai]; dsimp only; ring
  have hK_eq : benchmarkMorseWeights = ![4, 3, 2] := rfl
  have hW1_deriv : HasDerivAt (fun t =>
      (1 / 2) * dotProduct (attTrackPsi (6 / 5) 2 benchmarkMorseWeights (R t) (Ω t))
        (P.inertia *ᵥ attTrackPsi (6 / 5) 2 benchmarkMorseWeights (R t) (Ω t))) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hW10 : (1 / 2) * dotProduct (attTrackPsi (6 / 5) 2 benchmarkMorseWeights (R 0) (Ω 0))
        (P.inertia *ᵥ attTrackPsi (6 / 5) 2 benchmarkMorseWeights (R 0) (Ω 0)) = 0 := by
      have hR0 : R 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [R, rotZCtrl]
      have hO0 : Ω 0 = 0 := by simp [Ω]
      rw [hR0, hO0, attTrackPsi_one_zero]; simp
    have hsq_bound : ∀ t : ℝ, |t| ≤ 1 →
        |(1 / 2) * dotProduct (attTrackPsi (6 / 5) 2 benchmarkMorseWeights (R t) (Ω t))
            (P.inertia *ᵥ attTrackPsi (6 / 5) 2 benchmarkMorseWeights (R t) (Ω t))| ≤
          0.1377 * (2 * α + 2 * (7 * α + (7 * α) ^ (2 / 3 : ℝ))) ^ 2 * t ^ 2 := fun t ht1 => by
      let ψ := attTrackPsi (6 / 5) 2 benchmarkMorseWeights (R t) (Ω t)
      have hψ_nn : 0 ≤ (1 / 2) * dotProduct ψ (P.inertia *ᵥ ψ) := by
        by_cases h0 : ψ = 0
        · simp [h0]
        · exact mul_nonneg (by positivity) (dotProduct_pos_of_posDef hg.inertia_posDef h0).le
      rw [abs_of_nonneg hψ_nn]
      have hs_eq : morseGradVec benchmarkMorseWeights (R t) =
          (7 * Real.sin (-α * t ^ 2)) • e3Vec := by
        ext i; fin_cases i
        · simp [morseGradVec_zero, R, rotZCtrl, e3Vec_def]
        · simp [morseGradVec_one, R, rotZCtrl, e3Vec_def]
        · simp [morseGradVec_two, hK_eq, R, rotZCtrl, e3Vec_def]; ring
      have hsin_le : |7 * Real.sin (-α * t ^ 2)| ≤ 7 * α * t ^ 2 := by
        have h1 := Real.abs_sin_le_abs (x := -α * t ^ 2)
        have hα_nn : 0 ≤ α := by dsimp [α]; norm_num
        rw [abs_mul, abs_neg, abs_of_nonneg hα_nn, abs_sq] at h1
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7)]
        linarith
      have hsin_le_t : |7 * Real.sin (-α * t ^ 2)| ≤ 7 * α * |t| := by
        have h1 : t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
        have hα_nn : 0 ≤ α := by dsimp [α]; norm_num
        have h2 : |t| * |t| ≤ |t| := by nlinarith [ht1, abs_nonneg t]
        have h3 : 7 * α * t ^ 2 ≤ 7 * α * |t| := by
          rw [h1]
          exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) hα_nn)
        exact hsin_le.trans h3
      have hrpow_le : (7 * |Real.sin (-α * t ^ 2)|) ^ (2 / 3 : ℝ) ≤
          (7 * α) ^ (2 / 3 : ℝ) * |t| := by
        have hα_nn : 0 ≤ α := by dsimp [α]; norm_num
        have hb : 7 * |Real.sin (-α * t ^ 2)| ≤ 7 * α * t ^ 2 := by
          simpa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7)] using hsin_le
        have h23 := Real.rpow_le_rpow (by positivity) hb (by positivity : (0 : ℝ) ≤ 2 / 3)
        rw [Real.mul_rpow (by positivity) (sq_nonneg t),
          show (t ^ 2) ^ (2 / 3 : ℝ) = |t| ^ (4 / 3 : ℝ) by
            rw [← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]
            norm_num] at h23
        have hpow_le : |t| ^ (4 / 3 : ℝ) ≤ |t| := by
          by_cases ht0 : t = 0; · simp [ht0]
          have h1 := Real.rpow_le_rpow_of_exponent_ge (abs_pos.2 ht0) (by exact ht1)
            (by norm_num : (1 : ℝ) ≤ 4 / 3)
          simpa using h1
        exact h23.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      have he3_dot : dotProduct e3Vec e3Vec = 1 := by
        simp [e3Vec_def, dotProduct, Fin.sum_univ_three]
      have hψ_e3 : ∃ c : ℝ, ψ = c • e3Vec ∧
          |c| ≤ (2 * α + 2 * (7 * α + (7 * α) ^ (2 / 3 : ℝ))) * |t| := by
        have hdot_s : dotProduct (morseGradVec benchmarkMorseWeights (R t))
            (morseGradVec benchmarkMorseWeights (R t)) = (7 * Real.sin (-α * t ^ 2)) ^ 2 := by
          rw [hs_eq, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, he3_dot]; ring
        let k := 7 * Real.sin (-α * t ^ 2)
        refine ⟨-2 * α * t + 2 * (k + ((k ^ 2) ^ (-1 / 6 : ℝ)) * k), ?_, ?_⟩
        · dsimp [ψ]; rw [attTrackPsi_def, hdot_s, hs_eq,
            show (1 - (6 / 5 : ℝ)) / (6 / 5) = -1 / 6 by norm_num]
          ext i; simp [Ω, k]; ring
        · have hk2 : |(k ^ 2) ^ (-1 / 6 : ℝ) * k| ≤
              (7 * |Real.sin (-α * t ^ 2)|) ^ (2 / 3 : ℝ) := by
            by_cases hk0 : k = 0
            · rw [hk0]; simp only [mul_zero, abs_zero]; positivity
            have hk_pos : 0 < |k| := abs_pos.2 hk0
            have h1 : (k ^ 2) ^ (-1 / 6 : ℝ) = |k| ^ (-1 / 3 : ℝ) := by
              rw [← sq_abs k, ← Real.rpow_natCast |k| 2, ← Real.rpow_mul (abs_nonneg k)]; norm_num
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg k) _), h1,
              ← Real.rpow_add_one hk_pos.ne', show (-1 / 3 : ℝ) + 1 = 2 / 3 by norm_num]
            simp [k, abs_mul]
          have hα_nn : 0 ≤ α := by dsimp [α]; norm_num
          have htri1 : |-2 * α * t| = 2 * α * |t| := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg two_pos.le, abs_of_nonneg hα_nn]
          have htri := (abs_add_le (-2 * α * t) (2 * (k + (k ^ 2) ^ (-1 / 6 : ℝ) * k))).trans_eq
            (by rw [htri1])
          have htri2 : |2 * (k + (k ^ 2) ^ (-1 / 6 : ℝ) * k)| ≤
              2 * (|k| + (7 * |Real.sin (-α * t ^ 2)|) ^ (2 / 3 : ℝ)) := by
            rw [abs_mul, abs_of_nonneg two_pos.le]
            exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (le_refl _) hk2))
              two_pos.le
          have hk_le : |k| ≤ 7 * α * |t| := by simpa [k] using hsin_le_t
          calc |-2 * α * t + 2 * (k + (k ^ 2) ^ (-1 / 6 : ℝ) * k)|
              ≤ 2 * α * |t| + |2 * (k + (k ^ 2) ^ (-1 / 6 : ℝ) * k)| := htri
            _ ≤ 2 * α * |t| + 2 * (|k| + (7 * |Real.sin (-α * t ^ 2)|) ^ (2 / 3 : ℝ)) :=
              add_le_add (le_refl _) htri2
            _ ≤ 2 * α * |t| + 2 * (7 * α * |t| + (7 * α) ^ (2 / 3 : ℝ) * |t|) :=
              add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
                (add_le_add hk_le hrpow_le) two_pos.le)
            _ = (2 * α + 2 * (7 * α + (7 * α) ^ (2 / 3 : ℝ))) * |t| := by ring
      obtain ⟨c, hψ_c, hc_le⟩ := hψ_e3
      have hJ_c : (1 / 2) * dotProduct (c • e3Vec) (P.inertia *ᵥ (c • e3Vec)) =
          (1 / 2) * 0.1377 * c ^ 2 := by
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hJe3 : dotProduct e3Vec (P.inertia *ᵥ e3Vec) = 0.1377 := by
          simp [hJ_eq, e3Vec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [hJe3]; ring
      rw [hψ_c, hJ_c]
      have hc_sq : c ^ 2 ≤ ((2 * α + 2 * (7 * α + (7 * α) ^ (2 / 3 : ℝ))) * |t|) ^ 2 := by
        rw [← sq_abs c]
        exact pow_le_pow_left₀ (abs_nonneg c) hc_le 2
      rw [mul_pow, sq_abs] at hc_sq
      nlinarith
    let C := 0.1377 * (2 * α + 2 * (7 * α + (7 * α) ^ (2 / 3 : ℝ))) ^ 2
    have hm : Tendsto (fun t : ℝ => C * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => C * |t|) := by fun_prop
      simpa using (hc.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
    refine squeeze_zero_norm' ?_ hm
    filter_upwards [inter_mem (nhdsWithin_le_nhds
      (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)))
      self_mem_nhdsWithin] with t ⟨ht1, ht0⟩
    rw [slope_def_field, hW10, sub_zero, sub_zero, Real.norm_eq_abs, abs_div,
      div_le_iff₀ (abs_pos.2 ht0)]
    have hb := hsq_bound t (abs_le.2 ht1)
    rw [show t ^ 2 = |t| * |t| by rw [← sq_abs, sq]] at hb
    exact hb.trans_eq (by dsimp [C]; ring)
  have hW2_deriv : HasDerivAt (fun t => 3 * morseFunction benchmarkMorseWeights (R t)) 0 0 := by
    have hm := (hasDerivAt_morseFunction benchmarkMorseWeights (hR_deriv 0)).const_mul 3
    simpa [Ω] using hm
  have hW3_deriv : HasDerivAt (fun t : ℝ => (1 / 20 : ℝ) * (1 - t) ^ 2) (-1 / 10) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).congr_deriv (by ring)
    exact ((((hasDerivAt_pow 2 (1 - (0 : ℝ))).comp (0 : ℝ) h1).const_mul (1 / 20 : ℝ)).congr_deriv
      (by ring))
  have hVA_deriv : HasDerivAt V_A (-1 / 10) 0 :=
    (((hW1_deriv.add hW2_deriv).add hW3_deriv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp only [Pi.add_apply, hVA_eq t])).congr_deriv
      (by ring)
  have hVA0 : V_A 0 = 1 / 20 := by
    rw [hVA_eq 0]
    have hR0 : R 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [R, rotZCtrl]
    have hO0 : Ω 0 = 0 := by simp [Ω]
    rw [hR0, hO0, attTrackPsi_one_zero, morseFunction_one]; norm_num
  have hrpow_gt : (3 / 40 : ℝ) < ((1 / 20 : ℝ)) ^ (1 / (6 / 5 : ℝ)) := by
    have h6 : (3 / 2 : ℝ) ^ (6 : ℝ) < 20 := by norm_num
    have h16 := Real.rpow_lt_rpow (by positivity) h6 (by positivity : (0 : ℝ) < 1 / 6)
    rw [← Real.rpow_mul (by norm_num), show (6 : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one] at h16
    have hid : ((1 / 20 : ℝ)) ^ (1 / (6 / 5 : ℝ)) = (1 / 20 : ℝ) * (20 : ℝ) ^ (1 / 6 : ℝ) := by
      rw [show (1 / (6 / 5 : ℝ)) = 1 - 1 / 6 by norm_num, show (1 / 20 : ℝ) = 20⁻¹ by norm_num,
        Real.inv_rpow (by norm_num), Real.rpow_sub (by norm_num : (0 : ℝ) < 20), Real.rpow_one,
        div_eq_mul_inv, mul_inv, inv_inv]
    rw [hid]; linarith
  have hLA_diag : ∃ d : Fin 3 → ℝ, (∀ i, 0 < d i) ∧
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = Matrix.diagonal d :=
    ⟨fun _ => 1 / 2, fun _ => by norm_num, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have hRd_kin : ∀ t, (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      HasDerivAt (fun _ : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℝ))
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) * TauCeti.crossProductMatrix ℝ (0 : Fin 3 → ℝ)) t :=
    fun t => ⟨Submonoid.one_mem _, by
      rw [map_zero, Matrix.mul_zero]
      exact hasDerivAt_matrix_iff.2 fun _ _ => hasDerivAt_const t _⟩
  have hE0 : attEsoErr (R 0) (R 0) = 1 := by
    rw [attEsoErr_def]; exact (Matrix.mem_orthogonalGroup_iff' _ _).1 (rotZCtrl_mem_SO3 _).1
  refine ⟨6 / 5, 5, 6, 3, 3 / 2, 3, 3, 1 / 10, 2, -1 / 10, benchmarkMorseWeights,
    (10000 : ℝ) • 1, (1 / 2 : ℝ) • 1, hg, fun _ => 1, R, fun _ => 0, fun _ => 0, fun _ => 0,
    fun _ => 0, Ω, fun _ => P.mass * P.gravity, τ, fun _ => 0, fun _ => 0, R, Ω, fun _ => 0,
    ψ_AI, hLA_diag, hmotion, fun _ => rfl, hRd_kin, fun _ => rfl, hasDerivAt_const 0 0,
    heso_all, hctrl0, hQ0, hE0, hVA_deriv, ?_, ?_⟩
  · have hΓ1_le : attAdrcGamma1 3 (3 / 2) 3 2 hg.esoGains.posDef_P.isHermitian
        hg.esoGains.posDef_Q.isHermitian hg.inertia_posDef.isHermitian
        hg.posDef_LA.isHermitian ≤ 1 := by
      rw [attAdrcGamma1_def]
      calc min _ (min _ (2 * hg.posDef_LA.isHermitian.minEigenvalue))
          ≤ 2 * hg.posDef_LA.isHermitian.minEigenvalue :=
            (min_le_right _ _).trans (min_le_right _ _)
        _ = 1 := by rw [hL_min]; norm_num
    have hΓ2_le : attAdrcGamma2 (6 / 5) (3 / 2) 3 3 (1 / 10) 2 hg.esoGains.posDef_P.isHermitian
        hg.esoGains.posDef_Q.isHermitian hg.inertia_posDef.isHermitian
        hg.posDef_LA.isHermitian ≤
        (2 : ℝ) ^ (5 / 6 : ℝ) * (1 / 10 : ℝ) ^ (1 / 6 : ℝ) * (1 / 2 : ℝ) := by
      rw [attAdrcGamma2_def, hL_min, show (1 / (6 / 5 : ℝ)) = 5 / 6 by norm_num,
        show ((6 / 5 : ℝ) - 1) / (6 / 5 : ℝ) = 1 / 6 by norm_num]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hprod_eq : ((2 : ℝ) ^ (5 / 6 : ℝ) * (1 / 10 : ℝ) ^ (1 / 6 : ℝ) * (1 / 2 : ℝ)) *
        ((1 / 20 : ℝ) ^ (1 / (6 / 5 : ℝ))) = 1 / 20 := by
      rw [show (1 / (6 / 5 : ℝ)) = 5 / 6 by norm_num,
        show (1 / 20 : ℝ) = (1 / 2 : ℝ) * (1 / 10 : ℝ) by norm_num,
        Real.mul_rpow (by norm_num) (by norm_num)]
      calc ((2 : ℝ) ^ (5 / 6 : ℝ) * (1 / 10 : ℝ) ^ (1 / 6 : ℝ) * (1 / 2 : ℝ)) *
            ((1 / 2 : ℝ) ^ (5 / 6 : ℝ) * (1 / 10 : ℝ) ^ (5 / 6 : ℝ))
          = ((2 : ℝ) ^ (5 / 6 : ℝ) * (1 / 2 : ℝ) ^ (5 / 6 : ℝ)) *
              ((1 / 10 : ℝ) ^ (1 / 6 : ℝ) * (1 / 10 : ℝ) ^ (5 / 6 : ℝ)) * (1 / 2 : ℝ) := by ring
        _ = (2 * (1 / 2 : ℝ)) ^ (5 / 6 : ℝ) * (1 / 10 : ℝ) ^ (1 / 6 + 5 / 6 : ℝ) *
              (1 / 2 : ℝ) := by
            rw [← Real.mul_rpow (by norm_num) (by norm_num), ← Real.rpow_add (by norm_num)]
        _ = (1 / 2 : ℝ) * (1 / 10 : ℝ) := by norm_num
    have hterm2_le := (mul_le_mul_of_nonneg_right hΓ2_le
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20) _)).trans_eq hprod_eq
    dsimp only [V_A] at hVA0 hVA_deriv ⊢; rw [hVA0]; linarith
  · have hterm2 : (3 / 40 : ℝ) < attAdrcPaperGamma2 (6 / 5) (3 / 2) 3 3 2
        hg.esoGains.posDef_P.isHermitian hg.esoGains.posDef_Q.isHermitian
        hg.inertia_posDef.isHermitian hg.posDef_LA.isHermitian *
        ((1 / 20 : ℝ) ^ (1 / (6 / 5 : ℝ))) := by
      have h1 := mul_lt_mul' hΓ2p_gt.le hrpow_gt (by positivity) (by positivity)
      linarith
    dsimp only [V_A] at hVA0 hVA_deriv ⊢; rw [hVA0]; linarith

/-- **Joint Section VII-B LGVI non-vacuity witness (`benchmark_attitude_adrc_nonvacuous`)**:
verifies on `benchmarkRotorcraftParams` (`m = 4.34`, `J = diag(0.0820, 0.0845, 0.1377)`,
`g = 9.81`) that the Section VII-B LGVI gains satisfy `IsAttitudeAdrcGains` jointly with a
non-degenerate initial error state `(Q₀, ω₀, ψ_AI0, E_R0, e_Ω0, e_τ0)` giving strictly positive
`attEsoLyapunov`, `attAdrcLyapunov`, `attAdrcGamma1`, and `attAdrcGamma2`. -/
theorem benchmark_attitude_adrc_nonvacuous :
    ∃ (p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A : ℝ) (K : Fin 3 → ℝ)
      (Q_a : Matrix (Fin 2) (Fin 2) ℝ) (L_A : Matrix (Fin 3) (Fin 3) ℝ)
      (hg : IsAttitudeAdrcGains benchmarkRotorcraftParams
        p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A K Q_a L_A)
      (Q₀ E_R₀ : Matrix (Fin 3) (Fin 3) ℝ) (ω₀ ψ_AI0 e_Ω0 e_τ0 : Fin 3 → ℝ),
      IsPhysicalRotorcraft benchmarkRotorcraftParams ∧
      Q₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      E_R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      Q₀ ≠ 1 ∧ ω₀ ≠ 0 ∧ ψ_AI0 ≠ 0 ∧ E_R₀ ≠ 1 ∧ e_Ω0 ≠ 0 ∧ e_τ0 ≠ 0 ∧
      0 < attEsoLyapunov p k_a3 κ_a K benchmarkRotorcraftParams.inertia
        (lyapunovSol2 k_a1 k_a2 Q_a) E_R₀ e_Ω0 e_τ0 ∧
      0 < attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K benchmarkRotorcraftParams.inertia
        (lyapunovSol2 k_a1 k_a2 Q_a) Q₀ ω₀ ψ_AI0 E_R₀ e_Ω0 e_τ0 ∧
      0 < attAdrcGamma1 k_a3 κ_a k_AD κ_A hg.esoGains.posDef_P.isHermitian
        hg.esoGains.posDef_Q.isHermitian hg.inertia_posDef.isHermitian hg.posDef_LA.isHermitian ∧
      0 < attAdrcGamma2 p κ_a k_AD k_AP k_AI κ_A hg.esoGains.posDef_P.isHermitian
        hg.esoGains.posDef_Q.isHermitian hg.inertia_posDef.isHermitian
        hg.posDef_LA.isHermitian := by
  obtain ⟨hg, _⟩ := benchmark_att_adrc_gains_valid
  let Q₀ := rotZCtrl 1
  have hQ₀_SO : Q₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := rotZCtrl_mem_SO3 1
  have hQ₀_ne : Q₀ ≠ 1 := by
    intro h; have h00 := congrFun (congrFun h 0) 0
    simp only [Q₀, rotZCtrl, Matrix.of_apply, Matrix.cons_val_zero, Matrix.one_apply_eq] at h00
    have hcos1 : Real.cos (1 : ℝ) < 1 := by
      have hlt : Real.cos (1 : ℝ) < Real.cos 0 :=
        Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le)
          ⟨zero_le_one, by linarith [Real.two_le_pi]⟩ zero_lt_one
      simpa using hlt
    linarith
  have hv_ne : e3Vec ≠ 0 := by intro h; have := congrFun h 2; simp [e3Vec_def] at this
  have hVa_pos : 0 < attEsoLyapunov (6 / 5) 3 (3 / 2) benchmarkMorseWeights
      benchmarkRotorcraftParams.inertia (lyapunovSol2 5 6 ((10000 : ℝ) • 1))
      Q₀ e3Vec e3Vec := by
    by_contra! hle
    have heq := le_antisymm hle (attEsoLyapunov_nonneg (by norm_num) (by norm_num)
      isMorseWeightVec_benchmark _ hg.esoGains.posDef_P hQ₀_SO e3Vec e3Vec)
    exact hQ₀_ne ((attEsoLyapunov_eq_zero_iff (by norm_num) (by norm_num)
      isMorseWeightVec_benchmark hg.inertia_posDef hg.esoGains.posDef_P hQ₀_SO).1 heq).1
  have hVA_pos : 0 < attAdrcLyapunov (6 / 5) 3 (3 / 2) 3 (1 / 10) 2 benchmarkMorseWeights
      benchmarkRotorcraftParams.inertia (lyapunovSol2 5 6 ((10000 : ℝ) • 1))
      Q₀ e3Vec e3Vec Q₀ e3Vec e3Vec := by
    by_contra! hle
    have heq := le_antisymm hle (attAdrcLyapunov_nonneg (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) isMorseWeightVec_benchmark hg.inertia_posDef
      hg.esoGains.posDef_P hQ₀_SO hQ₀_SO e3Vec e3Vec e3Vec e3Vec)
    exact hQ₀_ne ((attAdrcLyapunov_eq_zero_iff (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) isMorseWeightVec_benchmark hg.inertia_posDef
      hg.esoGains.posDef_P hQ₀_SO hQ₀_SO).1 heq).1
  exact ⟨6 / 5, 5, 6, 3, 3 / 2, 3, 3, 1 / 10, 2, benchmarkMorseWeights, (10000 : ℝ) • 1,
    (1 / 2 : ℝ) • 1, hg, Q₀, Q₀, e3Vec, e3Vec, e3Vec, e3Vec, isPhysicalRotorcraft_benchmark,
    hQ₀_SO, hQ₀_SO, hQ₀_ne, hv_ne, hv_ne, hQ₀_ne, hv_ne, hv_ne, hVa_pos, hVA_pos,
    attAdrcGamma1_pos hg, attAdrcGamma2_pos hg⟩

end AttitudeAdrcCounterexamplesAndWitness

end Papers.arxiv_2306_08090
