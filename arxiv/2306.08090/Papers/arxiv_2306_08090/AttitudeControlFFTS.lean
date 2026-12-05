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

public import Papers.arxiv_2306_08090.AttitudeControlStability

/-!
# Rotational ADRC Equilibrium Instability and Theorem 5 FFTS / AG-FFTS (Section VI-B)

Under standard Lean axioms, this module completes Theorem 5 of Wang, Hamrah, Sanyal, and Glauser
(`arXiv:2306.08090v1`):

* `Papers.arxiv_2306_08090.non_identity_attAdrc_equilibria_unstable`:
  Lyapunov instability of all 15 non-identity equilibria in `attAdrcEquilibriumSet`.
* `Papers.arxiv_2306_08090.attitude_adrc_ffts_of_rayleigh_sublevel`,
  `Papers.arxiv_2306_08090.attitude_adrc_ffts_local`,
  `Papers.arxiv_2306_08090.attitude_adrc_ag_ffts`,
  `Papers.arxiv_2306_08090.attitude_adrc_closed_loop_ffts`:
  local FFTS with exact repaired rates `attAdrcGamma1`/`attAdrcGamma2`, almost-global FFTS on
  every sublevel $\{V_A(t_0) \le \min(1, k_{AP}) c\}$ with $c < 2(K_2 + K_3)$, and closed-loop
  plant-observer-controller formulation.
-/

public section

open Set Filter Topology Real Matrix

namespace Papers.arxiv_2306_08090

/-! ### 3. Instability of Non-Identity Equilibria and Theorem 5 (FFTS / AG-FFTS) -/

section AttitudeAdrcStability

private noncomputable def rotXCtrl (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ]

private noncomputable def rotZCtrl (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

private theorem rotXCtrl_mem_SO3 (θ : ℝ) :
    rotXCtrl θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hsc := Real.cos_sq_add_sin_sq θ
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, by rw [Matrix.det_fin_three]; simp [rotXCtrl]; nlinarith [hsc]⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotXCtrl, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hsc]

private theorem rotZCtrl_mem_SO3 (θ : ℝ) :
    rotZCtrl θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hsc := Real.cos_sq_add_sin_sq θ
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, by rw [Matrix.det_fin_three]; simp [rotZCtrl]; nlinarith [hsc]⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotZCtrl, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hsc]

private theorem exists_nearby_sliding_critical_drop
    {p κ : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2)
    {K : Fin 3 → ℝ} (hK : IsMorseWeightVec K) {R_c : Matrix (Fin 3) (Fin 3) ℝ}
    (hRc : R_c ∈ morseCriticalSet) (hne : R_c ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R₀ : Matrix (Fin 3) (Fin 3) ℝ) (v₀ : Fin 3 → ℝ),
      R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      (∀ i j, |R₀ i j - R_c i j| < ε) ∧ euclidNorm v₀ < ε ∧
      attEsoPsi p κ K R₀ v₀ = 0 ∧ morseFunction K R₀ < morseFunction K R_c := by
  have hRc_SO := morseCriticalSet_subset_SO3 hRc
  have hs_Rc := (morseGradVec_eq_zero_iff_mem_morseCriticalSet
    (hK.pos 2) hK.2.1 hK.2.2 hRc_SO).2 hRc
  have hcx : Continuous rotXCtrl := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> dsimp [rotXCtrl] <;> fun_prop
  have hcz : Continuous rotZCtrl := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> dsimp [rotZCtrl] <;> fun_prop
  have hex_curve : ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      γ 0 = R_c ∧ Continuous γ ∧ (∀ θ, γ θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ θ, Real.cos θ < 1 → morseFunction K (γ θ) < morseFunction K R_c) := by
    rcases (mem_morseCriticalSet_iff.1 hRc).resolve_left hne with rfl | rfl | rfl
    · refine ⟨fun θ => Matrix.diagonal ![1, -1, -1] * rotXCtrl θ,
        by ext i j; fin_cases i <;> fin_cases j <;> simp [rotXCtrl],
        continuous_const.mul hcx, fun θ => Submonoid.mul_mem _ hRc_SO (rotXCtrl_mem_SO3 θ),
        fun θ _ => ?_⟩
      rw [morseFunction_eq, morseFunction_eq]; simp [rotXCtrl, Matrix.mul_apply, Fin.sum_univ_three]
      have := hK.pos 1; have := hK.pos 2; nlinarith
    · refine ⟨fun θ => Matrix.diagonal ![-1, 1, -1] * rotZCtrl θ,
        by ext i j; fin_cases i <;> fin_cases j <;> simp [rotZCtrl],
        continuous_const.mul hcz, fun θ => Submonoid.mul_mem _ hRc_SO (rotZCtrl_mem_SO3 θ),
        fun θ _ => ?_⟩
      rw [morseFunction_eq, morseFunction_eq]; simp [rotZCtrl, Matrix.mul_apply, Fin.sum_univ_three]
      have := hK.2.2; nlinarith
    · refine ⟨fun θ => Matrix.diagonal ![-1, -1, 1] * rotXCtrl θ,
        by ext i j; fin_cases i <;> fin_cases j <;> simp [rotXCtrl],
        continuous_const.mul hcx, fun θ => Submonoid.mul_mem _ hRc_SO (rotXCtrl_mem_SO3 θ),
        fun θ _ => ?_⟩
      rw [morseFunction_eq, morseFunction_eq]; simp [rotXCtrl, Matrix.mul_apply, Fin.sum_univ_three]
      have := hK.2.1; nlinarith
  obtain ⟨γ, hγ0, hγ_cont, hγ_SO, hγ_lt⟩ := hex_curve
  let v_slide : ℝ → Fin 3 → ℝ := fun θ => -attEsoPsi p κ K (γ θ) 0
  have hv0 : v_slide 0 = 0 := by
    dsimp [v_slide]; rw [hγ0, attEsoPsi_of_morseGradVec_eq_zero p κ hs_Rc, neg_zero]
  have hv_cont : Continuous (fun θ => euclidNorm (v_slide θ)) := by
    have hc_norm : Continuous (euclidNorm (ι := Fin 3)) := by
      rw [funext euclidNorm_eq_sqrt_dotProduct]; simp only [dotProduct]; fun_prop
    exact hc_norm.comp (((continuous_attEsoPsi hp₀ hp₂ κ K).comp
      (hγ_cont.prodMk continuous_const)).neg)
  have hev1 : ∀ᶠ θ in 𝓝 0, ∀ i j : Fin 3, |γ θ i j - R_c i j| < ε := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    have hc : Continuous (fun θ => |γ θ i j - R_c i j|) := by fun_prop
    exact (hc.continuousAt (x := 0)).eventually
      (gt_mem_nhds (show |γ 0 i j - R_c i j| < ε by rw [hγ0, sub_self, abs_zero]; exact hε))
  have hev2 : ∀ᶠ θ in 𝓝 0, euclidNorm (v_slide θ) < ε :=
    (hv_cont.continuousAt (x := 0)).eventually
      (gt_mem_nhds (show euclidNorm (v_slide 0) < ε by rw [hv0, euclidNorm_zero]; exact hε))
  obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.1 (hev1.and hev2)
  let δ := min (r / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hr) zero_lt_one
  have hcos_lt : Real.cos δ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le)
      ⟨hδ_pos.le, (min_le_right _ _).trans (by linarith [Real.two_le_pi])⟩ hδ_pos
  obtain ⟨hclose, hv_lt⟩ := hr_ball (show dist δ 0 < r by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr))
  exact ⟨γ δ, v_slide δ, hγ_SO δ, hclose, hv_lt, by ext i; simp [v_slide, attEsoPsi_apply],
    hγ_lt δ hcos_lt⟩

/-- **Lyapunov instability of all 15 non-identity equilibria in `attAdrcEquilibriumSet`**: for
every $(Q_c, 0, 0, E_{Rc}, 0, 0) \in \mathrm{attAdrcEquilibriumSet}$ with $(Q_c, E_{Rc}) \ne
(I, I)$ and every $\varepsilon > 0$, there exists an initial error state $(Q_0, \omega_0, 0,
E_{R0}, e_{\Omega 0}, 0)$ within $\varepsilon$ of $(Q_c, 0, 0, E_{Rc}, 0, 0)$ such that every
closed-loop trajectory starting there leaves the $1$-box around $(Q_c, E_{Rc})$ in finite
time. -/
theorem non_identity_attAdrc_equilibria_unstable {P : RotorcraftParams}
    {p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} {L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAttitudeAdrcGains P p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A K Q_a L_A)
    {Q_c E_Rc : Matrix (Fin 3) (Fin 3) ℝ} (hQc : Q_c ∈ morseCriticalSet)
    (hERc : E_Rc ∈ morseCriticalSet) (hne : ¬(Q_c = 1 ∧ E_Rc = 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q₀ E_R0 : Matrix (Fin 3) (Fin 3) ℝ) (ω₀ e_Ω0 : Fin 3 → ℝ),
      Q₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      E_R0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      (∀ i j, |Q₀ i j - Q_c i j| < ε) ∧ euclidNorm ω₀ < ε ∧
      (∀ i j, |E_R0 i j - E_Rc i j| < ε) ∧ euclidNorm e_Ω0 < ε ∧
      attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia (lyapunovSol2 k_a1 k_a2 Q_a)
          Q₀ ω₀ 0 E_R0 e_Ω0 0 <
        morseFunction K E_Rc + k_AP * morseFunction K Q_c ∧
      ∀ (t₀ : ℝ) (Q E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
        (ω ψ_AI e_Ω e_τ ω' e_Ω' : ℝ → Fin 3 → ℝ),
        ContinuousOn Q (Ici t₀) → ContinuousOn ω (Ici t₀) → ContinuousOn ψ_AI (Ici t₀) →
        ContinuousOn E_R (Ici t₀) → ContinuousOn e_Ω (Ici t₀) → ContinuousOn e_τ (Ici t₀) →
        Q t₀ = Q₀ → ω t₀ = ω₀ → ψ_AI t₀ = 0 → E_R t₀ = E_R0 → e_Ω t₀ = e_Ω0 → e_τ t₀ = 0 →
        (∀ t ≥ t₀, HasAttitudeEsoErrorOdeAt P.inertia p k_a1 k_a2 k_a3 κ_a K
          E_R e_Ω e_τ (e_Ω' t) 0 (Ici t) t) →
        (∀ t ≥ t₀, HasAttitudeAdrcErrorOdeAt P.inertia p k_AD k_AP k_AI κ_A L_A K
          Q ω ψ_AI e_τ (ω' t) (Ici t) t) →
        ∃ t ≥ t₀, ∃ i j : Fin 3, 1 < |Q t i j - Q_c i j| ∨ 1 < |E_R t i j - E_Rc i j| := by
  have heso_raw := (IsAttitudeEsoGains_def p k_a1 k_a2 k_a3 κ_a K Q_a).1 hg.esoGains
  have hp₁ := heso_raw.1; have hp₂ := heso_raw.2.1; have hK := heso_raw.2.2.1
  have hk_a3 := heso_raw.2.2.2.2.1; have hJ := hg.inertia_posDef
  let P_a := lyapunovSol2 k_a1 k_a2 Q_a
  have hP_a := hg.esoGains.posDef_P; have hQ_a := hg.esoGains.posDef_Q
  have hQ_SO := morseCriticalSet_subset_SO3 hQc
  have hE_SO := morseCriticalSet_subset_SO3 hERc
  have hinit : ∃ (Q₀ E_R0 : Matrix (Fin 3) (Fin 3) ℝ) (ω₀ e_Ω0 : Fin 3 → ℝ),
      Q₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      E_R0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      (∀ i j, |Q₀ i j - Q_c i j| < ε) ∧ euclidNorm ω₀ < ε ∧
      (∀ i j, |E_R0 i j - E_Rc i j| < ε) ∧ euclidNorm e_Ω0 < ε ∧
      attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia P_a Q₀ ω₀ 0 E_R0 e_Ω0 0 <
        morseFunction K E_Rc + k_AP * morseFunction K Q_c := by
    by_cases hQ1 : Q_c = 1
    · have hE_ne : E_Rc ≠ 1 := fun h => hne ⟨hQ1, h⟩
      obtain ⟨E_R0, e_Ω0, hE0, hclose, heΩ_lt, hpsi0, hm_lt⟩ :=
        exists_nearby_sliding_critical_drop (by linarith) hp₂ hK hERc hE_ne hε
      refine ⟨Q_c, E_R0, 0, e_Ω0, hQ_SO, hE0, fun i j => by simpa using hε,
        by simpa using hε, hclose, heΩ_lt, ?_⟩
      have hψA0 : attTrackPsi p κ_A K Q_c 0 = 0 := by
        rw [attTrackPsi_of_morseGradVec_eq_zero p κ_A
          ((morseGradVec_eq_zero_iff_mem_morseCriticalSet (hK.pos 2) hK.2.1 hK.2.2 hQ_SO).2 hQc)]
      rw [attAdrcLyapunov_def, attEsoLyapunov_def, hpsi0, hψA0, Matrix.mulVec_zero,
        diffLyapunov_zero]
      simp only [zero_dotProduct, dotProduct_zero, mul_zero, add_zero, zero_add]
      linarith
    · obtain ⟨Q₀, ω₀, hQ0, hclose, hω_lt, hpsiA0, hm_lt⟩ :=
        exists_nearby_sliding_critical_drop (κ := κ_A) (by linarith) hp₂ hK hQc hQ1 hε
      refine ⟨Q₀, E_Rc, ω₀, 0, hQ0, hE_SO, hclose, hω_lt, fun i j => by simpa using hε,
        by simpa using hε, ?_⟩
      have hψa0 : attEsoPsi p κ_a K E_Rc 0 = 0 :=
        attEsoPsi_of_morseGradVec_eq_zero p κ_a
          ((morseGradVec_eq_zero_iff_mem_morseCriticalSet (hK.pos 2) hK.2.1 hK.2.2 hE_SO).2
            hERc) 0
      have hψA0' : attTrackPsi p κ_A K Q₀ ω₀ = 0 := by
        rw [attTrackPsi_def, ← attEsoPsi_def]; exact hpsiA0
      rw [attAdrcLyapunov_def, attEsoLyapunov_def, hψa0, hψA0', Matrix.mulVec_zero,
        diffLyapunov_zero]
      simp only [zero_dotProduct, dotProduct_zero, mul_zero, add_zero, zero_add]
      linarith [mul_lt_mul_of_pos_left hm_lt hg.k_AP_pos]
  obtain ⟨Q₀, E_R0, ω₀, e_Ω0, hQ0_SO, hE0_SO, hcQ, hω_lt, hcE, heΩ_lt, hVA_lt⟩ := hinit
  refine ⟨Q₀, E_R0, ω₀, e_Ω0, hQ0_SO, hE0_SO, hcQ, hω_lt, hcE, heΩ_lt, hVA_lt, ?_⟩
  intro t₀ Q E_R ω ψ_AI e_Ω e_τ ω' e_Ω' hQc_c hω_c hψ_c hEc_c heΩ_c heτ_c
    hQt₀ hωt₀ hψt₀ hEt₀ heΩt₀ heτt₀ heso hode
  by_contra! hstay
  let V_A := fun τ => attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia P_a
    (Q τ) (ω τ) (ψ_AI τ) (E_R τ) (e_Ω τ) (e_τ τ)
  obtain ⟨hanti, v', hv'⟩ := attitude_adrc_dissipation_to_equilibrium_set hg
    hQc_c hω_c hψ_c hEc_c heΩ_c heτ_c heso hode
  have hVA0_eq : V_A t₀ =
      attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia P_a Q₀ ω₀ 0 E_R0 e_Ω0 0 := by
    simp [V_A, hQt₀, hωt₀, hψt₀, hEt₀, heΩt₀, heτt₀]
  let K_set : Set (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) :=
    ((Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set _) ×ˢ
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set _)) ∩
      {z | ∀ i j, |z.1 i j - Q_c i j| ≤ 1 ∧ |z.2 i j - E_Rc i j| ≤ 1} ∩
      {z | morseFunction K z.2 + k_AP * morseFunction K z.1 ≤ V_A t₀}
  have hcl_box : IsClosed
      {z : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ |
        ∀ i j, |z.1 i j - Q_c i j| ≤ 1 ∧ |z.2 i j - E_Rc i j| ≤ 1} := by
    rw [show {z : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ |
        ∀ i j, |z.1 i j - Q_c i j| ≤ 1 ∧ |z.2 i j - E_Rc i j| ≤ 1} =
      ⋂ i : Fin 3, ⋂ j : Fin 3, {z | |z.1 i j - Q_c i j| ≤ 1} ∩
        {z | |z.2 i j - E_Rc i j| ≤ 1} by ext z; simp]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      (isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const)
  have hK_compact : IsCompact K_set :=
    ((isCompact_specialOrthogonalGroup3.prod isCompact_specialOrthogonalGroup3).inter_right
      hcl_box).inter_right
      (isClosed_le ((continuous_morseFunction K).comp continuous_snd |>.add
        (continuous_const.mul ((continuous_morseFunction K).comp continuous_fst))) continuous_const)
  have hmem_K : ∀ t ≥ t₀, (Q t, E_R t) ∈ K_set := fun t ht => by
    have hV_le : V_A t ≤ V_A t₀ := hanti (le_rfl : t₀ ∈ Ici t₀) ht ht
    have hV0_nn := (isPosDefOn_diffLyapunov hp₁ hk_a3 hP_a).nonneg
      (z := (attEsoPsi p κ_a K (E_R t) (e_Ω t), P.inertia⁻¹ *ᵥ e_τ t)) (mem_univ _)
    dsimp at hV0_nn
    have hw1_nn : 0 ≤ (1 / 2) * dotProduct (attTrackPsi p κ_A K (Q t) (ω t))
        (P.inertia *ᵥ attTrackPsi p κ_A K (Q t) (ω t)) := by
      by_cases h0 : attTrackPsi p κ_A K (Q t) (ω t) = 0
      · simp [h0]
      · exact mul_nonneg (by positivity) (dotProduct_pos_of_posDef hJ h0).le
    have hw3_nn : 0 ≤ (1 / 2) * k_AI * dotProduct (ψ_AI t) (ψ_AI t) :=
      mul_nonneg (mul_nonneg (by positivity) hg.k_AI_pos.le)
        (Fintype.sum_nonneg fun _ => mul_self_nonneg _)
    refine ⟨⟨⟨((HasAttitudeAdrcErrorOdeAt_def ..).1 (hode t ht)).1,
      ((HasAttitudeEsoErrorOdeAt_def ..).1 (heso t ht)).1⟩, fun i j => hstay t ht i j⟩, ?_⟩
    change attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia P_a
      (Q t) (ω t) (ψ_AI t) (E_R t) (e_Ω t) (e_τ t) ≤ V_A t₀ at hV_le
    rw [attAdrcLyapunov_def, attEsoLyapunov_def] at hV_le
    dsimp only at hV_le
    dsimp only [P_a] at hV_le
    change morseFunction K (E_R t) + k_AP * morseFunction K (Q t) ≤ V_A t₀
    linarith
  let g_sq : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun z =>
    (κ_a - 1 / 2) * dotProduct (morseGradVec K z.2) (morseGradVec K z.2) +
      κ_A * k_AP * dotProduct (morseGradVec K z.1) (morseGradVec K z.1)
  have hg_cont : ContinuousOn g_sq K_set := by
    have hc : Continuous g_sq := by
      simp only [g_sq, dotProduct]; have := continuous_morseGradVec K; fun_prop
    exact hc.continuousOn
  obtain ⟨z_m, hzm_mem, hzm_min⟩ :=
    hK_compact.exists_isMinOn ⟨(Q t₀, E_R t₀), hmem_K t₀ le_rfl⟩ hg_cont
  have hκa_sub : 0 < κ_a - 1 / 2 := by linarith [heso_raw.2.2.2.2.2.1]
  have hδ_pos : 0 < g_sq z_m := by
    by_contra! hle
    have hs1_nn : 0 ≤ dotProduct (morseGradVec K z_m.2) (morseGradVec K z_m.2) :=
      Fintype.sum_nonneg fun _ => mul_self_nonneg _
    have hs2_nn : 0 ≤ dotProduct (morseGradVec K z_m.1) (morseGradVec K z_m.1) :=
      Fintype.sum_nonneg fun _ => mul_self_nonneg _
    have hs1_z : morseGradVec K z_m.2 = 0 := by
      by_contra hne'; exact (dotProduct_self_pos_iff.2 hne').ne' (by
        have := mul_pos hκa_sub (dotProduct_self_pos_iff.2 hne')
        dsimp only [g_sq] at hle
        nlinarith [mul_nonneg (mul_pos hg.κ_A_pos hg.k_AP_pos).le hs2_nn])
    have hs2_z : morseGradVec K z_m.1 = 0 := by
      by_contra hne'; exact (dotProduct_self_pos_iff.2 hne').ne' (by
        have := mul_pos (mul_pos hg.κ_A_pos hg.k_AP_pos) (dotProduct_self_pos_iff.2 hne')
        dsimp only [g_sq] at hle
        nlinarith [mul_nonneg hκa_sub.le hs1_nn])
    have hQm_C := (morseGradVec_eq_zero_iff_mem_morseCriticalSet
      (hK.pos 2) hK.2.1 hK.2.2 hzm_mem.1.1.1).1 hs2_z
    have hEm_C := (morseGradVec_eq_zero_iff_mem_morseCriticalSet
      (hK.pos 2) hK.2.1 hK.2.2 hzm_mem.1.1.2).1 hs1_z
    have hQ_eq : z_m.1 = Q_c := by
      by_contra hne'
      rcases mem_morseCriticalSet_iff.1 hQm_C with h | h | h | h <;>
        rcases mem_morseCriticalSet_iff.1 hQc with h' | h' | h' | h'
      all_goals solve
        | exact hne' (h.trans h'.symm)
        | (have h0 := (hzm_mem.1.2 0 0).1; rw [h, h'] at h0; simp at h0; norm_num at h0)
        | (have h1 := (hzm_mem.1.2 1 1).1; rw [h, h'] at h1; simp at h1; norm_num at h1)
    have hE_eq : z_m.2 = E_Rc := by
      by_contra hne'
      rcases mem_morseCriticalSet_iff.1 hEm_C with h | h | h | h <;>
        rcases mem_morseCriticalSet_iff.1 hERc with h' | h' | h' | h'
      all_goals solve
        | exact hne' (h.trans h'.symm)
        | (have h0 := (hzm_mem.1.2 0 0).2; rw [h, h'] at h0; simp at h0; norm_num at h0)
        | (have h1 := (hzm_mem.1.2 1 1).2; rw [h, h'] at h1; simp at h1; norm_num at h1)
    have hle_m := hzm_mem.2
    change morseFunction K z_m.2 + k_AP * morseFunction K z_m.1 ≤ V_A t₀ at hle_m
    rw [hQ_eq, hE_eq, hVA0_eq] at hle_m
    linarith
  let T_esc := (V_A t₀ + 1) / g_sq z_m
  have hVA0_nn : 0 ≤ V_A t₀ := attAdrcLyapunov_nonneg hp₁ hk_a3 hg.k_AP_pos.le hg.k_AI_pos.le
    hK hJ hP_a ((HasAttitudeAdrcErrorOdeAt_def ..).1 (hode t₀ le_rfl)).1
    ((HasAttitudeEsoErrorOdeAt_def ..).1 (heso t₀ le_rfl)).1 _ _ _ _
  have hT_nn : 0 ≤ T_esc := div_nonneg (by linarith) hδ_pos.le
  have hVA_cont : ContinuousOn V_A (Icc t₀ (t₀ + T_esc)) :=
    ((continuous_attAdrcLyapunov hp₁ hp₂ k_a3 κ_a k_AP k_AI κ_A K P.inertia P_a).comp_continuousOn
      (hQc_c.prodMk (hω_c.prodMk (hψ_c.prodMk (hEc_c.prodMk (heΩ_c.prodMk heτ_c)))))).mono
      Icc_subset_Ici_self
  have hsub := image_sub_le_mul_sub_of_hasDerivWithinAt_Ici_off_countable (c := -g_sq z_m)
    (by linarith) (countable_attAdrcSingularSet hJ hK heso hode) hVA_cont
    (fun s hs => (hv' s hs.1.1 hs.2).1) fun s hs => by
      have hle := (hv' s hs.1.1 hs.2).2.1
      rw [attAdrcDissRate_def] at hle; dsimp only at hle
      have hgsq : g_sq z_m ≤ g_sq (Q s, E_R s) := hzm_min (hmem_K s hs.1.1)
      have hc1 : 0 < diffGamma1 k_a3 hP_a.isHermitian hQ_a.isHermitian -
          1 / (2 * k_a3 ^ 2 * hP_a.isHermitian.minEigenvalue) -
          (1 / 2) * (isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue⁻¹ *
            hP_a.isHermitian.minEigenvalue⁻¹ := by
        have := hg.eso_coupling_constraint; rw [attEsoGamma1_def] at this
        have := min_le_left (diffGamma1 k_a3 hP_a.isHermitian hQ_a.isHermitian -
          1 / (2 * k_a3 ^ 2 * hP_a.isHermitian.minEigenvalue)) (κ_a - 1 / 2)
        linarith
      have hJmax : 0 < hJ.isHermitian.maxEigenvalue :=
        lt_of_lt_of_le hJ.minEigenvalue_pos hJ.isHermitian.minEigenvalue_le_maxEigenvalue
      have hc2 := diffGamma2_pos hp₁ hP_a hQ_a
      have hV0_nn := (isPosDefOn_diffLyapunov hp₁ hk_a3 hP_a).nonneg
        (z := (attEsoPsi p κ_a K (E_R s) (e_Ω s), P.inertia⁻¹ *ᵥ e_τ s)) (mem_univ _)
      dsimp at hV0_nn
      have hw1_nn : 0 ≤ (1 / 2) * dotProduct (attTrackPsi p κ_A K (Q s) (ω s))
          (P.inertia *ᵥ attTrackPsi p κ_A K (Q s) (ω s)) := by
        by_cases h0 : attTrackPsi p κ_A K (Q s) (ω s) = 0
        · simp [h0]
        · exact mul_nonneg (by positivity) (dotProduct_pos_of_posDef hJ h0).le
      have hw3_nn : 0 ≤ (1 / 2) * k_AI * dotProduct (ψ_AI s) (ψ_AI s) :=
        mul_nonneg (mul_nonneg (by positivity) hg.k_AI_pos.le)
          (Fintype.sum_nonneg fun _ => mul_self_nonneg _)
      have hsER_nn : 0 ≤ dotProduct (morseGradVec K (E_R s)) (morseGradVec K (E_R s)) :=
        Fintype.sum_nonneg fun _ => mul_self_nonneg _
      have hsQ_nn : 0 ≤ dotProduct (morseGradVec K (Q s)) (morseGradVec K (Q s)) :=
        Fintype.sum_nonneg fun _ => mul_self_nonneg _
      have hr0 := Real.rpow_nonneg hV0_nn (1 / p); have hr1 := Real.rpow_nonneg hw1_nn (1 / p)
      have hr3 := Real.rpow_nonneg hw3_nn (1 / p); have hrER := Real.rpow_nonneg hsER_nn (1 / p)
      have hrQ := Real.rpow_nonneg hsQ_nn (1 / p)
      have hc5 : 0 < 2 * (k_AD * hg.posDef_LA.isHermitian.minEigenvalue - 1 / 2) *
          hJ.isHermitian.maxEigenvalue⁻¹ :=
        mul_pos (by linarith [hg.damping_constraint]) (inv_pos.2 hJmax)
      have hc6 : 0 < 2 ^ (1 / p) * k_AD * hg.posDef_LA.isHermitian.minEigenvalue *
          hJ.isHermitian.maxEigenvalue ^ (-(1 / p)) :=
        mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) hg.k_AD_pos)
          hg.posDef_LA.minEigenvalue_pos) (Real.rpow_pos_of_pos hJmax _)
      have hc7 : 0 < κ_A * k_AP := mul_pos hg.κ_A_pos hg.k_AP_pos
      have hc8 : 0 < 2 * hg.posDef_LA.isHermitian.minEigenvalue :=
        mul_pos two_pos hg.posDef_LA.minEigenvalue_pos
      have hc9 : 0 < 2 ^ (1 / p) * k_AI ^ ((p - 1) / p) *
          hg.posDef_LA.isHermitian.minEigenvalue :=
        mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hg.k_AI_pos _))
          hg.posDef_LA.minEigenvalue_pos
      have hc10 : 0 < κ_a := by linarith
      have ht1 : 0 ≤ (diffGamma1 k_a3 hP_a.isHermitian hQ_a.isHermitian -
          1 / (2 * k_a3 ^ 2 * hP_a.isHermitian.minEigenvalue) -
          (1 / 2) * (isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue⁻¹ *
            hP_a.isHermitian.minEigenvalue⁻¹) *
          diffLyapunov p k_a3 P_a (attEsoPsi p κ_a K (E_R s) (e_Ω s)) (P.inertia⁻¹ *ᵥ e_τ s) :=
        mul_nonneg hc1.le hV0_nn
      have ht2 : 0 ≤ diffGamma2 p hP_a.isHermitian hQ_a.isHermitian *
          diffLyapunov p k_a3 P_a (attEsoPsi p κ_a K (E_R s) (e_Ω s)) (P.inertia⁻¹ *ᵥ e_τ s) ^
            (1 / p) := mul_nonneg hc2.le hr0
      have ht3 : 0 ≤ κ_a * (dotProduct (morseGradVec K (E_R s)) (morseGradVec K (E_R s))) ^
          (1 / p) := mul_nonneg hc10.le hrER
      have ht4 : 0 ≤ (2 * (k_AD * hg.posDef_LA.isHermitian.minEigenvalue - 1 / 2) *
          hJ.isHermitian.maxEigenvalue⁻¹) *
          ((1 / 2) * dotProduct (attTrackPsi p κ_A K (Q s) (ω s))
            (P.inertia *ᵥ attTrackPsi p κ_A K (Q s) (ω s))) := mul_nonneg hc5.le hw1_nn
      have ht5 : 0 ≤ (2 ^ (1 / p) * k_AD * hg.posDef_LA.isHermitian.minEigenvalue *
          hJ.isHermitian.maxEigenvalue ^ (-(1 / p))) *
          ((1 / 2) * dotProduct (attTrackPsi p κ_A K (Q s) (ω s))
            (P.inertia *ᵥ attTrackPsi p κ_A K (Q s) (ω s))) ^ (1 / p) := mul_nonneg hc6.le hr1
      have ht6 : 0 ≤ κ_A * k_AP *
          (dotProduct (morseGradVec K (Q s)) (morseGradVec K (Q s))) ^ (1 / p) :=
        mul_nonneg hc7.le hrQ
      have ht7 : 0 ≤ (2 * hg.posDef_LA.isHermitian.minEigenvalue) *
          ((1 / 2) * k_AI * dotProduct (ψ_AI s) (ψ_AI s)) := mul_nonneg hc8.le hw3_nn
      have ht8 : 0 ≤ (2 ^ (1 / p) * k_AI ^ ((p - 1) / p) *
          hg.posDef_LA.isHermitian.minEigenvalue) *
          ((1 / 2) * k_AI * dotProduct (ψ_AI s) (ψ_AI s)) ^ (1 / p) := mul_nonneg hc9.le hr3
      dsimp only [g_sq] at hgsq ⊢; linarith
  have hcalc : -g_sq z_m * (t₀ + T_esc - t₀) = -(V_A t₀ + 1) := by
    dsimp [T_esc]; rw [add_sub_cancel_left, neg_mul, mul_div_cancel₀ _ hδ_pos.ne']
  rw [hcalc] at hsub
  have hVA_end : 0 ≤ V_A (t₀ + T_esc) :=
    attAdrcLyapunov_nonneg hp₁ hk_a3 hg.k_AP_pos.le hg.k_AI_pos.le hK hJ hP_a
      ((HasAttitudeAdrcErrorOdeAt_def ..).1 (hode (t₀ + T_esc) (by linarith))).1
      ((HasAttitudeEsoErrorOdeAt_def ..).1 (heso (t₀ + T_esc) (by linarith))).1 _ _ _ _
  linarith

/-- Sublevel FFTS engine for closed-loop rotational ADRC whenever $s_K(R)^\top s_K(R) \ge
\mu \langle K, I - R \rangle$ on $\{R \in \mathrm{SO}(3) \mid \langle K, I - R \rangle \le c\}$. -/
theorem attitude_adrc_ffts_of_rayleigh_sublevel {P : RotorcraftParams}
    {p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A t₀ c μ : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} {L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAttitudeAdrcGains P p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A K Q_a L_A)
    (hμ : 0 < μ)
    (hray : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, morseFunction K R ≤ c →
      μ * morseFunction K R ≤ dotProduct (morseGradVec K R) (morseGradVec K R))
    {Q E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω ψ_AI e_Ω e_τ ω' e_Ω' : ℝ → Fin 3 → ℝ}
    (hQ_cont : ContinuousOn Q (Ici t₀)) (hω_cont : ContinuousOn ω (Ici t₀))
    (hψ_cont : ContinuousOn ψ_AI (Ici t₀)) (hER_cont : ContinuousOn E_R (Ici t₀))
    (heΩ_cont : ContinuousOn e_Ω (Ici t₀)) (heτ_cont : ContinuousOn e_τ (Ici t₀))
    (heso : ∀ t ≥ t₀, HasAttitudeEsoErrorOdeAt P.inertia p k_a1 k_a2 k_a3 κ_a K
      E_R e_Ω e_τ (e_Ω' t) 0 (Ici t) t)
    (hode : ∀ t ≥ t₀, HasAttitudeAdrcErrorOdeAt P.inertia p k_AD k_AP k_AI κ_A L_A K
      Q ω ψ_AI e_τ (ω' t) (Ici t) t)
    (hV₀_sub : attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia (lyapunovSol2 k_a1 k_a2 Q_a)
      (Q t₀) (ω t₀) (ψ_AI t₀) (E_R t₀) (e_Ω t₀) (e_τ t₀) ≤ min 1 k_AP * c) :
    let hP_a := hg.esoGains.posDef_P; let hQ_a := hg.esoGains.posDef_Q
    let hJ := hg.inertia_posDef; let hL_A := hg.posDef_LA
    let V_A := fun τ => attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia
      (lyapunovSol2 k_a1 k_a2 Q_a) (Q τ) (ω τ) (ψ_AI τ) (E_R τ) (e_Ω τ) (e_τ τ);
    let Γ₁ := attAdrcSublevelGamma1 μ k_a3 κ_a k_AD κ_A
      hP_a.isHermitian hQ_a.isHermitian hJ.isHermitian hL_A.isHermitian;
    let Γ₂ := attAdrcSublevelGamma2 μ p κ_a k_AD k_AP k_AI κ_A
      hP_a.isHermitian hQ_a.isHermitian hJ.isHermitian hL_A.isHermitian;
    (∀ t ≥ t₀, V_A t ≤ V_A t₀) ∧
      (∀ t ≥ t₀ + fftsSettlingTimeBound (V_A t₀) Γ₁ Γ₂ (1 / p),
        V_A t = 0 ∧ Q t = 1 ∧ ω t = 0 ∧ ψ_AI t = 0 ∧ E_R t = 1 ∧ e_Ω t = 0 ∧ e_τ t = 0) := by
  have heso_raw := (IsAttitudeEsoGains_def p k_a1 k_a2 k_a3 κ_a K Q_a).1 hg.esoGains
  have hp₁ := heso_raw.1; have hp₂ := heso_raw.2.1; have hK := heso_raw.2.2.1
  have hk_a3 := heso_raw.2.2.2.2.1; have hJ := hg.inertia_posDef; have hL_A := hg.posDef_LA
  have hP_a := hg.esoGains.posDef_P; have hQ_a := hg.esoGains.posDef_Q
  let P_a := lyapunovSol2 k_a1 k_a2 Q_a
  let V_A := fun τ => attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia P_a
    (Q τ) (ω τ) (ψ_AI τ) (E_R τ) (e_Ω τ) (e_τ τ)
  let Γ₁ := attAdrcSublevelGamma1 μ k_a3 κ_a k_AD κ_A
    hP_a.isHermitian hQ_a.isHermitian hJ.isHermitian hL_A.isHermitian
  let Γ₂ := attAdrcSublevelGamma2 μ p κ_a k_AD k_AP k_AI κ_A
    hP_a.isHermitian hQ_a.isHermitian hJ.isHermitian hL_A.isHermitian
  obtain ⟨hanti, v', hv'⟩ := attitude_adrc_dissipation_to_equilibrium_set hg
    hQ_cont hω_cont hψ_cont hER_cont heΩ_cont heτ_cont heso hode
  have hVA_cont : ContinuousOn V_A (Ici t₀) :=
    (continuous_attAdrcLyapunov hp₁ hp₂ k_a3 κ_a k_AP k_AI κ_A K P.inertia P_a).comp_continuousOn
      (hQ_cont.prodMk (hω_cont.prodMk (hψ_cont.prodMk (hER_cont.prodMk
        (heΩ_cont.prodMk heτ_cont)))))
  have hVA_nn : ∀ t ≥ t₀, 0 ≤ V_A t := fun t ht =>
    attAdrcLyapunov_nonneg hp₁ hk_a3 hg.k_AP_pos.le hg.k_AI_pos.le hK hJ hP_a
      ((HasAttitudeAdrcErrorOdeAt_def ..).1 (hode t ht)).1
      ((HasAttitudeEsoErrorOdeAt_def ..).1 (heso t ht)).1 _ _ _ _
  have hα₁ : 1 / p < 1 := (div_lt_one (by linarith)).2 hp₁
  have hp_pos : 0 < p := by linarith
  obtain ⟨T, hT_nn, hT_le, hffts⟩ := scalar_ffts_of_hasDerivWithinAt_off_countable
    (countable_attAdrcSingularSet hJ hK heso hode) (attAdrcSublevelGamma1_pos hμ hg)
    (attAdrcSublevelGamma2_pos hμ hg) hα₁ hVA_cont hVA_nn
    (fun t ht _ htS => (hv' t ht htS).1) fun t ht _ htS => by
      have hle := (hv' t ht htS).2.1
      rw [attAdrcDissRate_def] at hle; dsimp only at hle
      have hVt_le : V_A t ≤ min 1 k_AP * c := (hanti (le_rfl : t₀ ∈ Ici t₀) ht ht).trans hV₀_sub
      let V₀ := diffLyapunov p k_a3 P_a (attEsoPsi p κ_a K (E_R t) (e_Ω t)) (P.inertia⁻¹ *ᵥ e_τ t)
      let mER := morseFunction K (E_R t)
      let w1 := (1 / 2) * dotProduct (attTrackPsi p κ_A K (Q t) (ω t))
        (P.inertia *ᵥ attTrackPsi p κ_A K (Q t) (ω t))
      let mQ := morseFunction K (Q t)
      let w2 := k_AP * mQ
      let w3 := (1 / 2) * k_AI * dotProduct (ψ_AI t) (ψ_AI t)
      have hV0_nn : 0 ≤ V₀ := (isPosDefOn_diffLyapunov hp₁ hk_a3 hP_a).nonneg
        (z := (attEsoPsi p κ_a K (E_R t) (e_Ω t), P.inertia⁻¹ *ᵥ e_τ t)) (mem_univ _)
      have hmER_nn := morseFunction_nonneg_of_mem_SO3 (fun i => (hK.pos i).le)
        ((HasAttitudeEsoErrorOdeAt_def ..).1 (heso t ht)).1
      have hmQ_nn := morseFunction_nonneg_of_mem_SO3 (fun i => (hK.pos i).le)
        ((HasAttitudeAdrcErrorOdeAt_def ..).1 (hode t ht)).1
      have hw1_nn : 0 ≤ w1 := by
        by_cases h0 : attTrackPsi p κ_A K (Q t) (ω t) = 0
        · simp [w1, h0]
        · exact mul_nonneg (by positivity) (dotProduct_pos_of_posDef hJ h0).le
      have hw2_nn : 0 ≤ w2 := mul_nonneg hg.k_AP_pos.le hmQ_nn
      have hw3_nn : 0 ≤ w3 := mul_nonneg (mul_nonneg (by positivity) hg.k_AI_pos.le)
        (Fintype.sum_nonneg fun _ => mul_self_nonneg _)
      have hc_nonneg : 0 ≤ c :=
        nonneg_of_mul_nonneg_right ((hVA_nn t ht).trans hVt_le) (lt_min zero_lt_one hg.k_AP_pos)
      have hmER_le : mER ≤ c := by
        have hVA_eq := attAdrcLyapunov_def p k_a3 κ_a k_AP k_AI κ_A K P.inertia P_a
          (Q t) (ω t) (ψ_AI t) (E_R t) (e_Ω t) (e_τ t)
        have hVa_eq := attEsoLyapunov_def p k_a3 κ_a K P.inertia P_a (E_R t) (e_Ω t) (e_τ t)
        dsimp only at hVA_eq
        have : mER ≤ V_A t := by
          dsimp only [V_A, mER, V₀, w1, mQ, w2, w3] at *; rw [hVA_eq, hVa_eq]; linarith
        exact this.trans (hVt_le.trans (mul_le_of_le_one_left hc_nonneg (min_le_left _ _)))
      have hmQ_le : mQ ≤ c := by
        have hVA_eq := attAdrcLyapunov_def p k_a3 κ_a k_AP k_AI κ_A K P.inertia P_a
          (Q t) (ω t) (ψ_AI t) (E_R t) (e_Ω t) (e_τ t)
        have hVa_nn := attEsoLyapunov_nonneg (κ_a := κ_a) hp₁ hk_a3 hK P.inertia hP_a
          ((HasAttitudeEsoErrorOdeAt_def ..).1 (heso t ht)).1 (e_Ω t) (e_τ t)
        dsimp only at hVA_eq
        have h1 : k_AP * mQ ≤ min 1 k_AP * c := by
          dsimp only [V_A, mQ, P_a, w1, w3] at *; rw [hVA_eq] at hVt_le; linarith
        have h2 : min 1 k_AP * c ≤ k_AP * c :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hc_nonneg
        exact le_of_mul_le_mul_left (h1.trans h2) hg.k_AP_pos
      have hray_ER := hray (E_R t) ((HasAttitudeEsoErrorOdeAt_def ..).1 (heso t ht)).1 hmER_le
      have hray_Q := hray (Q t) ((HasAttitudeAdrcErrorOdeAt_def ..).1 (hode t ht)).1 hmQ_le
      have hrpow_ER : μ ^ (1 / p) * mER ^ (1 / p) ≤
          (dotProduct (morseGradVec K (E_R t)) (morseGradVec K (E_R t))) ^ (1 / p) := by
        rw [← Real.mul_rpow hμ.le hmER_nn]
        exact Real.rpow_le_rpow (mul_nonneg hμ.le hmER_nn) hray_ER (by positivity)
      have hrpow_Q : μ ^ (1 / p) * κ_A * k_AP ^ ((p - 1) / p) * w2 ^ (1 / p) ≤
          κ_A * k_AP * (dotProduct (morseGradVec K (Q t)) (morseGradVec K (Q t))) ^ (1 / p) := by
        dsimp [w2]
        rw [Real.mul_rpow hg.k_AP_pos.le hmQ_nn]
        have hk_id : k_AP ^ ((p - 1) / p) * k_AP ^ (1 / p) = k_AP := by
          rw [← Real.rpow_add hg.k_AP_pos, show (p - 1) / p + 1 / p = 1 by
            rw [← add_div, sub_add_cancel, div_self hp_pos.ne'], Real.rpow_one]
        have hr_le : μ ^ (1 / p) * mQ ^ (1 / p) ≤
            (dotProduct (morseGradVec K (Q t)) (morseGradVec K (Q t))) ^ (1 / p) := by
          rw [← Real.mul_rpow hμ.le hmQ_nn]
          exact Real.rpow_le_rpow (mul_nonneg hμ.le hmQ_nn) hray_Q (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hr_le (mul_pos hg.κ_A_pos hg.k_AP_pos).le
        refine le_of_eq_of_le ?_ hmul
        calc
          μ ^ (1 / p) * κ_A * k_AP ^ ((p - 1) / p) * (k_AP ^ (1 / p) * mQ ^ (1 / p))
            = κ_A * (k_AP ^ ((p - 1) / p) * k_AP ^ (1 / p)) *
                (μ ^ (1 / p) * mQ ^ (1 / p)) := by ring
          _ = κ_A * k_AP * (μ ^ (1 / p) * mQ ^ (1 / p)) := by rw [hk_id]
      have hsubadd5 : V_A t ^ (1 / p) ≤
          V₀ ^ (1 / p) + mER ^ (1 / p) + w1 ^ (1 / p) + w2 ^ (1 / p) + w3 ^ (1 / p) := by
        have hVa_nn := add_nonneg hV0_nn hmER_nn
        have h4 := rpow_inv_add₄_le hVa_nn hw1_nn hw2_nn hw3_nn hp₁
        have h2 := rpow_inv_add_ge_of_one_lt hV0_nn hmER_nn hp₁
        have hVA_eq : V_A t = (V₀ + mER) + w1 + w2 + w3 := by
          dsimp [V_A, V₀, mER, w1, w2, w3]; rw [attAdrcLyapunov_def, attEsoLyapunov_def]
        rw [hVA_eq]; linarith
      have hΓ₁_a : Γ₁ ≤ diffGamma1 k_a3 hP_a.isHermitian hQ_a.isHermitian -
          1 / (2 * k_a3 ^ 2 * hP_a.isHermitian.minEigenvalue) -
          (1 / 2) * (isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue⁻¹ *
            hP_a.isHermitian.minEigenvalue⁻¹ := by
        have h1 : Γ₁ ≤ attEsoGamma1 k_a3 κ_a hP_a.isHermitian hQ_a.isHermitian -
            (1 / 2) * (isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue⁻¹ *
              hP_a.isHermitian.minEigenvalue⁻¹ := by
          dsimp only [Γ₁]; rw [attAdrcSublevelGamma1_def]
          exact (min_le_left _ _).trans (min_le_left _ _)
        rw [attEsoGamma1_def] at h1
        linarith [min_le_left (diffGamma1 k_a3 hP_a.isHermitian hQ_a.isHermitian -
          1 / (2 * k_a3 ^ 2 * hP_a.isHermitian.minEigenvalue)) (κ_a - 1 / 2)]
      have hΓ₁_b : Γ₁ ≤ μ * (κ_a - 1 / 2) := by
        dsimp only [Γ₁]; rw [attAdrcSublevelGamma1_def]
        exact (min_le_left _ _).trans (min_le_right _ _)
      have hΓ₁_c : Γ₁ ≤ 2 * (k_AD * hL_A.isHermitian.minEigenvalue - 1 / 2) *
          hJ.isHermitian.maxEigenvalue⁻¹ := by
        dsimp only [Γ₁]; rw [attAdrcSublevelGamma1_def]
        exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      have hΓ₁_d : Γ₁ ≤ μ * κ_A := by
        dsimp only [Γ₁]; rw [attAdrcSublevelGamma1_def]
        exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      have hΓ₁_e : Γ₁ ≤ 2 * hL_A.isHermitian.minEigenvalue := by
        dsimp only [Γ₁]; rw [attAdrcSublevelGamma1_def]
        exact (min_le_right _ _).trans (min_le_right _ _)
      have hΓ₂_a : Γ₂ ≤ diffGamma2 p hP_a.isHermitian hQ_a.isHermitian := by
        have h1 : Γ₂ ≤ attEsoSublevelGamma2 μ p κ_a hP_a.isHermitian hQ_a.isHermitian := by
          dsimp only [Γ₂]; rw [attAdrcSublevelGamma2_def]; exact min_le_left _ _
        rw [attEsoSublevelGamma2_def] at h1
        exact h1.trans (min_le_left _ _)
      have hΓ₂_b : Γ₂ ≤ μ ^ (1 / p) * κ_a := by
        have h1 : Γ₂ ≤ attEsoSublevelGamma2 μ p κ_a hP_a.isHermitian hQ_a.isHermitian := by
          dsimp only [Γ₂]; rw [attAdrcSublevelGamma2_def]; exact min_le_left _ _
        rw [attEsoSublevelGamma2_def] at h1
        exact h1.trans (min_le_right _ _)
      have hΓ₂_c : Γ₂ ≤ 2 ^ (1 / p) * k_AD * hL_A.isHermitian.minEigenvalue *
          hJ.isHermitian.maxEigenvalue ^ (-(1 / p)) := by
        dsimp only [Γ₂]; rw [attAdrcSublevelGamma2_def]
        exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      have hΓ₂_d : Γ₂ ≤ μ ^ (1 / p) * κ_A * k_AP ^ ((p - 1) / p) := by
        dsimp only [Γ₂]; rw [attAdrcSublevelGamma2_def]
        exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      have hΓ₂_e : Γ₂ ≤ 2 ^ (1 / p) * k_AI ^ ((p - 1) / p) * hL_A.isHermitian.minEigenvalue := by
        dsimp only [Γ₂]; rw [attAdrcSublevelGamma2_def]
        exact (min_le_right _ _).trans (min_le_right _ _)
      have hΓ₂_pos := attAdrcSublevelGamma2_pos hμ hg
      have hκa_sub : 0 < κ_a - 1 / 2 := by linarith [heso_raw.2.2.2.2.2.1]
      have hκa_pos : 0 < κ_a := by linarith
      have hr0 := Real.rpow_nonneg hV0_nn (1 / p); have hrmER := Real.rpow_nonneg hmER_nn (1 / p)
      have hr1 := Real.rpow_nonneg hw1_nn (1 / p); have hr2 := Real.rpow_nonneg hw2_nn (1 / p)
      have hr3 := Real.rpow_nonneg hw3_nn (1 / p)
      have hVA_eq : V_A t = V₀ + mER + w1 + w2 + w3 := by
        dsimp [V_A, V₀, mER, w1, w2, w3]; rw [attAdrcLyapunov_def, attEsoLyapunov_def]
      have ha1 := mul_le_mul_of_nonneg_left hray_ER hκa_sub.le
      have ha2 := mul_le_mul_of_nonneg_left hray_Q (mul_pos hg.κ_A_pos hg.k_AP_pos).le
      have ha3 := mul_le_mul_of_nonneg_left hrpow_ER hκa_pos.le
      have hb1 := mul_le_mul_of_nonneg_right hΓ₁_a hV0_nn
      have hb2 := mul_le_mul_of_nonneg_right hΓ₁_b hmER_nn
      have hb3 := mul_le_mul_of_nonneg_right hΓ₁_c hw1_nn
      have hb4 := mul_le_mul_of_nonneg_right hΓ₁_d hw2_nn
      have hb5 := mul_le_mul_of_nonneg_right hΓ₁_e hw3_nn
      have hc1' := mul_le_mul_of_nonneg_right hΓ₂_a hr0
      have hc2' := mul_le_mul_of_nonneg_right hΓ₂_b hrmER
      have hc3' := mul_le_mul_of_nonneg_right hΓ₂_c hr1
      have hc4' := mul_le_mul_of_nonneg_right hΓ₂_d hr2
      have hc5' := mul_le_mul_of_nonneg_right hΓ₂_e hr3
      have hΓ₁_mul : Γ₁ * V_A t ≤
          (diffGamma1 k_a3 hP_a.isHermitian hQ_a.isHermitian -
            1 / (2 * k_a3 ^ 2 * hP_a.isHermitian.minEigenvalue) -
            (1 / 2) * (isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue⁻¹ *
              hP_a.isHermitian.minEigenvalue⁻¹) * V₀ +
          (κ_a - 1 / 2) * dotProduct (morseGradVec K (E_R t)) (morseGradVec K (E_R t)) +
          2 * (k_AD * hL_A.isHermitian.minEigenvalue - 1 / 2) *
            hJ.isHermitian.maxEigenvalue⁻¹ * w1 +
          κ_A * k_AP * dotProduct (morseGradVec K (Q t)) (morseGradVec K (Q t)) +
          2 * hL_A.isHermitian.minEigenvalue * w3 := by
        dsimp only [P_a, V₀, mER, w1, mQ, w2, w3, Γ₁] at *
        rw [hVA_eq]; simp only [mul_add]
        have ha1' : μ * (κ_a - 1 / 2) * morseFunction K (E_R t) ≤
            (κ_a - 1 / 2) * dotProduct (morseGradVec K (E_R t)) (morseGradVec K (E_R t)) := by
          linarith [ha1, show μ * (κ_a - 1 / 2) * morseFunction K (E_R t) =
            (κ_a - 1 / 2) * (μ * morseFunction K (E_R t)) by ring]
        have ha2' : μ * κ_A * (k_AP * morseFunction K (Q t)) ≤
            κ_A * k_AP * dotProduct (morseGradVec K (Q t)) (morseGradVec K (Q t)) := by
          linarith [ha2, show μ * κ_A * (k_AP * morseFunction K (Q t)) =
            κ_A * k_AP * (μ * morseFunction K (Q t)) by ring]
        linarith [hb1, hb2, hb3, hb4, hb5, ha1', ha2']
      have hΓ₂_mul : Γ₂ * V_A t ^ (1 / p) ≤
          diffGamma2 p hP_a.isHermitian hQ_a.isHermitian * V₀ ^ (1 / p) +
          κ_a * (dotProduct (morseGradVec K (E_R t)) (morseGradVec K (E_R t))) ^ (1 / p) +
          2 ^ (1 / p) * k_AD * hL_A.isHermitian.minEigenvalue *
            hJ.isHermitian.maxEigenvalue ^ (-(1 / p)) * w1 ^ (1 / p) +
          κ_A * k_AP * (dotProduct (morseGradVec K (Q t)) (morseGradVec K (Q t))) ^ (1 / p) +
          2 ^ (1 / p) * k_AI ^ ((p - 1) / p) * hL_A.isHermitian.minEigenvalue * w3 ^ (1 / p) := by
        dsimp only [P_a, V₀, mER, w1, mQ, w2, w3, Γ₂] at *
        have hd'' := mul_le_mul_of_nonneg_left hsubadd5 hΓ₂_pos.le
        simp only [mul_add] at hd''
        have ha3' : μ ^ (1 / p) * κ_a * morseFunction K (E_R t) ^ (1 / p) ≤
            κ_a * (dotProduct (morseGradVec K (E_R t)) (morseGradVec K (E_R t))) ^ (1 / p) := by
          linarith [ha3, show μ ^ (1 / p) * κ_a * morseFunction K (E_R t) ^ (1 / p) =
            κ_a * (μ ^ (1 / p) * morseFunction K (E_R t) ^ (1 / p)) by ring]
        linarith [hd'', hc1', hc2', hc3', hc4', hc5', ha3', hrpow_Q]
      dsimp only [P_a, V₀, mER, w1, mQ, w2, w3, Γ₁, Γ₂] at *
      rw [neg_mul]
      linarith [hle, hΓ₁_mul, hΓ₂_mul]
  refine ⟨fun t ht => hanti (le_rfl : t₀ ∈ Ici t₀) ht ht, fun t ht => ?_⟩
  have ht₀ : t ≥ t₀ := by linarith
  have hVt0 : V_A t = 0 := hffts t (by linarith)
  exact ⟨hVt0, (attAdrcLyapunov_eq_zero_iff hp₁ hk_a3 hg.k_AP_pos hg.k_AI_pos hK hJ hP_a
    ((HasAttitudeAdrcErrorOdeAt_def ..).1 (hode t ht₀)).1
    ((HasAttitudeEsoErrorOdeAt_def ..).1 (heso t ht₀)).1).1 hVt0⟩

/-- **Local FFTS of closed-loop rotational ADRC with exact repaired rates `attAdrcGamma1` and
`attAdrcGamma2`**: on the sublevel $\{V_A(t_0) \le \min(1, k_{AP}) (3 K_3)\}$,
$(Q, \omega, \psi_{AI}, E_R, e_\Omega, e_\tau)$ converges to $(I, 0, 0, I, 0, 0)$ within
`fftsSettlingTimeBound (V_A t₀) Γ_{A1} Γ_{A2} (1 / p)`. -/
theorem attitude_adrc_ffts_local {P : RotorcraftParams}
    {p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A t₀ : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} {L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAttitudeAdrcGains P p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A K Q_a L_A)
    {Q E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω ψ_AI e_Ω e_τ ω' e_Ω' : ℝ → Fin 3 → ℝ}
    (hQ_cont : ContinuousOn Q (Ici t₀)) (hω_cont : ContinuousOn ω (Ici t₀))
    (hψ_cont : ContinuousOn ψ_AI (Ici t₀)) (hER_cont : ContinuousOn E_R (Ici t₀))
    (heΩ_cont : ContinuousOn e_Ω (Ici t₀)) (heτ_cont : ContinuousOn e_τ (Ici t₀))
    (heso : ∀ t ≥ t₀, HasAttitudeEsoErrorOdeAt P.inertia p k_a1 k_a2 k_a3 κ_a K
      E_R e_Ω e_τ (e_Ω' t) 0 (Ici t) t)
    (hode : ∀ t ≥ t₀, HasAttitudeAdrcErrorOdeAt P.inertia p k_AD k_AP k_AI κ_A L_A K
      Q ω ψ_AI e_τ (ω' t) (Ici t) t)
    (hV₀_sub : attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia (lyapunovSol2 k_a1 k_a2 Q_a)
      (Q t₀) (ω t₀) (ψ_AI t₀) (E_R t₀) (e_Ω t₀) (e_τ t₀) ≤ min 1 k_AP * (3 * K 2)) :
    let hP_a := hg.esoGains.posDef_P; let hQ_a := hg.esoGains.posDef_Q
    let hJ := hg.inertia_posDef; let hL_A := hg.posDef_LA
    let V_A := fun τ => attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia
      (lyapunovSol2 k_a1 k_a2 Q_a) (Q τ) (ω τ) (ψ_AI τ) (E_R τ) (e_Ω τ) (e_τ τ);
    let Γ₁ := attAdrcGamma1 k_a3 κ_a k_AD κ_A
      hP_a.isHermitian hQ_a.isHermitian hJ.isHermitian hL_A.isHermitian;
    let Γ₂ := attAdrcGamma2 p κ_a k_AD k_AP k_AI κ_A
      hP_a.isHermitian hQ_a.isHermitian hJ.isHermitian hL_A.isHermitian;
    (∀ t ≥ t₀, V_A t ≤ V_A t₀) ∧
      (∀ t ≥ t₀ + fftsSettlingTimeBound (V_A t₀) Γ₁ Γ₂ (1 / p),
        V_A t = 0 ∧ Q t = 1 ∧ ω t = 0 ∧ ψ_AI t = 0 ∧ E_R t = 1 ∧ e_Ω t = 0 ∧ e_τ t = 0) := by
  have hK := ((IsAttitudeEsoGains_def p k_a1 k_a2 k_a3 κ_a K Q_a).1 hg.esoGains).2.2.1
  have hsub := attitude_adrc_ffts_of_rayleigh_sublevel (μ := 1) (c := 3 * K 2) hg zero_lt_one
    (fun R hR hm => by
      rw [one_mul]
      exact morseFunction_le_dotProduct_morseGradVec_of_morseFunction_le_three_mul
        hK.1 hK.2.1.le hK.2.2.le hR hm)
    hQ_cont hω_cont hψ_cont hER_cont heΩ_cont heτ_cont heso hode hV₀_sub
  simpa only [attAdrcSublevelGamma1_one hg, attAdrcSublevelGamma2_one] using hsub

/-- **Almost-global FFTS of closed-loop rotational ADRC on every sublevel
$\{V_A(t_0) \le \min(1, k_{AP}) c\}$ with $c < 2(K_2 + K_3)$ (Theorem 5)**. -/
theorem attitude_adrc_ag_ffts {P : RotorcraftParams}
    {p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A t₀ c : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} {L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAttitudeAdrcGains P p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A K Q_a L_A)
    (hc : c < 2 * (K 1 + K 2)) :
    ∃ μ > 0, μ ≤ 1 ∧
      ∀ {Q E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω ψ_AI e_Ω e_τ ω' e_Ω' : ℝ → Fin 3 → ℝ},
        ContinuousOn Q (Ici t₀) → ContinuousOn ω (Ici t₀) → ContinuousOn ψ_AI (Ici t₀) →
        ContinuousOn E_R (Ici t₀) → ContinuousOn e_Ω (Ici t₀) → ContinuousOn e_τ (Ici t₀) →
        (∀ t ≥ t₀, HasAttitudeEsoErrorOdeAt P.inertia p k_a1 k_a2 k_a3 κ_a K
          E_R e_Ω e_τ (e_Ω' t) 0 (Ici t) t) →
        (∀ t ≥ t₀, HasAttitudeAdrcErrorOdeAt P.inertia p k_AD k_AP k_AI κ_A L_A K
          Q ω ψ_AI e_τ (ω' t) (Ici t) t) →
        attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia (lyapunovSol2 k_a1 k_a2 Q_a)
          (Q t₀) (ω t₀) (ψ_AI t₀) (E_R t₀) (e_Ω t₀) (e_τ t₀) ≤ min 1 k_AP * c →
        let hP_a := hg.esoGains.posDef_P; let hQ_a := hg.esoGains.posDef_Q
        let hJ := hg.inertia_posDef; let hL_A := hg.posDef_LA
        let V_A := fun τ => attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia
          (lyapunovSol2 k_a1 k_a2 Q_a) (Q τ) (ω τ) (ψ_AI τ) (E_R τ) (e_Ω τ) (e_τ τ);
        let Γ₁ := attAdrcSublevelGamma1 μ k_a3 κ_a k_AD κ_A
          hP_a.isHermitian hQ_a.isHermitian hJ.isHermitian hL_A.isHermitian;
        let Γ₂ := attAdrcSublevelGamma2 μ p κ_a k_AD k_AP k_AI κ_A
          hP_a.isHermitian hQ_a.isHermitian hJ.isHermitian hL_A.isHermitian;
        (∀ t ≥ t₀, V_A t ≤ V_A t₀) ∧
          (∀ t ≥ t₀ + fftsSettlingTimeBound (V_A t₀) Γ₁ Γ₂ (1 / p),
            V_A t = 0 ∧ Q t = 1 ∧ ω t = 0 ∧ ψ_AI t = 0 ∧ E_R t = 1 ∧ e_Ω t = 0 ∧ e_τ t = 0) := by
  have hK := ((IsAttitudeEsoGains_def p k_a1 k_a2 k_a3 κ_a K Q_a).1 hg.esoGains).2.2.1
  obtain ⟨μ, hμ_pos, hμ_le, hray⟩ := exists_pos_rayleigh_morseGradVec_on_sublevel hK hc
  exact ⟨μ, hμ_pos, hμ_le, fun hQ hω hψ hER heΩ heτ heso hode hsub =>
    attitude_adrc_ffts_of_rayleigh_sublevel hg hμ_pos hray hQ hω hψ hER heΩ heτ heso hode hsub⟩

/-- **Closed-loop plant + observer + controller formulation of Theorem 5**: connecting the
`SE(3)` rigid-body rotorcraft
equations, rotational FFTS-ESO (Proposition 2), and rotational FFTS-ADRC torque law (Proposition 4)
under constant disturbance torque $\dot{\tau}_D = 0$. -/
theorem attitude_adrc_closed_loop_ffts {P : RotorcraftParams}
    {p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A t₀ c : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} {L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAttitudeAdrcGains P p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A K Q_a L_A)
    (hc : c < 2 * (K 1 + K 2)) :
    ∃ μ > 0, μ ≤ 1 ∧
      ∀ {R_d R RHat : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {b v ν Ω_d Ω : ℝ → Fin 3 → ℝ} {f : ℝ → ℝ}
        {τ φ_D τ_D ΩHat τHat_D ψ_AI : ℝ → Fin 3 → ℝ},
        IsRotorcraftMotionOn P (Ici t₀) R b v ν Ω f τ φ_D τ_D →
        (∀ t ≥ t₀, ∃ Ω_d' : Fin 3 → ℝ,
          R_d t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
          HasDerivAt R_d (R_d t * TauCeti.crossProductMatrix ℝ (Ω_d t)) t ∧
          HasDerivAt Ω_d Ω_d' t ∧ HasDerivAt τ_D 0 t ∧
          HasAttitudeEsoAt P p k_a1 k_a2 k_a3 κ_a K RHat R ΩHat Ω τHat_D τ t ∧
          HasAttitudeAdrcControlAt P p k_AD k_AP k_AI κ_A L_A K R_d R Ω_d Ω τ τHat_D ψ_AI
            Ω_d' t) →
        let Q := fun τ => attTrackingErr (R_d τ) (R τ);
        let ω := fun τ => angVelTrackingErr (R_d τ) (R τ) (Ω_d τ) (Ω τ);
        let E_R := fun τ => attEsoErr (RHat τ) (R τ);
        let e_Ω := fun τ => angVelEsoErr (RHat τ) (R τ) (ΩHat τ) (Ω τ);
        let e_τ := fun τ => torqueDistEsoErr (τ_D τ) (τHat_D τ);
        let V_A := fun τ => attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia
          (lyapunovSol2 k_a1 k_a2 Q_a) (Q τ) (ω τ) (ψ_AI τ) (E_R τ) (e_Ω τ) (e_τ τ);
        let hP_a := hg.esoGains.posDef_P; let hQ_a := hg.esoGains.posDef_Q;
        let hJ := hg.inertia_posDef; let hL_A := hg.posDef_LA;
        let Γ₁ := attAdrcSublevelGamma1 μ k_a3 κ_a k_AD κ_A
          hP_a.isHermitian hQ_a.isHermitian hJ.isHermitian hL_A.isHermitian;
        let Γ₂ := attAdrcSublevelGamma2 μ p κ_a k_AD k_AP k_AI κ_A
          hP_a.isHermitian hQ_a.isHermitian hJ.isHermitian hL_A.isHermitian;
        V_A t₀ ≤ min 1 k_AP * c →
        (∀ t ≥ t₀, V_A t ≤ V_A t₀) ∧
          (∀ t ≥ t₀ + fftsSettlingTimeBound (V_A t₀) Γ₁ Γ₂ (1 / p),
            V_A t = 0 ∧ Q t = 1 ∧ ω t = 0 ∧ ψ_AI t = 0 ∧ E_R t = 1 ∧ e_Ω t = 0 ∧ e_τ t = 0) := by
  obtain ⟨μ, hμ_pos, hμ_le, hffts⟩ := attitude_adrc_ag_ffts hg hc
  refine ⟨μ, hμ_pos, hμ_le, fun {R_d R RHat b v ν Ω_d Ω f τ φ_D τ_D ΩHat τHat_D ψ_AI}
      hmotion hcl hV₀ => ?_⟩
  let Q := fun s => attTrackingErr (R_d s) (R s)
  let ω := fun s => angVelTrackingErr (R_d s) (R s) (Ω_d s) (Ω s)
  let E_R := fun s => attEsoErr (RHat s) (R s)
  let e_Ω := fun s => angVelEsoErr (RHat s) (R s) (ΩHat s) (Ω s)
  let e_τ := fun s => torqueDistEsoErr (τ_D s) (τHat_D s)
  have hpoint : ∀ t ≥ t₀, ∃ ω't e_Ω't : Fin 3 → ℝ,
      ContinuousWithinAt Q (Ici t₀) t ∧ ContinuousWithinAt ω (Ici t₀) t ∧
      ContinuousWithinAt ψ_AI (Ici t₀) t ∧ ContinuousWithinAt E_R (Ici t₀) t ∧
      ContinuousWithinAt e_Ω (Ici t₀) t ∧ ContinuousWithinAt e_τ (Ici t₀) t ∧
      HasAttitudeEsoErrorOdeAt P.inertia p k_a1 k_a2 k_a3 κ_a K E_R e_Ω e_τ e_Ω't 0 (Ici t) t ∧
      HasAttitudeAdrcErrorOdeAt P.inertia p k_AD k_AP k_AI κ_A L_A K Q ω ψ_AI e_τ ω't (Ici t) t :=
    fun t ht => by
      obtain ⟨_, Ω', ⟨hR_SO, _, _, hR⟩, _, hΩ, _, hEuler⟩ := hmotion t ht
      obtain ⟨Ω_d', hRd_SO, hRd, hΩd, hτD, heso_t, hctrl_t⟩ := hcl t ht
      obtain ⟨e_Ω't, hER_d, heΩ_d, he_dyn, heτ_d⟩ :=
        attitude_eso_error_dynamics hg.inertia_posDef hR_SO hR hΩ hEuler hτD heso_t
      obtain ⟨hQ_d, hω_d, hω_dyn, hψ_d⟩ :=
        attitude_adrc_error_dynamics hRd_SO hR_SO hRd hR hΩd hΩ hEuler hctrl_t
      refine ⟨Ω' + TauCeti.crossProductMatrix ℝ (ω t) *ᵥ ((Q t)ᵀ *ᵥ Ω_d t) - (Q t)ᵀ *ᵥ Ω_d',
        e_Ω't, (HasFDerivAt.continuousAt hQ_d).continuousWithinAt,
        hω_d.continuousAt.continuousWithinAt, hψ_d.continuousAt.continuousWithinAt,
        (HasFDerivAt.continuousAt hER_d).continuousWithinAt,
        heΩ_d.continuousAt.continuousWithinAt, heτ_d.continuousAt.continuousWithinAt,
        (HasAttitudeEsoErrorOdeAt_def ..).2
          ⟨attEsoErr_mem_SO3 ((HasAttitudeEsoAt_def ..).1 heso_t).1 hR_SO,
            HasFDerivAt.hasFDerivWithinAt hER_d, heΩ_d.hasDerivWithinAt,
            he_dyn, by simpa using heτ_d.hasDerivWithinAt⟩,
        (HasAttitudeAdrcErrorOdeAt_def ..).2
          ⟨attTrackingErr_mem_SO3 hRd_SO hR_SO, HasFDerivAt.hasFDerivWithinAt hQ_d,
            hω_d.hasDerivWithinAt, hω_dyn, hψ_d.hasDerivWithinAt⟩⟩
  let ω' : ℝ → Fin 3 → ℝ := fun t => if ht : t ≥ t₀ then (hpoint t ht).choose else 0
  let e_Ω' : ℝ → Fin 3 → ℝ :=
    fun t => if ht : t ≥ t₀ then (hpoint t ht).choose_spec.choose else 0
  exact hffts (ω' := ω') (e_Ω' := e_Ω')
    (fun t ht => (hpoint t ht).choose_spec.choose_spec.1)
    (fun t ht => (hpoint t ht).choose_spec.choose_spec.2.1)
    (fun t ht => (hpoint t ht).choose_spec.choose_spec.2.2.1)
    (fun t ht => (hpoint t ht).choose_spec.choose_spec.2.2.2.1)
    (fun t ht => (hpoint t ht).choose_spec.choose_spec.2.2.2.2.1)
    (fun t ht => (hpoint t ht).choose_spec.choose_spec.2.2.2.2.2.1)
    (fun t ht => by
      have h := (hpoint t ht).choose_spec.choose_spec.2.2.2.2.2.2.1
      simpa [e_Ω', ht] using h)
    (fun t ht => by
      have h := (hpoint t ht).choose_spec.choose_spec.2.2.2.2.2.2.2
      simpa [ω', ht] using h)
    hV₀

end AttitudeAdrcStability

end Papers.arxiv_2306_08090
