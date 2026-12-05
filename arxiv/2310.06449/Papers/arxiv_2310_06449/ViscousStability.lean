module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ghattassi, Nader Masmoudi, Eliot
   Pacherie, "Stability Analysis of a Non-Separable Mean-Field Games for Pedestrian Flow in
   Large Corridors", arXiv:2310.06449, https://arxiv.org/abs/2310.06449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06449.ViscousErrorBounds

/-!
# Nonlinear Viscous Stability and Vanishing-Viscosity Limit (Theorem 1.3)

Complete proof of Theorem 1.3 (`\label{voices}`, `PaperStabGMP.tex:358-389`) and Section 4.2
(`PaperStabGMP.tex:1322-1390`) for the Generalized Hughes Mean-Field Games system under standard
Lean axioms (`arXiv:2310.06449v1`):

* Quantitative $O(\sigma)$ vanishing-viscosity convergence rate (`viscous_vanishing_rate_gen`),
  uniform-on-$[0, T]$ $(L^2 \cap L^\infty)(\mathbb{R}^2)$ convergence as $\sigma \to 0^+$
  (**Theorem 1.3**, `viscous_stability_and_vanishing_viscosity`), exact `IsGHSystemSol` corollary
  (`viscous_ghSystem_vanishing_viscosity`), and explicit non-zero smooth Gaussian data witness
  (`exists_nonzero_viscous_vanishing_data`).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_06449

open Complex Filter Laplacian Matrix MeasureTheory Metric Real Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal Real Topology

private lemma fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma abs_c_le (ξ : Plane) (j : Fin 2) : |ξ j| ≤ ‖ξ‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
private lemma ppos (ξ : Plane) (k : ℕ) : 0 < (1 + ‖ξ‖) ^ k :=
  pow_pos (by linarith [norm_nonneg ξ]) k
private lemma pwb_nn {c T M : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    (h : HasPointwiseWeightedBound c T k F M) : 0 ≤ M :=
  ((hasPointwiseWeightedBound_iff c T k F M).mp h).1
private lemma pwb_le {c T M : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    (h : HasPointwiseWeightedBound c T k F M) {t : ℝ} (ht : t ∈ Icc 0 T) (ξ : Plane) :
    (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ M * fbDecayWeight c T ξ t :=
  ((hasPointwiseWeightedBound_iff c T k F M).mp h).2 t ht ξ
private lemma pwb_mk {c T M : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    (hM : 0 ≤ M)
    (h : ∀ t ∈ Icc 0 T, ∀ ξ : Plane, (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ M * fbDecayWeight c T ξ t) :
    HasPointwiseWeightedBound c T k F M := (hasPointwiseWeightedBound_iff c T k F M).mpr ⟨hM, h⟩
private lemma norm_gmul (ξ : Plane) (z : ℂ) :
    ‖WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) * z)‖ = ‖ξ‖ * ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, plane_norm_sq]; ring

/-! ### Quantitative $O(\sigma)$ vanishing-viscosity rate on $[0, T]$ -/

private theorem vanishing_diff_step {ρm ρbar cPsiSq σ T R_visc B₅ C_rate : ℝ}
    (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) (hσ : 0 < σ) (hT : 0 < T)
    (hB₅ : 0 ≤ B₅)
    (hRv_Knl : (2 * (viscousLinearBoundConst ρm ρbar + 1) *
        (saturation ρm ρbar * (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) + 1)) *
      (2 * (1 / (saturation ρm ρbar * viscousThetaLower ρm ρbar) +
        (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) / viscousThetaLower ρm ρbar) /
        viscousNonlinearDecayRate ρm ρbar) *
      (2 * nlQuarticConst ρm ρbar cPsiSq) *
      (R_visc + R_visc ^ 2 + R_visc ^ 3) ≤ 1 / 2)
    (hCrate : 6 * (splitDecayTwoConst (viscousNonlinearDecayRate ρm ρbar) +
        splitDecayInfConst (viscousNonlinearDecayRate ρm ρbar)) *
      (2 * (2 * (viscousLinearBoundConst ρm ρbar + 1) *
          (saturation ρm ρbar * (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) + 1)) *
        (2 * (1 / (saturation ρm ρbar * viscousThetaLower ρm ρbar) +
          (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) / viscousThetaLower ρm ρbar) /
          viscousNonlinearDecayRate ρm ρbar) * B₅) ≤ C_rate)
    {ψ0Hat φTHat : Plane → ℂ} {ψ_σ φ_σ ψ φ : Plane → ℝ → ℝ}
    {ψHat_σ φHat_σ ψHat_0 φHat_0 : Plane → ℝ → ℂ}
    (p_σ p_0 : ViscousFourierPair (viscousNonlinearDecayRate ρm ρbar) T)
    (hpσ_Rv : ‖p_σ‖ ≤ R_visc) (hp0_Rv : ‖p_0‖ ≤ R_visc)
    (hpσ_pt5 : ∀ s ∈ Icc 0 T, ∀ ξ : Plane,
      (1 + ‖ξ‖) ^ 5 * (‖viscPairPsi p_σ ξ s‖ + ‖viscPairScaledPhi p_σ ξ s‖) ≤
        B₅ * fbDecayWeight (viscousNonlinearDecayRate ρm ρbar) T ξ s)
    (hcont_σ : ∀ ξ : Plane, ContinuousOn (fun s ↦ ![ψHat_σ ξ s, φHat_σ ξ s]) (Icc 0 T))
    (hode_σ : ∀ ξ : Plane, ∀ u ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ ![ψHat_σ ξ s, φHat_σ ξ s])
        (linearSymbolSigma ρm ρbar σ ξ *ᵥ ![ψHat_σ ξ u, φHat_σ ξ u] +
          ![nl1Hat ρm ρbar ψHat_σ
              (fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat_σ ν s)) ξ u,
            nl2HatGen ρm ρbar cPsiSq ψHat_σ
              (fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat_σ ν s)) ξ u]) u)
    (h0_σ : ∀ ξ : Plane, ψHat_σ ξ 0 = ψ0Hat ξ)
    (hT_σ : ∀ ξ : Plane, φHat_σ ξ T = φTHat ξ)
    (hint_σ : ∀ s ∈ Icc 0 T, Integrable (fun ξ ↦ ψHat_σ ξ s) volume ∧
      Integrable (fun ξ ↦ φHat_σ ξ s) volume ∧
      Integrable (fun ξ ↦ ‖ξ‖ * ‖φHat_σ ξ s‖) volume)
    (hrec1_σ : ∀ x : Plane, ∀ s ∈ Icc 0 T, ψ_σ x s = fourierInvHatReal (fun ξ ↦ ψHat_σ ξ s) x)
    (hrec2_σ : ∀ x : Plane, ∀ s ∈ Icc 0 T, φ_σ x s = fourierInvHatReal (fun ξ ↦ φHat_σ ξ s) x)
    (hint_0 : ∀ s ∈ Icc 0 T, Integrable (fun ξ ↦ ψHat_0 ξ s) volume ∧
      Integrable (fun ξ ↦ φHat_0 ξ s) volume ∧
      Integrable (fun ξ ↦ ‖ξ‖ * ‖φHat_0 ξ s‖) volume)
    (hrec1_0 : ∀ x : Plane, ∀ s ∈ Icc 0 T, ψ x s = fourierInvHatReal (fun ξ ↦ ψHat_0 ξ s) x)
    (hrec2_0 : ∀ x : Plane, ∀ s ∈ Icc 0 T, φ x s = fourierInvHatReal (fun ξ ↦ φHat_0 ξ s) x)
    (hψσ_eq_pσ : ∀ ξ : Plane, ∀ s ∈ Icc 0 T, ψHat_σ ξ s = viscPairPsi p_σ ξ s)
    (hsΦσ_eq_pσ : ∀ ξ : Plane, ∀ s ∈ Icc 0 T,
      ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * φHat_σ ξ s = viscPairScaledPhi p_σ ξ s)
    (hgσ_eq_pσ : ∀ ν : Plane, ∀ s ∈ Icc 0 T,
      viscPairGradPhi σ p_σ ν s = WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat_σ ν s))
    (hψ0_eq_p0 : ∀ ξ : Plane, ∀ s ∈ Icc 0 T, ψHat_0 ξ s = viscPairPsi p_0 ξ s)
    (hg0_eq_p0 : ∀ ν : Plane, ∀ s ∈ Icc 0 T,
      viscPairGradPhi 0 p_0 ν s = WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat_0 ν s))
    (h0_as_0 : ∀ ξ : Plane, ∀ s ∈ Icc 0 T,
      ![ψHat_0 ξ s, φHat_0 ξ s] =
        ![viscousInhomogPsi ρm ρbar 0 T ψ0Hat φTHat
            (nl1Hat ρm ρbar (viscPairPsi p_0) (viscPairGradPhi 0 p_0))
            (nl2HatGen ρm ρbar cPsiSq (viscPairPsi p_0) (viscPairGradPhi 0 p_0)) ξ s,
          viscousInhomogPhi ρm ρbar 0 T ψ0Hat φTHat
            (nl1Hat ρm ρbar (viscPairPsi p_0) (viscPairGradPhi 0 p_0))
            (nl2HatGen ρm ρbar cPsiSq (viscPairPsi p_0) (viscPairGradPhi 0 p_0)) ξ s])
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    lpTwoCapInfNorm (fun x ↦ ψ_σ x t - ψ x t) +
      lpTwoCapInfNorm (fun x ↦ gradient (fun y ↦ φ_σ y t) x - gradient (fun y ↦ φ y t) x) ≤
      C_rate * σ := by
  let c_v := viscousNonlinearDecayRate ρm ρbar
  have hc_v : 0 < c_v := viscousNonlinearDecayRate_pos hρ₀ hρ
  obtain ⟨hKnl, _⟩ := viscMap_bound_and_lip hρ₀ hρ cPsiSq
  let K₀ := viscousLinearBoundConst ρm ρbar
  have hK₀ : 1 ≤ K₀ := one_le_viscousLinearBoundConst ρm ρbar
  have hf_pos : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hL_pos := viscousThetaLower_pos hρ₀ hρ
  have hU_pos := viscousThetaUpper_pos hρ₀ hρ
  let Q := saturation ρm ρbar * (viscousThetaUpper ρm ρbar / 2 + ρbar + 1)
  let C_S := 2 * (K₀ + 1) * (Q + 1)
  let CP := 1 / (saturation ρm ρbar * viscousThetaLower ρm ρbar) +
    (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) / viscousThetaLower ρm ρbar
  let K_D := 2 * CP / c_v
  let K_nl := C_S * K_D * (2 * nlQuarticConst ρm ρbar cPsiSq)
  let C_err := 2 * C_S * K_D * B₅
  have hCP : 0 < CP := by dsimp only [CP]; positivity
  have hKD : 0 < K_D := by dsimp only [K_D]; positivity
  have hCS : 0 < C_S := by dsimp only [C_S, Q]; positivity
  have hR_visc_nn : 0 ≤ R_visc := (norm_nonneg p_σ).trans hpσ_Rv
  let gHat_σ : Plane → ℝ → ComplexPlane :=
    fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat_σ ν s)
  let gHat_0 : Plane → ℝ → ComplexPlane :=
    fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat_0 ν s)
  let u_σ : WeightedFourierPair c_v T := viscPairToInviscid hσ.le p_σ
  let u_0 : WeightedFourierPair c_v T := viscPairToInviscid le_rfl p_0
  have huσ_Rv : ‖u_σ‖ ≤ R_visc := (norm_viscPairToInviscid_le hσ.le p_σ).trans hpσ_Rv
  have hu0_Rv : ‖u_0‖ ≤ R_visc := (norm_viscPairToInviscid_le le_rfl p_0).trans hp0_Rv
  obtain ⟨hcp0, hcp1, hcp2, _, _, _, hd0, hd1, hd2⟩ :=
    nl_pair_lipschitz_and_reg hc_v.le ρm ρbar cPsiSq u_σ u_0 huσ_Rv hu0_Rv
  obtain ⟨hcq00, hcq01, hcq02, _, _, _, _, _, _⟩ :=
    nl_pair_lipschitz_and_reg hc_v.le ρm ρbar cPsiSq u_0 u_σ hu0_Rv huσ_Rv
  rw [pairPsi_viscPairToInviscid, pairGradPhi_viscPairToInviscid] at hcp0 hcp1 hcp2
  rw [pairPsi_viscPairToInviscid, pairGradPhi_viscPairToInviscid] at hcq00 hcq01 hcq02
  rw [pairPsi_viscPairToInviscid, pairGradPhi_viscPairToInviscid,
    pairPsi_viscPairToInviscid, pairGradPhi_viscPairToInviscid] at hd0 hd1 hd2
  obtain ⟨D_u, hD_u⟩ : ∃ D_u : ℝ, ‖u_σ - u_0‖ = D_u := ⟨‖u_σ - u_0‖, rfl⟩
  have hDu_nn : 0 ≤ D_u := hD_u ▸ norm_nonneg (u_σ - u_0)
  rw [hD_u] at hd0 hd1 hd2
  let M_d : ℝ := 2 * (nlQuarticConst ρm ρbar cPsiSq * D_u *
    (R_visc + R_visc ^ 2 + R_visc ^ 3))
  have hM_d_nn : 0 ≤ M_d := mul_nonneg zero_le_two (pwb_nn hd0)
  have hM_tot_nn : 0 ≤ M_d + σ * B₅ := add_nonneg hM_d_nn (mul_nonneg hσ.le hB₅)
  let F1σ := nl1Hat ρm ρbar (viscPairPsi p_σ) (viscPairGradPhi σ p_σ)
  let F2σ := nl2HatGen ρm ρbar cPsiSq (viscPairPsi p_σ) (viscPairGradPhi σ p_σ)
  let F10 := nl1Hat ρm ρbar (viscPairPsi p_0) (viscPairGradPhi 0 p_0)
  let F20 := nl2HatGen ρm ρbar cPsiSq (viscPairPsi p_0) (viscPairGradPhi 0 p_0)
  let E1σ : Plane → ℝ → ℂ := fun ξ s ↦ -(((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * ψHat_σ ξ s
  let E2σ : Plane → ℝ → ℂ := fun ξ s ↦ ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * φHat_σ ξ s
  have hcF1σ (ξ : Plane) : ContinuousOn (F1σ ξ) (Icc 0 T) :=
    (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hcp0 ξ)).add
      ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hcp1 ξ))).congr
      fun _ _ ↦ by simp only [F1σ, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
  have hcF10 (ξ : Plane) : ContinuousOn (F10 ξ) (Icc 0 T) :=
    (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hcq00 ξ)).add
      ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hcq01 ξ))).congr
      fun _ _ ↦ by simp only [F10, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
  have hcE1σ (ξ : Plane) : ContinuousOn (E1σ ξ) (Icc 0 T) :=
    continuousOn_const.mul
      (((continuous_apply 0).comp_continuousOn (hcont_σ ξ)).congr fun _ _ ↦ rfl)
  have hcE2σ (ξ : Plane) : ContinuousOn (E2σ ξ) (Icc 0 T) :=
    continuousOn_const.mul
      (((continuous_apply 1).comp_continuousOn (hcont_σ ξ)).congr fun _ _ ↦ rfl)
  have hσ_as_0 (ξ : Plane) (s : ℝ) (hs : s ∈ Icc 0 T) :
      ![ψHat_σ ξ s, φHat_σ ξ s] =
        ![viscousInhomogPsi ρm ρbar 0 T ψ0Hat φTHat (F1σ + E1σ) (F2σ + E2σ) ξ s,
          viscousInhomogPhi ρm ρbar 0 T ψ0Hat φTHat (F1σ + E1σ) (F2σ + E2σ) ξ s] :=
    (viscousInhomog_solves_ode_and_bvp hρ₀ hρ le_rfl hT ψ0Hat φTHat
      ((hcF1σ ξ).add (hcE1σ ξ)) ((hcp2 ξ).add (hcE2σ ξ))).2.2.2.2
      (fun u ↦ ![ψHat_σ ξ u, φHat_σ ξ u]) (hcont_σ ξ) (fun u hu ↦ by
        have hu_cc : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le⟩
        obtain ⟨h1, h2⟩ := nl_slice_congr_van (ψ₁ := ψHat_σ) (ψ₂ := viscPairPsi p_σ)
          (g₁ := gHat_σ) (g₂ := viscPairGradPhi σ p_σ) ρm ρbar cPsiSq
          (fun ν ↦ hψσ_eq_pσ ν u hu_cc) (fun ν ↦ (hgσ_eq_pσ ν u hu_cc).symm) ξ
        refine (hode_σ ξ u hu).congr_deriv ?_
        rw [h1, h2, linearSymbolSigma_decomp ρm ρbar σ ξ]
        ext i; rcases fin2 i with rfl | rfl <;>
          simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            F1σ, F2σ, E1σ, E2σ] <;>
          ring) (h0_σ ξ) (hT_σ ξ) s hs
  have hS_tot {ξ : Plane} (hξ : ξ ≠ 0) {s : ℝ} (hs : s ∈ Icc 0 T) :
      (1 + ‖ξ‖) ^ 3 *
          ‖viscousDuhamelS1 ρm ρbar 0 (F1σ + E1σ - F10) (F2σ + E2σ - F20) ξ s‖ ≤
        (K_D * (M_d + σ * B₅)) * fbSplitWeight c_v T 1 1 ξ s ∧
      (1 + ‖ξ‖) ^ 3 *
          ‖viscousDuhamelS2 ρm ρbar 0 T (F1σ + E1σ - F10) (F2σ + E2σ - F20) ξ s‖ ≤
        (K_D * (M_d + σ * B₅)) * fbSplitWeight c_v T 1 1 ξ s := by
    refine viscousDuhamel_fbSplitWeight_le hρ₀ hρ le_rfl zero_le_one zero_le_one hM_tot_nn
      hξ hs (Eventually.of_forall fun u hu ↦ ?_) (Eventually.of_forall fun u hu ↦ ?_)
    · rw [fbSplitWeight_one_one, zero_mul, add_zero]
      let d0 := (nl1Flux0 ρm ρbar (viscPairPsi p_σ) (viscPairGradPhi σ p_σ) -
        nl1Flux0 ρm ρbar (viscPairPsi p_0) (viscPairGradPhi 0 p_0)) ξ u
      let d1 := (nl1Flux1 ρm ρbar (viscPairPsi p_σ) (viscPairGradPhi σ p_σ) -
        nl1Flux1 ρm ρbar (viscPairPsi p_0) (viscPairGradPhi 0 p_0)) ξ u
      have hsub_nl1 : (F1σ - F10) ξ u = I * (ξ 0 : ℂ) * d0 + I * (ξ 1 : ℂ) * d1 := by
        simp only [F1σ, F10, d0, d1, Pi.sub_apply, nl1Hat_apply]; ring
      have htri_nl1 : ‖(F1σ - F10) ξ u‖ ≤ ‖ξ‖ * (‖d0‖ + ‖d1‖) := by
        rw [hsub_nl1]; refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (abs_c_le ξ 0) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (abs_c_le ξ 1) (norm_nonneg _))
      have hb_nl1 : (1 + ‖ξ‖) ^ 3 * ‖(F1σ - F10) ξ u‖ ≤
          M_d * ‖ξ‖ * fbDecayWeight c_v T ξ u := by
        calc (1 + ‖ξ‖) ^ 3 * ‖(F1σ - F10) ξ u‖
            ≤ ‖ξ‖ * ((1 + ‖ξ‖) ^ 3 * ‖d0‖ + (1 + ‖ξ‖) ^ 3 * ‖d1‖) :=
              (mul_le_mul_of_nonneg_left htri_nl1 (ppos ξ 3).le).trans_eq (by ring)
          _ ≤ ‖ξ‖ * ((M_d / 2) * fbDecayWeight c_v T ξ u +
                (M_d / 2) * fbDecayWeight c_v T ξ u) :=
              mul_le_mul_of_nonneg_left (add_le_add
                ((pwb_le hd0 hu ξ).trans_eq (by dsimp only [M_d]; ring))
                ((pwb_le hd1 hu ξ).trans_eq (by dsimp only [M_d]; ring))) (norm_nonneg ξ)
          _ = M_d * ‖ξ‖ * fbDecayWeight c_v T ξ u := by ring
      have hb_E1 : (1 + ‖ξ‖) ^ 3 * ‖E1σ ξ u‖ ≤
          (σ * B₅) * ‖ξ‖ * fbDecayWeight c_v T ξ u := by
        dsimp only [E1σ]
        rw [hψσ_eq_pσ ξ u hu, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hσ.le (sq_nonneg ‖ξ‖))]
        have hpow : (1 + ‖ξ‖) ^ 3 * ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 5 := by
          have h1 : ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 2 := sub_nonneg.mp
            (by rw [show (1 + ‖ξ‖) ^ 2 - ‖ξ‖ = 1 + ‖ξ‖ + ‖ξ‖ ^ 2 by ring]; positivity)
          calc (1 + ‖ξ‖) ^ 3 * ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 3 * (1 + ‖ξ‖) ^ 2 :=
                mul_le_mul_of_nonneg_left h1 (ppos ξ 3).le
            _ = (1 + ‖ξ‖) ^ 5 := by ring
        have h5_psi : (1 + ‖ξ‖) ^ 5 * ‖viscPairPsi p_σ ξ u‖ ≤
            B₅ * fbDecayWeight c_v T ξ u :=
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
            (ppos ξ 5).le).trans (hpσ_pt5 u hu ξ)
        calc (1 + ‖ξ‖) ^ 3 * (σ * ‖ξ‖ ^ 2 * ‖viscPairPsi p_σ ξ u‖)
            = σ * ‖ξ‖ * (((1 + ‖ξ‖) ^ 3 * ‖ξ‖) * ‖viscPairPsi p_σ ξ u‖) := by ring
          _ ≤ σ * ‖ξ‖ * ((1 + ‖ξ‖) ^ 5 * ‖viscPairPsi p_σ ξ u‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) (by positivity)
          _ ≤ σ * ‖ξ‖ * (B₅ * fbDecayWeight c_v T ξ u) :=
              mul_le_mul_of_nonneg_left h5_psi (by positivity)
          _ = (σ * B₅) * ‖ξ‖ * fbDecayWeight c_v T ξ u := by ring
      have htri_tot : (1 + ‖ξ‖) ^ 3 * ‖(F1σ + E1σ - F10) ξ u‖ ≤
          (1 + ‖ξ‖) ^ 3 * ‖(F1σ - F10) ξ u‖ + (1 + ‖ξ‖) ^ 3 * ‖E1σ ξ u‖ := by
        have heq : (F1σ + E1σ - F10) ξ u = (F1σ - F10) ξ u + E1σ ξ u := by
          simp only [Pi.add_apply, Pi.sub_apply]; ring
        rw [heq]
        exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (ppos ξ 3).le).trans_eq (by ring)
      exact htri_tot.trans ((add_le_add hb_nl1 hb_E1).trans_eq (by rw [← add_mul, ← add_mul]))
    · rw [fbSplitWeight_one_one]
      have hb_nl2 : (1 + ‖ξ‖) ^ 3 * ‖(F2σ - F20) ξ u‖ ≤ M_d * fbDecayWeight c_v T ξ u :=
        (pwb_le hd2 hu ξ).trans (mul_le_mul_of_nonneg_right
          (by dsimp only [M_d]; exact le_mul_of_one_le_left (pwb_nn hd2) one_le_two)
          (fbDecayWeight_nonneg c_v T ξ u))
      have hb_E2 : (1 + ‖ξ‖) ^ 3 * ‖E2σ ξ u‖ ≤ (σ * B₅) * fbDecayWeight c_v T ξ u := by
        dsimp only [E2σ]
        have hsc_norm : (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φHat_σ ξ u‖ = ‖viscPairScaledPhi p_σ ξ u‖ := by
          rw [← hsΦσ_eq_pσ ξ u hu, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (add_nonneg (norm_nonneg ξ) (mul_nonneg hσ.le (sq_nonneg ‖ξ‖)))]
        have hle_sc : ‖ξ‖ * ‖φHat_σ ξ u‖ ≤ ‖viscPairScaledPhi p_σ ξ u‖ :=
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
            (norm_nonneg _)).trans_eq hsc_norm
        have hpow : (1 + ‖ξ‖) ^ 3 * ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 5 := by
          have h1 : ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 2 := sub_nonneg.mp
            (by rw [show (1 + ‖ξ‖) ^ 2 - ‖ξ‖ = 1 + ‖ξ‖ + ‖ξ‖ ^ 2 by ring]; positivity)
          calc (1 + ‖ξ‖) ^ 3 * ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 3 * (1 + ‖ξ‖) ^ 2 :=
                mul_le_mul_of_nonneg_left h1 (ppos ξ 3).le
            _ = (1 + ‖ξ‖) ^ 5 := by ring
        have h5_sphi : (1 + ‖ξ‖) ^ 5 * ‖viscPairScaledPhi p_σ ξ u‖ ≤
            B₅ * fbDecayWeight c_v T ξ u :=
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
            (ppos ξ 5).le).trans (hpσ_pt5 u hu ξ)
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hσ.le (sq_nonneg ‖ξ‖))]
        calc (1 + ‖ξ‖) ^ 3 * (σ * ‖ξ‖ ^ 2 * ‖φHat_σ ξ u‖)
            = σ * (((1 + ‖ξ‖) ^ 3 * ‖ξ‖) * (‖ξ‖ * ‖φHat_σ ξ u‖)) := by ring
          _ ≤ σ * ((1 + ‖ξ‖) ^ 5 * ‖viscPairScaledPhi p_σ ξ u‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hpow hle_sc (by positivity) (ppos ξ 5).le) hσ.le
          _ ≤ σ * (B₅ * fbDecayWeight c_v T ξ u) :=
              mul_le_mul_of_nonneg_left h5_sphi hσ.le
          _ = (σ * B₅) * fbDecayWeight c_v T ξ u := by ring
      have htri_tot : (1 + ‖ξ‖) ^ 3 * ‖(F2σ + E2σ - F20) ξ u‖ ≤
          (1 + ‖ξ‖) ^ 3 * ‖(F2σ - F20) ξ u‖ + (1 + ‖ξ‖) ^ 3 * ‖E2σ ξ u‖ := by
        have heq : (F2σ + E2σ - F20) ξ u = (F2σ - F20) ξ u + E2σ ξ u := by
          simp only [Pi.add_apply, Pi.sub_apply]; ring
        rw [heq]
        exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (ppos ξ 3).le).trans_eq (by ring)
      exact htri_tot.trans ((add_le_add hb_nl2 hb_E2).trans_eq (add_mul _ _ _).symm)
  have hu_diff_raw : D_u ≤
      K_nl * D_u * (R_visc + R_visc ^ 2 + R_visc ^ 3) + C_S * K_D * B₅ * σ := by
    have hu_rhs_nn : 0 ≤
        K_nl * D_u * (R_visc + R_visc ^ 2 + R_visc ^ 3) + C_S * K_D * B₅ * σ :=
      add_nonneg (mul_nonneg (mul_nonneg hKnl.le hDu_nn) (by positivity)) (by positivity)
    refine hD_u.symm.trans_le (WeightedFourierSpace.norm_le_of_bound (u_σ - u_0)
      (pwb_mk hu_rhs_nn fun s hs ξ ↦ ?_))
    rw [WithLp.prod_norm_eq_of_L1,
      show (WeightedFourierSpace.toFun (u_σ - u_0) ξ s).fst = pairPsi (u_σ - u_0) ξ s from
        (pairPsi_apply (u_σ - u_0) ξ s).symm,
      show (WeightedFourierSpace.toFun (u_σ - u_0) ξ s).snd =
        pairGradPhi (u_σ - u_0) ξ s from (pairGradPhi_apply (u_σ - u_0) ξ s).symm,
      pairPsi_sub, pairGradPhi_sub,
      Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      pairPsi_viscPairToInviscid, pairPsi_viscPairToInviscid,
      pairGradPhi_viscPairToInviscid, pairGradPhi_viscPairToInviscid,
      ← hψσ_eq_pσ ξ s hs, hgσ_eq_pσ ξ s hs,
      ← hψ0_eq_p0 ξ s hs, hg0_eq_p0 ξ s hs]
    have hg_sub : ‖gHat_σ ξ s - gHat_0 ξ s‖ =
        (‖ξ‖ + 0 * ‖ξ‖ ^ 2) * ‖φHat_σ ξ s - φHat_0 ξ s‖ := by
      have heq : gHat_σ ξ s - gHat_0 ξ s =
          WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) * (φHat_σ ξ s - φHat_0 ξ s)) := by
        ext j; dsimp only [gHat_σ, gHat_0]; rw [PiLp.sub_apply]; dsimp only; ring
      rw [heq, norm_gmul, zero_mul, add_zero]
    rw [hg_sub]
    obtain ⟨hd_psi, hd_phi⟩ := viscousInhomog_sub_eq
      (F1 := F1σ + E1σ) (G1 := F10) (F2 := F2σ + E2σ) (G2 := F20)
      hρ₀ hρ le_rfl hT ψ0Hat φTHat
      ((hcF1σ ξ).add (hcE1σ ξ)) (hcF10 ξ) ((hcp2 ξ).add (hcE2σ ξ)) (hcq02 ξ) hs
    have hψ_sub : ψHat_σ ξ s - ψHat_0 ξ s =
        viscousInhomogPsi ρm ρbar 0 T 0 0 (F1σ + E1σ - F10) (F2σ + E2σ - F20) ξ s := by
      have hs0 : ψHat_σ ξ s =
          viscousInhomogPsi ρm ρbar 0 T ψ0Hat φTHat (F1σ + E1σ) (F2σ + E2σ) ξ s := by
        simpa using congr_fun (hσ_as_0 ξ s hs) 0
      have h00 : ψHat_0 ξ s = viscousInhomogPsi ρm ρbar 0 T ψ0Hat φTHat F10 F20 ξ s := by
        simpa using congr_fun (h0_as_0 ξ s hs) 0
      rw [hs0, h00, hd_psi]
    have hφ_sub : φHat_σ ξ s - φHat_0 ξ s =
        viscousInhomogPhi ρm ρbar 0 T 0 0 (F1σ + E1σ - F10) (F2σ + E2σ - F20) ξ s := by
      have hs1 : φHat_σ ξ s =
          viscousInhomogPhi ρm ρbar 0 T ψ0Hat φTHat (F1σ + E1σ) (F2σ + E2σ) ξ s := by
        simpa using congr_fun (hσ_as_0 ξ s hs) 1
      have h01 : φHat_0 ξ s = viscousInhomogPhi ρm ρbar 0 T ψ0Hat φTHat F10 F20 ξ s := by
        simpa using congr_fun (h0_as_0 ξ s hs) 1
      rw [hs1, h01, hd_phi]
    rw [hψ_sub, hφ_sub]
    have hF10_zero (u : ℝ) : (F1σ + E1σ - F10) 0 u = 0 := by
      change F1σ 0 u + E1σ 0 u - F10 0 u = 0
      dsimp only [F1σ, F10, E1σ]
      rw [nl1Hat_zero_freq, nl1Hat_zero_freq, norm_zero, sq, mul_zero, mul_zero,
        Complex.ofReal_zero, neg_zero, zero_mul, add_zero, sub_self]
    have hinh := viscous_duhamel_to_inhomog_fbSplit_le
      (ψ0Hat := (0 : Plane → ℂ)) (φTHat := (0 : Plane → ℂ)) (ξ := ξ)
      hρ₀ hρ le_rfl hT le_rfl le_rfl
      zero_le_one zero_le_one (mul_nonneg hKD.le hM_tot_nn) 3 hF10_zero
      (fun _ ↦ by simp only [Pi.zero_apply, norm_zero, mul_zero, le_rfl])
      (fun _ ↦ by simp only [Pi.zero_apply, norm_zero, mul_zero, le_rfl]) hs
      (fun hξ ↦ (hS_tot hξ ⟨hT.le, le_rfl⟩).1) (fun hξ ↦ (hS_tot hξ ⟨le_rfl, hT.le⟩).2)
      (fun hξ ↦ (hS_tot hξ hs).1) (fun hξ ↦ (hS_tot hξ hs).2)
    have hw0 : fbSplitWeight c_v T 0 0 ξ s = 0 := by simp [fbSplitWeight_apply]
    rw [hw0, mul_zero, zero_add, fbSplitWeight_one_one] at hinh
    exact hinh.trans_eq (by dsimp only [K_nl, M_d]; ring)
  have hu_half : K_nl * D_u * (R_visc + R_visc ^ 2 + R_visc ^ 3) ≤ (1 / 2) * D_u :=
    (le_of_eq (mul_right_comm _ _ _)).trans (mul_le_mul_of_nonneg_right hRv_Knl hDu_nn)
  have hu_norm_le : ‖u_σ - u_0‖ ≤ C_err * σ := by
    rw [hD_u]
    have h1 := hu_diff_raw.trans (add_le_add hu_half le_rfl)
    have h2 := mul_le_mul_of_nonneg_left h1 zero_le_two
    have h3 := sub_le_sub_right h2 D_u
    exact (le_of_eq (by ring)).trans (h3.trans_eq (by dsimp only [C_err]; ring))
  have hbd_diff_pt (ξ : Plane) :
      (1 + ‖ξ‖) ^ 3 * (‖ψHat_σ ξ t - ψHat_0 ξ t‖ +
          (‖ξ‖ + 0 * ‖ξ‖ ^ 2) * ‖φHat_σ ξ t - φHat_0 ξ t‖) ≤
        (C_err * σ) * fbSplitWeight c_v T 1 1 ξ t := by
    have hpt := pair_pointwise_sum_le (u_σ - u_0) ht ξ
    rw [pairPsi_sub, pairGradPhi_sub,
      Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      pairPsi_viscPairToInviscid, pairPsi_viscPairToInviscid,
      pairGradPhi_viscPairToInviscid, pairGradPhi_viscPairToInviscid,
      ← hψσ_eq_pσ ξ t ht, hgσ_eq_pσ ξ t ht,
      ← hψ0_eq_p0 ξ t ht, hg0_eq_p0 ξ t ht] at hpt
    have hg_sub : ‖gHat_σ ξ t - gHat_0 ξ t‖ =
        (‖ξ‖ + 0 * ‖ξ‖ ^ 2) * ‖φHat_σ ξ t - φHat_0 ξ t‖ := by
      have heq : gHat_σ ξ t - gHat_0 ξ t =
          WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) * (φHat_σ ξ t - φHat_0 ξ t)) := by
        ext j; dsimp only [gHat_σ, gHat_0]; rw [PiLp.sub_apply]; dsimp only; ring
      rw [heq, norm_gmul, zero_mul, add_zero]
    rw [hg_sub] at hpt
    rw [fbSplitWeight_one_one]
    exact hpt.trans (mul_le_mul_of_nonneg_right hu_norm_le (fbDecayWeight_nonneg c_v T ξ t))
  have hC_err_σ_nn : 0 ≤ C_err * σ := by dsimp only [C_err]; positivity
  have hdec_diff := physical_decay_of_fbSplitWeight hc_v le_rfl zero_le_one zero_le_one
    hC_err_σ_nn ht ((hint_σ t ht).1.sub (hint_0 t ht).1).aestronglyMeasurable
    ((hint_σ t ht).2.1.sub (hint_0 t ht).2.1) hbd_diff_pt
  have hψ_diff_eq : (fun x ↦ ψ_σ x t - ψ x t) =
      fourierInvHatReal (fun ξ ↦ ψHat_σ ξ t - ψHat_0 ξ t) := by
    ext x
    rw [hrec1_σ x t ht, hrec1_0 x t ht,
      ← fourierInvHatReal_sub (hint_σ t ht).1 (hint_0 t ht).1 x]
  have hφ_diff_grad : (fun x ↦ gradient (fun y ↦ φ_σ y t) x - gradient (fun y ↦ φ y t) x) =
      gradient (fourierInvHatReal (fun ξ ↦ φHat_σ ξ t - φHat_0 ξ t)) := by
    ext x j
    have h1 : (fun y ↦ φ_σ y t) = fourierInvHatReal (fun ξ ↦ φHat_σ ξ t) :=
      funext fun y ↦ hrec2_σ y t ht
    have h2 : (fun y ↦ φ y t) = fourierInvHatReal (fun ξ ↦ φHat_0 ξ t) :=
      funext fun y ↦ hrec2_0 y t ht
    rw [h1, h2, ← gradient_fourierInvHatReal_sub (hint_σ t ht).2.1 (hint_σ t ht).2.2
      (hint_0 t ht).2.1 (hint_0 t ht).2.2 x]
  rw [lpTwoCapInfNorm_def, lpTwoCapInfNorm_def, hψ_diff_eq, hφ_diff_grad]
  have ht1 : 1 / (1 + t) + 1 / (1 + T - t) ≤ 2 := by
    have h1 : 1 / (1 + t) ≤ 1 :=
      div_le_one_of_le₀ (le_add_of_nonneg_right ht.1) (add_nonneg zero_le_one ht.1)
    have h2 : 1 / (1 + T - t) ≤ 1 := by
      rw [show 1 + T - t = 1 + (T - t) by ring]
      exact div_le_one_of_le₀ (le_add_of_nonneg_right (sub_nonneg.mpr ht.2))
        (add_nonneg zero_le_one (sub_nonneg.mpr ht.2))
    exact (add_le_add h1 h2).trans_eq (by norm_num)
  have ht2 : 1 / (1 + t) ^ 2 + 1 / (1 + T - t) ^ 2 ≤ 2 := by
    have h1 : 1 / (1 + t) ^ 2 ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (le_add_of_nonneg_right ht.1)) (sq_nonneg _)
    have h2 : 1 / (1 + T - t) ^ 2 ≤ 1 := by
      rw [show 1 + T - t = 1 + (T - t) by ring]
      exact div_le_one_of_le₀ (one_le_pow₀ (le_add_of_nonneg_right (sub_nonneg.mpr ht.2)))
        (sq_nonneg _)
    exact (add_le_add h1 h2).trans_eq (by norm_num)
  have hd_l2 := hdec_diff.2.2.2.2.1.trans
    (mul_le_mul_of_nonneg_left ht1
      (mul_nonneg (mul_nonneg zero_le_three (splitDecayTwoConst_pos hc_v).le) hC_err_σ_nn))
  have hd_linf := hdec_diff.2.2.2.2.2.trans
    (mul_le_mul_of_nonneg_left ht2
      (mul_nonneg (mul_nonneg zero_le_three (splitDecayInfConst_pos hc_v).le) hC_err_σ_nn))
  calc lpTwoNorm (fourierInvHatReal fun ξ ↦ ψHat_σ ξ t - ψHat_0 ξ t) +
        lpInfNorm (fourierInvHatReal fun ξ ↦ ψHat_σ ξ t - ψHat_0 ξ t) +
        (lpTwoNorm (gradient (fourierInvHatReal fun ξ ↦ φHat_σ ξ t - φHat_0 ξ t)) +
          lpInfNorm (gradient (fourierInvHatReal fun ξ ↦ φHat_σ ξ t - φHat_0 ξ t)))
      = (lpTwoNorm (fourierInvHatReal fun ξ ↦ ψHat_σ ξ t - ψHat_0 ξ t) +
          lpTwoNorm (gradient (fourierInvHatReal fun ξ ↦ φHat_σ ξ t - φHat_0 ξ t))) +
        (lpInfNorm (fourierInvHatReal fun ξ ↦ ψHat_σ ξ t - ψHat_0 ξ t) +
          lpInfNorm (gradient (fourierInvHatReal fun ξ ↦ φHat_σ ξ t - φHat_0 ξ t))) := by ring
    _ ≤ 3 * splitDecayTwoConst c_v * (C_err * σ) * 2 +
          3 * splitDecayInfConst c_v * (C_err * σ) * 2 := add_le_add hd_l2 hd_linf
    _ = (6 * (splitDecayTwoConst c_v + splitDecayInfConst c_v) * C_err) * σ := by ring
    _ ≤ C_rate * σ := mul_le_mul_of_nonneg_right hCrate hσ.le

/-- Parameterized uniform-in-$(\sigma, T)$ viscous well-posedness and quantitative $O(\sigma)$
vanishing-viscosity convergence rate on $[0, T]$ (`PaperStabGMP.tex:358-389, 1322-1390`). -/
theorem viscous_vanishing_rate_gen {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (cPsiSq : ℝ) :
    ∃ ε₀ > 0, ∃ K > 0, ∃ R_visc > 0, ∃ R_inv > 0,
      (∀ {σ T : ℝ}, 0 < σ → 0 < T → ∀ {ψ₀ φT : Plane → ℝ},
        Continuous ψ₀ → Integrable ψ₀ volume →
        Differentiable ℝ φT → Integrable φT volume →
        MemLp (fun ξ : Plane ↦
          ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) ∞ volume →
        MemLp (fun ξ : Plane ↦
          ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ∞ volume →
        lpInfNorm (fun ξ : Plane ↦
            ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) +
          lpInfNorm (fun ξ : Plane ↦
            ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ≤ ε₀ →
        ∃! pair : (Plane → ℝ → ℝ) × (Plane → ℝ → ℝ),
          (∀ x t, t ∉ Icc 0 T → pair.1 x t = 0 ∧ pair.2 x t = 0) ∧
          IsFourierViscousGenSol ρm ρbar cPsiSq R_visc σ T ψ₀ φT pair.1 pair.2 ∧
          (∀ t ∈ Ioo 0 T, AnalyticOnNhd ℝ (fun x ↦ pair.1 x t) Set.univ ∧
            AnalyticOnNhd ℝ (fun x ↦ pair.2 x t) Set.univ) ∧
          (∀ t ∈ Icc 0 T,
            MemLp (fun x ↦ pair.1 x t) 2 volume ∧ MemLp (fun x ↦ pair.1 x t) ∞ volume ∧
            MemLp (gradient fun x ↦ pair.2 x t) 2 volume ∧
            MemLp (gradient fun x ↦ pair.2 x t) ∞ volume ∧
            MemLp (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) 2 volume ∧
            MemLp (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) ∞ volume ∧
            lpTwoNorm (fun x ↦ pair.1 x t) + lpTwoNorm (gradient fun x ↦ pair.2 x t) +
                lpTwoNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) ≤
              K * (lpInfNorm (fun ξ : Plane ↦
                  ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) / (1 + t) +
                lpInfNorm (fun ξ : Plane ↦
                  ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) / (1 + T - t)) ∧
            lpInfNorm (fun x ↦ pair.1 x t) + lpInfNorm (gradient fun x ↦ pair.2 x t) +
                lpInfNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) ≤
              K * (lpInfNorm (fun ξ : Plane ↦
                  ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) / (1 + t) ^ 2 +
                lpInfNorm (fun ξ : Plane ↦
                  ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) /
                  (1 + T - t) ^ 2))) ∧
      (∀ {ψ₀ φT : Plane → ℝ},
        Continuous ψ₀ → Integrable ψ₀ volume →
        Differentiable ℝ φT → Integrable φT volume → Integrable (fderiv ℝ φT) volume →
        MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ∞ volume →
        MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) ∞ volume →
        lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) +
          lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) ≤ ε₀ / 2 →
        MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 5 • fourierHatReal ψ₀ ξ) ∞ volume →
        MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 7 • fourierHatReal φT ξ) ∞ volume →
        ∃ σ₀ > 0, ∃ C_rate > 0, ∀ {T : ℝ}, 0 < T →
          (∃! pair0 : (Plane → ℝ → ℝ) × (Plane → ℝ → ℝ),
            (∀ x t, t ∉ Icc 0 T → pair0.1 x t = 0 ∧ pair0.2 x t = 0) ∧
            IsFourierNonlinearInviscidGenSol ρm ρbar cPsiSq R_inv T ψ₀ φT pair0.1 pair0.2 ∧
            (∀ t ∈ Ioo 0 T, AnalyticOnNhd ℝ (fun x ↦ pair0.1 x t) Set.univ ∧
              AnalyticOnNhd ℝ (fun x ↦ pair0.2 x t) Set.univ) ∧
            (∀ t ∈ Icc 0 T,
              MemLp (fun x ↦ pair0.1 x t) 2 volume ∧ MemLp (fun x ↦ pair0.1 x t) ∞ volume ∧
              MemLp (gradient fun x ↦ pair0.2 x t) 2 volume ∧
              MemLp (gradient fun x ↦ pair0.2 x t) ∞ volume ∧
              lpTwoNorm (fun x ↦ pair0.1 x t) + lpTwoNorm (gradient fun x ↦ pair0.2 x t) ≤
                K * (lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) / (1 + t) +
                  lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) /
                    (1 + T - t)) ∧
              lpInfNorm (fun x ↦ pair0.1 x t) + lpInfNorm (gradient fun x ↦ pair0.2 x t) ≤
                K * (lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) /
                    (1 + t) ^ 2 +
                  lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) /
                    (1 + T - t) ^ 2))) ∧
          (∀ {σ : ℝ}, σ ∈ Ioo 0 σ₀ →
            MemLp (fun ξ : Plane ↦
              ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) ∞ volume ∧
            MemLp (fun ξ : Plane ↦
              ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ∞ volume ∧
            lpInfNorm (fun ξ : Plane ↦
                ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) +
              lpInfNorm (fun ξ : Plane ↦
                ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ≤ ε₀ ∧
            ∀ {ψ_σ φ_σ ψ φ : Plane → ℝ → ℝ},
              IsFourierViscousGenSol ρm ρbar cPsiSq R_visc σ T ψ₀ φT ψ_σ φ_σ →
              IsFourierNonlinearInviscidGenSol ρm ρbar cPsiSq R_inv T ψ₀ φT ψ φ →
              ∀ t ∈ Icc 0 T,
                lpTwoCapInfNorm (fun x ↦ ψ_σ x t - ψ x t) +
                  lpTwoCapInfNorm
                    (fun x ↦ gradient (fun y ↦ φ_σ y t) x - gradient (fun y ↦ φ y t) x) ≤
                  C_rate * σ)) := by
  let c_v := viscousNonlinearDecayRate ρm ρbar
  let c_i := nonlinearDecayRate ρm ρbar
  have hc_v : 0 < c_v := viscousNonlinearDecayRate_pos hρ₀ hρ
  have hc_le : c_v ≤ c_i := viscousNonlinearDecayRate_le_nonlinearDecayRate hρ₀ hρ
  obtain ⟨R_inv_u, hR_inv_u, huniq_i⟩ := exists_inviscidFixedPoint_uniqRadius hρ₀ hρ cPsiSq
  obtain ⟨K_sp_i, hKsp_i, M_sp_i, hMsp_i, hfp_i⟩ :=
    exists_inviscidFixedPointPair_fbSplitWeight hρ₀ hρ cPsiSq
  obtain ⟨K_sp_v, hKsp_v, M_sp_v, hMsp_v, R_fp_v, hRfp_v, K₅, hK₅, hfp_v⟩ :=
    exists_viscousFixedPointPair_fbSplitWeight hρ₀ hρ cPsiSq
  obtain ⟨C_nl5, hC_nl5, hnl5_pwb⟩ := nl_pointwise_five_of_enorm ρm ρbar cPsiSq
  obtain ⟨hKnl, _⟩ := viscMap_bound_and_lip hρ₀ hρ cPsiSq
  have hQn : 0 < nlQuarticConst ρm ρbar cPsiSq := nlQuarticConst_pos ρm ρbar cPsiSq
  let K₀ := viscousLinearBoundConst ρm ρbar
  have hK₀ : 1 ≤ K₀ := one_le_viscousLinearBoundConst ρm ρbar
  have hf_pos : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hL_pos := viscousThetaLower_pos hρ₀ hρ
  have hU_pos := viscousThetaUpper_pos hρ₀ hρ
  let Q := saturation ρm ρbar * (viscousThetaUpper ρm ρbar / 2 + ρbar + 1)
  let C_S := 2 * (K₀ + 1) * (Q + 1)
  let CP := 1 / (saturation ρm ρbar * viscousThetaLower ρm ρbar) +
    (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) / viscousThetaLower ρm ρbar
  let K_D := 2 * CP / c_v
  let K_nl := C_S * K_D * (2 * nlQuarticConst ρm ρbar cPsiSq)
  have hCP : 0 < CP := by dsimp [CP]; positivity
  have hKD : 0 < K_D := by dsimp [K_D]; positivity
  have hCS : 0 < C_S := by dsimp [C_S, Q]; positivity
  let R_visc : ℝ := min R_fp_v (min (1 / 4) (1 / (24 * K_nl)))
  have hR_visc : 0 < R_visc := lt_min hRfp_v (lt_min (by norm_num) (by positivity))
  have hRv_le_fp : R_visc ≤ R_fp_v := min_le_left _ _
  have hRv_le_qtr : R_visc ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hRv_le_knl : R_visc ≤ 1 / (24 * K_nl) := (min_le_right _ _).trans (min_le_right _ _)
  have hRv_Knl : K_nl * (R_visc + R_visc ^ 2 + R_visc ^ 3) ≤ 1 / 2 := by
    have hpoly : R_visc + R_visc ^ 2 + R_visc ^ 3 ≤ 3 * R_visc := by
      nlinarith [sq_nonneg R_visc, hR_visc.le, hRv_le_qtr]
    calc K_nl * (R_visc + R_visc ^ 2 + R_visc ^ 3)
        ≤ K_nl * (3 * R_visc) := mul_le_mul_of_nonneg_left hpoly hKnl.le
      _ ≤ K_nl * (3 * (1 / (24 * K_nl))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRv_le_knl zero_le_three) hKnl.le
      _ = 1 / 8 := by
          have hk : K_nl ≠ 0 := hKnl.ne'
          field_simp [hk]; norm_num
      _ ≤ 1 / 2 := by norm_num
  let R_inv : ℝ := R_inv_u
  have hR_inv : 0 < R_inv := hR_inv_u
  let ε₀ : ℝ := min M_sp_v (min M_sp_i
    (min (R_visc / (2 * K_sp_v)) (min (R_visc / (2 * K_sp_i)) (R_inv / (2 * K_sp_i)))))
  have hε₀ : 0 < ε₀ := lt_min hMsp_v (lt_min hMsp_i
    (lt_min (div_pos hR_visc (mul_pos two_pos hKsp_v))
      (lt_min (div_pos hR_visc (mul_pos two_pos hKsp_i))
        (div_pos hR_inv (mul_pos two_pos hKsp_i)))))
  let K_v : ℝ := max (7 * splitDecayTwoConst c_v * K_sp_v) (7 * splitDecayInfConst c_v * K_sp_v)
  have hK_v : 0 < K_v := lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num) (splitDecayTwoConst_pos hc_v)) hKsp_v) (le_max_left _ _)
  let K_i : ℝ := max (3 * splitDecayTwoConst c_i * K_sp_i) (3 * splitDecayInfConst c_i * K_sp_i)
  let K : ℝ := max K_v K_i
  have hK : 0 < K := lt_of_lt_of_le hK_v (le_max_left _ _)
  refine ⟨ε₀, hε₀, K, hK, R_visc, hR_visc, R_inv, hR_inv, ?_, ?_⟩
  · -- Part 1: Uniform-in-(σ, T) viscous well-posedness and decay
    intro σ T hσ hT ψ₀ φT hψc hψi hdφ hφi hψm_σ hφm hsm
    have hc_ψ : Continuous (fourierHatReal ψ₀) := continuous_fourierHatReal hψi
    have hcw_bare : Continuous (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) :=
      ((continuous_const.add continuous_norm).pow 3).smul hc_ψ
    have hle_pt (ξ : Plane) : ‖(1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ‖ ≤
        ‖((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (ppos ξ 3).le,
        Real.norm_of_nonneg (mul_nonneg (ppos ξ 3).le (by positivity))]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (ppos ξ 3).le (by linarith [mul_nonneg hσ.le (norm_nonneg ξ)]))
        (norm_nonneg _)
    have hψm_bare : MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ∞ volume :=
      hψm_σ.mono hcw_bare.aestronglyMeasurable (Eventually.of_forall hle_pt)
    have hlp_le : lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ≤
        lpInfNorm (fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) := by
      rw [lpInfNorm_def, lpInfNorm_def]
      exact ENNReal.toReal_mono hψm_σ.eLpNorm_lt_top.ne
        (eLpNorm_mono hcw_bare.aestronglyMeasurable hle_pt)
    obtain ⟨_, _, hψH_cs, _, hψH_pt_raw⟩ := fourierHatReal_psi0_reg hψi hψm_bare
    obtain ⟨hε₂, hφH_cont, hφH_cs, _, _, hφH_pt⟩ := fourierHatReal_viscous_phiT_reg hσ.le hφi hφm
    let ε₁ := lpInfNorm (fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ)
    let ε₂ :=
      lpInfNorm (fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ)
    have hsm_Msp : ε₁ + ε₂ ≤ M_sp_v := hsm.trans (min_le_left _ _)
    have hsm_Rv : K_sp_v * (ε₁ + ε₂) ≤ R_visc := by
      have h1 : ε₁ + ε₂ ≤ R_visc / (2 * K_sp_v) :=
        hsm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      calc K_sp_v * (ε₁ + ε₂) ≤ K_sp_v * (R_visc / (2 * K_sp_v)) :=
            mul_le_mul_of_nonneg_left h1 hKsp_v.le
        _ = R_visc / 2 := by field_simp [hKsp_v.ne']
        _ ≤ R_visc := half_le_self hR_visc.le
    obtain ⟨⟨p, hp_norm, _, hp_cs1, hp_cs2, hp_sp, hp_bvp, _⟩, huniq_v⟩ :=
      hfp_v hσ.le hT (fourierHatReal ψ₀) (fourierHatReal φT)
        hc_ψ.aestronglyMeasurable hφH_cont.aestronglyMeasurable hψH_cs hφH_cs
        (lpInfNorm_nonneg _) hε₂ hsm_Msp (fun ξ ↦ (hψH_pt_raw ξ).trans hlp_le) hφH_pt
    exact viscous_gen_wellposed_at_radius hρ₀ hρ hKsp_v hR_visc hRv_le_fp hσ hT (le_max_left _ _)
      hψc hψi hdφ hφi hψm_σ hφm hsm_Rv p hp_norm hp_cs1 hp_cs2 hp_sp hp_bvp huniq_v
  · -- Part 2: Quantitative O(σ) vanishing-viscosity rate on [0, T]
    intro ψ₀ φT hψc hψi hdφ hφi hφ' hψm3 hφm3 hsm0 hψm5 hφm7
    obtain ⟨hε₁_0, hψH_cont, hψH_cs, _, hψH_pt3⟩ := fourierHatReal_psi0_reg hψi hψm3
    obtain ⟨hε₂_0, hφH_cont, hφH_cs, _, _, hφH_pt3⟩ :=
      fourierHatGrad_phiT_inviscid_reg hφi hdφ hφ' hφm3
    let ε₁_0 := lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ)
    let ε₂_0 := lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ)
    let A₅ := lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 5 • fourierHatReal ψ₀ ξ)
    let B₇ := lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 7 • fourierHatReal φT ξ)
    have hA₅_nn : 0 ≤ A₅ := lpInfNorm_nonneg _
    have hB₇_nn : 0 ≤ B₇ := lpInfNorm_nonneg _
    have hψH_pt5 (ξ : Plane) : (1 + ‖ξ‖) ^ 5 * ‖fourierHatReal ψ₀ ξ‖ ≤ A₅ := by
      have h := norm_le_lpInfNorm_of_continuous
        (g := fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 5 • fourierHatReal ψ₀ ξ)
        (((continuous_const.add continuous_norm).pow 5).smul hψH_cont) hψm5 ξ
      rwa [norm_smul, Real.norm_of_nonneg (ppos ξ 5).le] at h
    have hφH_pt7 (ξ : Plane) : (1 + ‖ξ‖) ^ 7 * ‖fourierHatReal φT ξ‖ ≤ B₇ := by
      have h := norm_le_lpInfNorm_of_continuous
        (g := fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 7 • fourierHatReal φT ξ)
        (((continuous_const.add continuous_norm).pow 7).smul hφH_cont) hφm7 ξ
      rwa [norm_smul, Real.norm_of_nonneg (ppos ξ 7).le] at h
    let σ₀ : ℝ := min 1 ((ε₀ / 2) / (A₅ + B₇ + 1))
    have hσ₀ : 0 < σ₀ := lt_min zero_lt_one (div_pos (half_pos hε₀) (by positivity))
    let M₅ : ℝ := max A₅ (2 * B₇)
    have hM₅ : 0 ≤ M₅ := le_max_of_le_left hA₅_nn
    let M5_fp : ℝ := K₅ * M₅
    let B₅ : ℝ := K₀ * M₅ + C_S * (K_D * (2 * (C_nl5 * M5_fp * (1 + M5_fp) ^ 3)))
    have hB₅ : 0 ≤ B₅ := by dsimp [B₅, M5_fp]; positivity
    let C_err : ℝ := 2 * C_S * K_D * B₅
    let C_rate : ℝ := 6 * (splitDecayTwoConst c_v + splitDecayInfConst c_v) * C_err + 1
    have hC_rate : 0 < C_rate := by
      have := splitDecayTwoConst_pos hc_v; have := splitDecayInfConst_pos hc_v
      dsimp [C_rate, C_err]; positivity
    have hsm_full : ε₁_0 + ε₂_0 ≤ ε₀ := hsm0.trans (half_le_self hε₀.le)
    have hsm_i_Msp : ε₁_0 + ε₂_0 ≤ M_sp_i :=
      hsm_full.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hsm_i_Rv : K_sp_i * (ε₁_0 + ε₂_0) ≤ R_visc := by
      have h1 : ε₁_0 + ε₂_0 ≤ R_visc / (2 * K_sp_i) := hsm_full.trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
      calc K_sp_i * (ε₁_0 + ε₂_0) ≤ K_sp_i * (R_visc / (2 * K_sp_i)) :=
            mul_le_mul_of_nonneg_left h1 hKsp_i.le
        _ = R_visc / 2 := by field_simp [hKsp_i.ne']
        _ ≤ R_visc := half_le_self hR_visc.le
    have hsm_i_Rinv : K_sp_i * (ε₁_0 + ε₂_0) ≤ R_inv := by
      have h1 : ε₁_0 + ε₂_0 ≤ R_inv / (2 * K_sp_i) := hsm_full.trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))
      calc K_sp_i * (ε₁_0 + ε₂_0) ≤ K_sp_i * (R_inv / (2 * K_sp_i)) :=
            mul_le_mul_of_nonneg_left h1 hKsp_i.le
        _ = R_inv / 2 := by field_simp [hKsp_i.ne']
        _ ≤ R_inv := half_le_self hR_inv.le
    refine ⟨σ₀, hσ₀, C_rate, hC_rate, fun {T} hT ↦ ⟨?_, fun {σ} hσ_mem ↦ ?_⟩⟩
    · obtain ⟨p_i, hpi_norm, hpi_cs1, hpi_cs2, hpi_sp, hpi_bvp⟩ := hfp_i hT (fourierHatReal ψ₀)
        (fourierHatReal φT) hψH_cont.aestronglyMeasurable hφH_cont.aestronglyMeasurable
        hψH_cs hφH_cs hε₁_0 hε₂_0 hsm_i_Msp hψH_pt3 hφH_pt3
      exact inviscid_gen_wellposed_at_radius hρ₀ hρ hKsp_i hR_inv le_rfl hT (le_max_right _ _)
        hψc hψi hdφ hφi hφ' hψm3 hφm3 hsm_i_Rinv p_i hpi_norm hpi_cs1 hpi_cs2 hpi_sp hpi_bvp
        (huniq_i hT (fourierHatReal ψ₀) (fourierHatReal φT)
          hψH_cont.aestronglyMeasurable hφH_cont.aestronglyMeasurable (add_nonneg hε₁_0 hε₂_0)
          (fun ξ ↦ (hψH_pt3 ξ).trans (le_add_of_nonneg_right hε₂_0))
          (fun ξ ↦ (hφH_pt3 ξ).trans (le_add_of_nonneg_left hε₁_0)))
    · have hσ : 0 < σ := hσ_mem.1
      have hσ_lt : σ < σ₀ := hσ_mem.2
      have hσ_le_one : σ ≤ 1 := hσ_lt.le.trans (min_le_left _ _)
      have hσ_small : σ * (A₅ + B₇) ≤ ε₀ / 2 := by
        have h1 : σ ≤ (ε₀ / 2) / (A₅ + B₇ + 1) := hσ_lt.le.trans (min_le_right _ _)
        have hden : 0 < A₅ + B₇ + 1 := by positivity
        calc σ * (A₅ + B₇) ≤ σ * (A₅ + B₇ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hσ.le
          _ ≤ ((ε₀ / 2) / (A₅ + B₇ + 1)) * (A₅ + B₇ + 1) :=
              mul_le_mul_of_nonneg_right h1 hden.le
          _ = ε₀ / 2 := div_mul_cancel₀ _ hden.ne'
      have hcw_ψ_σ : Continuous (fun ξ : Plane ↦
          ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) :=
        (((continuous_const.add continuous_norm).pow 3).mul
          (continuous_const.add (continuous_const.mul continuous_norm))).smul hψH_cont
      have hcw_φ_σ : Continuous (fun ξ : Plane ↦
          ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) :=
        (((continuous_const.add continuous_norm).pow 3).mul
          (continuous_norm.add (continuous_const.mul (continuous_norm.pow 2)))).smul hφH_cont
      have hpt_ψ_σ (ξ : Plane) :
          ‖((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ‖ ≤ ε₁_0 + σ * A₅ := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (ppos ξ 3).le (by positivity))]
        have h1 : ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 2 :=
          sub_nonneg.mp (by rw [show (1 + ‖ξ‖) ^ 2 - ‖ξ‖ = 1 + ‖ξ‖ + ‖ξ‖ ^ 2 by ring]; positivity)
        have hpow : (1 + ‖ξ‖) ^ 3 * ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 5 :=
          calc (1 + ‖ξ‖) ^ 3 * ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 3 * (1 + ‖ξ‖) ^ 2 :=
                mul_le_mul_of_nonneg_left h1 (ppos ξ 3).le
            _ = (1 + ‖ξ‖) ^ 5 := by ring
        have h2 := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (hψH_pt5 ξ)) hσ.le
        rw [show ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) * ‖fourierHatReal ψ₀ ξ‖ =
          (1 + ‖ξ‖) ^ 3 * ‖fourierHatReal ψ₀ ξ‖ +
            σ * (((1 + ‖ξ‖) ^ 3 * ‖ξ‖) * ‖fourierHatReal ψ₀ ξ‖) by ring]
        exact add_le_add (hψH_pt3 ξ) h2
      have hpt_φ_σ (ξ : Plane) :
          ‖((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ‖ ≤ ε₂_0 + σ * B₇ := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (ppos ξ 3).le (by positivity))]
        have ha : ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 2 :=
          sub_nonneg.mp (by rw [show (1 + ‖ξ‖) ^ 2 - ‖ξ‖ = 1 + ‖ξ‖ + ‖ξ‖ ^ 2 by ring]; positivity)
        have h1 : ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 4 :=
          calc ‖ξ‖ ^ 2 ≤ ((1 + ‖ξ‖) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) ha 2
            _ = (1 + ‖ξ‖) ^ 4 := by ring
        have hpow : (1 + ‖ξ‖) ^ 3 * ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 7 :=
          calc (1 + ‖ξ‖) ^ 3 * ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 3 * (1 + ‖ξ‖) ^ 4 :=
                mul_le_mul_of_nonneg_left h1 (ppos ξ 3).le
            _ = (1 + ‖ξ‖) ^ 7 := by ring
        have h2 := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (hφH_pt7 ξ)) hσ.le
        rw [show ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) * ‖fourierHatReal φT ξ‖ =
          (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖fourierHatReal φT ξ‖) +
            σ * (((1 + ‖ξ‖) ^ 3 * ‖ξ‖ ^ 2) * ‖fourierHatReal φT ξ‖) by ring]
        exact add_le_add (hφH_pt3 ξ) h2
      have hm_ψ_σ : MemLp (fun ξ : Plane ↦
          ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) ∞ volume :=
        memLp_top_of_bound hcw_ψ_σ.aestronglyMeasurable (ε₁_0 + σ * A₅)
          (Eventually.of_forall hpt_ψ_σ)
      have hm_φ_σ : MemLp (fun ξ : Plane ↦
          ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ∞ volume :=
        memLp_top_of_bound hcw_φ_σ.aestronglyMeasurable (ε₂_0 + σ * B₇)
          (Eventually.of_forall hpt_φ_σ)
      have hlp_ψ_σ : lpInfNorm (fun ξ : Plane ↦
          ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) ≤ ε₁_0 + σ * A₅ := by
        rw [lpInfNorm_def, eLpNorm_exponent_top hcw_ψ_σ.aestronglyMeasurable]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
          (Eventually.of_forall hpt_ψ_σ))).trans_eq
          (ENNReal.toReal_ofReal (add_nonneg hε₁_0 (mul_nonneg hσ.le hA₅_nn)))
      have hlp_φ_σ : lpInfNorm (fun ξ : Plane ↦
          ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ≤ ε₂_0 + σ * B₇ := by
        rw [lpInfNorm_def, eLpNorm_exponent_top hcw_φ_σ.aestronglyMeasurable]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
          (Eventually.of_forall hpt_φ_σ))).trans_eq
          (ENNReal.toReal_ofReal (add_nonneg hε₂_0 (mul_nonneg hσ.le hB₇_nn)))
      let ε₁_σ := ε₁_0 + σ * A₅
      let ε₂_σ := ε₂_0 + σ * B₇
      have hsum_σ_ε0 : ε₁_σ + ε₂_σ ≤ ε₀ :=
        calc ε₁_σ + ε₂_σ = (ε₁_0 + ε₂_0) + σ * (A₅ + B₇) := by dsimp only [ε₁_σ, ε₂_σ]; ring
          _ ≤ ε₀ / 2 + ε₀ / 2 := add_le_add hsm0 hσ_small
          _ = ε₀ := add_halves ε₀
      have hsm_σ : lpInfNorm (fun ξ : Plane ↦
            ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) +
          lpInfNorm (fun ξ : Plane ↦
            ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ≤ ε₀ :=
        (add_le_add hlp_ψ_σ hlp_φ_σ).trans hsum_σ_ε0
      refine ⟨hm_ψ_σ, hm_φ_σ, hsm_σ, fun {ψ_σ φ_σ ψ φ} hsol_σ hsol_0 t ht ↦ ?_⟩
      have hε₁_σ : 0 ≤ ε₁_σ := add_nonneg hε₁_0 (mul_nonneg hσ.le hA₅_nn)
      have hε₂_σ : 0 ≤ ε₂_σ := add_nonneg hε₂_0 (mul_nonneg hσ.le hB₇_nn)
      have hsum_σ_Msp : ε₁_σ + ε₂_σ ≤ M_sp_v := hsum_σ_ε0.trans (min_le_left _ _)
      have hsum_σ_Rv : K_sp_v * (ε₁_σ + ε₂_σ) ≤ R_visc := by
        have h1 : ε₁_σ + ε₂_σ ≤ R_visc / (2 * K_sp_v) :=
          hsum_σ_ε0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        calc K_sp_v * (ε₁_σ + ε₂_σ) ≤ K_sp_v * (R_visc / (2 * K_sp_v)) :=
              mul_le_mul_of_nonneg_left h1 hKsp_v.le
          _ = R_visc / 2 := by field_simp [hKsp_v.ne']
          _ ≤ R_visc := half_le_self hR_visc.le
      have hψ0_b_σ (ξ : Plane) : (1 + ‖ξ‖) ^ 3 * ‖fourierHatReal ψ₀ ξ‖ ≤ ε₁_σ :=
        (hψH_pt3 ξ).trans (le_add_of_nonneg_right (mul_nonneg hσ.le hA₅_nn))
      have hφT_b_σ (ξ : Plane) :
          (1 + ‖ξ‖) ^ 3 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖fourierHatReal φT ξ‖) ≤ ε₂_σ := by
        have h := hpt_φ_σ ξ
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (ppos ξ 3).le (by positivity))] at h
        rwa [mul_assoc] at h
      obtain ⟨⟨p_σ, hpσ_norm, _, _, _, _, hpσ_bvp, hpσ_moser5⟩, huniq_σ⟩ :=
        hfp_v hσ.le hT (fourierHatReal ψ₀) (fourierHatReal φT)
          hψH_cont.aestronglyMeasurable hφH_cont.aestronglyMeasurable hψH_cs hφH_cs
          hε₁_σ hε₂_σ hsum_σ_Msp hψ0_b_σ hφT_b_σ
      have hpσ_Rv : ‖p_σ‖ ≤ R_visc := hpσ_norm.trans hsum_σ_Rv
      have hsum_0_Msp : ε₁_0 + ε₂_0 ≤ M_sp_v := hsm_full.trans (min_le_left _ _)
      have hsum_0_Rv : K_sp_v * (ε₁_0 + ε₂_0) ≤ R_visc := by
        have h1 : ε₁_0 + ε₂_0 ≤ R_visc / (2 * K_sp_v) :=
          hsm_full.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        calc K_sp_v * (ε₁_0 + ε₂_0) ≤ K_sp_v * (R_visc / (2 * K_sp_v)) :=
              mul_le_mul_of_nonneg_left h1 hKsp_v.le
          _ = R_visc / 2 := by field_simp [hKsp_v.ne']
          _ ≤ R_visc := half_le_self hR_visc.le
      obtain ⟨⟨p_0, hp0_norm, _, _, _, _, hp0_bvp, _⟩, huniq_0⟩ :=
        hfp_v le_rfl hT (fourierHatReal ψ₀) (fourierHatReal φT)
          hψH_cont.aestronglyMeasurable hφH_cont.aestronglyMeasurable hψH_cs hφH_cs
          hε₁_0 hε₂_0 hsum_0_Msp hψH_pt3
          (fun ξ ↦ by simpa only [zero_mul, add_zero] using hφH_pt3 ξ)
      have hp0_Rv : ‖p_0‖ ≤ R_visc := hp0_norm.trans hsum_0_Rv
      -- Identify (ψ_σ, φ_σ) on [0, T] with p_σ
      rcases hsol_σ with ⟨_, ψHat_σ, φHat_σ, _, _, hcont_σ, hode_σ, h0_σ, hT_σ, hint_σ, hbd_σ,
        hrec1_σ, hrec2_σ⟩
      let sΦ_σ_w : Plane → ℝ → ℂ := fun ν s ↦ ((‖ν‖ + σ * ‖ν‖ ^ 2 : ℝ) : ℂ) * φHat_σ ν s
      let gHat_σ : Plane → ℝ → ComplexPlane :=
        fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat_σ ν s)
      have hrm_σ : Measurable (fun ξ : Plane ↦ ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (continuous_norm.add (continuous_const.mul (continuous_norm.pow 2))).measurable
      let q_σ : ViscousFourierPair c_v T := ofViscPairSliceSum ψHat_σ sΦ_σ_w
        (fun ξ ↦ ((continuous_apply 0).comp_continuousOn (hcont_σ ξ)).congr fun _ _ ↦ rfl)
        (fun ξ ↦ continuousOn_const.mul
          (((continuous_apply 1).comp_continuousOn (hcont_σ ξ)).congr fun _ _ ↦ rfl))
        (fun s hs ↦ (hint_σ s hs).1.aestronglyMeasurable)
        (fun s hs ↦ hrm_σ.aestronglyMeasurable.mul (hint_σ s hs).2.1.aestronglyMeasurable)
        hR_visc.le (fun s hs ξ ↦ by
          dsimp only [sΦ_σ_w]
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (add_nonneg (norm_nonneg ξ) (mul_nonneg hσ.le (sq_nonneg ‖ξ‖)))]
          exact hbd_σ s hs ξ)
      have hqσ_gphi (ν : Plane) {s : ℝ} (hs : s ∈ Icc 0 T) :
          viscPairGradPhi σ q_σ ν s = gHat_σ ν s := by
        rw [viscPairGradPhi_apply]; split_ifs with hν
        · subst hν; ext j; simp [gHat_σ]
        · ext j; dsimp only [gHat_σ]
          rw [viscPairScaledPhi_ofViscPairSliceSum ν hs]; dsimp only [sΦ_σ_w]
          have hrne : (((‖ν‖ + σ * ‖ν‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr
            (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hν) (mul_nonneg hσ.le (sq_nonneg ‖ν‖))).ne'
          rw [← mul_assoc (((‖ν‖ + σ * ‖ν‖ ^ 2 : ℝ) : ℂ))⁻¹, inv_mul_cancel₀ hrne, one_mul]
      obtain ⟨hcqσ0, hcqσ1, hcqσ2, _, _, _, _, _, _⟩ :=
        nl_pair_lipschitz_and_reg hc_v.le ρm ρbar cPsiSq (viscPairToInviscid hσ.le q_σ)
          (viscPairToInviscid hσ.le q_σ) le_rfl le_rfl
      rw [pairPsi_viscPairToInviscid, pairGradPhi_viscPairToInviscid] at hcqσ0 hcqσ1 hcqσ2
      let F1qσ := nl1Hat ρm ρbar (viscPairPsi q_σ) (viscPairGradPhi σ q_σ)
      let F2qσ := nl2HatGen ρm ρbar cPsiSq (viscPairPsi q_σ) (viscPairGradPhi σ q_σ)
      have hcqσF1 (ξ : Plane) : ContinuousOn (F1qσ ξ) (Icc 0 T) :=
        (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hcqσ0 ξ)).add
          ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hcqσ1 ξ))).congr
          fun _ _ ↦ by simp only [F1qσ, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
      have hqσ_traj (ξ : Plane) (s : ℝ) (hs : s ∈ Icc 0 T) :
          ![ψHat_σ ξ s, φHat_σ ξ s] =
            ![viscousInhomogPsi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT) F1qσ F2qσ ξ s,
              viscousInhomogPhi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT) F1qσ F2qσ
                ξ s] :=
        (viscousInhomog_solves_ode_and_bvp hρ₀ hρ hσ.le hT (fourierHatReal ψ₀)
          (fourierHatReal φT) (hcqσF1 ξ) (hcqσ2 ξ)).2.2.2.2
          (fun u ↦ ![ψHat_σ ξ u, φHat_σ ξ u]) (hcont_σ ξ) (fun u hu ↦ by
            have hu_cc : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le⟩
            obtain ⟨h1, h2⟩ := nl_slice_congr_van (ψ₁ := ψHat_σ) (ψ₂ := viscPairPsi q_σ)
              (g₁ := gHat_σ) (g₂ := viscPairGradPhi σ q_σ) ρm ρbar cPsiSq
              (fun ν ↦ (viscPairPsi_ofViscPairSliceSum ν hu_cc).symm)
              (fun ν ↦ (hqσ_gphi ν hu_cc).symm) ξ
            dsimp only [F1qσ, F2qσ]
            rw [← h1, ← h2]; exact hode_σ ξ u hu) (h0_σ ξ) (hT_σ ξ) s hs
      have hqσ_traj0 (ξ : Plane) (s : ℝ) (hs : s ∈ Icc 0 T) :
          ψHat_σ ξ s = viscousInhomogPsi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT)
            F1qσ F2qσ ξ s := by
        simpa using congr_fun (hqσ_traj ξ s hs) 0
      have hqσ_traj1 (ξ : Plane) (s : ℝ) (hs : s ∈ Icc 0 T) :
          φHat_σ ξ s = viscousInhomogPhi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT)
            F1qσ F2qσ ξ s := by
        simpa using congr_fun (hqσ_traj ξ s hs) 1
      have hqσ_eq_pσ : q_σ = p_σ := huniq_σ (norm_ofViscPairSliceSum_le.trans hRv_le_fp)
        (hpσ_Rv.trans hRv_le_fp)
        (fun ξ s hs ↦ ⟨(viscPairPsi_ofViscPairSliceSum ξ hs).trans (hqσ_traj0 ξ s hs),
          (viscPairScaledPhi_ofViscPairSliceSum ξ hs).trans
            (by dsimp only [sΦ_σ_w]; rw [hqσ_traj1 ξ s hs])⟩) hpσ_bvp
      -- Identify (ψ, φ) on [0, T] with p_0
      rcases hsol_0 with ⟨_, ψHat_0, φHat_0, _, _, hcont_0, hode_0, h0_0, hT_0, hint_0, hbd_0,
        hrec1_0, hrec2_0⟩
      obtain ⟨p_i, hpi_norm, _, _, hpi_sp, hpi_bvp⟩ := hfp_i hT (fourierHatReal ψ₀)
        (fourierHatReal φT) hψH_cont.aestronglyMeasurable hφH_cont.aestronglyMeasurable
        hψH_cs hφH_cs hε₁_0 hε₂_0 hsm_i_Msp hψH_pt3 hφH_pt3
      let gHat_0 : Plane → ℝ → ComplexPlane :=
        fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat_0 ν s)
      have hg0_m (s : ℝ) (hs : s ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ gHat_0 ξ s) volume := by
        have hξm (j : Fin 2) : Measurable (fun ξ : Plane ↦ (ξ j : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
        have hcont_lp : Continuous (fun v : ℂ × ℂ ↦ WithLp.toLp 2 ![v.1, v.2]) :=
          (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp (continuous_pi fun j ↦ by
            fin_cases j <;> [exact continuous_fst; exact continuous_snd])
        exact (hcont_lp.comp_aestronglyMeasurable
          ((((measurable_const (a := I)).mul (hξm 0)).aestronglyMeasurable.mul
              (hint_0 s hs).2.1.aestronglyMeasurable).prodMk
            (((measurable_const (a := I)).mul (hξm 1)).aestronglyMeasurable.mul
              (hint_0 s hs).2.1.aestronglyMeasurable))).congr
          (Eventually.of_forall fun ξ ↦ by ext j; fin_cases j <;> simp [gHat_0])
      let q_i : WeightedFourierPair c_i T := ofPairSliceSum ψHat_0 gHat_0
        (fun ξ ↦ ((continuous_apply 0).comp_continuousOn (hcont_0 ξ)).congr fun _ _ ↦ rfl)
        (fun ξ ↦ ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp_continuousOn
          (continuousOn_pi.mpr fun _ ↦ continuousOn_const.mul
            (((continuous_apply 1).comp_continuousOn (hcont_0 ξ)).congr fun _ _ ↦ rfl))).congr
          fun _ _ ↦ rfl)
        (fun s hs ↦ (hint_0 s hs).1.aestronglyMeasurable) hg0_m hR_inv.le
        (fun s hs ξ ↦ by rw [norm_gmul]; exact hbd_0 s hs ξ)
      obtain ⟨hcqi0, hcqi1, hcqi2, _, _, _, _, _, _⟩ :=
        nl_pair_lipschitz_and_reg (nonlinearDecayRate_pos hρ₀ hρ).le ρm ρbar cPsiSq q_i q_i
          le_rfl le_rfl
      let F1qi := nl1Hat ρm ρbar (pairPsi q_i) (pairGradPhi q_i)
      let F2qi := nl2HatGen ρm ρbar cPsiSq (pairPsi q_i) (pairGradPhi q_i)
      have hcqiF1 (ξ : Plane) : ContinuousOn (F1qi ξ) (Icc 0 T) :=
        (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hcqi0 ξ)).add
          ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hcqi1 ξ))).congr
          fun _ _ ↦ by simp only [F1qi, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
      have hqi_traj (ξ : Plane) (s : ℝ) (hs : s ∈ Icc 0 T) :
          ![ψHat_0 ξ s, φHat_0 ξ s] =
            ![inhomogFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) F1qi F2qi ξ s,
              inhomogFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) F1qi F2qi ξ s] :=
        (inhomogFourier_solves_ode_and_bvp hρ₀ hρ hT (fourierHatReal ψ₀) (fourierHatReal φT)
          (hcqiF1 ξ) (hcqi2 ξ)).2.2.2.2 (fun u ↦ ![ψHat_0 ξ u, φHat_0 ξ u]) (hcont_0 ξ)
          (fun u hu ↦ by
            have hu_cc : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le⟩
            obtain ⟨h1, h2⟩ := nl_slice_congr_van (ψ₁ := ψHat_0) (ψ₂ := pairPsi q_i)
              (g₁ := gHat_0) (g₂ := pairGradPhi q_i) ρm ρbar cPsiSq
              (fun ν ↦ (pairPsi_ofPairSliceSum ν hu_cc).symm)
              (fun ν ↦ (pairGradPhi_ofPairSliceSum ν hu_cc).symm) ξ
            dsimp only [F1qi, F2qi]
            rw [← h1, ← h2]; exact hode_0 ξ u hu) (h0_0 ξ) (hT_0 ξ) s hs
      have hqi_traj0 (ξ : Plane) (s : ℝ) (hs : s ∈ Icc 0 T) :
          ψHat_0 ξ s = inhomogFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT)
            F1qi F2qi ξ s := by
        simpa using congr_fun (hqi_traj ξ s hs) 0
      have hqi_traj1 (ξ : Plane) (s : ℝ) (hs : s ∈ Icc 0 T) :
          φHat_0 ξ s = inhomogFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT)
            F1qi F2qi ξ s := by
        simpa using congr_fun (hqi_traj ξ s hs) 1
      have hqi_eq_pi : q_i = p_i := huniq_i hT (fourierHatReal ψ₀) (fourierHatReal φT)
        hψH_cont.aestronglyMeasurable hφH_cont.aestronglyMeasurable (add_nonneg hε₁_0 hε₂_0)
        (fun ξ ↦ (hψH_pt3 ξ).trans (le_add_of_nonneg_right hε₂_0))
        (fun ξ ↦ (hφH_pt3 ξ).trans (le_add_of_nonneg_left hε₁_0))
        norm_ofPairSliceSum_le (hpi_norm.trans hsm_i_Rinv)
        (fun ξ s hs ↦ ⟨(pairPsi_ofPairSliceSum ξ hs).trans (hqi_traj0 ξ s hs),
          (pairGradPhi_ofPairSliceSum ξ hs).trans
            (by ext j; dsimp only [gHat_0]; rw [hqi_traj1 ξ s hs])⟩) hpi_bvp
      have hbd0_Rv (s : ℝ) (hs : s ∈ Icc 0 T) (ξ : Plane) :
          (1 + ‖ξ‖) ^ 3 * (‖ψHat_0 ξ s‖ + ‖((‖ξ‖ + 0 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * φHat_0 ξ s‖) ≤
            R_visc * fbDecayWeight c_v T ξ s := by
        have hpsi_s : ψHat_0 ξ s = pairPsi p_i ξ s := by
          rw [← hqi_eq_pi]; exact (pairPsi_ofPairSliceSum ξ hs).symm
        have hg_s : gHat_0 ξ s = pairGradPhi p_i ξ s := by
          rw [← hqi_eq_pi]; exact (pairGradPhi_ofPairSliceSum ξ hs).symm
        have hnorm_phi : ‖((‖ξ‖ + 0 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * φHat_0 ξ s‖ = ‖pairGradPhi p_i ξ s‖ := by
          rw [zero_mul, add_zero, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg ξ), ← norm_gmul ξ (φHat_0 ξ s), ← hg_s]
        rw [hpsi_s, hnorm_phi]
        have hw1 : fbSplitWeight c_i T ε₁_0 ε₂_0 ξ s ≤
            (ε₁_0 + ε₂_0) * fbDecayWeight c_i T ξ s := by
          rw [fbSplitWeight_apply, fbDecayWeight_def, add_mul, mul_add, mul_add]
          exact add_le_add (le_add_of_nonneg_right (mul_nonneg hε₁_0 (Real.exp_nonneg _)))
            (le_add_of_nonneg_left (mul_nonneg hε₂_0 (Real.exp_nonneg _)))
        have hw2 : fbDecayWeight c_i T ξ s ≤ fbDecayWeight c_v T ξ s := by
          rw [fbDecayWeight_def, fbDecayWeight_def]
          exact add_le_add
            (Real.exp_le_exp.mpr (by
              simpa only [neg_mul] using neg_le_neg
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (norm_nonneg ξ))
                  hs.1)))
            (Real.exp_le_exp.mpr (by
              simpa only [neg_mul] using neg_le_neg
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (norm_nonneg ξ))
                  (sub_nonneg.mpr hs.2))))
        exact (hpi_sp s hs ξ).trans ((mul_le_mul_of_nonneg_left hw1 hKsp_i.le).trans
          (by rw [← mul_assoc]
              exact mul_le_mul hsm_i_Rv hw2 (fbDecayWeight_nonneg _ _ _ _) hR_visc.le))
      let sΦ_0_w : Plane → ℝ → ℂ := fun ν s ↦ ((‖ν‖ + 0 * ‖ν‖ ^ 2 : ℝ) : ℂ) * φHat_0 ν s
      have hrm_0 : Measurable (fun ξ : Plane ↦ ((‖ξ‖ + 0 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (continuous_norm.add (continuous_const.mul (continuous_norm.pow 2))).measurable
      let q_0 : ViscousFourierPair c_v T := ofViscPairSliceSum ψHat_0 sΦ_0_w
        (fun ξ ↦ ((continuous_apply 0).comp_continuousOn (hcont_0 ξ)).congr fun _ _ ↦ rfl)
        (fun ξ ↦ continuousOn_const.mul
          (((continuous_apply 1).comp_continuousOn (hcont_0 ξ)).congr fun _ _ ↦ rfl))
        (fun s hs ↦ (hint_0 s hs).1.aestronglyMeasurable)
        (fun s hs ↦ hrm_0.aestronglyMeasurable.mul (hint_0 s hs).2.1.aestronglyMeasurable)
        hR_visc.le hbd0_Rv
      have hq0_gphi (ν : Plane) {s : ℝ} (hs : s ∈ Icc 0 T) :
          viscPairGradPhi 0 q_0 ν s = gHat_0 ν s := by
        rw [viscPairGradPhi_apply]; split_ifs with hν
        · subst hν; ext j; simp [gHat_0]
        · ext j; dsimp only [gHat_0]
          rw [viscPairScaledPhi_ofViscPairSliceSum ν hs]; dsimp only [sΦ_0_w]
          have hrne : (((‖ν‖ + 0 * ‖ν‖ ^ 2 : ℝ) : ℂ)) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (by rw [zero_mul, add_zero]; exact (norm_pos_iff.mpr hν).ne')
          rw [← mul_assoc (((‖ν‖ + 0 * ‖ν‖ ^ 2 : ℝ) : ℂ))⁻¹, inv_mul_cancel₀ hrne, one_mul]
      obtain ⟨hcq0_0, hcq0_1, hcq0_2, _, _, _, _, _, _⟩ :=
        nl_pair_lipschitz_and_reg hc_v.le ρm ρbar cPsiSq (viscPairToInviscid le_rfl q_0)
          (viscPairToInviscid le_rfl q_0) le_rfl le_rfl
      rw [pairPsi_viscPairToInviscid, pairGradPhi_viscPairToInviscid] at hcq0_0 hcq0_1 hcq0_2
      let F1q0 := nl1Hat ρm ρbar (viscPairPsi q_0) (viscPairGradPhi 0 q_0)
      let F2q0 := nl2HatGen ρm ρbar cPsiSq (viscPairPsi q_0) (viscPairGradPhi 0 q_0)
      have hcq0F1 (ξ : Plane) : ContinuousOn (F1q0 ξ) (Icc 0 T) :=
        (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hcq0_0 ξ)).add
          ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hcq0_1 ξ))).congr
          fun _ _ ↦ by simp only [F1q0, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
      have hq0_traj (ξ : Plane) (s : ℝ) (hs : s ∈ Icc 0 T) :
          ![ψHat_0 ξ s, φHat_0 ξ s] =
            ![viscousInhomogPsi ρm ρbar 0 T (fourierHatReal ψ₀) (fourierHatReal φT) F1q0 F2q0 ξ s,
              viscousInhomogPhi ρm ρbar 0 T (fourierHatReal ψ₀) (fourierHatReal φT) F1q0 F2q0
                ξ s] :=
        (viscousInhomog_solves_ode_and_bvp hρ₀ hρ le_rfl hT (fourierHatReal ψ₀)
          (fourierHatReal φT) (hcq0F1 ξ) (hcq0_2 ξ)).2.2.2.2
          (fun u ↦ ![ψHat_0 ξ u, φHat_0 ξ u]) (hcont_0 ξ) (fun u hu ↦ by
            have hu_cc : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le⟩
            obtain ⟨h1, h2⟩ := nl_slice_congr_van (ψ₁ := ψHat_0) (ψ₂ := viscPairPsi q_0)
              (g₁ := gHat_0) (g₂ := viscPairGradPhi 0 q_0) ρm ρbar cPsiSq
              (fun ν ↦ (viscPairPsi_ofViscPairSliceSum ν hu_cc).symm)
              (fun ν ↦ (hq0_gphi ν hu_cc).symm) ξ
            rw [linearSymbolSigma_zero_visc]
            dsimp only [F1q0, F2q0]
            rw [← h1, ← h2]; exact hode_0 ξ u hu) (h0_0 ξ) (hT_0 ξ) s hs
      have hq0_traj0 (ξ : Plane) (s : ℝ) (hs : s ∈ Icc 0 T) :
          ψHat_0 ξ s = viscousInhomogPsi ρm ρbar 0 T (fourierHatReal ψ₀) (fourierHatReal φT)
            F1q0 F2q0 ξ s := by
        simpa using congr_fun (hq0_traj ξ s hs) 0
      have hq0_traj1 (ξ : Plane) (s : ℝ) (hs : s ∈ Icc 0 T) :
          φHat_0 ξ s = viscousInhomogPhi ρm ρbar 0 T (fourierHatReal ψ₀) (fourierHatReal φT)
            F1q0 F2q0 ξ s := by
        simpa using congr_fun (hq0_traj ξ s hs) 1
      have hq0_eq_p0 : q_0 = p_0 := huniq_0 (norm_ofViscPairSliceSum_le.trans hRv_le_fp)
        (hp0_Rv.trans hRv_le_fp)
        (fun ξ s hs ↦ ⟨(viscPairPsi_ofViscPairSliceSum ξ hs).trans (hq0_traj0 ξ s hs),
          (viscPairScaledPhi_ofViscPairSliceSum ξ hs).trans
            (by dsimp only [sΦ_0_w]; rw [hq0_traj1 ξ s hs])⟩) hp0_bvp
      -- Upgrade p_σ's a.e. k=5 Moser bound to pointwise everywhere (`∀ ξ : Plane`)
      have hψ0_5_M5 (ξ : Plane) : (1 + ‖ξ‖) ^ 5 * ‖fourierHatReal ψ₀ ξ‖ ≤ M₅ :=
        (hψH_pt5 ξ).trans (le_max_left _ _)
      have hφT_5_M5 (ξ : Plane) :
          (1 + ‖ξ‖) ^ 5 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖fourierHatReal φT ξ‖) ≤ M₅ := by
        have hpow : (1 + ‖ξ‖) ^ 5 * (‖ξ‖ + σ * ‖ξ‖ ^ 2) ≤ 2 * (1 + ‖ξ‖) ^ 7 := by
          have h1 : ‖ξ‖ + σ * ‖ξ‖ ^ 2 ≤ 2 * (1 + ‖ξ‖) ^ 2 := by
            have hσ2 : σ * ‖ξ‖ ^ 2 ≤ 1 * ‖ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hσ_le_one (sq_nonneg ‖ξ‖)
            exact (add_le_add le_rfl hσ2).trans (sub_nonneg.mp (by
              rw [show 2 * (1 + ‖ξ‖) ^ 2 - (‖ξ‖ + 1 * ‖ξ‖ ^ 2) =
                2 + 3 * ‖ξ‖ + ‖ξ‖ ^ 2 by ring]; positivity))
          calc (1 + ‖ξ‖) ^ 5 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)
              ≤ (1 + ‖ξ‖) ^ 5 * (2 * (1 + ‖ξ‖) ^ 2) :=
                mul_le_mul_of_nonneg_left h1 (ppos ξ 5).le
            _ = 2 * (1 + ‖ξ‖) ^ 7 := by ring
        calc (1 + ‖ξ‖) ^ 5 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖fourierHatReal φT ξ‖)
            = ((1 + ‖ξ‖) ^ 5 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) * ‖fourierHatReal φT ξ‖ := by ring
          _ ≤ (2 * (1 + ‖ξ‖) ^ 7) * ‖fourierHatReal φT ξ‖ :=
              mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          _ = 2 * ((1 + ‖ξ‖) ^ 7 * ‖fourierHatReal φT ξ‖) := by ring
          _ ≤ 2 * B₇ := mul_le_mul_of_nonneg_left (hφH_pt7 ξ) zero_le_two
          _ ≤ M₅ := le_max_right _ _
      have hae5 := hpσ_moser5 hM₅ hψ0_5_M5 hφT_5_M5
      have hM5_fp_nn : 0 ≤ M5_fp := mul_nonneg hK₅.le hM₅
      have hψσ_ae5 (s : ℝ) (hs : s ∈ Icc 0 T) : ∀ᵐ ξ ∂volume,
          (1 + ‖ξ‖) ^ 5 * ‖viscPairPsi p_σ ξ s‖ ≤ M5_fp * fbDecayWeight c_v T ξ s := by
        filter_upwards [hae5 s hs] with ξ hξ
        exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
          (ppos ξ 5).le).trans hξ
      have hgσ_ae5 (s : ℝ) (hs : s ∈ Icc 0 T) : ∀ᵐ ξ ∂volume,
          (1 + ‖ξ‖) ^ 5 * ‖viscPairGradPhi σ p_σ ξ s‖ ≤ M5_fp * fbDecayWeight c_v T ξ s := by
        filter_upwards [hae5 s hs] with ξ hξ
        exact (mul_le_mul_of_nonneg_left
          ((norm_viscPairGradPhi_le hσ.le p_σ ξ s).trans (le_add_of_nonneg_left (norm_nonneg _)))
          (ppos ξ 5).le).trans hξ
      obtain ⟨h5_f0, h5_f1, h5_f2⟩ := hnl5_pwb hc_v.le hM5_fp_nn
        ((weightedFourierENorm_le_of_ae_bound
          (fun _ hs ↦ aestronglyMeasurable_viscPairPsi p_σ hs) hψσ_ae5).trans_lt
          ENNReal.ofReal_lt_top)
        (weightedFourierNorm_le_of_ae_bound hM5_fp_nn
          (fun _ hs ↦ aestronglyMeasurable_viscPairPsi p_σ hs) hψσ_ae5)
        ((weightedFourierENorm_le_of_ae_bound
          (fun _ hs ↦ aestronglyMeasurable_viscPairGradPhi σ p_σ hs) hgσ_ae5).trans_lt
          ENNReal.ofReal_lt_top)
        (weightedFourierNorm_le_of_ae_bound hM5_fp_nn
          (fun _ hs ↦ aestronglyMeasurable_viscPairGradPhi σ p_σ hs) hgσ_ae5)
      let M_nl5 : ℝ := 2 * (C_nl5 * M5_fp * (1 + M5_fp) ^ 3)
      have hM_nl5_nn : 0 ≤ M_nl5 := by dsimp [M_nl5]; positivity
      have hpσ_pt5 (s : ℝ) (hs : s ∈ Icc 0 T) (ξ : Plane) :
          (1 + ‖ξ‖) ^ 5 * (‖viscPairPsi p_σ ξ s‖ + ‖viscPairScaledPhi p_σ ξ s‖) ≤
            B₅ * fbDecayWeight c_v T ξ s := by
        have hS5_pt {ν : Plane} (hν : ν ≠ 0) {t' : ℝ} (ht' : t' ∈ Icc 0 T) :
            (1 + ‖ν‖) ^ 5 * ‖viscousDuhamelS1 ρm ρbar σ
                (nl1Hat ρm ρbar (viscPairPsi p_σ) (viscPairGradPhi σ p_σ))
                (nl2HatGen ρm ρbar cPsiSq (viscPairPsi p_σ) (viscPairGradPhi σ p_σ)) ν t'‖ ≤
              (K_D * M_nl5) * fbSplitWeight c_v T 1 1 ν t' ∧
            (1 + ‖ν‖) ^ 5 * ‖viscousDuhamelS2 ρm ρbar σ T
                (nl1Hat ρm ρbar (viscPairPsi p_σ) (viscPairGradPhi σ p_σ))
                (nl2HatGen ρm ρbar cPsiSq (viscPairPsi p_σ) (viscPairGradPhi σ p_σ)) ν t'‖ ≤
              (K_D * M_nl5) * fbSplitWeight c_v T 1 1 ν t' := by
          refine viscousDuhamel_fbSplitWeight_le hρ₀ hρ hσ.le zero_le_one zero_le_one hM_nl5_nn
            hν ht' (Eventually.of_forall fun u hu ↦ ?_) (Eventually.of_forall fun u hu ↦ ?_)
          · rw [fbSplitWeight_one_one]
            have htri : ‖nl1Hat ρm ρbar (viscPairPsi p_σ) (viscPairGradPhi σ p_σ) ν u‖ ≤
                (‖ν‖ + σ * ‖ν‖ ^ 2) *
                  (‖nl1Flux0 ρm ρbar (viscPairPsi p_σ) (viscPairGradPhi σ p_σ) ν u‖ +
                    ‖nl1Flux1 ρm ρbar (viscPairPsi p_σ) (viscPairGradPhi σ p_σ) ν u‖) :=
              (norm_nl1Hat_le _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_right
                (le_add_of_nonneg_right (by positivity)) (by positivity))
            calc (1 + ‖ν‖) ^ 5 * ‖nl1Hat ρm ρbar (viscPairPsi p_σ) (viscPairGradPhi σ p_σ) ν u‖
                ≤ (‖ν‖ + σ * ‖ν‖ ^ 2) * ((1 + ‖ν‖) ^ 5 *
                    ‖nl1Flux0 ρm ρbar (viscPairPsi p_σ) (viscPairGradPhi σ p_σ) ν u‖ +
                    (1 + ‖ν‖) ^ 5 *
                    ‖nl1Flux1 ρm ρbar (viscPairPsi p_σ) (viscPairGradPhi σ p_σ) ν u‖) :=
                  (mul_le_mul_of_nonneg_left htri (ppos ν 5).le).trans_eq (by ring)
              _ ≤ (‖ν‖ + σ * ‖ν‖ ^ 2) * ((M_nl5 / 2) * fbDecayWeight c_v T ν u +
                    (M_nl5 / 2) * fbDecayWeight c_v T ν u) :=
                  mul_le_mul_of_nonneg_left (add_le_add
                    ((pwb_le h5_f0 hu ν).trans_eq (by dsimp [M_nl5]; ring))
                    ((pwb_le h5_f1 hu ν).trans_eq (by dsimp [M_nl5]; ring))) (by positivity)
              _ = M_nl5 * (‖ν‖ + σ * ‖ν‖ ^ 2) * fbDecayWeight c_v T ν u := by ring
          · rw [fbSplitWeight_one_one]
            exact (pwb_le h5_f2 hu ν).trans (mul_le_mul_of_nonneg_right
              (by dsimp [M_nl5]; exact le_mul_of_one_le_left (pwb_nn h5_f2) one_le_two)
              (fbDecayWeight_nonneg c_v T ν u))
        have hinh := viscous_duhamel_to_inhomog_fbSplit_le (ξ := ξ) hρ₀ hρ hσ.le hT hM₅ hM₅
          zero_le_one zero_le_one (mul_nonneg hKD.le hM_nl5_nn) 5 (nl1Hat_zero_freq _ _ _ _)
          hψ0_5_M5 hφT_5_M5 hs
          (fun hν ↦ (hS5_pt hν ⟨hT.le, le_rfl⟩).1) (fun hν ↦ (hS5_pt hν ⟨le_rfl, hT.le⟩).2)
          (fun hν ↦ (hS5_pt hν hs).1) (fun hν ↦ (hS5_pt hν hs).2)
        have hwM : fbSplitWeight c_v T M₅ M₅ ξ s = M₅ * fbDecayWeight c_v T ξ s := by
          rw [fbSplitWeight_apply, fbDecayWeight_def]; ring
        rw [(hpσ_bvp ξ s hs).1, (hpσ_bvp ξ s hs).2, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (add_nonneg (norm_nonneg ξ) (mul_nonneg hσ.le (sq_nonneg ‖ξ‖)))]
        rw [hwM, fbSplitWeight_one_one] at hinh
        exact hinh.trans_eq (by dsimp [B₅, M_nl5]; ring)
      have hF10_eq : F1q0 = nl1Hat ρm ρbar (viscPairPsi p_0) (viscPairGradPhi 0 p_0) := by
        dsimp only [F1q0]; rw [hq0_eq_p0]
      have hF20_eq : F2q0 = nl2HatGen ρm ρbar cPsiSq (viscPairPsi p_0) (viscPairGradPhi 0 p_0) := by
        dsimp only [F2q0]; rw [hq0_eq_p0]
      exact vanishing_diff_step hρ₀ hρ hσ hT hB₅ hRv_Knl
        (by dsimp only [C_rate, C_err, C_S, Q, K₀, K_D, CP, c_v]
            exact le_add_of_nonneg_right zero_le_one)
        p_σ p_0 hpσ_Rv hp0_Rv hpσ_pt5
        hcont_σ hode_σ h0_σ hT_σ hint_σ hrec1_σ hrec2_σ hint_0 hrec1_0 hrec2_0
        (fun ξ s hs ↦ by rw [← hqσ_eq_pσ]; exact (viscPairPsi_ofViscPairSliceSum ξ hs).symm)
        (fun ξ s hs ↦ by rw [← hqσ_eq_pσ, viscPairScaledPhi_ofViscPairSliceSum ξ hs])
        (fun ν s hs ↦ by rw [← hqσ_eq_pσ]; exact hqσ_gphi ν hs)
        (fun ξ s hs ↦ by rw [← hq0_eq_p0]; exact (viscPairPsi_ofViscPairSliceSum ξ hs).symm)
        (fun ν s hs ↦ by rw [← hq0_eq_p0]; exact hq0_gphi ν hs)
        (fun ξ s hs ↦ by have h := hq0_traj ξ s hs; rwa [hF10_eq, hF20_eq] at h) ht

/-! ### Theorem 1.3 and Generalized Hughes PDE corollary -/

/-- **Theorem 1.3** (`\label{voices}`, `\eqref{viscoNL2}`, `\eqref{viscoNLinf}`,
`PaperStabGMP.tex:358-389`):
Nonlinear viscous stability and uniform-on-$[0, T]$ $(L^2 \cap L^\infty)(\mathbb{R}^2)$
vanishing-viscosity convergence as $\sigma \to 0^+$ when $0 < \bar{\rho} < \rho_m / 2$:
1. Uniformly in $\sigma > 0$ and $T > 0$, small data in the viscous Fourier norm admit a unique
   solution $(\psi_\sigma, \varphi_\sigma)$ satisfying `\eqref{viscoNL2}` and `\eqref{viscoNLinf}`
   and spatial real-analyticity on $(0, T)$.
2. If additionally $(1 + \|\xi\|)^5 \hat{\psi}_0 \in L^\infty(\mathbb{R}^2)$ and
   $(1 + \|\xi\|)^7 \hat{\varphi}_T \in L^\infty(\mathbb{R}^2)$, then
   $(\psi_\sigma, \varphi_\sigma)$ converges to the unique inviscid Theorem 1.2 solution
   $(\psi, \varphi)$ at quantitative rate $O(\sigma)$ and hence
   $\sup_{t \in [0, T]} (\|\psi_\sigma(t) - \psi(t)\|_{L^2 \cap L^\infty} +
   \|\nabla \varphi_\sigma(t) - \nabla \varphi(t)\|_{L^2 \cap L^\infty}) \to 0$ as
   $\sigma \to 0^+$. -/
theorem viscous_stability_and_vanishing_viscosity {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar)
    (hρ : ρbar < ρm / 2) :
    ∃ ε₀ > 0, ∃ K > 0, ∃ R_visc > 0, ∃ R_inv > 0,
      (∀ {σ T : ℝ}, 0 < σ → 0 < T → ∀ {ψ₀ φT : Plane → ℝ},
        Continuous ψ₀ → Integrable ψ₀ volume →
        Differentiable ℝ φT → Integrable φT volume →
        MemLp (fun ξ : Plane ↦
          ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) ∞ volume →
        MemLp (fun ξ : Plane ↦
          ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ∞ volume →
        lpInfNorm (fun ξ : Plane ↦
            ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) +
          lpInfNorm (fun ξ : Plane ↦
            ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ≤ ε₀ →
        ∃! pair : (Plane → ℝ → ℝ) × (Plane → ℝ → ℝ),
          (∀ x t, t ∉ Icc 0 T → pair.1 x t = 0 ∧ pair.2 x t = 0) ∧
          IsFourierViscousSol ρm ρbar R_visc σ T ψ₀ φT pair.1 pair.2 ∧
          (∀ t ∈ Ioo 0 T, AnalyticOnNhd ℝ (fun x ↦ pair.1 x t) Set.univ ∧
            AnalyticOnNhd ℝ (fun x ↦ pair.2 x t) Set.univ) ∧
          (∀ t ∈ Icc 0 T,
            MemLp (fun x ↦ pair.1 x t) 2 volume ∧ MemLp (fun x ↦ pair.1 x t) ∞ volume ∧
            MemLp (gradient fun x ↦ pair.2 x t) 2 volume ∧
            MemLp (gradient fun x ↦ pair.2 x t) ∞ volume ∧
            MemLp (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) 2 volume ∧
            MemLp (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) ∞ volume ∧
            lpTwoNorm (fun x ↦ pair.1 x t) + lpTwoNorm (gradient fun x ↦ pair.2 x t) +
                lpTwoNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) ≤
              K * (lpInfNorm (fun ξ : Plane ↦
                  ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) / (1 + t) +
                lpInfNorm (fun ξ : Plane ↦
                  ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) / (1 + T - t)) ∧
            lpInfNorm (fun x ↦ pair.1 x t) + lpInfNorm (gradient fun x ↦ pair.2 x t) +
                lpInfNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) ≤
              K * (lpInfNorm (fun ξ : Plane ↦
                  ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) / (1 + t) ^ 2 +
                lpInfNorm (fun ξ : Plane ↦
                  ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) /
                  (1 + T - t) ^ 2))) ∧
      (∀ {ψ₀ φT : Plane → ℝ},
        Continuous ψ₀ → Integrable ψ₀ volume →
        Differentiable ℝ φT → Integrable φT volume → Integrable (fderiv ℝ φT) volume →
        MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ∞ volume →
        MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) ∞ volume →
        lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) +
          lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) ≤ ε₀ / 2 →
        MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 5 • fourierHatReal ψ₀ ξ) ∞ volume →
        MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 7 • fourierHatReal φT ξ) ∞ volume →
        ∃ σ₀ > 0, ∃ C_rate > 0, ∀ {T : ℝ}, 0 < T →
          (∃! pair0 : (Plane → ℝ → ℝ) × (Plane → ℝ → ℝ),
            (∀ x t, t ∉ Icc 0 T → pair0.1 x t = 0 ∧ pair0.2 x t = 0) ∧
            IsFourierNonlinearInviscidSol ρm ρbar R_inv T ψ₀ φT pair0.1 pair0.2 ∧
            (∀ t ∈ Ioo 0 T, AnalyticOnNhd ℝ (fun x ↦ pair0.1 x t) Set.univ ∧
              AnalyticOnNhd ℝ (fun x ↦ pair0.2 x t) Set.univ) ∧
            (∀ t ∈ Icc 0 T,
              MemLp (fun x ↦ pair0.1 x t) 2 volume ∧ MemLp (fun x ↦ pair0.1 x t) ∞ volume ∧
              MemLp (gradient fun x ↦ pair0.2 x t) 2 volume ∧
              MemLp (gradient fun x ↦ pair0.2 x t) ∞ volume ∧
              lpTwoNorm (fun x ↦ pair0.1 x t) + lpTwoNorm (gradient fun x ↦ pair0.2 x t) ≤
                K * (lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) / (1 + t) +
                  lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) /
                    (1 + T - t)) ∧
              lpInfNorm (fun x ↦ pair0.1 x t) + lpInfNorm (gradient fun x ↦ pair0.2 x t) ≤
                K * (lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) /
                    (1 + t) ^ 2 +
                  lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) /
                    (1 + T - t) ^ 2))) ∧
          (∀ {σ : ℝ}, σ ∈ Ioo 0 σ₀ →
            MemLp (fun ξ : Plane ↦
              ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) ∞ volume ∧
            MemLp (fun ξ : Plane ↦
              ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ∞ volume ∧
            lpInfNorm (fun ξ : Plane ↦
                ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) +
              lpInfNorm (fun ξ : Plane ↦
                ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ≤ ε₀ ∧
            ∀ {ψ_σ φ_σ ψ φ : Plane → ℝ → ℝ},
              IsFourierViscousSol ρm ρbar R_visc σ T ψ₀ φT ψ_σ φ_σ →
              IsFourierNonlinearInviscidSol ρm ρbar R_inv T ψ₀ φT ψ φ →
              ∀ t ∈ Icc 0 T,
                lpTwoCapInfNorm (fun x ↦ ψ_σ x t - ψ x t) +
                  lpTwoCapInfNorm
                    (fun x ↦ gradient (fun y ↦ φ_σ y t) x - gradient (fun y ↦ φ y t) x) ≤
                  C_rate * σ) ∧
          (∀ {ψ φ : Plane → ℝ → ℝ} (fam : ℝ → (Plane → ℝ → ℝ) × (Plane → ℝ → ℝ)),
            IsFourierNonlinearInviscidSol ρm ρbar R_inv T ψ₀ φT ψ φ →
            (∀ᶠ σ in 𝓝[>] 0,
              IsFourierViscousSol ρm ρbar R_visc σ T ψ₀ φT (fam σ).1 (fam σ).2) →
            Tendsto (fun σ : ℝ ↦ sSup ((fun t : ℝ ↦
              lpTwoCapInfNorm (fun x ↦ (fam σ).1 x t - ψ x t) +
                lpTwoCapInfNorm
                  (fun x ↦ gradient (fun y ↦ (fam σ).2 y t) x - gradient (fun y ↦ φ y t) x)) ''
              Icc 0 T)) (𝓝[>] 0) (𝓝 0))) := by
  obtain ⟨ε₀, hε₀, K, hK, R_visc, hRv, R_inv, hRi, hpart1, hpart2⟩ :=
    viscous_vanishing_rate_gen hρ₀ hρ (1 / (2 * saturation ρm ρbar))
  refine ⟨ε₀, hε₀, K, hK, R_visc, hRv, R_inv, hRi, ?_, ?_⟩
  · intro σ T hσ hT ψ₀ φT hψc hψi hdφ hφi hψm hφm hsm
    simpa only [isFourierViscousSol_iff_gen] using
      hpart1 hσ hT hψc hψi hdφ hφi hψm hφm hsm
  · intro ψ₀ φT hψc hψi hdφ hφi hφ' hψm3 hφm3 hsm0 hψm5 hφm7
    obtain ⟨σ₀, hσ₀, C_rate, hCr, hvan⟩ :=
      hpart2 hψc hψi hdφ hφi hφ' hψm3 hφm3 hsm0 hψm5 hφm7
    refine ⟨σ₀, hσ₀, C_rate, hCr, fun {T} hT ↦ ?_⟩
    obtain ⟨hinv_ex, hrate_all⟩ := hvan hT
    refine ⟨by simpa only [isFourierNonlinearInviscidSol_iff_gen] using hinv_ex,
      fun {σ} hσ_mem ↦ ?_, fun {ψ φ} fam hsol0 hfam ↦ ?_⟩
    · obtain ⟨hm1, hm2, hsm_s, hr⟩ := hrate_all hσ_mem
      refine ⟨hm1, hm2, hsm_s, fun hsol_s hsol_0 t ht ↦ hr
        ((isFourierViscousSol_iff_gen _ _ _ _ _ _ _ _ _).mp hsol_s)
        ((isFourierNonlinearInviscidSol_iff_gen _ _ _ _ _ _ _ _).mp hsol_0) t ht⟩
    · have hsol0_g := (isFourierNonlinearInviscidSol_iff_gen _ _ _ _ _ _ _ _).mp hsol0
      let g : ℝ → ℝ := fun σ ↦ sSup ((fun t : ℝ ↦
        lpTwoCapInfNorm (fun x ↦ (fam σ).1 x t - ψ x t) +
          lpTwoCapInfNorm
            (fun x ↦ gradient (fun y ↦ (fam σ).2 y t) x - gradient (fun y ↦ φ y t) x)) ''
        Icc 0 T)
      have hev : ∀ᶠ σ in 𝓝[>] 0, 0 ≤ g σ ∧ g σ ≤ C_rate * σ := by
        filter_upwards [Ioo_mem_nhdsGT hσ₀, hfam] with σ hσ_mem hsol_s
        have hsol_g := (isFourierViscousSol_iff_gen _ _ _ _ _ _ _ _ _).mp hsol_s
        have hpt := (hrate_all hσ_mem).2.2.2 hsol_g hsol0_g
        have hbdd : BddAbove ((fun t : ℝ ↦
            lpTwoCapInfNorm (fun x ↦ (fam σ).1 x t - ψ x t) +
              lpTwoCapInfNorm
                (fun x ↦ gradient (fun y ↦ (fam σ).2 y t) x - gradient (fun y ↦ φ y t) x)) ''
            Icc 0 T) := ⟨C_rate * σ, by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht⟩
        have h0_nn : 0 ≤ lpTwoCapInfNorm (fun x ↦ (fam σ).1 x 0 - ψ x 0) +
            lpTwoCapInfNorm
              (fun x ↦ gradient (fun y ↦ (fam σ).2 y 0) x - gradient (fun y ↦ φ y 0) x) := by
          rw [lpTwoCapInfNorm_def, lpTwoCapInfNorm_def]
          positivity [lpTwoNorm_nonneg (fun x ↦ (fam σ).1 x 0 - ψ x 0),
            lpInfNorm_nonneg (fun x ↦ (fam σ).1 x 0 - ψ x 0),
            lpTwoNorm_nonneg (fun x ↦ gradient (fun y ↦ (fam σ).2 y 0) x -
              gradient (fun y ↦ φ y 0) x),
            lpInfNorm_nonneg (fun x ↦ gradient (fun y ↦ (fam σ).2 y 0) x -
              gradient (fun y ↦ φ y 0) x)]
        exact ⟨h0_nn.trans (le_csSup hbdd (mem_image_of_mem _ ⟨le_rfl, hT.le⟩)),
          csSup_le ((nonempty_Icc.mpr hT.le).image _) (by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht)⟩
      have htend_rhs : Tendsto (fun σ : ℝ ↦ C_rate * σ) (𝓝[>] 0) (𝓝 0) := by
        have hcont : Continuous (fun σ : ℝ ↦ C_rate * σ) := continuous_const.mul continuous_id'
        simpa only [mul_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      exact squeeze_zero' (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2) htend_rhs

/-- Exact Generalized Hughes PDE vanishing-viscosity corollary (`IsGHSystemSol`, $\beta = 2$) around
$(\bar{\rho}, x_0 / f(\bar{\rho}))$ using the exact HJB $\psi^2$ coefficient
$1 / (2 f(\bar{\rho})^2)$ (`PaperStabGMP.tex:214`). -/
theorem viscous_ghSystem_vanishing_viscosity {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    ∃ ε₀ > 0, ∀ {ψ₀ φT : Plane → ℝ},
      Continuous ψ₀ → Integrable ψ₀ volume →
      Differentiable ℝ φT → Integrable φT volume → Integrable (fderiv ℝ φT) volume →
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ∞ volume →
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) ∞ volume →
      lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) +
        lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) ≤ ε₀ / 2 →
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 5 • fourierHatReal ψ₀ ξ) ∞ volume →
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 7 • fourierHatReal φT ξ) ∞ volume →
      ∃ σ₀ > 0, ∃ C_rate > 0, ∀ {T : ℝ}, 0 < T →
        ∃ (ψ φ : Plane → ℝ → ℝ),
          IsGHSystemSol ρm 0 T (fun x ↦ ρbar + ψ₀ x)
            (fun x ↦ x 0 / saturation ρm ρbar + φT x)
            (fun x t ↦ ρbar + ψ x t) (fun x t ↦ x 0 / saturation ρm ρbar + φ x t) ∧
          (∀ t ∈ Ioo 0 T, AnalyticOnNhd ℝ (fun x ↦ ψ x t) Set.univ ∧
            AnalyticOnNhd ℝ (fun x ↦ φ x t) Set.univ) ∧
          (∀ t ∈ Icc 0 T,
            MemLp (fun x ↦ ψ x t) 2 volume ∧ MemLp (fun x ↦ ψ x t) ∞ volume ∧
            MemLp (gradient fun x ↦ φ x t) 2 volume ∧
            MemLp (gradient fun x ↦ φ x t) ∞ volume) ∧
          ∀ {σ : ℝ}, σ ∈ Ioo 0 σ₀ →
            ∃ (ψ_σ φ_σ : Plane → ℝ → ℝ),
              IsGHSystemSol ρm σ T (fun x ↦ ρbar + ψ₀ x)
                (fun x ↦ x 0 / saturation ρm ρbar + φT x)
                (fun x t ↦ ρbar + ψ_σ x t) (fun x t ↦ x 0 / saturation ρm ρbar + φ_σ x t) ∧
              (∀ t ∈ Ioo 0 T, AnalyticOnNhd ℝ (fun x ↦ ψ_σ x t) Set.univ ∧
                AnalyticOnNhd ℝ (fun x ↦ φ_σ x t) Set.univ) ∧
              ∀ t ∈ Icc 0 T,
                MemLp (fun x ↦ ψ_σ x t) 2 volume ∧ MemLp (fun x ↦ ψ_σ x t) ∞ volume ∧
                MemLp (gradient fun x ↦ φ_σ x t) 2 volume ∧
                MemLp (gradient fun x ↦ φ_σ x t) ∞ volume ∧
                MemLp (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ φ_σ y t) x) 2 volume ∧
                MemLp (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ φ_σ y t) x) ∞ volume ∧
                MemLp (fun x ↦ ψ_σ x t - ψ x t) 2 volume ∧
                MemLp (fun x ↦ ψ_σ x t - ψ x t) ∞ volume ∧
                MemLp (fun x ↦ gradient (fun y ↦ φ_σ y t) x - gradient (fun y ↦ φ y t) x)
                  2 volume ∧
                MemLp (fun x ↦ gradient (fun y ↦ φ_σ y t) x - gradient (fun y ↦ φ y t) x)
                  ∞ volume ∧
                lpTwoCapInfNorm (fun x ↦ ψ_σ x t - ψ x t) +
                  lpTwoCapInfNorm
                    (fun x ↦ gradient (fun y ↦ φ_σ y t) x - gradient (fun y ↦ φ y t) x) ≤
                  C_rate * σ := by
  have hf : saturation ρm ρbar ≠ 0 := by rw [saturation_def]; linarith
  obtain ⟨ε₀, hε₀, _, _, R_visc, _, R_inv, _, hpart1, hpart2⟩ :=
    viscous_vanishing_rate_gen hρ₀ hρ (1 / (2 * saturation ρm ρbar ^ 2))
  refine ⟨ε₀, hε₀, fun {ψ₀ φT} hψc hψi hdφ hφi hφ' hψm3 hφm3 hsm0 hψm5 hφm7 ↦ ?_⟩
  obtain ⟨σ₀, hσ₀, C_rate, hCr, hvan⟩ :=
    hpart2 hψc hψi hdφ hφi hφ' hψm3 hφm3 hsm0 hψm5 hφm7
  refine ⟨σ₀, hσ₀, C_rate, hCr, fun {T} hT ↦ ?_⟩
  obtain ⟨⟨⟨ψ, φ⟩, ⟨_, hsol0, hana0, hdec0⟩, _⟩, hrate_all⟩ := hvan hT
  refine ⟨ψ, φ, isGHSystemSol_of_gen hf hsol0.1, hana0, fun t ht ↦ ?_, fun {σ} hσ_mem ↦ ?_⟩
  · exact ⟨(hdec0 t ht).1, (hdec0 t ht).2.1, (hdec0 t ht).2.2.1, (hdec0 t ht).2.2.2.1⟩
  · obtain ⟨hm1, hm2, hsm_s, hr⟩ := hrate_all hσ_mem
    obtain ⟨⟨ψ_σ, φ_σ⟩, ⟨_, hsol_s, hana_s, hdec_s⟩, _⟩ :=
      hpart1 hσ_mem.1 hT hψc hψi hdφ hφi hm1 hm2 hsm_s
    refine ⟨ψ_σ, φ_σ, isGHSystemSol_of_gen hf hsol_s.1, hana_s, fun t ht ↦ ?_⟩
    have h0 := hdec0 t ht
    have hs := hdec_s t ht
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
      hs.1.sub h0.1, hs.2.1.sub h0.2.1, hs.2.2.1.sub h0.2.2.1, hs.2.2.2.1.sub h0.2.2.2.1,
      hr hsol_s hsol0 t ht⟩

/-- Non-vacuity witness for Theorem 1.3: for every $\varepsilon_0 > 0$, there exist smooth non-zero
radial Gaussian perturbations $\psi_0 \neq 0$ and $\varphi_T \neq 0$ satisfying all regularity,
smallness, and higher-order ($k = 5, 7$) Fourier decay hypotheses of
`viscous_stability_and_vanishing_viscosity`. -/
theorem exists_nonzero_viscous_vanishing_data {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ψ₀ φT : Plane → ℝ,
      ψ₀ ≠ 0 ∧ φT ≠ 0 ∧
      Continuous ψ₀ ∧ Integrable ψ₀ volume ∧
      Differentiable ℝ φT ∧ Integrable φT volume ∧ Integrable (fderiv ℝ φT) volume ∧
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ∞ volume ∧
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) ∞ volume ∧
      lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) +
        lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) ≤ ε₀ / 2 ∧
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 5 • fourierHatReal ψ₀ ξ) ∞ volume ∧
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 7 • fourierHatReal φT ξ) ∞ volume := by
  let C3 : ℝ := (4 * ((3 + 1 : ℕ) : ℝ)) ^ 3 * Real.exp 1 / (4 * Real.pi)
  let C4 : ℝ := (4 * ((4 + 1 : ℕ) : ℝ)) ^ 4 * Real.exp 1 / (4 * Real.pi)
  have hC3 : 0 < C3 := by dsimp [C3]; positivity
  have hC4 : 0 < C4 := by dsimp [C4]; positivity
  let δ : ℝ := ε₀ / (4 * (C3 + C4))
  have hδ : 0 < δ := div_pos hε₀ (by positivity)
  let g := gaussianPerturb δ
  have hg_cont : Continuous g := (contDiff_gaussianPerturb δ).continuous
  have hg_diff : Differentiable ℝ g := (contDiff_gaussianPerturb δ).differentiable (by simp)
  have hg_int : Integrable g volume := integrable_gaussianPerturb δ
  have hg_fderiv : Integrable (fderiv ℝ g) volume := integrable_fderiv_gaussianPerturb δ
  obtain ⟨_, _, hm3, hlp3⟩ := gaussianPerturb_fourier_pow_bound hδ.le 3
  obtain ⟨_, hpt4, _, _⟩ := gaussianPerturb_fourier_pow_bound hδ.le 4
  obtain ⟨_, _, hm5, _⟩ := gaussianPerturb_fourier_pow_bound hδ.le 5
  obtain ⟨_, _, hm7, _⟩ := gaussianPerturb_fourier_pow_bound hδ.le 7
  have hcw_grad : Continuous (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad g ξ) :=
    ((continuous_const.add continuous_norm).pow 3).smul (continuous_fourierHatGrad hg_fderiv)
  have hpt_grad (ξ : Plane) : ‖(1 + ‖ξ‖) ^ 3 • fourierHatGrad g ξ‖ ≤ δ * C4 := by
    rw [norm_smul, Real.norm_of_nonneg (ppos ξ 3).le,
      norm_fourierHatGrad_eq hg_int hg_diff hg_fderiv ξ]
    have hle : (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖fourierHatReal g ξ‖) ≤
        (1 + ‖ξ‖) ^ 4 * ‖fourierHatReal g ξ‖ := by
      rw [show (1 + ‖ξ‖) ^ 4 = (1 + ‖ξ‖) ^ 3 * (1 + ‖ξ‖) by ring]
      nlinarith [ppos ξ 3, norm_nonneg (fourierHatReal g ξ)]
    exact hle.trans (hpt4 ξ)
  have hm_grad : MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad g ξ) ∞ volume :=
    memLp_top_of_bound hcw_grad.aestronglyMeasurable (δ * C4) (Eventually.of_forall hpt_grad)
  have hlp_grad : lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad g ξ) ≤ δ * C4 := by
    rw [lpInfNorm_def, eLpNorm_exponent_top hcw_grad.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
      (Eventually.of_forall hpt_grad))).trans_eq (ENNReal.toReal_ofReal (mul_nonneg hδ.le hC4.le))
  have hlp3' : lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal g ξ) ≤ δ * C3 := hlp3
  have hsum : δ * C3 + δ * C4 = ε₀ / 4 := by
    dsimp [δ]
    have hne : C3 + C4 ≠ 0 := (add_pos hC3 hC4).ne'
    field_simp [hne]
  refine ⟨g, g, gaussianPerturb_ne_zero hδ.ne', gaussianPerturb_ne_zero hδ.ne',
    hg_cont, hg_int, hg_diff, hg_int, hg_fderiv, hm3, hm_grad, ?_, hm5, hm7⟩
  linarith [hlp3', hlp_grad, hsum, hε₀]

end Papers.arxiv_2310_06449
