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

public import Papers.arxiv_2310_06449.NonlinearFixedPoint

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Inviscid Fixed Point with Separated Split-Exponential Decay

Propagation of the separated `(ε₁, ε₂)` forward-backward split weight `fbSplitWeight` through
the nonlinear Duhamel contraction map and existence of the conjugate-symmetric fixed point
`inviscidFixedPointPair` satisfying `\eqref{NL2}` / `\eqref{NLinf}` (`arXiv:2310.06449v1`,
Section 3.3).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_06449

open Complex Filter Matrix MeasureTheory Metric Real Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real Topology WeightedFourierSpace

private lemma fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma pinv_zero_mulVec (ρm ρbar : ℝ) (z : ℂ) (j : Fin 2) :
    (eigenMatrixInv ρm ρbar 0 *ᵥ ![0, z]) j = 0 := by
  simp [eigenMatrixInv_apply, mulVec, dotProduct]
private lemma star_mul_c (a b : ℂ) : star (a * b) = star a * star b := by
  rw [star_mul, mul_comm]
private lemma abs_c_le (ξ : Plane) (j : Fin 2) : |ξ j| ≤ ‖ξ‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
private lemma ppos (ξ : Plane) (k : ℕ) : 0 < (1 + ‖ξ‖) ^ k :=
  pow_pos (by linarith [norm_nonneg ξ]) k
private lemma norm_gmul (ξ : Plane) (z : ℂ) :
    ‖WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) * z)‖ = ‖ξ‖ * ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, plane_norm_sq]; ring

private lemma nl1Hat_pair_outside {c T : ℝ} (ρm ρbar : ℝ) (q : WeightedFourierPair c T)
    (ξ : Plane) {s : ℝ} (hs : s ∉ Icc 0 T) :
    nl1Hat ρm ρbar (pairPsi q) (pairGradPhi q) ξ s = 0 := by
  have h1 (ν : Plane) : pairPsi q ν s = 0 := by
    rw [pairPsi_apply, WeightedFourierSpace.toFun_eq_zero_of_not_mem _ _ hs]; rfl
  have h2 (ν : Plane) (j : Fin 2) : pairGradPhi q ν s j = 0 := by
    rw [pairGradPhi_apply, WeightedFourierSpace.toFun_eq_zero_of_not_mem _ _ hs]; rfl
  simp only [nl1Hat_apply, nl1Flux0_apply, nl1Flux1_apply, freqConv_apply, h1, h2,
    mul_zero, add_zero, integral_zero]

private lemma nl2HatGen_pair_outside {c T : ℝ} (ρm ρbar cPsiSq : ℝ) (q : WeightedFourierPair c T)
    (ξ : Plane) {s : ℝ} (hs : s ∉ Icc 0 T) :
    nl2HatGen ρm ρbar cPsiSq (pairPsi q) (pairGradPhi q) ξ s = 0 := by
  have h1 (ν : Plane) : pairPsi q ν s = 0 := by
    rw [pairPsi_apply, WeightedFourierSpace.toFun_eq_zero_of_not_mem _ _ hs]; rfl
  have h2 (ν : Plane) (j : Fin 2) : pairGradPhi q ν s j = 0 := by
    rw [pairGradPhi_apply, WeightedFourierSpace.toFun_eq_zero_of_not_mem _ _ hs]; rfl
  simp only [nl2HatGen_apply, gradSqHat_apply, freqConv_apply, h1, h2,
    mul_zero, add_zero, integral_zero]

private lemma isClosed_splitBall {c T R K_sp ε₁ ε₂ : ℝ} (hc : 0 < c) :
    IsClosed {p : WeightedFourierPair c T | ‖p‖ ≤ R ∧
      ∀ t ∈ Icc 0 T, ∀ ξ : Plane, (1 + ‖ξ‖) ^ 3 * (‖pairPsi p ξ t‖ + ‖pairGradPhi p ξ t‖) ≤
        K_sp * fbSplitWeight c T ε₁ ε₂ ξ t} := by
  change IsClosed ({p : WeightedFourierPair c T | ‖p‖ ≤ R} ∩
    {p : WeightedFourierPair c T | ∀ t ∈ Icc 0 T, ∀ ξ : Plane,
      (1 + ‖ξ‖) ^ 3 * (‖pairPsi p ξ t‖ + ‖pairGradPhi p ξ t‖) ≤
        K_sp * fbSplitWeight c T ε₁ ε₂ ξ t})
  refine IsClosed.inter
    (isClosed_le (continuous_norm (E := WeightedFourierPair c T)) continuous_const) ?_
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun t ↦ isClosed_iInter fun ht ↦ isClosed_iInter fun ξ ↦
    isClosed_le ?_ continuous_const
  have heval : Continuous (fun p : WeightedFourierPair c T ↦ pairPsi p ξ t) ∧
      Continuous (fun p : WeightedFourierPair c T ↦ pairGradPhi p ξ t) := by
    have hlip {E : Type} [NormedAddCommGroup E] (f : WeightedFourierPair c T → E)
        (hf : ∀ p q, ‖f p - f q‖ ≤ 2 * ‖p - q‖) : Continuous f := by
      rw [Metric.continuous_iff]; intro p ε hε
      refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
      rw [dist_eq_norm] at hq ⊢
      exact (hf q p).trans_lt (by linarith)
    have hw := fbDecayWeight_le_two hc.le ξ ht
    have hp1 : 1 ≤ (1 + ‖ξ‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg ξ])
    refine ⟨hlip (fun p ↦ pairPsi p ξ t) fun p q ↦ ?_,
        hlip (fun p ↦ pairGradPhi p ξ t) fun p q ↦ ?_⟩
    · have hsub := pair_pointwise_sum_le (p - q) ht ξ
      calc ‖pairPsi p ξ t - pairPsi q ξ t‖
          = ‖pairPsi (p - q) ξ t‖ := by rw [pairPsi_sub]; rfl
        _ ≤ ‖pairPsi (p - q) ξ t‖ + ‖pairGradPhi (p - q) ξ t‖ :=
            le_add_of_nonneg_right (norm_nonneg _)
        _ ≤ (1 + ‖ξ‖) ^ 3 * _ := le_mul_of_one_le_left (by positivity) hp1
        _ ≤ ‖p - q‖ * fbDecayWeight c T ξ t := hsub
        _ ≤ ‖p - q‖ * 2 := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
        _ = 2 * ‖p - q‖ := mul_comm _ _
    · have hsub := pair_pointwise_sum_le (p - q) ht ξ
      calc ‖pairGradPhi p ξ t - pairGradPhi q ξ t‖
          = ‖pairGradPhi (p - q) ξ t‖ := by rw [pairGradPhi_sub]; rfl
        _ ≤ ‖pairPsi (p - q) ξ t‖ + ‖pairGradPhi (p - q) ξ t‖ :=
            le_add_of_nonneg_left (norm_nonneg _)
        _ ≤ (1 + ‖ξ‖) ^ 3 * _ := le_mul_of_one_le_left (by positivity) hp1
        _ ≤ ‖p - q‖ * fbDecayWeight c T ξ t := hsub
        _ ≤ ‖p - q‖ * 2 := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
        _ = 2 * ‖p - q‖ := mul_comm _ _
  exact continuous_const.mul (heval.1.norm.add heval.2.norm)

private lemma conj_of_tendsto_iter {ρm ρbar cPsiSq T : ℝ} {hρ₀ : 0 < ρbar} {hρ : ρbar < ρm / 2}
    {hT : 0 < T} {ψ0Hat φTHat : Plane → ℂ} {hψ0_m : AEStronglyMeasurable ψ0Hat volume}
    {hφT_m : AEStronglyMeasurable φTHat volume} (hψ0_c : IsConjSymm ψ0Hat)
    (hφT_c : IsConjSymm φTHat) {M₀ : ℝ} {hM₀ : 0 ≤ M₀}
    {hψ0_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ M₀}
    {hφT_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖φTHat ξ‖) ≤ M₀}
    {pB : WeightedFourierPair (nonlinearDecayRate ρm ρbar) T}
    (hp_tend : Tendsto (fun n ↦ (nonlinearDuhamelMap ρm ρbar cPsiSq T hρ₀ hρ hT ψ0Hat φTHat
      hψ0_m hφT_m hM₀ hψ0_b hφT_b)^[n] 0) atTop (𝓝 pB)) :
    (∀ ξ, ∀ t ∈ Icc 0 T, star (pairPsi pB ξ t) = pairPsi pB (-ξ) t) ∧
      (∀ ξ, ∀ t ∈ Icc 0 T, ∀ j : Fin 2, star (pairGradPhi pB ξ t j) = pairGradPhi pB (-ξ) t j) := by
  let c := nonlinearDecayRate ρm ρbar
  have hc : 0 < c := nonlinearDecayRate_pos hρ₀ hρ
  let map := nonlinearDuhamelMap ρm ρbar cPsiSq T hρ₀ hρ hT ψ0Hat φTHat hψ0_m hφT_m hM₀
    hψ0_b hφT_b
  have hconj_step : ∀ q : WeightedFourierPair c T,
      ((∀ ξ, ∀ t ∈ Icc 0 T, star (pairPsi q ξ t) = pairPsi q (-ξ) t) ∧
       (∀ ξ, ∀ t ∈ Icc 0 T, ∀ j : Fin 2, star (pairGradPhi q ξ t j) = pairGradPhi q (-ξ) t j)) →
      (∀ ξ, ∀ t ∈ Icc 0 T, star (pairPsi (map q) ξ t) = pairPsi (map q) (-ξ) t) ∧
      (∀ ξ, ∀ t ∈ Icc 0 T, ∀ j : Fin 2,
        star (pairGradPhi (map q) ξ t j) = pairGradPhi (map q) (-ξ) t j) := by
    intro q ⟨hq1, hq2⟩
    have hF1 : ∀ ξ s, star (nl1Hat ρm ρbar (pairPsi q) (pairGradPhi q) ξ s) =
        nl1Hat ρm ρbar (pairPsi q) (pairGradPhi q) (-ξ) s := fun ξ s ↦ by
      by_cases hs : s ∈ Icc 0 T
      · exact star_nl1Hat (fun ν ↦ hq1 ν s hs) (fun ν j ↦ hq2 ν s hs j) ξ
      · rw [nl1Hat_pair_outside _ _ q ξ hs, nl1Hat_pair_outside _ _ q (-ξ) hs, star_zero]
    have hF2 : ∀ ξ s, star (nl2HatGen ρm ρbar cPsiSq (pairPsi q) (pairGradPhi q) ξ s) =
        nl2HatGen ρm ρbar cPsiSq (pairPsi q) (pairGradPhi q) (-ξ) s := fun ξ s ↦ by
      by_cases hs : s ∈ Icc 0 T
      · exact star_nl2HatGen (fun ν ↦ hq1 ν s hs) (fun ν j ↦ hq2 ν s hs j) ξ
      · rw [nl2HatGen_pair_outside _ _ _ q ξ hs, nl2HatGen_pair_outside _ _ _ q (-ξ) hs, star_zero]
    have hψ0s : ∀ ξ, star (ψ0Hat ξ) = ψ0Hat (-ξ) := (isConjSymm_iff ψ0Hat).mp hψ0_c
    have hφTs : ∀ ξ, star (φTHat ξ) = φTHat (-ξ) := (isConjSymm_iff φTHat).mp hφT_c
    refine ⟨fun ξ t ht ↦ ?_, fun ξ t ht j ↦ ?_⟩
    · rw [pairPsi_nonlinearDuhamelMap ht, pairPsi_nonlinearDuhamelMap ht]
      exact (star_inhomogFourier hψ0s hφTs hF1 hF2 ξ t).1
    · rw [pairGradPhi_nonlinearDuhamelMap ht, pairGradPhi_nonlinearDuhamelMap ht]
      have hn : ((-ξ) j : ℂ) = -(ξ j : ℂ) := by simp
      have hphi := (star_inhomogFourier (ρm := ρm) (ρbar := ρbar) (T := T) hψ0s hφTs hF1 hF2 ξ t).2
      dsimp only
      simp only [star_mul_c, RCLike.star_def, Complex.conj_I, Complex.conj_ofReal, hn]
      rw [← RCLike.star_def, hphi]; ring
  have hiter_conj : ∀ n : ℕ,
      (∀ ξ, ∀ t ∈ Icc 0 T, star (pairPsi (map^[n] 0) ξ t) = pairPsi (map^[n] 0) (-ξ) t) ∧
      (∀ ξ, ∀ t ∈ Icc 0 T, ∀ j : Fin 2,
        star (pairGradPhi (map^[n] 0) ξ t j) = pairGradPhi (map^[n] 0) (-ξ) t j) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => simpa only [Function.iterate_succ_apply'] using hconj_step _ ih
  refine ⟨fun ξ t ht ↦ ?_, fun ξ t ht j ↦ ?_⟩
  · have hpt (ν : Plane) : Filter.Tendsto (fun n ↦ pairPsi (map^[n] 0) ν t) atTop
        (𝓝 (pairPsi pB ν t)) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_tend (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hsub := pair_pointwise_sum_le (map^[n] 0 - pB) ht ν
      have hw := fbDecayWeight_le_two hc.le ν ht
      have hp1 : 1 ≤ (1 + ‖ν‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg ν])
      have hnorm : ‖pairPsi (map^[n] 0) ν t - pairPsi pB ν t‖ ≤ 2 * ‖map^[n] 0 - pB‖ := by
        calc ‖pairPsi (map^[n] 0) ν t - pairPsi pB ν t‖
            = ‖pairPsi (map^[n] 0 - pB) ν t‖ := by rw [pairPsi_sub]; rfl
          _ ≤ ‖pairPsi (map^[n] 0 - pB) ν t‖ + ‖pairGradPhi (map^[n] 0 - pB) ν t‖ :=
              le_add_of_nonneg_right (norm_nonneg _)
          _ ≤ (1 + ‖ν‖) ^ 3 * (‖pairPsi (map^[n] 0 - pB) ν t‖ +
                ‖pairGradPhi (map^[n] 0 - pB) ν t‖) := le_mul_of_one_le_left (by positivity) hp1
          _ ≤ ‖map^[n] 0 - pB‖ * fbDecayWeight c T ν t := hsub
          _ ≤ ‖map^[n] 0 - pB‖ * 2 := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
          _ = 2 * ‖map^[n] 0 - pB‖ := mul_comm _ _
      have hlt := hN n hn
      rw [dist_eq_norm] at hlt ⊢
      linarith
    exact tendsto_nhds_unique (continuous_star.continuousAt.tendsto.comp (hpt ξ))
      ((hpt (-ξ)).congr fun n ↦ ((hiter_conj n).1 ξ t ht).symm)
  · have hpt (ν : Plane) : Filter.Tendsto (fun n ↦ pairGradPhi (map^[n] 0) ν t j) atTop
        (𝓝 (pairGradPhi pB ν t j)) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_tend (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hsub := pair_pointwise_sum_le (map^[n] 0 - pB) ht ν
      have hw := fbDecayWeight_le_two hc.le ν ht
      have hp1 : 1 ≤ (1 + ‖ν‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg ν])
      have hnorm : ‖pairGradPhi (map^[n] 0) ν t j - pairGradPhi pB ν t j‖ ≤
          2 * ‖map^[n] 0 - pB‖ := by
        calc ‖pairGradPhi (map^[n] 0) ν t j - pairGradPhi pB ν t j‖
            = ‖pairGradPhi (map^[n] 0 - pB) ν t j‖ := by rw [pairGradPhi_sub]; rfl
          _ ≤ ‖pairGradPhi (map^[n] 0 - pB) ν t‖ := PiLp.norm_apply_le _ j
          _ ≤ ‖pairPsi (map^[n] 0 - pB) ν t‖ + ‖pairGradPhi (map^[n] 0 - pB) ν t‖ :=
              le_add_of_nonneg_left (norm_nonneg _)
          _ ≤ (1 + ‖ν‖) ^ 3 * (‖pairPsi (map^[n] 0 - pB) ν t‖ +
                ‖pairGradPhi (map^[n] 0 - pB) ν t‖) := le_mul_of_one_le_left (by positivity) hp1
          _ ≤ ‖map^[n] 0 - pB‖ * fbDecayWeight c T ν t := hsub
          _ ≤ ‖map^[n] 0 - pB‖ * 2 := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
          _ = 2 * ‖map^[n] 0 - pB‖ := mul_comm _ _
      have hlt := hN n hn
      rw [dist_eq_norm] at hlt ⊢
      linarith
    exact tendsto_nhds_unique (continuous_star.continuousAt.tendsto.comp (hpt ξ))
      ((hpt (-ξ)).congr fun n ↦ ((hiter_conj n).2 ξ t ht j).symm)

theorem duhamel_to_inhomog_fbSplit_le {ρm ρbar T ε₁ ε₂ : ℝ} (hρ₀ : 0 < ρbar)
    (hρ : ρbar < ρm / 2) (hT : 0 < T) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {ψ0Hat φTHat : Plane → ℂ} {F1 F2 : Plane → ℝ → ℂ}
    (hF10 : ∀ t, F1 0 t = 0)
    {K₀ : ℝ} (hK₀ : 0 < K₀)
    (hlin : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ (a b : Plane → ℂ) (ξ : Plane),
      ‖linearFourierPsi ρm ρbar T a b ξ t‖ + ‖ξ‖ * ‖linearFourierPhi ρm ρbar T a b ξ t‖ ≤
        K₀ * (Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * t) * ‖a ξ‖ +
          Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * (T - t)) * (‖ξ‖ * ‖b ξ‖)))
    (hψ0 : ∀ ξ, (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ ε₁)
    (hφT : ∀ ξ, (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖φTHat ξ‖) ≤ ε₂)
    {L : ℝ} (hL : 0 ≤ L)
    (hS1 : ∀ t ∈ Icc 0 T, ∀ ξ : Plane,
      (1 + ‖ξ‖) ^ 3 * ‖duhamelS1 ρm ρbar F1 F2 ξ t‖ ≤
        L * fbSplitWeight (nonlinearDecayRate ρm ρbar) T ε₁ ε₂ ξ t)
    (hS2 : ∀ t ∈ Icc 0 T, ∀ ξ : Plane,
      (1 + ‖ξ‖) ^ 3 * ‖duhamelS2 ρm ρbar T F1 F2 ξ t‖ ≤
        L * fbSplitWeight (nonlinearDecayRate ρm ρbar) T ε₁ ε₂ ξ t) :
    let c := nonlinearDecayRate ρm ρbar
    let P_const := eigenMatrixBoundConst ρm ρbar + 1
    let C_S := 2 * (K₀ * P_const + eigenMatrixBoundConst ρm ρbar)
    ∀ t ∈ Icc 0 T, ∀ ξ : Plane,
      (1 + ‖ξ‖) ^ 3 * (‖inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t‖ +
        ‖ξ‖ * ‖inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t‖) ≤
        K₀ * fbSplitWeight c T ε₁ ε₂ ξ t +
          C_S * L * fbSplitWeight c T ε₁ ε₂ ξ t := by
  intro c P_const C_S t ht ξ
  have hc : 0 < c := nonlinearDecayRate_pos hρ₀ hρ
  have hf : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hcθ := thetaLowerConst_pos hρ₀ hρ
  let A : ℝ := saturation ρm ρbar / 2 * (1 / thetaLowerConst ρm ρbar + 2 * ρbar)
  have hA : 0 ≤ A := by positivity
  have hA1 : A + 1 ≤ eigenMatrixBoundConst ρm ρbar := by
    rw [eigenMatrixBoundConst_def]; dsimp [A]
    linarith [mul_nonneg hf.le (by positivity : 0 ≤ 1 / thetaLowerConst ρm ρbar + 2 * ρbar)]
  have hPC : 0 ≤ eigenMatrixBoundConst ρm ρbar := (eigenMatrixBoundConst_pos hρ₀ hρ).le
  have hCS : 0 ≤ C_S := by dsimp [C_S, P_const]; positivity
  have hw_nn (s : ℝ) : 0 ≤ fbSplitWeight c T ε₁ ε₂ ξ s :=
    fbSplitWeight_nonneg hε₁ hε₂ c T ξ s
  have hexp_le1 : Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * t) ≤ Real.exp (-c * ‖ξ‖ * t) := by
    rw [show -linearDecayRate ρm ρbar * ‖ξ‖ * t = -(linearDecayRate ρm ρbar * ‖ξ‖ * t) by ring,
      show -c * ‖ξ‖ * t = -(c * ‖ξ‖ * t) by ring]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (nonlinearDecayRate_le_linearDecayRate hρ₀ hρ) (norm_nonneg ξ))
      ht.1))
  have hexp_le2 : Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * (T - t)) ≤
      Real.exp (-c * ‖ξ‖ * (T - t)) := by
    rw [show -linearDecayRate ρm ρbar * ‖ξ‖ * (T - t) =
        -(linearDecayRate ρm ρbar * ‖ξ‖ * (T - t)) by ring,
      show -c * ‖ξ‖ * (T - t) = -(c * ‖ξ‖ * (T - t)) by ring]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (nonlinearDecayRate_le_linearDecayRate hρ₀ hρ) (norm_nonneg ξ))
      (sub_nonneg.mpr ht.2)))
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hP0 : inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 0 t = ψ0Hat 0 := by
      simp [inhomogFourierPsi_def, hF10]
    have hw0 : fbSplitWeight c T ε₁ ε₂ 0 t = ε₁ + ε₂ := by
      simp [fbSplitWeight_apply]
    simp only [hP0, norm_zero, zero_mul, add_zero, one_pow, one_mul, hw0]
    have hlin1 := hlin ht (fun _ ↦ 1) 0 0
    simp only [linearFourierPsi_def, reduceIte, Pi.zero_apply, norm_zero, mul_zero, zero_mul,
      add_zero, norm_one, mul_one, Real.exp_zero] at hlin1
    have h0 := hψ0 0
    simp only [norm_zero, add_zero, one_pow, one_mul] at h0
    have h1 : ‖ψ0Hat 0‖ ≤ K₀ * (ε₁ + ε₂) :=
      (h0.trans (le_add_of_nonneg_right hε₂)).trans
        ((one_mul (ε₁ + ε₂)).symm.trans_le
          (mul_le_mul_of_nonneg_right hlin1 (add_nonneg hε₁ hε₂)))
    exact h1.trans (le_add_of_nonneg_right (by positivity))
  · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hP01 : ‖eigenMatrix ρm ρbar ξ 0 1‖ ≤ A * ‖ξ‖ := by
      rw [show eigenMatrix ρm ρbar ξ 0 1 = -((saturation ρm ρbar : ℂ) / 2 *
          ((thetaFreq ρm ρbar ξ : ℂ) - 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ))) by
        simp only [eigenMatrix_apply, Fin.isValue, one_ne_zero, reduceIte, eigenVec2_def,
          Matrix.cons_val_zero]; ring,
        norm_neg, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf,
        Complex.norm_ofNat]
      exact (mul_le_mul_of_nonneg_left (norm_theta_pm_two_I_bound hρ₀ hρ ξ).2
        (div_nonneg hf.le zero_le_two)).trans_eq (by dsimp [A]; ring)
    have hP00 : ‖eigenMatrix ρm ρbar ξ 0 0‖ ≤ A * ‖ξ‖ := by
      simp only [eigenMatrix_apply, Fin.isValue, reduceIte, eigenVec1_def, Matrix.cons_val_zero]
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf,
        Complex.norm_ofNat]
      exact (mul_le_mul_of_nonneg_left (norm_theta_pm_two_I_bound hρ₀ hρ ξ).1
        (div_nonneg hf.le zero_le_two)).trans_eq (by dsimp [A]; ring)
    have hinv_cancel (z : ℂ) : ‖ξ‖ * ‖((‖ξ‖ : ℂ))⁻¹ * z‖ = ‖z‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hξpos.le,
        ← mul_assoc, mul_inv_cancel₀ hξpos.ne', one_mul]
    have hw_exp0 : Real.exp (-c * ‖ξ‖ * t) * fbSplitWeight c T ε₁ ε₂ ξ 0 ≤
        2 * fbSplitWeight c T ε₁ ε₂ ξ t := by
      rw [fbSplitWeight_apply, fbSplitWeight_apply]
      have hT0 : T - 0 = T := sub_zero T
      rw [hT0, mul_zero, Real.exp_zero, mul_one, mul_add]
      have h1 : Real.exp (-c * ‖ξ‖ * t) * (ε₂ * Real.exp (-c * ‖ξ‖ * T)) ≤
          ε₂ * Real.exp (-c * ‖ξ‖ * (T - t)) := by
        rw [show Real.exp (-c * ‖ξ‖ * t) * (ε₂ * Real.exp (-c * ‖ξ‖ * T)) =
          ε₂ * (Real.exp (-c * ‖ξ‖ * t) * Real.exp (-c * ‖ξ‖ * T)) by ring, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hε₂
        have hcξ : 0 ≤ c * ‖ξ‖ := mul_nonneg hc.le (norm_nonneg ξ)
        nlinarith [hcξ, ht.1, ht.2]
      have h2 : Real.exp (-c * ‖ξ‖ * t) * ε₁ ≤ ε₁ * Real.exp (-c * ‖ξ‖ * t) := by linarith
      linarith [mul_nonneg hε₁ (Real.exp_nonneg (-c * ‖ξ‖ * t)),
        mul_nonneg hε₂ (Real.exp_nonneg (-c * ‖ξ‖ * (T - t)))]
    have hw_expT : Real.exp (-c * ‖ξ‖ * (T - t)) * fbSplitWeight c T ε₁ ε₂ ξ T ≤
        2 * fbSplitWeight c T ε₁ ε₂ ξ t := by
      rw [fbSplitWeight_apply, fbSplitWeight_apply]
      have hTT : T - T = 0 := sub_self T
      rw [hTT, mul_zero, Real.exp_zero, mul_one, mul_add]
      have h1 : Real.exp (-c * ‖ξ‖ * (T - t)) * (ε₁ * Real.exp (-c * ‖ξ‖ * T)) ≤
          ε₁ * Real.exp (-c * ‖ξ‖ * t) := by
        rw [show Real.exp (-c * ‖ξ‖ * (T - t)) * (ε₁ * Real.exp (-c * ‖ξ‖ * T)) =
          ε₁ * (Real.exp (-c * ‖ξ‖ * (T - t)) * Real.exp (-c * ‖ξ‖ * T)) by ring, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hε₁
        have hcξ : 0 ≤ c * ‖ξ‖ := mul_nonneg hc.le (norm_nonneg ξ)
        nlinarith [hcξ, ht.1, ht.2]
      have h2 : Real.exp (-c * ‖ξ‖ * (T - t)) * ε₂ ≤ ε₂ * Real.exp (-c * ‖ξ‖ * (T - t)) := by
        linarith
      linarith [mul_nonneg hε₁ (Real.exp_nonneg (-c * ‖ξ‖ * t)),
        mul_nonneg hε₂ (Real.exp_nonneg (-c * ‖ξ‖ * (T - t)))]
    have hEψ : (1 + ‖ξ‖) ^ 3 * ‖inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2 ξ‖ ≤
        ε₁ + eigenMatrixBoundConst ρm ρbar * L * fbSplitWeight c T ε₁ ε₂ ξ 0 := by
      rw [inhomogEffPsi0_def]; simp only [hξ, ↓reduceIte]
      have htri : ‖ψ0Hat ξ - eigenMatrix ρm ρbar ξ 0 1 *
          ((‖ξ‖ : ℂ)⁻¹ * duhamelS2 ρm ρbar T F1 F2 ξ 0)‖ ≤
          ‖ψ0Hat ξ‖ + eigenMatrixBoundConst ρm ρbar * ‖duhamelS2 ρm ρbar T F1 F2 ξ 0‖ := by
        refine (norm_sub_le (ψ0Hat ξ) _).trans (add_le_add (le_refl ‖ψ0Hat ξ‖) ?_)
        rw [norm_mul]
        have hm := mul_le_mul_of_nonneg_right hP01
          (norm_nonneg ((‖ξ‖ : ℂ)⁻¹ * duhamelS2 ρm ρbar T F1 F2 ξ 0))
        rw [mul_assoc, hinv_cancel] at hm
        exact hm.trans (mul_le_mul_of_nonneg_right (by linarith : A ≤ eigenMatrixBoundConst ρm ρbar)
          (norm_nonneg _))
      calc (1 + ‖ξ‖) ^ 3 * _
          ≤ (1 + ‖ξ‖) ^ 3 * (‖ψ0Hat ξ‖ + eigenMatrixBoundConst ρm ρbar *
              ‖duhamelS2 ρm ρbar T F1 F2 ξ 0‖) :=
            mul_le_mul_of_nonneg_left htri (ppos ξ 3).le
        _ = (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ + eigenMatrixBoundConst ρm ρbar *
              ((1 + ‖ξ‖) ^ 3 * ‖duhamelS2 ρm ρbar T F1 F2 ξ 0‖) := by ring
        _ ≤ ε₁ + eigenMatrixBoundConst ρm ρbar * (L * fbSplitWeight c T ε₁ ε₂ ξ 0) :=
            add_le_add (hψ0 ξ) (mul_le_mul_of_nonneg_left (hS2 0 ⟨le_rfl, hT.le⟩ ξ) hPC)
        _ = ε₁ + eigenMatrixBoundConst ρm ρbar * L * fbSplitWeight c T ε₁ ε₂ ξ 0 := by ring
    have hEφ : (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖inhomogEffPhiT ρm ρbar φTHat F1 F2 T ξ‖) ≤
        ε₂ + L * fbSplitWeight c T ε₁ ε₂ ξ T := by
      rw [inhomogEffPhiT_def]; simp only [hξ, ↓reduceIte]
      have htri : ‖ξ‖ * ‖φTHat ξ - (‖ξ‖ : ℂ)⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ T‖ ≤
          ‖ξ‖ * ‖φTHat ξ‖ + ‖duhamelS1 ρm ρbar F1 F2 ξ T‖ := by
        calc ‖ξ‖ * ‖φTHat ξ - (‖ξ‖ : ℂ)⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ T‖
            ≤ ‖ξ‖ * (‖φTHat ξ‖ + ‖(‖ξ‖ : ℂ)⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ T‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) hξpos.le
          _ = ‖ξ‖ * ‖φTHat ξ‖ + ‖duhamelS1 ρm ρbar F1 F2 ξ T‖ := by rw [mul_add, hinv_cancel]
      calc (1 + ‖ξ‖) ^ 3 * _
          ≤ (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖φTHat ξ‖ + ‖duhamelS1 ρm ρbar F1 F2 ξ T‖) :=
            mul_le_mul_of_nonneg_left htri (ppos ξ 3).le
        _ = (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖φTHat ξ‖) +
              (1 + ‖ξ‖) ^ 3 * ‖duhamelS1 ρm ρbar F1 F2 ξ T‖ := by ring
        _ ≤ ε₂ + L * fbSplitWeight c T ε₁ ε₂ ξ T := add_le_add (hφT ξ) (hS1 T ⟨hT.le, le_rfl⟩ ξ)
    let Svec := ![((‖ξ‖ : ℂ))⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ t,
      ((‖ξ‖ : ℂ))⁻¹ * duhamelS2 ρm ρbar T F1 F2 ξ t]
    have hPS : (1 + ‖ξ‖) ^ 3 * (‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 0‖ +
        ‖ξ‖ * ‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 1‖) ≤
        2 * eigenMatrixBoundConst ρm ρbar * L * fbSplitWeight c T ε₁ ε₂ ξ t := by
      have hs0 : ‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 0‖ ≤
          A * (‖duhamelS1 ρm ρbar F1 F2 ξ t‖ + ‖duhamelS2 ρm ρbar T F1 F2 ξ t‖) := by
        simp only [Svec, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul (eigenMatrix ρm ρbar ξ 0 0), norm_mul (eigenMatrix ρm ρbar ξ 0 1)]
        have h0 := mul_le_mul_of_nonneg_right hP00
          (norm_nonneg (((‖ξ‖ : ℂ))⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ t))
        have h1 := mul_le_mul_of_nonneg_right hP01
          (norm_nonneg (((‖ξ‖ : ℂ))⁻¹ * duhamelS2 ρm ρbar T F1 F2 ξ t))
        rw [mul_assoc, hinv_cancel] at h0 h1; linarith
      have hs1 : ‖ξ‖ * ‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 1‖ ≤
          ‖duhamelS1 ρm ρbar F1 F2 ξ t‖ + ‖duhamelS2 ρm ρbar T F1 F2 ξ t‖ := by
        simp only [Svec, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          eigenMatrix_apply, one_ne_zero, ↓reduceIte, eigenVec1_def, eigenVec2_def,
          Matrix.cons_val_one, one_mul, Matrix.cons_val_zero]
        have htri := mul_le_mul_of_nonneg_left
          (norm_add_le (((‖ξ‖ : ℂ))⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ t)
            (((‖ξ‖ : ℂ))⁻¹ * duhamelS2 ρm ρbar T F1 F2 ξ t)) hξpos.le
        rw [mul_add, hinv_cancel, hinv_cancel] at htri; exact htri
      have hs_sum : (1 + ‖ξ‖) ^ 3 * (‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 0‖ +
          ‖ξ‖ * ‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 1‖) ≤
          eigenMatrixBoundConst ρm ρbar * ((1 + ‖ξ‖) ^ 3 * ‖duhamelS1 ρm ρbar F1 F2 ξ t‖ +
            (1 + ‖ξ‖) ^ 3 * ‖duhamelS2 ρm ρbar T F1 F2 ξ t‖) := by
        calc (1 + ‖ξ‖) ^ 3 * (‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 0‖ +
              ‖ξ‖ * ‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 1‖)
            ≤ (1 + ‖ξ‖) ^ 3 * ((A + 1) * (‖duhamelS1 ρm ρbar F1 F2 ξ t‖ +
                ‖duhamelS2 ρm ρbar T F1 F2 ξ t‖)) := by
              refine mul_le_mul_of_nonneg_left ?_ (ppos ξ 3).le; linarith
          _ ≤ (1 + ‖ξ‖) ^ 3 * (eigenMatrixBoundConst ρm ρbar *
                (‖duhamelS1 ρm ρbar F1 F2 ξ t‖ + ‖duhamelS2 ρm ρbar T F1 F2 ξ t‖)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA1 (by positivity))
                (ppos ξ 3).le
          _ = eigenMatrixBoundConst ρm ρbar * ((1 + ‖ξ‖) ^ 3 * ‖duhamelS1 ρm ρbar F1 F2 ξ t‖ +
                (1 + ‖ξ‖) ^ 3 * ‖duhamelS2 ρm ρbar T F1 F2 ξ t‖) := by ring
      exact hs_sum.trans ((mul_le_mul_of_nonneg_left (add_le_add (hS1 t ht ξ) (hS2 t ht ξ))
        hPC).trans_eq (by ring))
    let E1 := Real.exp (-c * ‖ξ‖ * t)
    let E2 := Real.exp (-c * ‖ξ‖ * (T - t))
    have hLpart : (1 + ‖ξ‖) ^ 3 * (‖linearFourierPsi ρm ρbar T
          (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2) (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) ξ t‖ +
        ‖ξ‖ * ‖linearFourierPhi ρm ρbar T
          (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2) (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) ξ t‖) ≤
        K₀ * fbSplitWeight c T ε₁ ε₂ ξ t +
          2 * K₀ * P_const * L * fbSplitWeight c T ε₁ ε₂ ξ t := by
      have hlin0 := hlin ht (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2)
        (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) ξ
      have hexp01 : Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * t) *
          ‖inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2 ξ‖ ≤
          E1 * ‖inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2 ξ‖ :=
        mul_le_mul_of_nonneg_right hexp_le1 (norm_nonneg _)
      have hexp02 : Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * (T - t)) *
          (‖ξ‖ * ‖inhomogEffPhiT ρm ρbar φTHat F1 F2 T ξ‖) ≤
          E2 * (‖ξ‖ * ‖inhomogEffPhiT ρm ρbar φTHat F1 F2 T ξ‖) :=
        mul_le_mul_of_nonneg_right hexp_le2 (by positivity)
      have h13 := mul_le_mul_of_nonneg_left
        (hlin0.trans (mul_le_mul_of_nonneg_left (add_le_add hexp01 hexp02) hK₀.le)) (ppos ξ 3).le
      have hb1 : (1 + ‖ξ‖) ^ 3 * (E1 * ‖inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2 ξ‖) ≤
          ε₁ * E1 + 2 * eigenMatrixBoundConst ρm ρbar * L * fbSplitWeight c T ε₁ ε₂ ξ t := by
        rw [show (1 + ‖ξ‖) ^ 3 * (E1 * ‖inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2 ξ‖) =
          E1 * ((1 + ‖ξ‖) ^ 3 * ‖inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2 ξ‖) by ring]
        calc E1 * ((1 + ‖ξ‖) ^ 3 * ‖inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2 ξ‖)
            ≤ E1 * (ε₁ + eigenMatrixBoundConst ρm ρbar * L * fbSplitWeight c T ε₁ ε₂ ξ 0) :=
              mul_le_mul_of_nonneg_left hEψ (Real.exp_nonneg _)
          _ = ε₁ * E1 + eigenMatrixBoundConst ρm ρbar * L * (E1 * fbSplitWeight c T ε₁ ε₂ ξ 0) :=
              by ring
          _ ≤ ε₁ * E1 + eigenMatrixBoundConst ρm ρbar * L * (2 * fbSplitWeight c T ε₁ ε₂ ξ t) :=
              add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hw_exp0 (mul_nonneg hPC hL))
          _ = ε₁ * E1 + 2 * eigenMatrixBoundConst ρm ρbar * L * fbSplitWeight c T ε₁ ε₂ ξ t := by
              ring
      have hb2 : (1 + ‖ξ‖) ^ 3 * (E2 * (‖ξ‖ * ‖inhomogEffPhiT ρm ρbar φTHat F1 F2 T ξ‖)) ≤
          ε₂ * E2 + 2 * L * fbSplitWeight c T ε₁ ε₂ ξ t := by
        rw [show (1 + ‖ξ‖) ^ 3 * (E2 * (‖ξ‖ * ‖inhomogEffPhiT ρm ρbar φTHat F1 F2 T ξ‖)) =
          E2 * ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖inhomogEffPhiT ρm ρbar φTHat F1 F2 T ξ‖)) by ring]
        calc E2 * ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖inhomogEffPhiT ρm ρbar φTHat F1 F2 T ξ‖))
            ≤ E2 * (ε₂ + L * fbSplitWeight c T ε₁ ε₂ ξ T) :=
              mul_le_mul_of_nonneg_left hEφ (Real.exp_nonneg _)
          _ = ε₂ * E2 + L * (E2 * fbSplitWeight c T ε₁ ε₂ ξ T) := by ring
          _ ≤ ε₂ * E2 + L * (2 * fbSplitWeight c T ε₁ ε₂ ξ t) :=
              add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hw_expT hL)
          _ = ε₂ * E2 + 2 * L * fbSplitWeight c T ε₁ ε₂ ξ t := by ring
      calc (1 + ‖ξ‖) ^ 3 * _
          ≤ K₀ * ((1 + ‖ξ‖) ^ 3 * (E1 * ‖inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2 ξ‖) +
              (1 + ‖ξ‖) ^ 3 * (E2 * (‖ξ‖ * ‖inhomogEffPhiT ρm ρbar φTHat F1 F2 T ξ‖))) :=
            h13.trans_eq (by ring)
        _ ≤ K₀ * ((ε₁ * E1 + 2 * eigenMatrixBoundConst ρm ρbar * L * fbSplitWeight c T ε₁ ε₂ ξ t) +
              (ε₂ * E2 + 2 * L * fbSplitWeight c T ε₁ ε₂ ξ t)) :=
            mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hK₀.le
        _ = K₀ * fbSplitWeight c T ε₁ ε₂ ξ t +
              2 * K₀ * P_const * L * fbSplitWeight c T ε₁ ε₂ ξ t := by
            rw [fbSplitWeight_apply]; dsimp [E1, E2, P_const]; ring
    have hfull : (1 + ‖ξ‖) ^ 3 * (‖inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t‖ +
        ‖ξ‖ * ‖inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t‖) ≤
        (1 + ‖ξ‖) ^ 3 * (‖linearFourierPsi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2)
          (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) ξ t‖ +
        ‖ξ‖ * ‖linearFourierPhi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2)
          (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) ξ t‖) +
        (1 + ‖ξ‖) ^ 3 * (‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 0‖ +
          ‖ξ‖ * ‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 1‖) := by
      rw [inhomogFourierPsi_def, inhomogFourierPhi_def]
      simp only [hξ, ↓reduceIte]
      have h1 := norm_add_le (linearFourierPsi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2)
        (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) ξ t) ((eigenMatrix ρm ρbar ξ *ᵥ Svec) 0)
      have h2 := mul_le_mul_of_nonneg_left (norm_add_le
        (linearFourierPhi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2)
          (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) ξ t) ((eigenMatrix ρm ρbar ξ *ᵥ Svec) 1))
        hξpos.le
      nlinarith [ppos ξ 3]
    exact hfull.trans ((add_le_add hLpart hPS).trans_eq (by dsimp [C_S]; ring))

/-- Existence of a fixed point in `WeightedFourierPair (nonlinearDecayRate ρm ρbar) T` satisfying
both `IsConjSymm` and the sharp separated `(ε₁, ε₂)` split-weight estimate
(`PaperStabGMP.tex:1070-1102`, `\eqref{NL2}` / `\eqref{NLinf}` Fourier prerequisite). -/
theorem exists_inviscidFixedPointPair_fbSplitWeight {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar)
    (hρ : ρbar < ρm / 2) (cPsiSq : ℝ) :
    ∃ K_sp > 0, ∃ M_sp > 0, ∀ {T : ℝ}, 0 < T → ∀ (ψ0Hat φTHat : Plane → ℂ),
      AEStronglyMeasurable ψ0Hat volume → AEStronglyMeasurable φTHat volume →
      IsConjSymm ψ0Hat → IsConjSymm φTHat →
      ∀ {ε₁ ε₂ : ℝ}, 0 ≤ ε₁ → 0 ≤ ε₂ → ε₁ + ε₂ ≤ M_sp →
      (∀ ξ, (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ ε₁) →
      (∀ ξ, (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖φTHat ξ‖) ≤ ε₂) →
      ∃ p : WeightedFourierPair (nonlinearDecayRate ρm ρbar) T,
        ‖p‖ ≤ K_sp * (ε₁ + ε₂) ∧
        (∀ ξ, ∀ t ∈ Icc 0 T, star (pairPsi p ξ t) = pairPsi p (-ξ) t) ∧
        (∀ ξ, ∀ t ∈ Icc 0 T, ∀ j : Fin 2,
          star (pairGradPhi p ξ t j) = pairGradPhi p (-ξ) t j) ∧
        (∀ t ∈ Icc 0 T, ∀ ξ : Plane,
          (1 + ‖ξ‖) ^ 3 * (‖pairPsi p ξ t‖ + ‖pairGradPhi p ξ t‖) ≤
            K_sp * fbSplitWeight (nonlinearDecayRate ρm ρbar) T ε₁ ε₂ ξ t) ∧
        (∀ ξ, ∀ t ∈ Icc 0 T, pairPsi p ξ t = inhomogFourierPsi ρm ρbar T ψ0Hat φTHat
            (nl1Hat ρm ρbar (pairPsi p) (pairGradPhi p))
            (nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p)) ξ t ∧
          pairGradPhi p ξ t = WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) *
            inhomogFourierPhi ρm ρbar T ψ0Hat φTHat
              (nl1Hat ρm ρbar (pairPsi p) (pairGradPhi p))
              (nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p)) ξ t)) := by
  obtain ⟨K₀, hK₀, K_nl, hKnl, hmap_bd, hmap_lip⟩ :=
    exists_nonlinearDuhamelMap_consts hρ₀ hρ cPsiSq
  obtain ⟨K₀', hK₀', C₁, hC₁, hlin, hC₁eq⟩ := exists_inviscid_consts hρ₀ hρ
  let c := nonlinearDecayRate ρm ρbar
  have hc : 0 < c := nonlinearDecayRate_pos hρ₀ hρ
  let K_sp : ℝ := 2 * max K₀ K₀'
  let C_S : ℝ := 2 * (K₀' * (eigenMatrixBoundConst ρm ρbar + 1) + eigenMatrixBoundConst ρm ρbar)
  let C_nl : ℝ := C_S * (3 * invEigenMatrixBoundConst ρm ρbar / c) * nlQuarticConst ρm ρbar cPsiSq
  have hCS : 0 < C_S := by
    have := eigenMatrixBoundConst_pos hρ₀ hρ
    exact mul_pos two_pos (by positivity)
  have hCnl : 0 < C_nl := by
    have h1 := invEigenMatrixBoundConst_pos hρ₀ hρ
    have h2 := nlQuarticConst_pos ρm ρbar cPsiSq
    exact mul_pos (mul_pos hCS (div_pos (mul_pos three_pos h1) hc)) h2
  let R₀ : ℝ := min (1 / 2) (min (1 / (6 * K_nl)) (min 1 (1 / (8 * C_nl))))
  let M_sp : ℝ := R₀ / K_sp
  have hKsp : 0 < K_sp := by positivity
  have hR₀ : 0 < R₀ := by positivity
  have hM_sp : 0 < M_sp := div_pos hR₀ hKsp
  refine ⟨K_sp, hKsp, M_sp, hM_sp, fun {T} hT ψ0Hat φTHat hψ0_m hφT_m hψ0_c hφT_c
      {ε₁ ε₂} hε₁ hε₂ hsum hψ0 hφT ↦ ?_⟩
  let S : ℝ := ε₁ + ε₂
  have hS : 0 ≤ S := add_nonneg hε₁ hε₂
  have hψ0_S : ∀ ξ, (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ S := fun ξ ↦ (hψ0 ξ).trans (by linarith)
  have hφT_S : ∀ ξ, (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖φTHat ξ‖) ≤ S := fun ξ ↦ (hφT ξ).trans (by linarith)
  let R : ℝ := K_sp * S
  have hR_nn : 0 ≤ R := mul_nonneg hKsp.le hS
  have hR_le : R ≤ R₀ := by
    calc R = K_sp * S := rfl
      _ ≤ K_sp * M_sp := mul_le_mul_of_nonneg_left hsum hKsp.le
      _ = R₀ := mul_div_cancel₀ _ hKsp.ne'
  have hR_Knl : K_nl * (R + R ^ 2 + R ^ 3) ≤ 1 / 2 := by
    have hR1 : R ≤ 1 / 2 := hR_le.trans (min_le_left _ _)
    have hpoly : R + R ^ 2 + R ^ 3 ≤ 3 * R := by nlinarith [sq_nonneg R]
    have h1 : R ≤ 1 / (6 * K_nl) := hR_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hK_le : K_nl * (3 * R) ≤ 1 / 2 := by
      calc K_nl * (3 * R) ≤ K_nl * (3 * (1 / (6 * K_nl))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 zero_le_three) hKnl.le
        _ = 1 / 2 := by field_simp [hKnl.ne']; ring
    exact (mul_le_mul_of_nonneg_left hpoly hKnl.le).trans hK_le
  let map := nonlinearDuhamelMap ρm ρbar cPsiSq T hρ₀ hρ hT ψ0Hat φTHat hψ0_m hφT_m hS
    hψ0_S hφT_S
  let B : Set (WeightedFourierPair c T) := {p | ‖p‖ ≤ R ∧
    ∀ t ∈ Icc 0 T, ∀ ξ : Plane, (1 + ‖ξ‖) ^ 3 * (‖pairPsi p ξ t‖ + ‖pairGradPhi p ξ t‖) ≤
      K_sp * fbSplitWeight c T ε₁ ε₂ ξ t}
  have hB_comp : IsComplete B := (isClosed_splitBall hc).isComplete
  have hB_zero : (0 : WeightedFourierPair c T) ∈ B :=
    ⟨by simpa using hR_nn, fun t _ ξ ↦ by
      simp only [pairPsi_zero, pairGradPhi_zero, Pi.zero_apply, norm_zero, add_zero, mul_zero]
      exact mul_nonneg hKsp.le (fbSplitWeight_nonneg hε₁ hε₂ c T ξ t)⟩
  have hB_self : Set.MapsTo map B B := fun p ⟨hpR, hp_sp⟩ ↦ by
    refine ⟨?_, fun t ht ξ ↦ ?_⟩
    · have hbd := hmap_bd T hT ψ0Hat φTHat hψ0_m hφT_m hS hψ0_S hφT_S p
      have hp_poly : ‖p‖ ^ 2 + ‖p‖ ^ 3 + ‖p‖ ^ 4 = (‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3) * ‖p‖ := by ring
      have hnl : K_nl * (‖p‖ ^ 2 + ‖p‖ ^ 3 + ‖p‖ ^ 4) ≤ (1 / 2) * R := by
        calc K_nl * (‖p‖ ^ 2 + ‖p‖ ^ 3 + ‖p‖ ^ 4)
            = K_nl * (‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3) * ‖p‖ := by rw [hp_poly, mul_assoc]
          _ ≤ K_nl * (R + R ^ 2 + R ^ 3) * R := by
              have h1 : ‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3 ≤ R + R ^ 2 + R ^ 3 := by gcongr
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hKnl.le) hpR (norm_nonneg p)
                (by positivity)
          _ ≤ (1 / 2) * R := mul_le_mul_of_nonneg_right hR_Knl hR_nn
      have hK0S : K₀ * S ≤ (1 / 2) * R := by
        have hKK : K₀ ≤ K_sp / 2 := by dsimp [K_sp]; linarith [le_max_left K₀ K₀']
        calc K₀ * S ≤ (K_sp / 2) * S := mul_le_mul_of_nonneg_right hKK hS
          _ = (1 / 2) * R := by dsimp [R]; ring
      linarith
    · let F1 := nl1Hat ρm ρbar (pairPsi p) (pairGradPhi p)
      let F2 := nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p)
      let Pinv := eigenMatrixInv ρm ρbar
      have hKS_sp : 0 ≤ K_sp * S := mul_nonneg hKsp.le hS
      have hnl_pt (s : ℝ) (hs : s ∈ Icc 0 T) :
          AEStronglyMeasurable (fun ν ↦ nl1Flux0 ρm ρbar (pairPsi p) (pairGradPhi p) ν s) volume ∧
          AEStronglyMeasurable (fun ν ↦ nl1Flux1 ρm ρbar (pairPsi p) (pairGradPhi p) ν s) volume ∧
          AEStronglyMeasurable
            (fun ν ↦ nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p) ν s) volume ∧
          ∀ ν : Plane,
            (1 + ‖ν‖) ^ 3 * ‖nl1Flux0 ρm ρbar (pairPsi p) (pairGradPhi p) ν s‖ ≤
              nlQuarticConst ρm ρbar cPsiSq * K_sp ^ 2 * S * (1 + K_sp * S) ^ 2 *
                fbSplitWeight c T ε₁ ε₂ ν s ∧
            (1 + ‖ν‖) ^ 3 * ‖nl1Flux1 ρm ρbar (pairPsi p) (pairGradPhi p) ν s‖ ≤
              nlQuarticConst ρm ρbar cPsiSq * K_sp ^ 2 * S * (1 + K_sp * S) ^ 2 *
                fbSplitWeight c T ε₁ ε₂ ν s ∧
            (1 + ‖ν‖) ^ 3 * ‖nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p) ν s‖ ≤
              nlQuarticConst ρm ρbar cPsiSq * K_sp ^ 2 * S * (1 + K_sp * S) ^ 2 *
                fbSplitWeight c T ε₁ ε₂ ν s :=
        nl_fbSplitWeight_le hc.le hε₁ hε₂ ρm ρbar cPsiSq hKsp.le hs
          (aestronglyMeasurable_pairPsi p hs) (aestronglyMeasurable_pairGradPhi p hs)
          (Eventually.of_forall fun ν ↦ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
            (norm_nonneg _)) (ppos ν 3).le).trans (hp_sp s hs ν))
          (Eventually.of_forall fun ν ↦ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
            (norm_nonneg _)) (ppos ν 3).le).trans (hp_sp s hs ν))
      let M_nl := nlQuarticConst ρm ρbar cPsiSq * K_sp ^ 2 * S * (1 + K_sp * S) ^ 2
      have hM_nl : 0 ≤ M_nl := by
        have hq := (nlQuarticConst_pos ρm ρbar cPsiSq).le
        exact mul_nonneg (mul_nonneg (mul_nonneg hq (sq_nonneg K_sp)) hS) (sq_nonneg _)
      have hG_sp (j : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 T) (ν : Plane) :
          (1 + ‖ν‖) ^ 3 * ‖(Pinv ν *ᵥ ![F1 ν s, F2 ν s]) j‖ ≤
            3 * invEigenMatrixBoundConst ρm ρbar * M_nl * fbSplitWeight c T ε₁ ε₂ ν s := by
        rcases eq_or_ne ν 0 with rfl | hν
        · have hf1z : F1 0 s = 0 := nl1Hat_zero_freq _ _ _ _ _
          have h20 : (Pinv 0 *ᵥ ![F1 0 s, F2 0 s]) j = 0 := by
            rw [hf1z]; exact pinv_zero_mulVec ρm ρbar _ j
          simp only [h20, norm_zero, mul_zero]
          have := invEigenMatrixBoundConst_pos hρ₀ hρ
          exact mul_nonneg (by positivity) (fbSplitWeight_nonneg hε₁ hε₂ c T 0 s)
        · have hνpos : 0 < ‖ν‖ := norm_pos_iff.mpr hν
          have hnl1_le : (1 + ‖ν‖) ^ 3 * (‖F1 ν s‖ / ‖ν‖) ≤
              2 * M_nl * fbSplitWeight c T ε₁ ε₂ ν s := by
            have htri : ‖F1 ν s‖ ≤ ‖ν‖ * (‖nl1Flux0 ρm ρbar (pairPsi p) (pairGradPhi p) ν s‖ +
                ‖nl1Flux1 ρm ρbar (pairPsi p) (pairGradPhi p) ν s‖) := norm_nl1Hat_le _ _ _ _ _ _
            have hdiv : ‖F1 ν s‖ / ‖ν‖ ≤ ‖nl1Flux0 ρm ρbar (pairPsi p) (pairGradPhi p) ν s‖ +
                ‖nl1Flux1 ρm ρbar (pairPsi p) (pairGradPhi p) ν s‖ :=
              (div_le_iff₀ hνpos).mpr (htri.trans_eq (mul_comm _ _))
            calc (1 + ‖ν‖) ^ 3 * (‖F1 ν s‖ / ‖ν‖)
                ≤ (1 + ‖ν‖) ^ 3 * (‖nl1Flux0 ρm ρbar (pairPsi p) (pairGradPhi p) ν s‖ +
                    ‖nl1Flux1 ρm ρbar (pairPsi p) (pairGradPhi p) ν s‖) :=
                  mul_le_mul_of_nonneg_left hdiv (ppos ν 3).le
              _ = (1 + ‖ν‖) ^ 3 * ‖nl1Flux0 ρm ρbar (pairPsi p) (pairGradPhi p) ν s‖ +
                    (1 + ‖ν‖) ^ 3 * ‖nl1Flux1 ρm ρbar (pairPsi p) (pairGradPhi p) ν s‖ := by ring
              _ ≤ M_nl * fbSplitWeight c T ε₁ ε₂ ν s + M_nl * fbSplitWeight c T ε₁ ε₂ ν s :=
                  add_le_add ((hnl_pt s hs).2.2.2 ν).1 ((hnl_pt s hs).2.2.2 ν).2.1
              _ = 2 * M_nl * fbSplitWeight c T ε₁ ε₂ ν s := by ring
          have hpt := invEigenMatrix_pt_le hρ₀ hρ hν (F1 ν s) (F2 ν s) j
          have hPI := (invEigenMatrixBoundConst_pos hρ₀ hρ).le
          calc (1 + ‖ν‖) ^ 3 * ‖(Pinv ν *ᵥ ![F1 ν s, F2 ν s]) j‖
              ≤ (1 + ‖ν‖) ^ 3 * (invEigenMatrixBoundConst ρm ρbar * (‖F1 ν s‖ / ‖ν‖ + ‖F2 ν s‖)) :=
                mul_le_mul_of_nonneg_left hpt (ppos ν 3).le
            _ = invEigenMatrixBoundConst ρm ρbar *
                  ((1 + ‖ν‖) ^ 3 * (‖F1 ν s‖ / ‖ν‖) + (1 + ‖ν‖) ^ 3 * ‖F2 ν s‖) := by ring
            _ ≤ invEigenMatrixBoundConst ρm ρbar *
                  (2 * M_nl * fbSplitWeight c T ε₁ ε₂ ν s + M_nl * fbSplitWeight c T ε₁ ε₂ ν s) :=
                mul_le_mul_of_nonneg_left (add_le_add hnl1_le ((hnl_pt s hs).2.2.2 ν).2.2) hPI
            _ = 3 * invEigenMatrixBoundConst ρm ρbar * M_nl * fbSplitWeight c T ε₁ ε₂ ν s := by
                ring
      let L_sp := (3 * invEigenMatrixBoundConst ρm ρbar / c) * M_nl
      have hPI := (invEigenMatrixBoundConst_pos hρ₀ hρ).le
      have hL_sp : 0 ≤ L_sp :=
        mul_nonneg (div_nonneg (mul_nonneg zero_le_three hPI) hc.le) hM_nl
      have hS1_sp (t' : ℝ) (ht' : t' ∈ Icc 0 T) (ν : Plane) :
          (1 + ‖ν‖) ^ 3 * ‖duhamelS1 ρm ρbar F1 F2 ν t'‖ ≤
            L_sp * fbSplitWeight c T ε₁ ε₂ ν t' := by
        have hfw := forwardDuhamel_fbSplitWeight_le (c := c) (T := T) (σ := 0) (ε₁ := ε₁)
          (ε₂ := ε₂) (M := 3 * invEigenMatrixBoundConst ρm ρbar * M_nl) hc le_rfl hε₁ hε₂
          (by positivity) (μ := lambda1 ρm ρbar) (F := fun ω s ↦ (Pinv ω *ᵥ ![F1 ω s, F2 ω s]) 0)
          (by simpa only [zero_mul, add_zero] using lambda1_re_le_nonlinearDecayRate hρ₀ hρ ν) ht'
          (Eventually.of_forall fun s hs ↦ hG_sp 0 s hs ν)
        have heq : duhamelS1 ρm ρbar F1 F2 ν t' = ∫ s in (0 : ℝ)..t',
            cexp (lambda1 ρm ρbar ν * ((t' : ℂ) - s)) * ((‖ν‖ + 0 * ‖ν‖ ^ 2 : ℝ) : ℂ) *
              (Pinv ν *ᵥ ![F1 ν s, F2 ν s]) 0 := by
          rw [duhamelS1_def]; simp only [zero_mul, add_zero, Pinv]
        rw [heq]; exact hfw.trans_eq (by dsimp [L_sp]; ring)
      have hS2_sp (t' : ℝ) (ht' : t' ∈ Icc 0 T) (ν : Plane) :
          (1 + ‖ν‖) ^ 3 * ‖duhamelS2 ρm ρbar T F1 F2 ν t'‖ ≤
            L_sp * fbSplitWeight c T ε₁ ε₂ ν t' := by
        have hbw := backwardDuhamel_fbSplitWeight_le (c := c) (T := T) (σ := 0) (ε₁ := ε₁)
          (ε₂ := ε₂) (M := 3 * invEigenMatrixBoundConst ρm ρbar * M_nl) hc le_rfl hε₁ hε₂
          (by positivity) (μ := lambda2 ρm ρbar) (F := fun ω s ↦ (Pinv ω *ᵥ ![F1 ω s, F2 ω s]) 1)
          (by simpa only [zero_mul, add_zero] using nonlinearDecayRate_le_lambda2_re hρ₀ hρ ν) ht'
          (Eventually.of_forall fun s hs ↦ hG_sp 1 s hs ν)
        have heq : ‖duhamelS2 ρm ρbar T F1 F2 ν t'‖ = ‖∫ s in t'..T,
            cexp (-lambda2 ρm ρbar ν * ((s : ℂ) - t')) * ((‖ν‖ + 0 * ‖ν‖ ^ 2 : ℝ) : ℂ) *
              (Pinv ν *ᵥ ![F1 ν s, F2 ν s]) 1‖ := by
          rw [duhamelS2_def, norm_neg]; simp only [zero_mul, add_zero, Pinv]
        rw [heq]; exact hbw.trans_eq (by dsimp [L_sp]; ring)
      have hinh := duhamel_to_inhomog_fbSplit_le hρ₀ hρ hT hε₁ hε₂ (nl1Hat_zero_freq _ _ _ _)
        hK₀' (fun {s} hs a b ν ↦ hlin hT hs a b ν) hψ0 hφT hL_sp hS1_sp hS2_sp t ht ξ
      have hK0le : K₀' ≤ K_sp / 2 := by dsimp [K_sp]; linarith [le_max_right K₀ K₀']
      have hR_one : K_sp * S ≤ 1 := by
        calc K_sp * S = R := rfl
          _ ≤ R₀ := hR_le
          _ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hR_cnl : K_sp * S ≤ 1 / (8 * C_nl) := by
        calc K_sp * S = R := rfl
          _ ≤ R₀ := hR_le
          _ ≤ 1 / (8 * C_nl) :=
              (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hCSL : C_S * L_sp ≤ K_sp / 2 := by
        have h1 : (1 + K_sp * S) ^ 2 ≤ 4 := by nlinarith [hR_one, hKS_sp]
        have h2 : C_S * L_sp = (C_nl * K_sp) * (K_sp * S) * (1 + K_sp * S) ^ 2 := by
          dsimp [L_sp, M_nl, C_nl]; ring
        have h3 : (C_nl * K_sp) * (K_sp * S) * (1 + K_sp * S) ^ 2 ≤
            (C_nl * K_sp) * (1 / (8 * C_nl)) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hR_cnl (by positivity)) h1
            (by positivity) (by positivity)
        exact h2.trans_le (h3.trans_eq (by field_simp [hCnl.ne']; ring))
      have hcoef : K₀' * fbSplitWeight c T ε₁ ε₂ ξ t + C_S * L_sp * fbSplitWeight c T ε₁ ε₂ ξ t ≤
          K_sp * fbSplitWeight c T ε₁ ε₂ ξ t := by
        have hw := fbSplitWeight_nonneg hε₁ hε₂ c T ξ t
        exact (add_le_add (mul_le_mul_of_nonneg_right hK0le hw)
          (mul_le_mul_of_nonneg_right hCSL hw)).trans_eq (by ring)
      rw [pairPsi_nonlinearDuhamelMap ht, pairGradPhi_nonlinearDuhamelMap ht, norm_gmul]
      exact hinh.trans hcoef
  let mapB := hB_self.restrict map B B
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) mapB := by
    refine ⟨by norm_num, fun p q ↦ ?_⟩
    rw [Subtype.edist_eq, edist_dist, edist_dist]
    have hlip := hmap_lip T hT ψ0Hat φTHat hψ0_m hφT_m hS hψ0_S hφT_S p.1 q.1 p.2.1 q.2.1
    have hd : dist (map p.1) (map q.1) ≤ (1 / 2 : ℝ) * dist p.1 q.1 := by
      rw [dist_eq_norm, dist_eq_norm]
      exact hlip.trans (mul_le_mul_of_nonneg_right hR_Knl (norm_nonneg _))
    exact ENNReal.ofReal_le_ofReal hd |>.trans_eq (by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), Subtype.dist_eq,
        show ENNReal.ofReal (1 / 2) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by
          rw [ENNReal.ofReal_div_of_pos zero_lt_two]; simp]; rfl)
  obtain ⟨pB, hpB_mem, hp_fix, hp_tend, _⟩ :=
    hcontr.exists_fixedPoint' hB_comp hB_self hB_zero (edist_ne_top 0 (map 0))
  obtain ⟨hp_star1, hp_star2⟩ := conj_of_tendsto_iter hψ0_c hφT_c hp_tend
  refine ⟨pB, hpB_mem.1, hp_star1, hp_star2, hpB_mem.2, fun ξ t ht ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← hp_fix.eq]
    exact pairPsi_nonlinearDuhamelMap ht
  · conv_lhs => rw [← hp_fix.eq]
    exact pairGradPhi_nonlinearDuhamelMap ht

/-- Contraction uniqueness radius `R_uniq > 0` on `WeightedFourierPair`: any two pairs of norm at
most `R_uniq` solving the Duhamel fixed-point equations on `Icc 0 T` coincide. -/
theorem exists_inviscidFixedPoint_uniqRadius {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar)
    (hρ : ρbar < ρm / 2) (cPsiSq : ℝ) :
    ∃ R_uniq > 0, ∀ {T : ℝ}, 0 < T → ∀ (ψ0Hat φTHat : Plane → ℂ),
      AEStronglyMeasurable ψ0Hat volume → AEStronglyMeasurable φTHat volume →
      ∀ {M₀ : ℝ}, 0 ≤ M₀ →
      (∀ ξ, (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ M₀) →
      (∀ ξ, (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖φTHat ξ‖) ≤ M₀) →
      ∀ {p q : WeightedFourierPair (nonlinearDecayRate ρm ρbar) T},
      ‖p‖ ≤ R_uniq → ‖q‖ ≤ R_uniq →
      (∀ ξ, ∀ t ∈ Icc 0 T, pairPsi p ξ t = inhomogFourierPsi ρm ρbar T ψ0Hat φTHat
          (nl1Hat ρm ρbar (pairPsi p) (pairGradPhi p))
          (nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p)) ξ t ∧
        pairGradPhi p ξ t = WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) *
          inhomogFourierPhi ρm ρbar T ψ0Hat φTHat
            (nl1Hat ρm ρbar (pairPsi p) (pairGradPhi p))
            (nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p)) ξ t)) →
      (∀ ξ, ∀ t ∈ Icc 0 T, pairPsi q ξ t = inhomogFourierPsi ρm ρbar T ψ0Hat φTHat
          (nl1Hat ρm ρbar (pairPsi q) (pairGradPhi q))
          (nl2HatGen ρm ρbar cPsiSq (pairPsi q) (pairGradPhi q)) ξ t ∧
        pairGradPhi q ξ t = WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) *
          inhomogFourierPhi ρm ρbar T ψ0Hat φTHat
            (nl1Hat ρm ρbar (pairPsi q) (pairGradPhi q))
            (nl2HatGen ρm ρbar cPsiSq (pairPsi q) (pairGradPhi q)) ξ t)) →
      p = q := by
  obtain ⟨_, _, K_nl, hKnl, _, hmap_lip⟩ := exists_nonlinearDuhamelMap_consts hρ₀ hρ cPsiSq
  let R_uniq : ℝ := min (1 / 2) (1 / (6 * K_nl))
  have hR : 0 < R_uniq := lt_min (by norm_num) (by positivity)
  have hR_half : R_uniq ≤ 1 / 2 := min_le_left _ _
  have hKnl_le : K_nl * (R_uniq + R_uniq ^ 2 + R_uniq ^ 3) ≤ 1 / 2 := by
    have hpoly : R_uniq + R_uniq ^ 2 + R_uniq ^ 3 ≤ 3 * R_uniq := by
      nlinarith [sq_nonneg R_uniq, hR.le, hR_half]
    have h1 : R_uniq ≤ 1 / (6 * K_nl) := min_le_right _ _
    have hK_le : K_nl * (3 * R_uniq) ≤ 1 / 2 := by
      calc K_nl * (3 * R_uniq) ≤ K_nl * (3 * (1 / (6 * K_nl))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 zero_le_three) hKnl.le
        _ = 1 / 2 := by field_simp [hKnl.ne']; ring
    exact (mul_le_mul_of_nonneg_left hpoly hKnl.le).trans hK_le
  refine ⟨R_uniq, hR, fun {T} hT ψ0Hat φTHat hψ0_m hφT_m {M₀} hM₀ hψ0_b hφT_b
      {p q} hp hq hp_bvp hq_bvp ↦ ?_⟩
  have hp_eq := eq_nonlinearDuhamelMap_of_bvp (hρ₀ := hρ₀) (hρ := hρ) (hT := hT)
    (hψ0_m := hψ0_m) (hφT_m := hφT_m) (hM₀ := hM₀) (hψ0_b := hψ0_b) (hφT_b := hφT_b) hp_bvp
  have hq_eq := eq_nonlinearDuhamelMap_of_bvp (hρ₀ := hρ₀) (hρ := hρ) (hT := hT)
    (hψ0_m := hψ0_m) (hφT_m := hφT_m) (hM₀ := hM₀) (hψ0_b := hψ0_b) (hφT_b := hφT_b) hq_bvp
  have hlip := hmap_lip T hT ψ0Hat φTHat hψ0_m hφT_m hM₀ hψ0_b hφT_b p q hp hq
  rw [← hp_eq, ← hq_eq] at hlip
  have hhalf : ‖p - q‖ ≤ (1 / 2) * ‖p - q‖ :=
    hlip.trans (mul_le_mul_of_nonneg_right hKnl_le (norm_nonneg _))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (p - q)]))

end Papers.arxiv_2310_06449

