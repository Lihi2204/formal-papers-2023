module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Horiguchi, Li Ma, Botond T. Szabó,
   "Sampling depth trade-off in function estimation under a two-level design", arXiv:2310.02968
   (v1), https://arxiv.org/abs/2310.02968. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02968.MinimaxLower

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Subject-Specific Minimax Lower Bound and Gaussian Prior Ellipsoid Concentration

Frequentist minimax lower bound for estimating the first subject's function $f^{(1)}$ under
the two-level Gaussian white noise model of `arXiv:2310.02968v1` (Theorem 6,
`\label{thm:lbminimaxf}`), together with the formal refutation of display `(S.24)`
(`\label{eq: UB:complement}`, `proofs_v5.tex:366-369`) and its finite-mode truncation repair,
under standard Lean axioms.

## Source correspondence
- Theorem 6 (`\label{thm:lbminimaxf}`, `bodytext.tex:234-241`, Section S.3): proved via exact
  Gaussian orthogonal decomposition of $f^{(1)}_k - \hat f^{(1)}_k$ around the conditional mean
  bridge and the dyadic Rademacher hypercube (`minimax_lower_subjOneFunc_of_radius`,
  `minimax_lower_subjOneFunc`, `minimax_lower_subjOneFunc_real`).
- Display `(S.24)` (`\label{eq: UB:complement}`, `proofs_v5.tex:366-369`): refuted in
  `bayesian_popFunc_notMem_sobolevEllipsoid_prob_eq_one` and `refute_eq_S11_complement_bound`, and
  repaired for finite-mode truncated Gaussian priors in
  `karhunenLoevePartial_notMem_sobolevEllipsoid_le_of_polyDecay`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02968

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

/-! ### 3. Minimax lower bound for the subject-specific function `f^{(1)}` (Theorem 6) -/

private lemma subjOne_resid_indep_and_moments {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (M : TwoLevelFreqSetup m Ω P)
    (gStar : L2Unit) (k : ℕ) :
    let j₀ : Fin m := ⟨0, hm⟩
    let w : ℝ := (n : ℝ) * (M.tlam k : ℝ) / ((n : ℝ) * (M.tlam k : ℝ) + 1)
    let R1 : Ω → ℝ := fun ω ↦ √(M.tlam k : ℝ) * M.ξ j₀ k ω - w * M.rawObsNoise n j₀ k ω
    AEStronglyMeasurable R1 P ∧ Integrable (fun ω ↦ R1 ω ^ 2) P ∧
      (∫ ω, R1 ω ∂P = 0) ∧
      (∫ ω, R1 ω ^ 2 ∂P = (M.tlam k : ℝ) / ((n : ℝ) * (M.tlam k : ℝ) + 1)) ∧
      IndepFun R1 (M.obsMatrix n gStar) P := by
  classical
  have := M.isProbabilityMeasure
  intro j₀ w R1
  let U : (Fin m × ℕ) ⊕ (Fin m × ℕ) → Ω → ℝ :=
    Sum.elim (fun p ω ↦ M.ξ p.1 p.2 ω) (fun p ω ↦ M.wienerCoord p.1 p.2 ω)
  have hU_law : ∀ a, HasLaw (U a) (gaussianReal 0 1) P := by
    rintro (p | p); exacts [M.hξ_law p.1 p.2, M.wienerCoord_hasLaw p.1 p.2]
  let U' : (Fin m × ℕ) ⊕ (Fin m × ℕ) → Ω → ℝ := fun a ↦ (hU_law a).aemeasurable.mk (U a)
  have hU'_meas : ∀ a, Measurable (U' a) := fun a ↦ (hU_law a).aemeasurable.measurable_mk
  have hU'_ae : ∀ a, U a =ᵐ[P] U' a := fun a ↦ (hU_law a).aemeasurable.ae_eq_mk
  have hU'_ind : iIndepFun U' P := by
    have heq : Sum.elim (fun (p : Fin m × ℕ) ω ↦ M.ξ p.1 p.2 ω) (fun (p : Fin m × ℕ) ω ↦
        (M.hW.toIsIndepPreBrownian.coord p.1).wienerIntegralL2 1 (M.ψ p.2) ω) = U :=
      funext fun a ↦ funext fun ω ↦ by rcases a with p | p <;> simp [U, M.wienerCoord_def]
    exact (heq ▸ M.h_indep).congr hU'_ae
  have hU'_law : ∀ a, HasLaw (U' a) (gaussianReal 0 1) P :=
    fun a ↦ (hU_law a).congr (hU'_ae a).symm
  let a₁ : (Fin m × ℕ) ⊕ (Fin m × ℕ) := Sum.inl (j₀, k)
  let a₂ : (Fin m × ℕ) ⊕ (Fin m × ℕ) := Sum.inr (j₀, k)
  have h12 : IndepFun (U' a₁) (U' a₂) P := hU'_ind.indepFun Sum.inl_ne_inr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let cA : ℝ := √(M.tlam k : ℝ); let cB : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ))
  have hcA_sq : cA ^ 2 = (M.tlam k : ℝ) := Real.sq_sqrt (M.tlam k).coe_nonneg
  have hcB_sq : cB ^ 2 = (n : ℝ)⁻¹ := by
    dsimp [cB]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num
    exact Real.rpow_neg_one _
  have hden_ne : (n : ℝ) * (M.tlam k : ℝ) + 1 ≠ 0 := by positivity
  have h1w : 1 - w = 1 / ((n : ℝ) * (M.tlam k : ℝ) + 1) := by
    dsimp [w]; field_simp [hden_ne]; ring
  let R1' : Ω → ℝ := fun ω ↦ (1 - w) * cA * U' a₁ ω - w * cB * U' a₂ ω
  let Y0' : Ω → ℝ := fun ω ↦ cA * U' a₁ ω + cB * U' a₂ ω
  have hR1_ae : R1 =ᵐ[P] R1' := by
    filter_upwards [hU'_ae a₁, hU'_ae a₂] with ω h1 h2
    dsimp only [R1, R1', U, a₁, a₂] at h1 h2 ⊢; simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
    rw [M.rawObsNoise_def, ← h1, ← h2]
    change cA * M.ξ j₀ k ω - w * (cA * M.ξ j₀ k ω + cB * M.wienerCoord j₀ k ω) = _; ring
  let vR : ℝ≥0 := NNReal.mk (((1 - w) * cA) ^ 2) (sq_nonneg _) * 1 +
    NNReal.mk ((-w * cB) ^ 2) (sq_nonneg _) * 1
  have hvR_coe : (vR : ℝ) = (M.tlam k : ℝ) / ((n : ℝ) * (M.tlam k : ℝ) + 1) := by
    simp only [vR, NNReal.coe_add, NNReal.coe_mk, mul_one, mul_pow, neg_sq, hcA_sq, hcB_sq, h1w]
    dsimp only [w]; field_simp [hn_pos.ne', hden_ne]; ring
  have hR1'_law : HasLaw R1' (gaussianReal 0 vR) P := by
    have hsum := gaussianReal_add_gaussianReal_of_indepFun
      (h12.comp (measurable_const_mul _) (measurable_const_mul _))
      (gaussianReal_const_mul (hU'_law a₁) ((1 - w) * cA))
      (gaussianReal_const_mul (hU'_law a₂) (-w * cB))
    rw [show ((fun x ↦ (1 - w) * cA * x) ∘ U' a₁) + ((fun x ↦ -w * cB * x) ∘ U' a₂) = R1' from
      funext fun ω ↦ by dsimp [R1']; ring] at hsum
    simp only [mul_zero, add_zero] at hsum
    exact ⟨((measurable_const.mul (hU'_meas a₁)).sub
      (measurable_const.mul (hU'_meas a₂))).aemeasurable, hsum⟩
  have hR1_law : HasLaw R1 (gaussianReal 0 vR) P := hR1'_law.congr hR1_ae
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 vR) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := vR) 2 (by simp)).integrable_norm_pow
        two_ne_zero
  have hint_R1_val : ∫ ω, R1 ω ∂P = 0 := by
    have hid : Integrable id (gaussianReal 0 vR) :=
      (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := vR) 1 (by simp)).integrable le_rfl
    rw [show R1 = id ∘ R1 from rfl, hR1_law.integral_comp hid.aestronglyMeasurable]
    exact integral_id_gaussianReal
  have hint_R1_sq_val : ∫ ω, R1 ω ^ 2 ∂P = (M.tlam k : ℝ) / ((n : ℝ) * (M.tlam k : ℝ) + 1) := by
    rw [show (fun ω ↦ R1 ω ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ R1 from rfl,
      hR1_law.integral_comp hsq_int.aestronglyMeasurable, integral_sq_gaussianReal,
      zero_pow two_ne_zero, add_zero, hvR_coe]
  have hind_R1'_Y0' : IndepFun R1' Y0' P := by
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.prod
      (((1 - w) * cA) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (w * cB) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (cA • ContinuousLinearMap.fst ℝ ℝ ℝ + cB • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hR1Y0_g : HasGaussianLaw (fun ω ↦ (R1' ω, Y0' ω)) P := by
      simpa [L, R1', Y0', smul_eq_mul] using
        (h12.hasGaussianLaw (hU'_law a₁).hasGaussianLaw (hU'_law a₂).hasGaussianLaw).map_fun L
    refine hR1Y0_g.indepFun_of_covariance_eq_zero ?_
    let A1 : Ω → ℝ := fun ω ↦ cA * U' a₁ ω; let B1 : Ω → ℝ := fun ω ↦ cB * U' a₂ ω
    have hA1_lp : MemLp A1 2 P := (hU'_law a₁).hasGaussianLaw.memLp_two.const_mul cA
    have hB1_lp : MemLp B1 2 P := (hU'_law a₂).hasGaussianLaw.memLp_two.const_mul cB
    have hAB_ind : IndepFun A1 B1 P := h12.comp (measurable_const_mul _) (measurable_const_mul _)
    have hcov_sq : ∀ {c : ℝ} {u : Ω → ℝ}, HasLaw u (gaussianReal 0 1) P →
        covariance (fun ω ↦ c * u ω) (fun ω ↦ c * u ω) P = c ^ 2 := fun {c u} hu ↦ by
      have hl : HasLaw (fun ω ↦ c * u ω)
          (gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg _) * 1)) P := by
        simpa only [mul_zero] using gaussianReal_const_mul hu c
      rw [covariance_self hl.aemeasurable, hl.variance_eq, variance_id_gaussianReal]; simp
    have hcov_A1 : covariance A1 A1 P = cA ^ 2 := hcov_sq (hU'_law a₁)
    have hcov_B1 : covariance B1 B1 P = cB ^ 2 := hcov_sq (hU'_law a₂)
    rw [show R1' = (fun ω ↦ (1 - w) * A1 ω) - (fun ω ↦ w * B1 ω) from
        funext fun ω ↦ by dsimp [R1', A1, B1]; ring,
      show Y0' = A1 + B1 from rfl,
      covariance_sub_left (hA1_lp.const_mul _) (hB1_lp.const_mul _) (hA1_lp.add hB1_lp),
      covariance_add_right (hA1_lp.const_mul _) hA1_lp hB1_lp,
      covariance_add_right (hB1_lp.const_mul _) hA1_lp hB1_lp]
    simp_rw [covariance_const_mul_left, hcov_A1, hcov_B1,
      hAB_ind.covariance_eq_zero hA1_lp hB1_lp, hAB_ind.symm.covariance_eq_zero hB1_lp hA1_lp,
      hcA_sq, hcB_sq]
    dsimp only [w]; field_simp [hn_pos.ne', hden_ne]; ring
  let Xrest : Ω → ({p : Fin m × ℕ // p ≠ (j₀, k)} → ℝ) := fun ω p ↦
    √(M.tlam p.1.2 : ℝ) * U' (Sum.inl p.1) ω + cB * U' (Sum.inr p.1) ω
  have hR1'_meas : Measurable R1' :=
    (measurable_const.mul (hU'_meas a₁)).sub (measurable_const.mul (hU'_meas a₂))
  have hY0'_meas : Measurable Y0' :=
    (measurable_const.mul (hU'_meas a₁)).add (measurable_const.mul (hU'_meas a₂))
  have hXrest_meas : Measurable Xrest := measurable_pi_iff.mpr fun p ↦
    (measurable_const.mul (hU'_meas (Sum.inl p.1))).add
      (measurable_const.mul (hU'_meas (Sum.inr p.1)))
  have hind_pair_rest : IndepFun (fun ω ↦ (R1' ω, Y0' ω)) Xrest P := by
    let S0 : Set ((Fin m × ℕ) ⊕ (Fin m × ℕ)) := {a₁, a₂}
    let T0 : Set ((Fin m × ℕ) ⊕ (Fin m × ℕ)) := {a | a ≠ a₁ ∧ a ≠ a₂}
    have hS0 : Measurable[blockSigma U' S0] (fun ω ↦ (R1' ω, Y0' ω)) :=
      ((measurable_const.mul (measurable_blockSigma_of_mem (Z := U') (S := S0) (by simp [S0]))).sub
        (measurable_const.mul (measurable_blockSigma_of_mem (Z := U') (S := S0)
          (by simp [S0])))).prodMk
        ((measurable_const.mul (measurable_blockSigma_of_mem (Z := U') (S := S0)
          (by simp [S0]))).add
          (measurable_const.mul (measurable_blockSigma_of_mem (Z := U') (S := S0) (by simp [S0]))))
    have hT0 : Measurable[blockSigma U' T0] Xrest :=
      (@measurable_pi_iff Ω {p : Fin m × ℕ // p ≠ (j₀, k)} (fun _ ↦ ℝ) (blockSigma U' T0) _
        Xrest).mpr fun p ↦
          (measurable_const.mul (measurable_blockSigma_of_mem (Z := U') (S := T0)
            (i := Sum.inl p.1) ⟨fun h ↦ p.2 (Sum.inl.inj h), Sum.inl_ne_inr⟩)).add
          (measurable_const.mul (measurable_blockSigma_of_mem (Z := U') (S := T0)
            (i := Sum.inr p.1) ⟨Sum.inr_ne_inl, fun h ↦ p.2 (Sum.inr.inj h)⟩))
    have hdisj : Disjoint S0 T0 := Set.disjoint_left.mpr fun a hS hT ↦ by
      dsimp only [S0, T0] at hS hT; rcases hS with rfl | rfl <;> [exact hT.1 rfl; exact hT.2 rfl]
    have hind_blk := indep_blockSigma_of_disjoint hU'_ind hU'_meas hdisj
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB; rw [Indep_iff] at hind_blk; exact hind_blk _ _ (hS0 hA) (hT0 hB)
  have hind_R1'_full : IndepFun R1' (fun ω ↦ (Y0' ω, Xrest ω)) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hR1'_meas.aemeasurable
      (hY0'_meas.prodMk hXrest_meas).aemeasurable]
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map hR1'_meas.aemeasurable
      hY0'_meas.aemeasurable).mp hind_R1'_Y0'
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map
      (hR1'_meas.prodMk hY0'_meas).aemeasurable hXrest_meas.aemeasurable).mp hind_pair_rest
    have h3 := (indepFun_iff_map_prod_eq_prod_map_map hY0'_meas.aemeasurable
      hXrest_meas.aemeasurable).mp (hind_pair_rest.comp measurable_snd measurable_id)
    have hassoc := Measure.prodAssoc_prod (μ := P.map R1') (ν := P.map Y0') (τ := P.map Xrest)
    rwa [← h1, ← h2, Measure.map_map MeasurableEquiv.prodAssoc.measurable
      ((hR1'_meas.prodMk hY0'_meas).prodMk hXrest_meas), ← h3] at hassoc
  let reconstruct : ℝ × ({p : Fin m × ℕ // p ≠ (j₀, k)} → ℝ) → Fin m → ℕ → ℝ :=
    fun q j i ↦ ⟪gStar, M.ψ i⟫_ℝ + if h : (j, i) = (j₀, k) then q.1 else q.2 ⟨(j, i), h⟩
  have hrec_meas : Measurable reconstruct := by
    refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ measurable_const.add ?_
    by_cases h : (j, i) = (j₀, k)
    · simp [h, measurable_fst]
    · rw [show (fun q : ℝ × ({p : Fin m × ℕ // p ≠ (j₀, k)} → ℝ) ↦
          if h' : (j, i) = (j₀, k) then q.1 else q.2 ⟨(j, i), h'⟩) =
          fun q ↦ q.2 ⟨(j, i), h⟩ by ext q; exact dite_eq_right_of_eq_false (eq_false h)]
      exact (measurable_pi_apply (⟨(j, i), h⟩ : {p : Fin m × ℕ // p ≠ (j₀, k)})).comp
        measurable_snd
  have hobs_ae : (fun ω ↦ reconstruct (Y0' ω, Xrest ω)) =ᵐ[P] M.obsMatrix n gStar := by
    filter_upwards [M.obsMatrix_ae_eq n gStar, ae_all_iff.mpr hU'_ae] with ω hobs hUω
    ext j i; rw [hobs j i]; dsimp only [reconstruct]
    by_cases h : (j, i) = (j₀, k)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [dite_eq_left_of_eq_true (eq_true rfl)]
      simp [Y0', ← hUω a₁, ← hUω a₂, U, a₁, a₂, cA, cB, add_assoc]
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      simp [Xrest, ← hUω (Sum.inl (j, i)), ← hUω (Sum.inr (j, i)), U, cB, add_assoc]
  exact ⟨hR1_law.aemeasurable.aestronglyMeasurable, hR1_law.integrable_fun_comp hsq_int,
    hint_R1_val, hint_R1_sq_val,
    (hind_R1'_full.comp measurable_id hrec_meas).congr hR1_ae.symm hobs_ae⟩

private lemma subjOne_coord_mse_decomp {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (M : TwoLevelFreqSetup m Ω P)
    {fhat : (Fin m → ℕ → ℝ) → L2Unit} (hfhat : StronglyMeasurable fhat)
    (gStar : L2Unit)
    (hint : Integrable (fun ω ↦ ‖fhat (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2) P)
    (k : ℕ) :
    let w : ℝ := (n : ℝ) * (M.tlam k : ℝ) / ((n : ℝ) * (M.tlam k : ℝ) + 1)
    let htilde : (Fin m → ℕ → ℝ) → ℝ := fun Y ↦ (⟪fhat Y, M.ψ k⟫_ℝ - w * subjOneObs Y k) / (1 - w)
    Integrable (fun ω ↦ (htilde (M.obsMatrix n gStar ω) - ⟪gStar, M.ψ k⟫_ℝ) ^ 2) P ∧
      ∫ ω, (⟪fhat (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω, M.ψ k⟫_ℝ) ^ 2 ∂P =
        (M.tlam k : ℝ) / ((n : ℝ) * (M.tlam k : ℝ) + 1) +
          (1 - w) ^ 2 * ∫ ω, (htilde (M.obsMatrix n gStar ω) - ⟪gStar, M.ψ k⟫_ℝ) ^ 2 ∂P := by
  classical
  have _ := M.isProbabilityMeasure
  intro w htilde
  have hm0 : 0 < m := hm; let j₀ : Fin m := ⟨0, hm0⟩
  let R1 : Ω → ℝ := fun ω ↦ √(M.tlam k : ℝ) * M.ξ j₀ k ω - w * M.rawObsNoise n j₀ k ω
  have hden_pos : 0 < (n : ℝ) * (M.tlam k : ℝ) + 1 := by positivity
  have h1w_pos : 0 < 1 - w := by dsimp [w]; rw [sub_pos, div_lt_one hden_pos]; linarith
  obtain ⟨hR1_aesm, hR1_sq_int, hR1_mean, hR1_sq_val, hR1_ind⟩ :
      AEStronglyMeasurable R1 P ∧ Integrable (fun ω ↦ R1 ω ^ 2) P ∧
        (∫ ω, R1 ω ∂P = 0) ∧
        (∫ ω, R1 ω ^ 2 ∂P = (M.tlam k : ℝ) / ((n : ℝ) * (M.tlam k : ℝ) + 1)) ∧
        IndepFun R1 (M.obsMatrix n gStar) P :=
    subjOne_resid_indep_and_moments hm hn M gStar k
  let u : Ω → L2Unit := fun ω ↦ fhat (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω
  have huk_aesm : AEStronglyMeasurable (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ) P :=
    ((hfhat.aestronglyMeasurable.comp_aemeasurable (M.aemeasurable_obsMatrix n gStar)).sub
      (M.aestronglyMeasurable_subjOneFunc gStar)).inner aestronglyMeasurable_const
  have huk_sq_int : Integrable (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ ^ 2) P :=
    Integrable.mono' hint (huk_aesm.pow 2) (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hcs := (abs_real_inner_le_norm (u ω) (M.ψ k)).trans_eq
        (by rw [M.ψ.orthonormal.1 k, mul_one])
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2)
  let A : Ω → ℝ := fun ω ↦ (1 - w) * (htilde (M.obsMatrix n gStar ω) - ⟪gStar, M.ψ k⟫_ℝ)
  have hA_ae : (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ + R1 ω) =ᵐ[P] A := by
    filter_upwards [M.obsMatrix_ae_eq n gStar,
      karhunenLoeve_inner_basis_ae M.ψ gStar M.summable_tlam (M.hξ_law j₀) k] with ω hobs hsub
    dsimp only [u, A, htilde, R1]
    rw [inner_sub_left, M.subjOneFunc_eq_of_pos hm0, M.subjFunc_def, hsub,
      subjOneObs_apply_of_pos hm0, hobs j₀ k, M.rawObsNoise_def]
    field_simp [h1w_pos.ne']; ring
  have hA_aesm : AEStronglyMeasurable A P := (huk_aesm.add hR1_aesm).congr hA_ae
  have hA_sq_int : Integrable (fun ω ↦ A ω ^ 2) P :=
    Integrable.mono' ((huk_sq_int.const_mul 2).add (hR1_sq_int.const_mul 2)) (hA_aesm.pow 2)
      (hA_ae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← hω]
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (⟪u ω, M.ψ k⟫_ℝ - R1 ω)])
  have hht_sq_int :
      Integrable (fun ω ↦ (htilde (M.obsMatrix n gStar ω) - ⟪gStar, M.ψ k⟫_ℝ) ^ 2) P :=
    (hA_sq_int.const_mul ((1 - w) ^ 2)⁻¹).congr (ae_of_all P fun ω ↦ by
      dsimp only [A]; field_simp [h1w_pos.ne'])
  refine ⟨hht_sq_int, ?_⟩
  have hA_ind : IndepFun R1 A P := hR1_ind.comp measurable_id (measurable_const.mul
    ((((((continuous_id.inner continuous_const).comp_stronglyMeasurable hfhat).measurable).sub
      (measurable_const.mul (measurable_subjOneObs k))).div_const (1 - w)).sub_const _))
  have hAR_int : Integrable (fun ω ↦ A ω * R1 ω) P :=
    Integrable.mono' ((hA_sq_int.add hR1_sq_int).div_const 2) (hA_aesm.mul hR1_aesm)
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
        nlinarith [abs_mul (A ω) (R1 ω), two_mul_le_add_sq |A ω| |R1 ω|,
          sq_abs (A ω), sq_abs (R1 ω)])
  have hAR_zero : ∫ ω, A ω * R1 ω ∂P = 0 := by
    have hmul := hA_ind.integral_fun_mul_eq_mul_integral hR1_aesm hA_aesm
    rw [hR1_mean, zero_mul] at hmul; simpa only [mul_comm (R1 _)] using hmul
  have huk_sq_ae : (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ ^ 2) =ᵐ[P]
      fun ω ↦ (A ω ^ 2 + R1 ω ^ 2) - 2 * (A ω * R1 ω) :=
    hA_ae.mono fun ω hω ↦ by
      have hu_eq : ⟪u ω, M.ψ k⟫_ℝ = A ω - R1 ω := by linarith
      dsimp only; rw [hu_eq]; ring
  have hAR_sum_int : Integrable (fun ω ↦ A ω ^ 2 + R1 ω ^ 2) P := hA_sq_int.add hR1_sq_int
  rw [integral_congr_ae huk_sq_ae, integral_sub hAR_sum_int (hAR_int.const_mul 2),
    integral_add hA_sq_int hR1_sq_int, integral_const_mul, hAR_zero, mul_zero, sub_zero,
    hR1_sq_val, show ∫ ω, A ω ^ 2 ∂P =
      (1 - w) ^ 2 * ∫ ω, (htilde (M.obsMatrix n gStar ω) - ⟪gStar, M.ψ k⟫_ℝ) ^ 2 ∂P from by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only [A]; ring), add_comm]

/-- Real-valued finite-witness minimax lower bound for square-integrable estimators of the
first subject's function `f^{(1)}`. -/
theorem minimax_lower_subjOneFunc_exists_real
    {α R₀ d₁ d₂ : ℝ} (hα : 0 < α) (hR₀ : 0 < R₀) (hd₁ : 0 < d₁) :
    ∃ C > 0, ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        (M : TwoLevelFreqSetup m Ω P), d₁ ≤ M.d₁ → M.d₂ ≤ d₂ →
      ∀ {R : ℝ}, R₀ ≤ R →
      ∀ (fhat : (Fin m → ℕ → ℝ) → L2Unit), StronglyMeasurable fhat →
      (∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        Integrable (fun ω ↦ ‖fhat (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2) P) →
      ∃ gStar ∈ M.ψ.sobolevEllipsoid α R,
        C * ((n : ℝ) ^ (-(2 * M.αtilde) / (1 + 2 * M.αtilde)) +
            ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) ≤
          ∫ ω, ‖fhat (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2 ∂P := by
  let C1 : ℝ := d₁ / (2 * (d₁ + 1))
  let C2 : ℝ := (max d₂ 1 + 1)⁻¹ ^ 2 *
    ((min R₀ 1) ^ 2 * (2 : ℝ) ^ (-2 * α) * Real.exp (-((2 : ℝ) ^ (1 + 2 * α))))
  let C : ℝ := min C1 C2 / 2
  refine ⟨C, by positivity, fun {m n} hm hn {Ω} _ {P} M hd₁_le hd₂_le {R} hR fhat hfhat hint ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hparseval : ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
      Summable (fun k : ℕ ↦ ∫ ω, ⟪fhat (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω,
        M.ψ k⟫_ℝ ^ 2 ∂P) ∧
      ∫ ω, ‖fhat (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2 ∂P =
        ∑' k : ℕ, ∫ ω, ⟪fhat (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω,
          M.ψ k⟫_ℝ ^ 2 ∂P := by
    intro gStar hgStar
    let u : Ω → L2Unit := fun ω ↦ fhat (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω
    have hu : AEStronglyMeasurable u P :=
      (hfhat.aestronglyMeasurable.comp_aemeasurable (M.aemeasurable_obsMatrix n gStar)).sub
        (M.aestronglyMeasurable_subjOneFunc gStar)
    have hpar := hilbertBasis_integral_norm_sub_sq P M.ψ hu 0
      (by simpa only [sub_zero] using hint gStar hgStar)
    simp only [sub_zero, inner_zero_left] at hpar
    refine ⟨summable_of_sum_range_le (c := ∫ ω, ‖u ω‖ ^ 2 ∂P)
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun N ↦ ?_, hpar⟩
    have hint_k : ∀ k : ℕ, Integrable (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ ^ 2) P := fun k ↦
      Integrable.mono' (hint gStar hgStar) ((hu.inner aestronglyMeasurable_const).pow 2)
        (ae_of_all P fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hcs := (abs_real_inner_le_norm (u ω) (M.ψ k)).trans_eq
            (by rw [M.ψ.orthonormal.1 k, mul_one])
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2)
    have hsum_int : ∀ M₀ : ℕ, Integrable (fun ω ↦ ∑ k ∈ Finset.range M₀, ⟪u ω, M.ψ k⟫_ℝ ^ 2) P ∧
        (∑ k ∈ Finset.range M₀, ∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 2 ∂P) =
          ∫ ω, ∑ k ∈ Finset.range M₀, ⟪u ω, M.ψ k⟫_ℝ ^ 2 ∂P := fun M₀ ↦ by
      induction M₀ with
      | zero => simp
      | succ M₀ ih =>
          simp_rw [Finset.sum_range_succ]
          exact ⟨ih.1.add (hint_k M₀), by rw [ih.2, integral_add ih.1 (hint_k M₀)]⟩
    rw [(hsum_int N).2]
    refine integral_mono (hsum_int N).1 (hint gStar hgStar) fun ω ↦ ?_
    have hss : Summable (fun k : ℕ ↦ ⟪u ω, M.ψ k⟫_ℝ ^ 2) := by
      simpa only [real_inner_comm (M.ψ _), ← sq] using M.ψ.summable_inner_mul_inner (u ω) (u ω)
    rw [show ‖u ω‖ ^ 2 = ∑' k : ℕ, ⟪u ω, M.ψ k⟫_ℝ ^ 2 from by
      simpa only [real_inner_self_eq_norm_sq, real_inner_comm (M.ψ _), ← sq] using
        (M.ψ.hasSum_inner_mul_inner (u ω) (u ω)).tsum_eq.symm]
    exact hss.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _)
  have hzero_mem := M.ψ.zero_mem_sobolevEllipsoid α R
  obtain ⟨hsum0, hpar0⟩ := hparseval 0 hzero_mem
  let x : ℝ := (n : ℝ) ^ (1 / (1 + 2 * M.αtilde))
  have hx_ge1 : 1 ≤ x := Real.one_le_rpow (Nat.one_le_cast.mpr hn)
    (by have := M.hαtilde; positivity)
  have hx_pow : x ^ (-1 - 2 * M.αtilde) = (n : ℝ)⁻¹ := by
    dsimp [x]; rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_neg_one (n : ℝ)]
    congr 1; field_simp [show 1 + 2 * M.αtilde ≠ 0 by linarith [M.hαtilde]]; ring
  have hpow_div : ∀ {a b : ℝ}, 0 < a → 0 ≤ b →
      a ^ (-(2 * b) / (1 + 2 * b)) = a ^ (1 / (1 + 2 * b)) / a := fun {a b} ha hb ↦ by
    rw [div_eq_mul_inv _ a, ← Real.rpow_neg_one a, ← Real.rpow_add ha]
    congr 1; field_simp [show 1 + 2 * b ≠ 0 by linarith]; ring
  have hpart1 : C1 * (n : ℝ) ^ (-(2 * M.αtilde) / (1 + 2 * M.αtilde)) ≤
      ∫ ω, ‖fhat (M.obsMatrix n 0 ω) - M.subjOneFunc 0 ω‖ ^ 2 ∂P := by
    let K : ℕ := Nat.floor x
    have hK_ge1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast hx_ge1)
    have hK_le_x : (K : ℝ) ≤ x := Nat.floor_le (by positivity)
    have hx_half_le_K : x / 2 ≤ K := by
      linarith [Nat.lt_floor_add_one x, (Nat.one_le_cast.mpr hK_ge1 : (1 : ℝ) ≤ K)]
    have hterm_ge : ∀ k ∈ Finset.range K, (d₁ / (d₁ + 1)) * (n : ℝ)⁻¹ ≤
        ∫ ω, ⟪fhat (M.obsMatrix n 0 ω) - M.subjOneFunc 0 ω, M.ψ k⟫_ℝ ^ 2 ∂P := fun k hk ↦ by
      have h0_le : (M.tlam k : ℝ) / ((n : ℝ) * (M.tlam k : ℝ) + 1) ≤
          ∫ ω, ⟪fhat (M.obsMatrix n 0 ω) - M.subjOneFunc 0 ω, M.ψ k⟫_ℝ ^ 2 ∂P := by
        rw [(subjOne_coord_mse_decomp hm hn M hfhat 0 (hint 0 hzero_mem) k).2]
        exact le_add_of_nonneg_right
          (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
      have hk_le_x : (k + 1 : ℝ) ≤ x :=
        (by exact_mod_cast (Finset.mem_range.mp hk : k < K) : (k + 1 : ℝ) ≤ K).trans hK_le_x
      have htlam_ge : d₁ * (n : ℝ)⁻¹ ≤ (M.tlam k : ℝ) := by
        have hlo := (((isPolyDecay_iff _ _ _ _).mp M.htlam).2.2 k).1
        have hrp : (n : ℝ)⁻¹ ≤ (k + 1 : ℝ) ^ (-1 - 2 * M.αtilde) :=
          hx_pow ▸ Real.rpow_le_rpow_of_nonpos (by positivity) hk_le_x (by linarith [M.hαtilde])
        exact (mul_le_mul_of_nonneg_left hrp hd₁.le).trans
          ((mul_le_mul_of_nonneg_right hd₁_le (by positivity)).trans hlo)
      have hmono : (d₁ / (d₁ + 1)) * (n : ℝ)⁻¹ ≤
          (M.tlam k : ℝ) / ((n : ℝ) * (M.tlam k : ℝ) + 1) := by
        rw [show (d₁ / (d₁ + 1)) * (n : ℝ)⁻¹ =
            (d₁ * (n : ℝ)⁻¹) / ((n : ℝ) * (d₁ * (n : ℝ)⁻¹) + 1) by field_simp [hn_pos.ne'],
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hn0 : (0 : ℝ) ≤ n := hn_pos.le; nlinarith
      exact hmono.trans h0_le
    have hsum_range : C1 * (n : ℝ) ^ (-(2 * M.αtilde) / (1 + 2 * M.αtilde)) ≤
        ∑ k ∈ Finset.range K,
          ∫ ω, ⟪fhat (M.obsMatrix n 0 ω) - M.subjOneFunc 0 ω, M.ψ k⟫_ℝ ^ 2 ∂P := by
      calc C1 * (n : ℝ) ^ (-(2 * M.αtilde) / (1 + 2 * M.αtilde))
          = (x / 2) * ((d₁ / (d₁ + 1)) * (n : ℝ)⁻¹) := by
              rw [hpow_div hn_pos M.hαtilde.le]; dsimp [C1, x]
              field_simp [show d₁ + 1 ≠ 0 by positivity]
        _ ≤ ∑ _k ∈ Finset.range K, (d₁ / (d₁ + 1)) * (n : ℝ)⁻¹ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right hx_half_le_K (by positivity)
        _ ≤ _ := Finset.sum_le_sum hterm_ge
    rw [hpar0]
    exact hsum_range.trans (hsum0.sum_le_tsum (Finset.range K)
      fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  let y : ℝ := ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))
  by_cases hcmp : y ≤ x
  · refine ⟨0, hzero_mem, ?_⟩
    have hrate_le : ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
        (n : ℝ) ^ (-(2 * M.αtilde) / (1 + 2 * M.αtilde)) := by
      rw [hpow_div (by positivity) hα.le, hpow_div hn_pos M.hαtilde.le]
      exact div_le_div₀ (by positivity) hcmp hn_pos
        (by exact_mod_cast Nat.le_mul_of_pos_right n hm)
    have hC_le_C1 : C ≤ C1 / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have hC_nn : 0 ≤ C := by positivity
    have hna : 0 ≤ (n : ℝ) ^ (-(2 * M.αtilde) / (1 + 2 * M.αtilde)) := by positivity
    exact (by nlinarith : C * (_ + _) ≤ C1 * _).trans hpart1
  · push Not at hcmp
    let K : ℕ := Nat.floor y; let I : Finset ℕ := Finset.Ico K (2 * K)
    let w : ℕ → ℝ := fun k ↦ (n : ℝ) * (M.tlam k : ℝ) / ((n : ℝ) * (M.tlam k : ℝ) + 1)
    let htilde : ℕ → (Fin m → ℕ → ℝ) → ℝ :=
      fun k Y ↦ (⟪fhat Y, M.ψ k⟫_ℝ - w k * subjOneObs Y k) / (1 - w k)
    have hh : ∀ k, Measurable (htilde k) := fun k ↦
      ((((continuous_id.inner continuous_const).comp_stronglyMeasurable hfhat).measurable).sub
        (measurable_const.mul (measurable_subjOneObs k))).div_const (1 - w k)
    have hc : ∀ i ∈ I, (max d₂ 1 + 1)⁻¹ ^ 2 ≤ (1 - w i) ^ 2 := fun i hi ↦ by
      have hxi : x < (i + 1 : ℝ) := hcmp.trans ((Nat.lt_floor_add_one y).trans_le
        (by exact_mod_cast (by have := (Finset.mem_Ico.mp hi).1; omega : K + 1 ≤ i + 1)))
      have hi_pow : (i + 1 : ℝ) ^ (-1 - 2 * M.αtilde) ≤ (n : ℝ)⁻¹ :=
        hx_pow ▸ Real.rpow_le_rpow_of_nonpos (by positivity) hxi.le (by linarith [M.hαtilde])
      have hnt_le : (n : ℝ) * (M.tlam i : ℝ) ≤ max d₂ 1 := by
        have hi_hi : (M.tlam i : ℝ) ≤ M.d₂ * (i + 1 : ℝ) ^ (-1 - 2 * M.αtilde) :=
          (((isPolyDecay_iff _ _ _ _).mp M.htlam).2.2 i).2
        have hstep1 : (n : ℝ) * (M.tlam i : ℝ) ≤
            (n : ℝ) * (M.d₂ * (i + 1 : ℝ) ^ (-1 - 2 * M.αtilde)) :=
          mul_le_mul_of_nonneg_left hi_hi hn_pos.le
        have hstep2 : (n : ℝ) * (M.d₂ * (i + 1 : ℝ) ^ (-1 - 2 * M.αtilde)) ≤
            (n : ℝ) * (max d₂ 1 * (n : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hd₂_le.trans (le_max_left d₂ 1)) hi_pow (by positivity) (by positivity))
            hn_pos.le
        exact hstep1.trans (hstep2.trans_eq (by field_simp [hn_pos.ne']))
      have hden_pos : 0 < (n : ℝ) * (M.tlam i : ℝ) + 1 := by positivity
      rw [show 1 - w i = ((n : ℝ) * (M.tlam i : ℝ) + 1)⁻¹ by
        dsimp [w]; field_simp [hden_pos.ne']; ring]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hden_pos (by linarith)) 2
    obtain ⟨g2, hg2, hbd2⟩ := hypercube_rate_exists_mem_sobolevEllipsoid hm hn M hα hR₀ hR hh
      (c := fun k ↦ (1 - w k) ^ 2) (c₀ := (max d₂ 1 + 1)⁻¹ ^ 2) (by positivity) hc
    obtain ⟨hsum2, hpar2⟩ := hparseval g2 hg2
    have hsum_le_err : (∑ i ∈ I, ENNReal.ofReal ((1 - w i) ^ 2) *
          ∫⁻ ω, ENNReal.ofReal ((htilde i (M.obsMatrix n g2 ω) - ⟪g2, M.ψ i⟫_ℝ) ^ 2) ∂P) ≤
        ENNReal.ofReal (∫ ω, ‖fhat (M.obsMatrix n g2 ω) - M.subjOneFunc g2 ω‖ ^ 2 ∂P) := by
      have hterm_eq : ∀ i : ℕ, ENNReal.ofReal ((1 - w i) ^ 2) *
          ∫⁻ ω, ENNReal.ofReal ((htilde i (M.obsMatrix n g2 ω) - ⟪g2, M.ψ i⟫_ℝ) ^ 2) ∂P =
          ENNReal.ofReal
            ((1 - w i) ^ 2 * ∫ ω, (htilde i (M.obsMatrix n g2 ω) - ⟪g2, M.ψ i⟫_ℝ) ^ 2 ∂P) :=
        fun i ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal
            (subjOne_coord_mse_decomp hm hn M hfhat g2 (hint g2 hg2) i).1
            (ae_of_all _ fun _ ↦ sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      simp_rw [hterm_eq, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∑ i ∈ I, (1 - w i) ^ 2 *
              ∫ ω, (htilde i (M.obsMatrix n g2 ω) - ⟪g2, M.ψ i⟫_ℝ) ^ 2 ∂P
          ≤ ∑ i ∈ I, ∫ ω, ⟪fhat (M.obsMatrix n g2 ω) - M.subjOneFunc g2 ω, M.ψ i⟫_ℝ ^ 2 ∂P :=
              Finset.sum_le_sum fun i _ ↦ by
                linarith [(subjOne_coord_mse_decomp hm hn M hfhat g2 (hint g2 hg2) i).2,
                  show (0 : ℝ) ≤ (M.tlam i : ℝ) / ((n : ℝ) * (M.tlam i : ℝ) + 1) by positivity]
        _ ≤ ∫ ω, ‖fhat (M.obsMatrix n g2 ω) - M.subjOneFunc g2 ω‖ ^ 2 ∂P :=
              hpar2 ▸ hsum2.sum_le_tsum I (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    have herr2_ge : C2 * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
        ∫ ω, ‖fhat (M.obsMatrix n g2 ω) - M.subjOneFunc g2 ω‖ ^ 2 ∂P :=
      (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp
        (hbd2.trans hsum_le_err)
    have hC_le1 : C ≤ C1 / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have hC_le2 : C ≤ C2 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    have hC_nn : 0 ≤ C := by positivity
    have hna : 0 ≤ (n : ℝ) ^ (-(2 * M.αtilde) / (1 + 2 * M.αtilde)) := by positivity
    have hnmb : 0 ≤ ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by positivity
    by_cases hcmp2 : C1 * (n : ℝ) ^ (-(2 * M.αtilde) / (1 + 2 * M.αtilde)) ≤
        C2 * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))
    · exact ⟨g2, hg2, (by nlinarith : C * (_ + _) ≤ C2 * _).trans herr2_ge⟩
    · push Not at hcmp2; exact ⟨0, hzero_mem, (by nlinarith : C * (_ + _) ≤ C1 * _).trans hpart1⟩

/-- Constant-radius frequentist minimax lower bound for estimating the first subject's function
`f^{(1)}` over a Sobolev ellipsoid `M.ψ.sobolevEllipsoid α R` with `R ≥ R₀ > 0`. -/
theorem minimax_lower_subjOneFunc_of_radius
    {α R₀ d₁ d₂ : ℝ} (hα : 0 < α) (hR₀ : 0 < R₀) (hd₁ : 0 < d₁) :
    ∃ C > 0, ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        (M : TwoLevelFreqSetup m Ω P), d₁ ≤ M.d₁ → M.d₂ ≤ d₂ →
      ∀ {R : ℝ}, R₀ ≤ R →
      ∀ (fhat : (Fin m → ℕ → ℝ) → L2Unit), StronglyMeasurable fhat →
      ENNReal.ofReal (C * ((n : ℝ) ^ (-(2 * M.αtilde) / (1 + 2 * M.αtilde)) +
          ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))) ≤
        ⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
          ∫⁻ ω, ENNReal.ofReal
            (‖fhat (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2) ∂P := by
  obtain ⟨C, hC, h⟩ := minimax_lower_subjOneFunc_exists_real hα hR₀ hd₁
  refine ⟨C, hC, fun {m n} hm hn {Ω} _ {P} M hd₁_le hd₂_le {R} hR fhat hfhat ↦ ?_⟩
  by_cases htop : (⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
      ∫⁻ ω, ENNReal.ofReal (‖fhat (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2) ∂P) = ⊤
  · rw [htop]; exact le_top
  · have hint : ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        Integrable (fun ω ↦ ‖fhat (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2) P :=
      fun gStar hgStar ↦ (lintegral_ofReal_ne_top_iff_integrable
        (((hfhat.aestronglyMeasurable.comp_aemeasurable (M.aemeasurable_obsMatrix n gStar)).sub
          (M.aestronglyMeasurable_subjOneFunc gStar)).norm.pow 2)
        (ae_of_all _ fun _ ↦ sq_nonneg _)).mp (fun heq ↦ htop (top_unique (heq ▸ le_biSup
          (fun g ↦ ∫⁻ ω, ENNReal.ofReal
            (‖fhat (M.obsMatrix n g ω) - M.subjOneFunc g ω‖ ^ 2) ∂P) hgStar)))
    obtain ⟨gStar, hgStar, hbd⟩ := h hm hn M hd₁_le hd₂_le hR fhat hfhat hint
    refine (ENNReal.ofReal_le_ofReal hbd).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hint gStar hgStar) (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact le_biSup (fun gStar ↦
      ∫⁻ ω, ENNReal.ofReal (‖fhat (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2) ∂P) hgStar

/-- Frequentist minimax lower bound for estimating the first subject's function `f^{(1)}` over
the logarithmic-radius Sobolev ellipsoid `M.ψ.sobolevEllipsoid α (2 * √(Real.log n))`. -/
theorem minimax_lower_subjOneFunc {α d₁ d₂ : ℝ} (hα : 0 < α) (hd₁ : 0 < d₁) :
    ∃ C > 0, ∀ {m n : ℕ}, 1 ≤ m → 2 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        (M : TwoLevelFreqSetup m Ω P), d₁ ≤ M.d₁ → M.d₂ ≤ d₂ →
      ENNReal.ofReal (C * ((n : ℝ) ^ (-(2 * M.αtilde) / (1 + 2 * M.αtilde)) +
          ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))) ≤
        ⨅ fhat : {fhat : (Fin m → ℕ → ℝ) → L2Unit // StronglyMeasurable fhat},
          ⨆ gStar ∈ M.ψ.sobolevEllipsoid α (2 * √(Real.log (n : ℝ))),
            ∫⁻ ω, ENNReal.ofReal
              (‖fhat.1 (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2) ∂P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨C, hC, h⟩ :=
    minimax_lower_subjOneFunc_of_radius hα (by positivity : 0 < 2 * √(Real.log 2)) hd₁
  refine ⟨C, hC, fun {m n} hm hn {Ω} _ {P} M hd₁_le hd₂_le ↦ le_iInf fun fhat ↦ ?_⟩
  have hR : 2 * √(Real.log 2) ≤ 2 * √(Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.log_le_log two_pos (by exact_mod_cast hn)))
      zero_le_two
  exact h hm (le_trans (by decide : 1 ≤ 2) hn) M hd₁_le hd₂_le hR fhat.1 fhat.2

private lemma le_biSup_real_of_bddAbove {α : Type*} {s : Set α} {f : α → ℝ}
    (hbdd : BddAbove (f '' s)) {x : α} (hx : x ∈ s) :
    f x ≤ ⨆ y ∈ s, f y := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd' : BddAbove (Set.range fun y ↦ ⨆ _ : y ∈ s, f y) := by
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨y, rfl⟩
    dsimp only
    by_cases hy : y ∈ s
    · rw [ciSup_pos hy]
      exact le_max_of_le_left (hM ⟨y, hy, rfl⟩)
    · rw [ciSup_neg hy, Real.sSup_empty]
      exact le_max_right M 0
  exact (ciSup_pos hx).symm.trans_le (le_ciSup hbdd' x)

/-- Real-valued frequentist minimax lower bound for estimating the first subject's function
`f^{(1)}` over the logarithmic-radius Sobolev ellipsoid, guarded over square-integrable
uniformly-bounded-risk estimators so the real-valued supremum is finite. -/
theorem minimax_lower_subjOneFunc_real {α d₁ d₂ : ℝ} (hα : 0 < α) (hd₁ : 0 < d₁) :
    ∃ C > 0, ∀ {m n : ℕ}, 1 ≤ m → 2 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        (M : TwoLevelFreqSetup m Ω P), d₁ ≤ M.d₁ → M.d₂ ≤ d₂ →
      C * ((n : ℝ) ^ (-(2 * M.αtilde) / (1 + 2 * M.αtilde)) +
          ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) ≤
        ⨅ fhat : {fhat : (Fin m → ℕ → ℝ) → L2Unit //
          StronglyMeasurable fhat ∧
          (∀ gStar ∈ M.ψ.sobolevEllipsoid α (2 * √(Real.log (n : ℝ))),
            Integrable (fun ω ↦ ‖fhat (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2) P) ∧
          BddAbove ((fun gStar ↦
            ∫ ω, ‖fhat (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2 ∂P) ''
            M.ψ.sobolevEllipsoid α (2 * √(Real.log (n : ℝ))))},
          ⨆ gStar ∈ M.ψ.sobolevEllipsoid α (2 * √(Real.log (n : ℝ))),
            ∫ ω, ‖fhat.1 (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2 ∂P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨C, hC, h⟩ :=
    minimax_lower_subjOneFunc_exists_real hα (by positivity : 0 < 2 * √(Real.log 2)) hd₁
  refine ⟨C, hC, fun {m n} hm hn {Ω} _ {P} M hd₁_le hd₂_le ↦ ?_⟩
  have := M.isProbabilityMeasure; let R : ℝ := 2 * √(Real.log (n : ℝ))
  have hR : 2 * √(Real.log 2) ≤ R :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.log_le_log two_pos (by exact_mod_cast hn)))
      zero_le_two
  have hnonempty : Nonempty {fhat : (Fin m → ℕ → ℝ) → L2Unit //
      StronglyMeasurable fhat ∧
      (∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        Integrable (fun ω ↦ ‖fhat (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2) P) ∧
      BddAbove ((fun gStar ↦
        ∫ ω, ‖fhat (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2 ∂P) ''
        M.ψ.sobolevEllipsoid α R)} := by
    have hsum_zero : Summable (fun k : ℕ ↦ ((0 : ℕ → ℝ≥0) k : ℝ)) := by simp
    refine ⟨⟨postMeanF M.ψ 0 0 n, stronglyMeasurable_postMeanF M.ψ 0 0 n,
      fun gStar _ ↦ (postMeanF_mse M hm (le_trans (by decide : 1 ≤ 2) hn)
        hsum_zero hsum_zero gStar).1, ⟨R ^ 2 + ∑' k : ℕ, (M.tlam k : ℝ), ?_⟩⟩⟩
    rintro _ ⟨gStar, hgStar, rfl⟩; dsimp only
    rw [(postMeanF_mse M hm (le_trans (by decide : 1 ≤ 2) hn) hsum_zero hsum_zero gStar).2]
    simp_rw [show ∀ k : ℕ, (1 / ((n : ℝ) * ((0 : ℕ → ℝ≥0) k : ℝ) + 1 +
        (n : ℝ) * (m : ℝ) * ((0 : ℕ → ℝ≥0) k : ℝ))) ^ 2 * ⟪M.ψ k, gStar⟫_ℝ ^ 2 +
        postMeanFNoiseTerm 0 0 M.tlam m n k = ⟪M.ψ k, gStar⟫_ℝ ^ 2 + (M.tlam k : ℝ) from
      fun k ↦ by simp [postMeanFNoiseTerm_def]]
    have hsum_g : Summable (fun k : ℕ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2) := by
      simpa only [real_inner_comm gStar (M.ψ _), ← sq] using
        M.ψ.summable_inner_mul_inner gStar gStar
    have hnorm : ∑' k : ℕ, ⟪M.ψ k, gStar⟫_ℝ ^ 2 = ‖gStar‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq, real_inner_comm gStar (M.ψ _), ← sq] using
        (M.ψ.hasSum_inner_mul_inner gStar gStar).tsum_eq
    rw [hsum_g.tsum_add M.summable_tlam, hnorm]
    linarith [norm_sq_le_sq_of_mem_sobolevEllipsoid M.ψ hα.le hgStar]
  refine le_ciInf fun fhat ↦ ?_
  obtain ⟨gStar, hgStar, hbd⟩ := h hm (le_trans (by decide : 1 ≤ 2) hn) M hd₁_le hd₂_le hR fhat.1
    fhat.2.1 fhat.2.2.1
  exact hbd.trans (le_biSup_real_of_bddAbove fhat.2.2.2 hgStar)

/-! ### 4. Refutation and finite-mode truncation repair of `\label{eq: UB:complement}` (`(S.24)`) -/

/-- Under the Bayesian hierarchical model, the infinite-mode Gaussian process prior `B.popFunc`
assigns probability `1` to the complement of every Sobolev ellipsoid `B.ψ.sobolevEllipsoid B.α R`
of matching regularity `B.α` and finite radius `R`. -/
theorem bayesian_popFunc_notMem_sobolevEllipsoid_prob_eq_one
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : TwoLevelBayesSetup m Ω P) (R : ℝ) :
    P.real {ω | B.popFunc ω ∉ B.ψ.sobolevEllipsoid B.α R} = 1 := by
  have := B.isProbabilityMeasure; let E : Set Ω := {ω | B.popFunc ω ∈ B.ψ.sobolevEllipsoid B.α R}
  have hzero_real : P.real E = 0 := by
    change P.real {ω | B.popFunc ω ∈ B.ψ.sobolevEllipsoid B.α R} = 0
    rw [show B.popFunc = karhunenLoeve B.ψ 0 B.lam B.ζ from funext B.popFunc_def]
    exact measureReal_karhunenLoeve_mem_sobolevEllipsoid_eq_zero_of_isPolyDecay
      B.ψ B.hα B.hlam B.ζ_iIndepFun B.hζ_law le_rfl R
  have hzero : P E = 0 :=
    (ENNReal.toReal_eq_zero_iff (P E)).mp hzero_real |>.resolve_right (measure_ne_top P E)
  have hcompl : P Eᶜ = 1 := by
    rw [measure_compl₀ (NullMeasurableSet.of_null hzero) (measure_ne_top P E),
      measure_univ, hzero]; simp
  change P.real Eᶜ = 1; simp [measureReal_def, hcompl]

/-- Explicit counterexample refuting the dyadic Sobolev-ellipsoid complement tail bound: for any
`m : ℕ`, `α > 0`, and `αtilde > 0`, the canonical Gaussian process prior `B.popFunc` with
polynomial eigenvalues `stdPolyDecay α` puts probability `1` outside every dyadically scaled
Sobolev ellipsoid `Θ(α, 2^{r/2} R_n)` (`R_n = 2 √(log n)`, `n ≥ 2`), strictly exceeding
`exp (-2 ^ (r - 2) * R_n ^ 2) < 1`. -/
theorem refute_eq_S11_complement_bound (m : ℕ) {α αtilde : ℝ} (hα : 0 < α)
    (hαtilde : 0 < αtilde) :
    ∃ B : TwoLevelBayesSetup m (CanonicalBayesSpace m) (canonicalBayesMeasure m),
      B.α = α ∧ B.αtilde = αtilde ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ r : ℕ,
        let R_n : ℝ := 2 * √(Real.log (n : ℝ))
        (canonicalBayesMeasure m).real
            {ω | B.popFunc ω ∉ B.ψ.sobolevEllipsoid α ((2 : ℝ) ^ ((r : ℝ) / 2) * R_n)} = 1 ∧
          Real.exp (-(2 : ℝ) ^ ((r : ℝ) - 2) * R_n ^ 2) <
            (canonicalBayesMeasure m).real
              {ω | B.popFunc ω ∉ B.ψ.sobolevEllipsoid α ((2 : ℝ) ^ ((r : ℝ) / 2) * R_n)} := by
  obtain ⟨ψ⟩ := nonempty_hilbertBasis_L2Unit
  obtain ⟨B₀⟩ := exists_canonical_twoLevelBayesSetup m ψ hα (isPolyDecay_stdPolyDecay α) hαtilde
    (isPolyDecay_stdPolyDecay αtilde)
  let B : TwoLevelBayesSetup m (CanonicalBayesSpace m) (canonicalBayesMeasure m) :=
    { B₀ with
      lam := stdPolyDecay α, α := α, c₁ := 1, c₂ := 1, hα := hα,
      hlam := isPolyDecay_stdPolyDecay α, tlam := stdPolyDecay αtilde, αtilde := αtilde,
      d₁ := 1, d₂ := 1, hαtilde := hαtilde, htlam := isPolyDecay_stdPolyDecay αtilde }
  refine ⟨B, rfl, rfl, fun {n} hn r ↦ ?_⟩
  have hprob : (canonicalBayesMeasure m).real
      {ω | B.popFunc ω ∉ B.ψ.sobolevEllipsoid α
        ((2 : ℝ) ^ ((r : ℝ) / 2) * (2 * √(Real.log (n : ℝ))))} = 1 :=
    bayesian_popFunc_notMem_sobolevEllipsoid_prob_eq_one B _
  refine ⟨hprob, ?_⟩
  rw [hprob, Real.exp_lt_one_iff]
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hR_pos : 0 < (2 * √(Real.log (n : ℝ))) ^ 2 := by positivity
  have h2 : (0 : ℝ) < (2 : ℝ) ^ ((r : ℝ) - 2) := by positivity
  rw [neg_mul]
  exact neg_neg_of_pos (mul_pos h2 hR_pos)

/-- Finite-mode truncation repair of the Sobolev-ellipsoid complement tail bound: replacing the
infinite-mode prior `B.popFunc` by the `K`-mode Karhunen–Loève partial sum
`karhunenLoevePartial B.ψ 0 B.lam B.ζ K` restores exponential sub-gamma tail concentration outside
the matching-regularity Sobolev ellipsoid `B.ψ.sobolevEllipsoid B.α √(B.c₂ * (1 + log K) + t)`. -/
theorem karhunenLoevePartial_notMem_sobolevEllipsoid_le_of_polyDecay
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : TwoLevelBayesSetup m Ω P) (K : ℕ) {t : ℝ} (ht : 0 < t) :
    P.real {ω | karhunenLoevePartial B.ψ 0 B.lam B.ζ K ω ∉
        B.ψ.sobolevEllipsoid B.α √(B.c₂ * (1 + Real.log (K : ℝ)) + t)} ≤
      Real.exp (-t ^ 2 / (4 * (2 * B.c₂ ^ 2 + t * B.c₂))) := by
  have := B.isProbabilityMeasure
  have hc₂_pos : 0 < B.c₂ :=
    ((isPolyDecay_iff _ _ _ _).mp B.hlam).1.trans_le ((isPolyDecay_iff _ _ _ _).mp B.hlam).2.1
  let w : ℕ → ℝ := fun k ↦ ((k + 1 : ℝ) ^ (2 * B.α)) * (B.lam k : ℝ)
  have hw_le_inv : ∀ k : ℕ, w k ≤ B.c₂ * (k + 1 : ℝ)⁻¹ := fun k ↦ by
    have hhi := (((isPolyDecay_iff _ _ _ _).mp B.hlam).2.2 k).2
    refine (mul_le_mul_of_nonneg_left hhi (by positivity)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add (by positivity),
      show 2 * B.α + (-1 - 2 * B.α) = -1 by ring, Real.rpow_neg_one]
  have hharm : ∀ N : ℕ, (∑ k ∈ Finset.range N, (k + 1 : ℝ)⁻¹) = (harmonic N : ℝ) := fun N ↦ by
    induction N with
    | zero => simp [harmonic_zero]
    | succ N ih =>
        rw [Finset.sum_range_succ, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv,
          Rat.cast_natCast]; push_cast; ring
  have hSK_le : ∑ k ∈ Finset.range K, w k ≤ B.c₂ * (1 + Real.log (K : ℝ)) :=
    ((Finset.sum_le_sum fun k _ ↦ hw_le_inv k).trans_eq
      (by rw [← Finset.mul_sum, hharm K])).trans
      (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log K) hc₂_pos.le)
  have hSK₂_le : ∑ k ∈ Finset.range K, w k ^ 2 ≤ 2 * B.c₂ ^ 2 := by
    have hinv_sq : ∀ N : ℕ, 1 ≤ N → ∑ k ∈ Finset.range N, (k + 1 : ℝ)⁻¹ ^ 2 ≤ 2 - (N : ℝ)⁻¹ := by
      intro N hN; induction N, hN using Nat.le_induction with
      | base => norm_num
      | succ N hN ih =>
          rw [Finset.sum_range_succ]
          have h1 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          have h2 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          have hstep : ((N : ℝ) + 1)⁻¹ ^ 2 ≤ (N : ℝ)⁻¹ - ((N : ℝ) + 1)⁻¹ := by
            rw [← one_div, ← one_div, div_sub_div _ _ h1.ne' h2.ne', one_mul, mul_one, div_pow,
              one_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          rw [show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by push_cast; ring]; linarith
    have hinv_le : ∑ k ∈ Finset.range K, (k + 1 : ℝ)⁻¹ ^ 2 ≤ 2 := by
      rcases K with _ | K
      · norm_num
      · linarith [hinv_sq (K + 1) (Nat.succ_pos K),
          show (0 : ℝ) ≤ ((K + 1 : ℕ) : ℝ)⁻¹ by positivity]
    calc ∑ k ∈ Finset.range K, w k ^ 2
        ≤ ∑ k ∈ Finset.range K, (B.c₂ * (k + 1 : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun k _ ↦
            pow_le_pow_left₀ (mul_nonneg (by positivity) (B.lam k).coe_nonneg) (hw_le_inv k) 2
      _ = B.c₂ ^ 2 * ∑ k ∈ Finset.range K, (k + 1 : ℝ)⁻¹ ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]
      _ ≤ 2 * B.c₂ ^ 2 := by nlinarith [sq_nonneg B.c₂]
  have hw_le_c2 : ∀ k < K, w k ≤ B.c₂ := fun k _ ↦ (hw_le_inv k).trans
    (mul_le_of_le_one_right hc₂_pos.le
      (inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])))
  have htail := measureReal_karhunenLoevePartial_notMem_sobolevEllipsoid_le B.ψ B.lam
    B.ζ_iIndepFun B.hζ_law K hc₂_pos.le hw_le_c2 ht
  dsimp only at htail
  have hsub : {ω | karhunenLoevePartial B.ψ 0 B.lam B.ζ K ω ∉
        B.ψ.sobolevEllipsoid B.α √(B.c₂ * (1 + Real.log (K : ℝ)) + t)} ⊆
      {ω | karhunenLoevePartial B.ψ 0 B.lam B.ζ K ω ∉
        B.ψ.sobolevEllipsoid B.α √((∑ k ∈ Finset.range K, w k) + t)} := fun ω hω hmem ↦
    hω (B.ψ.sobolevEllipsoid_mono_radius B.α (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (by linarith)) hmem)
  refine (measureReal_mono hsub).trans (htail.trans (Real.exp_le_exp.mpr ?_))
  have hden_pos : 0 < 4 * ((∑ k ∈ Finset.range K, w k ^ 2) + t * B.c₂) :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_pos ht hc₂_pos))
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg t) hden_pos (by linarith)

end Papers.arxiv_2310_02968
