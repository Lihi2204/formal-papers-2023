module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinglun Li, Li Shen, Guanghao Li, Quanjun
   Yin, Dacheng Tao, "DFedADMM: Dual Constraints Controlled Model Inconsistency for
   Decentralized Federated Learning", arXiv:2308.08290 (v1), https://arxiv.org/abs/2308.08290.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08290.OneRoundDescent

/-!
# Convergence Analysis (Theorem 1) for DFedADMM and DFedADMM-SAM

This module formalizes Section 4 Theorem 1 of *DFedADMM: Dual
Constraints Controlled Model Inconsistency for Decentralized Federated Learning*
(`arXiv:2308.08290v1`) under standard Lean axioms, building on the one-round telescoping descent
inequality of `Papers.arxiv_2308_08290.OneRoundDescent`.

## Main declarations

- `Papers.arxiv_2308_08290.convergence_of_pertBound`:
  general telescoping non-convex convergence bound parameterized by a uniform expected squared
  perturbation envelope $P$.
- `Papers.arxiv_2308_08290.dfedAdmmSam_convergence`:
  Theorem 1 for normalized DFedADMM-SAM (`samEvalModel`), establishing the sharp perturbation
  term $6 \rho^2 L^2 / \kappa$.
- `Papers.arxiv_2308_08290.dfedAdmmSam_convergence_paper_bound_of_one_le`:
  auxiliary variant yielding $6 \rho^2 L^2 (\sigma_l^2 + B^2) / \kappa$ when
  $1 \le \sigma_l^2 + B^2$.
- `Papers.arxiv_2308_08290.dfedAdmmSamUnnorm_convergence`:
  Theorem 1 for unnormalized DFedADMM-SAM (`samEvalModelUnnorm`), yielding the unconditional
  perturbation term $6 \rho^2 L^2 (\sigma_l^2 + B^2) / \kappa$.
- `Papers.arxiv_2308_08290.dfedAdmm_convergence`:
  Theorem 1 specialized to DFedADMM ($\rho = 0$).
- `Papers.arxiv_2308_08290.dfedAdmmOracle_convergence`:
  Theorem 1 directly for the constructive minibatch-oracle trajectory `dfedAdmmOraclePair` of
  Algorithm 1.

## Source correspondence

- Section 4, Theorem `\label{convergence1}` (Theorem 1) and Appendix Section 2.1.3
  (`tex/7-proof.tex:425-448`):
  `convergence_of_pertBound`, `dfedAdmmSam_convergence`,
  `dfedAdmmSam_convergence_paper_bound_of_one_le`, `dfedAdmmSamUnnorm_convergence`,
  `dfedAdmm_convergence`, `dfedAdmmOracle_convergence`

## Formalization Notes

- Theorem 1 (`tex/4-convergence_analysis.tex:65`) requires $\eta_l \le \lambda$ rather than
  $\eta_l \le 2\lambda$ (`tex/7-proof.tex:421`).
- In dividing by $\lambda \kappa$ (`tex/7-proof.tex:429-436`), the SAM perturbation term loses
  the $\lambda$ factor (`6 * ρ ^ 2 * L ^ 2 / κ` for normalized SAM, or
  `6 * ρ ^ 2 * L ^ 2 * (σ_l ^ 2 + B ^ 2) / κ` for unnormalized SAM), rather than
  `6 * ρ ^ 2 * lam * L ^ 2 * (σ_l ^ 2 + B ^ 2) / κ`; see `README.md#formalization-notes`.

## Source notes

- `convergence_of_pertBound`, `dfedAdmmSam_convergence`,
  `dfedAdmmSam_convergence_paper_bound_of_one_le`, `dfedAdmmSamUnnorm_convergence`,
  `dfedAdmm_convergence`, and `dfedAdmmOracle_convergence` hold for arbitrary `(σ_g : ℝ)` without
  requiring an explicit `IsBoundedHeterogeneity σ_g gradF` hypothesis: in `AuxiliaryLemmas.lean`,
  Lemma 7 bounds local drift directly from `IsBoundedGrad B gradF` and `0 ≤ 3 * σ_g ^ 2`,
  strictly generalizing Theorem 1 under Assumption 3. `Witnesses.lean` explicitly verifies
  `IsBoundedHeterogeneity (1 / 2) witnessGrad` jointly alongside Assumptions 1, 2, and 4.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2308_08290

open MeasureTheory

/-! ### Section 4, Theorem 1 -/

/-- General telescoping convergence theorem parameterized by a uniform perturbation bound `P`. -/
theorem convergence_of_pertBound {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {η_l lam : ℝ} {K T : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {L σ_l B : ℝ} (σ_g : ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hstep : 96 * (K : ℝ) * L * η_l ≤ 1) (hK_ratio : lam / η_l ≤ (K : ℝ))
    (Q : ℕ → Ω → Fin m → ℕ → ℝ) (P : ℝ)
    (hQ_int : ∀ t < T, ∀ i : Fin m, ∀ k : ℕ, MeasureTheory.Integrable (fun ω ↦ Q t ω i k) μ)
    (hQ_pt : ∀ t < T, ∀ ω, ∀ i : Fin m, ∀ k ∈ Finset.range K,
      ‖xEval ω t i k - localIterModel W η_l lam K (x₀ ω) (g ω) t i k‖ ^ 2 ≤ Q t ω i k)
    (hQ_bound : ∀ t < T, (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
      (localWeight η_l lam K k / totalWeight η_l lam K) * ∫ ω, Q t ω i k ∂μ ≤ P) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ ≤
      (∫ ω, globalObj f (auxSeqW W η_l lam K (x₀ ω) (g ω) 0) ∂μ - fStar) /
          (lam * kappaConst L η_l K * (T : ℝ)) +
        96 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        3 * lam ^ 2 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        L * lam * (σ_l ^ 2 + B ^ 2) / (2 * kappaConst L η_l K) +
        96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
          (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) /
          (kappaConst L η_l K * (1 - spectralRadiusPsi hW) ^ 2) +
        6 * lam ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          (kappaConst L η_l K * (1 - spectralRadiusPsi hW) ^ 2) +
        6 * L ^ 2 * P / kappaConst L η_l K := by
  set κ := kappaConst L η_l K
  have hκ_pos : 0 < κ := kappaConst_pos hL.nonneg hη.le hstep
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hdenom_pos : 0 < lam * κ * (T : ℝ) := by positivity
  let Fseq : ℕ → ℝ := fun t ↦ ∫ ω, globalObj f (auxSeqW W η_l lam K (x₀ ω) (g ω) t) ∂μ
  let Rconst : ℝ :=
    96 * lam * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) +
    3 * lam ^ 3 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) +
    (L / 2) * lam ^ 2 * (σ_l ^ 2 + B ^ 2) +
    6 * lam * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
      consensusDriftBoundC2 η_l lam K σ_g σ_l B / (1 - spectralRadiusPsi hW) ^ 2 +
    6 * lam * L ^ 2 * P
  have hsum_rounds : lam * κ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ ≤
      ∑ t ∈ Finset.range T, (Fseq t - Fseq (t + 1) + Rconst) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht ↦ by
      have ht' := Finset.mem_range.mp ht
      dsimp only [Fseq, Rconst, κ]
      have h1 := one_round_descent_auxSeqW_of_pertBound hW hx₀_cons σ_g hL hStoch hGrad hη hlam
        hle hK hK_ratio t (Q t) P (hQ_int t ht') (hQ_pt t ht') (hQ_bound t ht')
      linarith
  have htele : ∑ t ∈ Finset.range T, (Fseq t - Fseq (t + 1)) = Fseq 0 - Fseq T :=
    Finset.sum_range_sub' Fseq T
  have hF_lower : fStar ≤ Fseq T := by
    have hfT_int : MeasureTheory.Integrable
        (fun ω ↦ globalObj f (auxSeqW W η_l lam K (x₀ ω) (g ω) T)) μ :=
      hL.integrable_globalObj_comp (memLp_auxSeqW W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g T)
    have hconst : fStar = ∫ _ω, fStar ∂μ := by simp
    rw [hconst]
    exact MeasureTheory.integral_mono (MeasureTheory.integrable_const fStar) hfT_int
      fun ω ↦ hLower.le_globalObj _
  have hsum_le : lam * κ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ ≤
      (Fseq 0 - fStar) + (T : ℝ) * Rconst := by
    rw [Finset.sum_add_distrib, htele, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      at hsum_rounds
    linarith
  have hdiv : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ ≤
      (Fseq 0 - fStar) / (lam * κ * (T : ℝ)) + Rconst / (lam * κ) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hdenom_pos.le)
    have hL_eq : (lam * κ * (T : ℝ))⁻¹ * (lam * κ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ) =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, ‖globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ := by
      field_simp [hlam.ne', hκ_pos.ne', hT_pos.ne']
    have hR_eq : (lam * κ * (T : ℝ))⁻¹ * ((Fseq 0 - fStar) + (T : ℝ) * Rconst) =
        (Fseq 0 - fStar) / (lam * κ * (T : ℝ)) + Rconst / (lam * κ) := by
      field_simp [hlam.ne', hκ_pos.ne', hT_pos.ne']
    linarith
  have hgap_ne : 1 - spectralRadiusPsi hW ≠ 0 := by
    rw [← spectralGap_def]
    exact (spectralGap_pos hW).ne'
  have hR_expand : Rconst / (lam * κ) =
      96 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) / κ +
      3 * lam ^ 2 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) / κ +
      L * lam * (σ_l ^ 2 + B ^ 2) / (2 * κ) +
      96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
        (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) / (κ * (1 - spectralRadiusPsi hW) ^ 2) +
      6 * lam ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
        (κ * (1 - spectralRadiusPsi hW) ^ 2) +
      6 * L ^ 2 * P / κ := by
    dsimp only [Rconst]
    rw [consensusDriftBoundC2_def]
    field_simp [hlam.ne', hκ_pos.ne', hgap_ne]
    ring
  linarith [hdiv, hR_expand]

/-- Theorem 1 for normalized DFedADMM-SAM (`samEvalModel`):
sharp non-convex convergence bound with perturbation term $6 \rho^2 L^2 / \kappa$. -/
theorem dfedAdmmSam_convergence {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {η_l lam ρ : ℝ} {K T : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g₁ g : Ω → ℕ → Fin m → ℕ → E} {L σ_l B : ℝ} (σ_g : ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀
      (fun ω t i k ↦ samEvalModel W η_l lam ρ K (x₀ ω) (g₁ ω) (g ω) t i k) g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hstep : 96 * (K : ℝ) * L * η_l ≤ 1) (hK_ratio : lam / η_l ≤ (K : ℝ)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ ≤
      (∫ ω, globalObj f (auxSeqW W η_l lam K (x₀ ω) (g ω) 0) ∂μ - fStar) /
          (lam * kappaConst L η_l K * (T : ℝ)) +
        96 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        3 * lam ^ 2 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        L * lam * (σ_l ^ 2 + B ^ 2) / (2 * kappaConst L η_l K) +
        96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
          (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) /
          (kappaConst L η_l K * (1 - spectralRadiusPsi hW) ^ 2) +
        6 * lam ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          (kappaConst L η_l K * (1 - spectralRadiusPsi hW) ^ 2) +
        6 * ρ ^ 2 * L ^ 2 / kappaConst L η_l K := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hγ_pos : 0 < totalWeight η_l lam K := totalWeight_pos hη hlam hle hK
  have h := convergence_of_pertBound hW hx₀_cons σ_g hLower hL hStoch hGrad hη hlam hle hK hT
    hstep hK_ratio (fun _ _ _ _ ↦ ρ ^ 2) (ρ ^ 2)
    (fun _ _ _ _ ↦ MeasureTheory.integrable_const _)
    (fun t _ ω i k _ ↦ by
      rw [samEvalModel_def]
      exact norm_samPerturb_sub_sq_le ρ (localIterModel W η_l lam K (x₀ ω) (g ω) t i k)
        (g₁ ω t i k))
    (fun _ _ ↦ by
      simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul,
        ← Finset.sum_mul, sum_localWeight_div_totalWeight hγ_pos.ne', Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul])
  linarith [h, show 6 * L ^ 2 * ρ ^ 2 / kappaConst L η_l K =
    6 * ρ ^ 2 * L ^ 2 / kappaConst L η_l K by ring]

/-- Under the auxiliary condition $1 \le \sigma_l^2 + B^2$, normalized DFedADMM-SAM also
satisfies the $(\sigma_l^2 + B^2)$-scaled SAM bound $6 \rho^2 L^2 (\sigma_l^2 + B^2) / \kappa$. -/
theorem dfedAdmmSam_convergence_paper_bound_of_one_le {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {η_l lam ρ : ℝ} {K T : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g₁ g : Ω → ℕ → Fin m → ℕ → E} {L σ_l B : ℝ} (σ_g : ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀
      (fun ω t i k ↦ samEvalModel W η_l lam ρ K (x₀ ω) (g₁ ω) (g ω) t i k) g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hOne : 1 ≤ σ_l ^ 2 + B ^ 2)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hstep : 96 * (K : ℝ) * L * η_l ≤ 1) (hK_ratio : lam / η_l ≤ (K : ℝ)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ ≤
      (∫ ω, globalObj f (auxSeqW W η_l lam K (x₀ ω) (g ω) 0) ∂μ - fStar) /
          (lam * kappaConst L η_l K * (T : ℝ)) +
        96 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        3 * lam ^ 2 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        L * lam * (σ_l ^ 2 + B ^ 2) / (2 * kappaConst L η_l K) +
        96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
          (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) /
          (kappaConst L η_l K * (1 - spectralRadiusPsi hW) ^ 2) +
        6 * lam ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          (kappaConst L η_l K * (1 - spectralRadiusPsi hW) ^ 2) +
        6 * ρ ^ 2 * L ^ 2 * (σ_l ^ 2 + B ^ 2) / kappaConst L η_l K := by
  have h := dfedAdmmSam_convergence hW hx₀_cons σ_g hLower hL hStoch hGrad hη hlam hle hK hT
    hstep hK_ratio
  have hκ_pos : 0 < kappaConst L η_l K := kappaConst_pos hL.nonneg hη.le hstep
  have hsam_le : 6 * ρ ^ 2 * L ^ 2 / kappaConst L η_l K ≤
      6 * ρ ^ 2 * L ^ 2 * (σ_l ^ 2 + B ^ 2) / kappaConst L η_l K :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hOne) hκ_pos.le
  linarith

/-- Theorem 1 for unnormalized DFedADMM-SAM (`samEvalModelUnnorm`):
unconditional non-convex convergence bound with $6 \rho^2 L^2 (\sigma_l^2 + B^2) / \kappa$. -/
theorem dfedAdmmSamUnnorm_convergence {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_pert : ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {η_l lam ρ : ℝ} {K T : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g₁ g : Ω → ℕ → Fin m → ℕ → E} {L σ_l B : ℝ} (σ_g : ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hSam : IsSamStochasticGrad μ ℱ ℱ_pert W η_l lam K gradF x₀
      (fun ω t i k ↦ samEvalModelUnnorm W η_l lam ρ K (x₀ ω) (g₁ ω) (g ω) t i k) g₁ g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hstep : 96 * (K : ℝ) * L * η_l ≤ 1) (hK_ratio : lam / η_l ≤ (K : ℝ)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ ≤
      (∫ ω, globalObj f (auxSeqW W η_l lam K (x₀ ω) (g ω) 0) ∂μ - fStar) /
          (lam * kappaConst L η_l K * (T : ℝ)) +
        96 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        3 * lam ^ 2 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        L * lam * (σ_l ^ 2 + B ^ 2) / (2 * kappaConst L η_l K) +
        96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
          (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) /
          (kappaConst L η_l K * (1 - spectralRadiusPsi hW) ^ 2) +
        6 * lam ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          (kappaConst L η_l K * (1 - spectralRadiusPsi hW) ^ 2) +
        6 * ρ ^ 2 * L ^ 2 * (σ_l ^ 2 + B ^ 2) / kappaConst L η_l K := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hγ_pos : 0 < totalWeight η_l lam K := totalWeight_pos hη hlam hle hK
  have h := convergence_of_pertBound hW hx₀_cons σ_g hLower hL hSam.descent hGrad hη hlam hle hK hT
    hstep hK_ratio (fun t ω i k ↦ ρ ^ 2 * ‖g₁ ω t i k‖ ^ 2) (ρ ^ 2 * (σ_l ^ 2 + B ^ 2))
    (fun t _ i k ↦ (hSam.memLp_g₁ t i k).norm.integrable_sq.const_mul _)
    (fun t _ ω i k _ ↦ by
      rw [samEvalModelUnnorm_def, norm_samPerturbUnnorm_sub_sq])
    (fun t _ ↦ by
      have hsub : ∑ i : Fin m, ∑ k ∈ Finset.range K,
            (localWeight η_l lam K k / totalWeight η_l lam K) *
              ∫ ω, ρ ^ 2 * ‖g₁ ω t i k‖ ^ 2 ∂μ ≤
          ∑ _i : Fin m, ∑ k ∈ Finset.range K,
            (localWeight η_l lam K k / totalWeight η_l lam K) * (ρ ^ 2 * (σ_l ^ 2 + B ^ 2)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left ?_
            (div_nonneg (localWeight_nonneg hη.le hlam hle K k) hγ_pos.le)
        rw [MeasureTheory.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hSam.integral_norm_g₁_sq_le hGrad t i k) (sq_nonneg ρ)
      have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hm_pos.le)
      refine hmul.trans_eq ?_
      simp only [← Finset.sum_mul, sum_localWeight_div_totalWeight hγ_pos.ne', one_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne'])
  linarith [h, show 6 * L ^ 2 * (ρ ^ 2 * (σ_l ^ 2 + B ^ 2)) / kappaConst L η_l K =
    6 * ρ ^ 2 * L ^ 2 * (σ_l ^ 2 + B ^ 2) / kappaConst L η_l K by ring]

/-- Theorem 1 specialized to DFedADMM ($\rho = 0$). -/
theorem dfedAdmm_convergence {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {η_l lam : ℝ} {K T : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g : Ω → ℕ → Fin m → ℕ → E} {L σ_l B : ℝ} (σ_g : ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀
      (fun ω t i k ↦ localIterModel W η_l lam K (x₀ ω) (g ω) t i k) g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hstep : 96 * (K : ℝ) * L * η_l ≤ 1) (hK_ratio : lam / η_l ≤ (K : ℝ)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ ≤
      (∫ ω, globalObj f (auxSeqW W η_l lam K (x₀ ω) (g ω) 0) ∂μ - fStar) /
          (lam * kappaConst L η_l K * (T : ℝ)) +
        96 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        3 * lam ^ 2 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        L * lam * (σ_l ^ 2 + B ^ 2) / (2 * kappaConst L η_l K) +
        96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
          (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) /
          (kappaConst L η_l K * (1 - spectralRadiusPsi hW) ^ 2) +
        6 * lam ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          (kappaConst L η_l K * (1 - spectralRadiusPsi hW) ^ 2) := by
  have hStoch' : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀
      (fun ω t i k ↦ samEvalModel W η_l lam 0 K (x₀ ω) (g ω) (g ω) t i k) g σ_l := by
    simpa only [samEvalModel_zero_rho] using hStoch
  have h := dfedAdmmSam_convergence hW hx₀_cons σ_g hLower hL hStoch' hGrad hη hlam hle hK hT
    hstep hK_ratio
  simpa only [zero_pow two_ne_zero, mul_zero, zero_mul, zero_div, add_zero] using h

/-- Theorem 1 directly for the constructive oracle-driven trajectory
`dfedAdmmOraclePair` of Algorithm 1. -/
theorem dfedAdmmOracle_convergence {m : ℕ} [NeZero m] {E Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) (gradSample : Fin m → E → Ξ → E)
    {η_l lam ρ : ℝ} {K T : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    (ε₁ ε₂ : Ω → ℕ → Fin m → ℕ → Ξ) {L σ_l B : ℝ} (σ_g : ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀
      (fun ω t i k ↦ samEvalModel W η_l lam ρ K (x₀ ω)
        (dfedAdmmOracleAscentGrad samPerturb gradSample W η_l lam ρ K (x₀ ω) (ε₁ ω) (ε₂ ω))
        (dfedAdmmOracleDescentGrad samPerturb gradSample W η_l lam ρ K (x₀ ω) (ε₁ ω) (ε₂ ω))
        t i k)
      (fun ω ↦
        dfedAdmmOracleDescentGrad samPerturb gradSample W η_l lam ρ K (x₀ ω) (ε₁ ω) (ε₂ ω))
      σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hstep : 96 * (K : ℝ) * L * η_l ≤ 1) (hK_ratio : lam / η_l ≤ (K : ℝ)) :
    let g := fun ω ↦
      dfedAdmmOracleDescentGrad samPerturb gradSample W η_l lam ρ K (x₀ ω) (ε₁ ω) (ε₂ ω)
    let w₀ := fun ω ↦
      clientMean (dfedAdmmOraclePair samPerturb gradSample W η_l lam ρ K (x₀ ω) (ε₁ ω) (ε₂ ω) 0).1
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ ≤
      (∫ ω, globalObj f (w₀ ω) ∂μ - fStar) / (lam * kappaConst L η_l K * (T : ℝ)) +
        96 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        3 * lam ^ 2 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        L * lam * (σ_l ^ 2 + B ^ 2) / (2 * kappaConst L η_l K) +
        96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
          (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) /
          (kappaConst L η_l K * (1 - spectralRadiusPsi hW) ^ 2) +
        6 * lam ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          (kappaConst L η_l K * (1 - spectralRadiusPsi hW) ^ 2) +
        6 * ρ ^ 2 * L ^ 2 / kappaConst L η_l K := by
  have h := dfedAdmmSam_convergence hW hx₀_cons σ_g hLower hL hStoch hGrad hη hlam hle hK hT
    hstep hK_ratio
  simpa only [dfedAdmmOraclePair_zero, auxSeqW_zero, avgModel_def, clientModel_zero] using h

end Papers.arxiv_2308_08290
