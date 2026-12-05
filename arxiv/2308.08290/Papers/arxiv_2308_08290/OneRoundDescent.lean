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

public import Papers.arxiv_2308_08290.AuxiliaryLemmas

/-!
# One-Round Descent Analysis for DFedADMM and DFedADMM-SAM

This module formalizes Appendix Section 2.1 (`R1`, `R2`, Eq. 23 `\label{20}`, and the one-round
telescoping descent inequality on the auxiliary sequence $\mathbf{w}^t$) of *DFedADMM: Dual
Constraints Controlled Model Inconsistency for Decentralized Federated Learning*
(`arXiv:2308.08290v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_08290.kappaConst`, `Papers.arxiv_2308_08290.kappaConst_ge_three_eighths`,
  `Papers.arxiv_2308_08290.kappaConst_pos`:
  convergence denominator factor $\kappa = \frac{1}{2} - 1152 L^2 \eta_l^2 K^2$ and its lower
  bound $\kappa \ge \frac{3}{8}$ whenever $96 K L \eta_l \le 1$.
- `Papers.arxiv_2308_08290.integral_norm_auxSeqW_succ_sub_sq_le`,
  `Papers.arxiv_2308_08290.half_L_integral_norm_auxSeqW_succ_sub_sq_le`:
  Appendix `Bounded R1` bound:
  $\frac{L}{2}\mathbb{E}\|\mathbf{w}^{t+1} - \mathbf{w}^t\|^2 \le
  \frac{L}{2}\lambda^2(\sigma_l^2 + B^2)$.
- `Papers.arxiv_2308_08290.integral_inner_globalGrad_auxSeqW_succ_sub_eq`,
  `Papers.arxiv_2308_08290.bounded_R21_of_pertBound`,
  `Papers.arxiv_2308_08290.bounded_R2_of_pertBound`:
  Appendix `Bounded R2` bound for any perturbation envelope $P$.
- `Papers.arxiv_2308_08290.avg_integral_norm_globalGrad_clientModel_sq_le`:
  Appendix Eq. (23) bounding
  $\frac{1}{m}\sum_{i=1}^m \mathbb{E}\|\nabla f(x_i^t)\|^2$.
- `Papers.arxiv_2308_08290.one_round_descent_auxSeqW_of_pertBound`:
  one-round descent inequality linking $\lambda\kappa\mathbb{E}\|\nabla f(\mathbf{w}^t)\|^2$ to
  $\mathbb{E}[f(\mathbf{w}^t) - f(\mathbf{w}^{t+1})]$ plus drift and perturbation error terms.

## Source correspondence

- Appendix Section 2.1.1 (`Bounded R1`, Eq. 22):
  `integral_norm_auxSeqW_succ_sub_sq_le`, `half_L_integral_norm_auxSeqW_succ_sub_sq_le`
- Appendix Section 2.1.2 (`Bounded R2`): `integral_inner_globalGrad_auxSeqW_succ_sub_eq`,
  `bounded_R21_of_pertBound`, `bounded_R2_of_pertBound`
- Appendix Section 2.1.3 (`Bounded Global Gradient`, Eq. 21 `\label{L-smoth}`, Eq. 23 `\label{20}`):
  `avg_integral_norm_globalGrad_clientModel_sq_le`, `kappaConst`,
  `one_round_descent_auxSeqW_of_pertBound`

## Formalization Notes

- Appendix Section 2.1.3 (`tex/7-proof.tex:415-421`) uses $\eta_l \le 2\lambda$ when invoking
  Lemma 10's decay-factor bound; the valid sufficient condition is $\eta_l \le \lambda$ (see
  `README.md#formalization-notes`).
- In `Bounded R2` (`tex/7-proof.tex:375`) and Theorem 1, the source carries
  a spurious $\lambda(\sigma_l^2 + B^2)$ factor on the SAM perturbation term for normalized SAM; the
  parameterized bound `bounded_R2_of_pertBound` tracks the exact weighted expected squared
  perturbation $P$, yielding `6 * lam * L ^ 2 * P` before dividing by $\lambda\kappa$.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2308_08290

open MeasureTheory

/-! ### Helper Bounds and Convergence Factor $\kappa$ -/

/-- Convergence denominator constant $\kappa = \frac{1}{2} - 1152 L^2 \eta_l^2 K^2$. -/
noncomputable def kappaConst (L η_l : ℝ) (K : ℕ) : ℝ :=
  1 / 2 - 1152 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2

theorem kappaConst_def (L η_l : ℝ) (K : ℕ) :
    kappaConst L η_l K = 1 / 2 - 1152 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 := by rfl

/-- When $96 K L \eta_l \le 1$ and $0 \le L, \eta_l$, we have $\kappa \ge 3 / 8$. -/
theorem kappaConst_ge_three_eighths {L η_l : ℝ} {K : ℕ}
    (hL : 0 ≤ L) (hη : 0 ≤ η_l) (hstep : 96 * (K : ℝ) * L * η_l ≤ 1) :
    3 / 8 ≤ kappaConst L η_l K := by
  rw [kappaConst_def]
  have hnonneg : 0 ≤ 96 * (K : ℝ) * L * η_l := by positivity
  have hsq : (96 * (K : ℝ) * L * η_l) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hnonneg hstep 2
  have hprod : 1152 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 =
      (1 / 8 : ℝ) * (96 * (K : ℝ) * L * η_l) ^ 2 := by ring
  linarith

/-- Strict positivity $0 < \kappa$ when $96 K L \eta_l \le 1$. -/
theorem kappaConst_pos {L η_l : ℝ} {K : ℕ}
    (hL : 0 ≤ L) (hη : 0 ≤ η_l) (hstep : 96 * (K : ℝ) * L * η_l ≤ 1) :
    0 < kappaConst L η_l K := by
  linarith [kappaConst_ge_three_eighths hL hη hstep]

private theorem norm_sub_sq_le_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hdiff : 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 - ‖u - v‖ ^ 2 = ‖u + v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hnonneg : 0 ≤ ‖u + v‖ ^ 2 := sq_nonneg _
  linarith

private theorem norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simpa [sub_neg_eq_add, norm_neg] using norm_sub_sq_le_two u (-v)

private theorem norm_add3_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) : ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 - ‖a + b + c‖ ^ 2 =
      ‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 + ‖c - a‖ ^ 2 := by
    simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_left, real_inner_comm c a,
      real_inner_comm c b, real_inner_comm b a]
    ring
  have hnonneg : 0 ≤ ‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 + ‖c - a‖ ^ 2 := by positivity
  linarith

private theorem neg_inner_le_half_sum_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    -⟪u, v⟫_ℝ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  have h0 : 0 ≤ ‖u + v‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real] at h0
  linarith

private theorem integral_add_const_mono {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {f g : Ω → ℝ} {C : ℝ} (hf : MeasureTheory.Integrable f μ)
    (hg : MeasureTheory.Integrable g μ) (hpt : ∀ ω, f ω ≤ g ω + C) :
    ∫ ω, f ω ∂μ ≤ (∫ ω, g ω ∂μ) + C := by
  have hc : MeasureTheory.Integrable (fun _ : Ω ↦ C) μ := MeasureTheory.integrable_const C
  have hm : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω + C ∂μ :=
    MeasureTheory.integral_mono hf (hg.add hc) hpt
  rw [MeasureTheory.integral_add hg hc, MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, smul_eq_mul, one_mul] at hm
  exact hm

private theorem integral_add4_le {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {f g₁ g₂ g₃ g₄ : Ω → ℝ} (hf : MeasureTheory.Integrable f μ)
    (h₁ : MeasureTheory.Integrable g₁ μ) (h₂ : MeasureTheory.Integrable g₂ μ)
    (h₃ : MeasureTheory.Integrable g₃ μ) (h₄ : MeasureTheory.Integrable g₄ μ)
    (hpt : ∀ ω, f ω ≤ g₁ ω + g₂ ω + g₃ ω + g₄ ω) :
    ∫ ω, f ω ∂μ ≤ (∫ ω, g₁ ω ∂μ) + (∫ ω, g₂ ω ∂μ) + (∫ ω, g₃ ω ∂μ) + ∫ ω, g₄ ω ∂μ := by
  have hm : ∫ ω, f ω ∂μ ≤ ∫ ω, g₁ ω + g₂ ω + g₃ ω + g₄ ω ∂μ :=
    MeasureTheory.integral_mono hf (((h₁.add h₂).add h₃).add h₄) hpt
  have ha1 := MeasureTheory.integral_add ((h₁.add h₂).add h₃) h₄
  have ha2 := MeasureTheory.integral_add (h₁.add h₂) h₃
  have ha3 := MeasureTheory.integral_add h₁ h₂
  simp only [Pi.add_apply] at ha1 ha2 ha3
  linarith

/-! ### Appendix Section 2.1.1: Bounded R1 -/

/-- Step-norm bound $\mathbb{E}\|\mathbf{w}^{t+1} - \mathbf{w}^t\|^2 \le
\lambda^2(\sigma_l^2 + B^2)$. -/
theorem integral_norm_auxSeqW_succ_sub_sq_le {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {W : Matrix (Fin m) (Fin m) ℝ} (hcol : ∀ l : Fin m, ∑ i : Fin m, W i l = 1)
    {η_l lam : ℝ} {K : ℕ}
    {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {σ_l B : ℝ}
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (t : ℕ) :
    ∫ ω, ‖auxSeqW W η_l lam K (x₀ ω) (g ω) (t + 1) -
        auxSeqW W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ∂μ ≤
      lam ^ 2 * (σ_l ^ 2 + B ^ 2) := by
  have hγ_pos : 0 < totalWeight η_l lam K := totalWeight_pos hη hlam hle hK
  have hpt : ∀ ω, ‖auxSeqW W η_l lam K (x₀ ω) (g ω) (t + 1) -
        auxSeqW W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 =
      lam ^ 2 * ‖clientMean (fun i ↦ ∑ k ∈ Finset.range K,
        (localWeight η_l lam K k / totalWeight η_l lam K) • g ω t i k)‖ ^ 2 := fun ω ↦ by
    rw [auxSeqW_succ_eq hcol η_l hlam.ne' hγ_pos.ne' (x₀ ω) (g ω) t, sub_sub_cancel_left,
      norm_neg, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
  simp_rw [hpt, MeasureTheory.integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_norm_clientMean_weighted_stochGrad_sq_le hStoch hGrad hη hlam hle hK t)
    (sq_nonneg lam)

/-- Appendix `Bounded R1`:
$\frac{L}{2}\mathbb{E}\|\mathbf{w}^{t+1} - \mathbf{w}^t\|^2 \le
\frac{L}{2}\lambda^2(\sigma_l^2 + B^2)$. -/
theorem half_L_integral_norm_auxSeqW_succ_sub_sq_le {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {W : Matrix (Fin m) (Fin m) ℝ} (hcol : ∀ l : Fin m, ∑ i : Fin m, W i l = 1)
    {η_l lam : ℝ} {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {L σ_l B : ℝ}
    (hL : IsLSmooth L f gradF)
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (t : ℕ) :
    (L / 2) * ∫ ω, ‖auxSeqW W η_l lam K (x₀ ω) (g ω) (t + 1) -
        auxSeqW W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ∂μ ≤
      (L / 2) * lam ^ 2 * (σ_l ^ 2 + B ^ 2) := by
  have h1 := integral_norm_auxSeqW_succ_sub_sq_le hcol hStoch hGrad hη hlam hle hK t
  have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hL.nonneg (by norm_num : (0 : ℝ) ≤ 2))
  linarith

/-! ### Appendix Section 2.1.2: Bounded R2 -/

private noncomputable def weightedClientGradMean {m : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E]
    (η_l lam : ℝ) (K : ℕ) (gradF : Fin m → E → E) (xEval : Fin m → ℕ → E) : E :=
  clientMean (fun i ↦ ∑ k ∈ Finset.range K,
    (localWeight η_l lam K k / totalWeight η_l lam K) • gradF i (xEval i k))

private theorem memLp_weightedClientGradMean {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    (η_l lam : ℝ) {K : ℕ} {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {σ_l : ℝ}
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l) (t : ℕ) :
    MeasureTheory.MemLp
      (fun ω ↦ weightedClientGradMean η_l lam K gradF (xEval ω t)) 2 μ := by
  refine memLp_clientMean fun i ↦ MeasureTheory.memLp_finsetSum _ fun k _ ↦ ?_
  exact (hStoch.memLp_gradF_xEval t i k).const_smul
    (localWeight η_l lam K k / totalWeight η_l lam K)

/-- Exact conditional-expectation identity for `R2`:
$\mathbb{E}\langle \nabla f(w^t), w^{t+1} - w^t \rangle =
\lambda \mathbb{E}\langle \nabla f(w^t), \nabla f(w^t) - \overline{g}_{\mathrm{eval}}^t \rangle
- \lambda \mathbb{E}\|\nabla f(w^t)\|^2$. -/
theorem integral_inner_globalGrad_auxSeqW_succ_sub_eq {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {W : Matrix (Fin m) (Fin m) ℝ} (hcol : ∀ l : Fin m, ∑ i : Fin m, W i l = 1)
    {η_l lam : ℝ} {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {L σ_l : ℝ}
    (hL : IsLSmooth L f gradF)
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (t : ℕ) :
    ∫ ω, ⟪globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t),
        auxSeqW W η_l lam K (x₀ ω) (g ω) (t + 1) -
          auxSeqW W η_l lam K (x₀ ω) (g ω) t⟫_ℝ ∂μ =
      lam * ∫ ω, ⟪globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t),
          globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t) -
            (m : ℝ)⁻¹ • ∑ i : Fin m, ∑ k ∈ Finset.range K,
              (localWeight η_l lam K k / totalWeight η_l lam K) •
                gradF i (xEval ω t i k)⟫_ℝ ∂μ -
        lam * ∫ ω, ‖globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ := by
  set γ := totalWeight η_l lam K
  have hγ_pos : 0 < γ := totalWeight_pos hη hlam hle hK
  let w : Ω → E := fun ω ↦ auxSeqW W η_l lam K (x₀ ω) (g ω) t
  let gw : Ω → E := fun ω ↦ globalGrad gradF (w ω)
  let u : Ω → E := fun ω ↦ weightedClientGradMean η_l lam K gradF (xEval ω t)
  have hw_lp : MeasureTheory.MemLp w 2 μ :=
    memLp_auxSeqW W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t
  have hgw_lp : MeasureTheory.MemLp gw 2 μ := hL.memLp_globalGrad_comp hw_lp
  have hu_lp : MeasureTheory.MemLp u 2 μ := memLp_weightedClientGradMean η_l lam hStoch t
  have hint_step :
      ∫ ω, ⟪gw ω, auxSeqW W η_l lam K (x₀ ω) (g ω) (t + 1) - w ω⟫_ℝ ∂μ =
        -(lam * ∫ ω, ⟪gw ω, u ω⟫_ℝ ∂μ) := by
    have hpt : ∀ ω, ⟪gw ω, auxSeqW W η_l lam K (x₀ ω) (g ω) (t + 1) - w ω⟫_ℝ =
        -(lam * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
          (localWeight η_l lam K k / γ) * ⟪gw ω, g ω t i k⟫_ℝ)) := fun ω ↦ by
      rw [auxSeqW_succ_eq hcol η_l hlam.ne' hγ_pos.ne' (x₀ ω) (g ω) t]
      simp only [w, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, clientMean_def,
        inner_sum]
      dsimp only [γ]
    have hg_int : ∀ i : Fin m, ∀ k,
        MeasureTheory.Integrable (fun ω ↦ (localWeight η_l lam K k / γ) * ⟪gw ω, g ω t i k⟫_ℝ) μ :=
      fun i k ↦ (memLp_two_integrable_inner hgw_lp (hStoch.memLp_g t i k)).const_mul _
    have hG_int : ∀ i : Fin m, ∀ k,
        MeasureTheory.Integrable
          (fun ω ↦ (localWeight η_l lam K k / γ) * ⟪gw ω, gradF i (xEval ω t i k)⟫_ℝ) μ :=
      fun i k ↦ (memLp_two_integrable_inner hgw_lp (hStoch.memLp_gradF_xEval t i k)).const_mul _
    have hterm : ∀ i : Fin m, ∀ k,
        ∫ ω, ⟪gw ω, g ω t i k⟫_ℝ ∂μ = ∫ ω, ⟪gw ω, gradF i (xEval ω t i k)⟫_ℝ ∂μ := fun i k ↦ by
      have h0 := hStoch.integral_inner_globalGrad_auxSeqW_sub_eq_zero hL W η_l lam t i k
      have hsub : (fun ω ↦ ⟪gw ω, g ω t i k - gradF i (xEval ω t i k)⟫_ℝ) =
          fun ω ↦ ⟪gw ω, g ω t i k⟫_ℝ - ⟪gw ω, gradF i (xEval ω t i k)⟫_ℝ := by
        ext ω; exact inner_sub_right _ _ _
      rw [hsub,
        MeasureTheory.integral_sub (memLp_two_integrable_inner hgw_lp (hStoch.memLp_g t i k))
          (memLp_two_integrable_inner hgw_lp (hStoch.memLp_gradF_xEval t i k)),
        sub_eq_zero] at h0
      exact h0
    simp_rw [hpt, MeasureTheory.integral_neg, MeasureTheory.integral_const_mul]
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ hg_int i k]
    have hsum_eq :
        ∑ i : Fin m, ∫ ω, ∑ k ∈ Finset.range K,
            (localWeight η_l lam K k / γ) * ⟪gw ω, g ω t i k⟫_ℝ ∂μ =
          ∑ i : Fin m, ∫ ω, ∑ k ∈ Finset.range K,
            (localWeight η_l lam K k / γ) * ⟪gw ω, gradF i (xEval ω t i k)⟫_ℝ ∂μ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hg_int i k,
        MeasureTheory.integral_finsetSum _ fun k _ ↦ hG_int i k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hterm i k]
    rw [hsum_eq, ← MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ hG_int i k]
    congr 2; rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [u, weightedClientGradMean, γ]
    simp only [clientMean_def, real_inner_smul_right, inner_sum]
  have hdiff_eq :
      lam * ∫ ω, ⟪gw ω, gw ω - u ω⟫_ℝ ∂μ - lam * ∫ ω, ‖gw ω‖ ^ 2 ∂μ =
        -(lam * ∫ ω, ⟪gw ω, u ω⟫_ℝ ∂μ) := by
    have h1 := memLp_two_integrable_inner hgw_lp hgw_lp
    have h2 := memLp_two_integrable_inner hgw_lp hu_lp
    have hsub : (fun ω ↦ ⟪gw ω, gw ω - u ω⟫_ℝ) = fun ω ↦ ⟪gw ω, gw ω⟫_ℝ - ⟪gw ω, u ω⟫_ℝ := by
      ext ω; exact inner_sub_right _ _ _
    have hnorm : (fun ω ↦ ‖gw ω‖ ^ 2) = fun ω ↦ ⟪gw ω, gw ω⟫_ℝ := by
      ext ω; exact (real_inner_self_eq_norm_sq _).symm
    rw [hsub, hnorm, MeasureTheory.integral_sub h1 h2]; ring
  rw [hint_step, ← hdiff_eq]
  dsimp only [u, weightedClientGradMean, γ, gw, w]
  simp_rw [clientMean_def]

/-- Appendix `Bounded R2.1` for any perturbation envelope `Q` with weighted expected bound `P`. -/
theorem bounded_R21_of_pertBound {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {η_l lam : ℝ} {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {L σ_l B : ℝ} (σ_g : ℝ)
    (hL : IsLSmooth L f gradF)
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (t : ℕ)
    (Q : Ω → Fin m → ℕ → ℝ) (P : ℝ)
    (hQ_int : ∀ i : Fin m, ∀ k : ℕ, MeasureTheory.Integrable (fun ω ↦ Q ω i k) μ)
    (hQ_pt : ∀ ω, ∀ i : Fin m, ∀ k ∈ Finset.range K,
      ‖xEval ω t i k - localIterModel W η_l lam K (x₀ ω) (g ω) t i k‖ ^ 2 ≤ Q ω i k)
    (hQ_bound : (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
      (localWeight η_l lam K k / totalWeight η_l lam K) * ∫ ω, Q ω i k ∂μ ≤ P) :
    lam * ∫ ω, ⟪globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t),
        globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t) -
          (m : ℝ)⁻¹ • ∑ i : Fin m, ∑ k ∈ Finset.range K,
            (localWeight η_l lam K k / totalWeight η_l lam K) •
              gradF i (xEval ω t i k)⟫_ℝ ∂μ ≤
      96 * lam * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) +
        288 * lam * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i)‖ ^ 2 ∂μ) +
        6 * lam * L ^ 2 * consensusDriftBoundC2 η_l lam K σ_g σ_l B /
          (1 - spectralRadiusPsi hW) ^ 2 +
        6 * lam * L ^ 2 * lam ^ 2 * (totalWeight η_l lam K - 1) ^ 2 *
          (1 + (totalWeight η_l lam K - 1) ^ 2 / totalWeight η_l lam K ^ 2) *
          (σ_l ^ 2 + B ^ 2) +
        (1 / 2 : ℝ) * lam * ∫ ω, ‖globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ +
        6 * lam * L ^ 2 * P := by
  set γ := totalWeight η_l lam K
  have hγ_pos : 0 < γ := totalWeight_pos hη hlam hle hK
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  let w : Ω → E := fun ω ↦ auxSeqW W η_l lam K (x₀ ω) (g ω) t
  let gw : Ω → E := fun ω ↦ globalGrad gradF (w ω)
  let u : Ω → E := fun ω ↦ weightedClientGradMean η_l lam K gradF (xEval ω t)
  have hw_lp : MeasureTheory.MemLp w 2 μ :=
    memLp_auxSeqW W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t
  have hgw_lp : MeasureTheory.MemLp gw 2 μ := hL.memLp_globalGrad_comp hw_lp
  have hu_lp : MeasureTheory.MemLp u 2 μ := memLp_weightedClientGradMean η_l lam hStoch t
  have hdiff_lp : MeasureTheory.MemLp (fun ω ↦ gw ω - u ω) 2 μ := hgw_lp.sub hu_lp
  have hinner_int : MeasureTheory.Integrable (fun ω ↦ ⟪gw ω, gw ω - u ω⟫_ℝ) μ :=
    memLp_two_integrable_inner hgw_lp hdiff_lp
  have hgw_sq_int : MeasureTheory.Integrable (fun ω ↦ ‖gw ω‖ ^ 2) μ := hgw_lp.norm.integrable_sq
  have hdiff_sq_int : MeasureTheory.Integrable (fun ω ↦ ‖gw ω - u ω‖ ^ 2) μ :=
    hdiff_lp.norm.integrable_sq
  have hinner_pt : ∀ ω, ⟪gw ω, gw ω - u ω⟫_ℝ ≤ (1 / 2 : ℝ) * ‖gw ω‖ ^ 2 +
      (1 / 2 : ℝ) * ‖u ω - gw ω‖ ^ 2 := fun ω ↦ by
    have h1 := neg_inner_le_half_sum_norm_sq (gw ω) (u ω - gw ω)
    have h2 : -(u ω - gw ω) = gw ω - u ω := by module
    rwa [← inner_neg_right, h2] at h1
  have hdiff_sq_eq : (fun ω ↦ ‖gw ω - u ω‖ ^ 2) = fun ω ↦ ‖u ω - gw ω‖ ^ 2 := by
    ext ω; rw [norm_sub_rev]
  have hint1 : ∫ ω, ⟪gw ω, gw ω - u ω⟫_ℝ ∂μ ≤ (1 / 2 : ℝ) * (∫ ω, ‖gw ω‖ ^ 2 ∂μ) +
      (1 / 2 : ℝ) * ∫ ω, ‖u ω - gw ω‖ ^ 2 ∂μ := by
    have hm : ∫ ω, ⟪gw ω, gw ω - u ω⟫_ℝ ∂μ ≤
        ∫ ω, (1 / 2 : ℝ) * ‖gw ω‖ ^ 2 + (1 / 2 : ℝ) * ‖gw ω - u ω‖ ^ 2 ∂μ :=
      MeasureTheory.integral_mono hinner_int
        ((hgw_sq_int.const_mul (1 / 2 : ℝ)).add (hdiff_sq_int.const_mul (1 / 2 : ℝ)))
        (fun ω ↦ by
          have h := hinner_pt ω
          rwa [norm_sub_rev (u ω) (gw ω)] at h)
    rw [MeasureTheory.integral_add (hgw_sq_int.const_mul _) (hdiff_sq_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hdiff_sq_eq] at hm
    exact hm
  have hgw_eq : ∀ ω, gw ω = clientMean (fun i ↦ ∑ k ∈ Finset.range K,
      (localWeight η_l lam K k / γ) • gradF i (w ω)) := fun ω ↦ by
    simp only [gw, globalGrad_def, clientMean_def]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul, sum_localWeight_div_totalWeight hγ_pos.ne', one_smul]
  have hdiff_pt : ∀ ω, ‖u ω - gw ω‖ ^ 2 ≤
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (localWeight η_l lam K k / γ) * ‖gradF i (xEval ω t i k) - gradF i (w ω)‖ ^ 2 :=
    fun ω ↦ by
    have hsub : u ω - gw ω = clientMean (fun i ↦ ∑ k ∈ Finset.range K,
        (localWeight η_l lam K k / γ) • (gradF i (xEval ω t i k) - gradF i (w ω))) := by
      rw [hgw_eq ω]
      dsimp only [u, weightedClientGradMean]
      rw [← clientMean_sub]
      congr 1; ext i
      rw [Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
    rw [hsub]
    refine (norm_clientMean_sq_le _).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ norm_sum_localWeight_div_sq_le hη hlam hle hK _)
      (inv_nonneg.mpr hm_pos.le))
  have hgrad_diff_int : ∀ i : Fin m, ∀ k,
      MeasureTheory.Integrable (fun ω ↦ ‖gradF i (xEval ω t i k) - gradF i (w ω)‖ ^ 2) μ :=
    fun i k ↦
      ((hStoch.memLp_gradF_xEval t i k).sub (hL.memLp_gradF_comp i hw_lp)).norm.integrable_sq
  have hrhs_int : MeasureTheory.Integrable (fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
      (localWeight η_l lam K k / γ) * ‖gradF i (xEval ω t i k) - gradF i (w ω)‖ ^ 2) μ :=
    (MeasureTheory.integrable_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun k _ ↦
        (hgrad_diff_int i k).const_mul _).const_mul (m : ℝ)⁻¹
  have hint2 : ∫ ω, ‖u ω - gw ω‖ ^ 2 ∂μ ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
      (localWeight η_l lam K k / γ) * ∫ ω, ‖gradF i (xEval ω t i k) - gradF i (w ω)‖ ^ 2 ∂μ := by
    have hm := MeasureTheory.integral_mono
      (by rw [← hdiff_sq_eq]; exact hdiff_sq_int) hrhs_int hdiff_pt
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hgrad_diff_int i k).const_mul _] at hm
    refine hm.trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (hgrad_diff_int i k).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ MeasureTheory.integral_const_mul _ _
  have hpt_grad : ∀ ω, ∀ i : Fin m, ∀ k ∈ Finset.range K,
      ‖gradF i (xEval ω t i k) - gradF i (w ω)‖ ^ 2 ≤
        6 * L ^ 2 * ‖localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
          clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 +
        6 * L ^ 2 * Q ω i k +
        3 * L ^ 2 * ‖clientModel W η_l lam K (x₀ ω) (g ω) t i -
          avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 +
        3 * L ^ 2 * ‖w ω - avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 := fun ω i k hk ↦ by
    have hlip : ‖gradF i (xEval ω t i k) - gradF i (w ω)‖ ^ 2 ≤
        L ^ 2 * ‖xEval ω t i k - w ω‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hL.lipschitz i (xEval ω t i k) (w ω)) 2
      rwa [mul_pow] at h1
    have hsplit3 : xEval ω t i k - w ω =
        (xEval ω t i k - clientModel W η_l lam K (x₀ ω) (g ω) t i) +
        (clientModel W η_l lam K (x₀ ω) (g ω) t i - avgModel W η_l lam K (x₀ ω) (g ω) t) +
        (avgModel W η_l lam K (x₀ ω) (g ω) t - w ω) := by module
    have h3 : ‖xEval ω t i k - w ω‖ ^ 2 ≤
        3 * ‖xEval ω t i k - clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 +
        3 * ‖clientModel W η_l lam K (x₀ ω) (g ω) t i - avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 +
        3 * ‖w ω - avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 := by
      rw [hsplit3]
      simpa [norm_sub_rev] using norm_add3_sq_le
        (xEval ω t i k - clientModel W η_l lam K (x₀ ω) (g ω) t i)
        (clientModel W η_l lam K (x₀ ω) (g ω) t i - avgModel W η_l lam K (x₀ ω) (g ω) t)
        (avgModel W η_l lam K (x₀ ω) (g ω) t - w ω)
    have hsplit2 : xEval ω t i k - clientModel W η_l lam K (x₀ ω) (g ω) t i =
        (localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
          clientModel W η_l lam K (x₀ ω) (g ω) t i) +
        (xEval ω t i k - localIterModel W η_l lam K (x₀ ω) (g ω) t i k) := by module
    have h2 : ‖xEval ω t i k - clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ≤
        2 * ‖localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
            clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 +
          2 * Q ω i k := by
      rw [hsplit2]
      have ha := norm_add_sq_le_two
        (localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
          clientModel W η_l lam K (x₀ ω) (g ω) t i)
        (xEval ω t i k - localIterModel W η_l lam K (x₀ ω) (g ω) t i k)
      linarith [hQ_pt ω i k hk]
    have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
    nlinarith
  have hloc_int : ∀ i : Fin m, ∀ k, MeasureTheory.Integrable
      (fun ω ↦ ‖localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
        clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2) μ := fun i k ↦
    ((memLp_localIterModel W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t i k).sub
      (memLp_clientModel W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t i)).norm.integrable_sq
  have hcon_int : ∀ i : Fin m, MeasureTheory.Integrable
      (fun ω ↦ ‖clientModel W η_l lam K (x₀ ω) (g ω) t i -
        avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2) μ := fun i ↦
    ((memLp_clientModel W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t i).sub
      (memLp_avgModel W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t)).norm.integrable_sq
  have hdev_int : MeasureTheory.Integrable
      (fun ω ↦ ‖w ω - avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2) μ :=
    (hw_lp.sub (memLp_avgModel W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t)).norm.integrable_sq
  have hint_ik : ∀ i : Fin m, ∀ k ∈ Finset.range K,
      ∫ ω, ‖gradF i (xEval ω t i k) - gradF i (w ω)‖ ^ 2 ∂μ ≤
        6 * L ^ 2 * ∫ ω, ‖localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
            clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ +
          6 * L ^ 2 * ∫ ω, Q ω i k ∂μ +
          3 * L ^ 2 * ∫ ω, ‖clientModel W η_l lam K (x₀ ω) (g ω) t i -
            avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ∂μ +
          3 * L ^ 2 * ∫ ω, ‖w ω - avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ∂μ := fun i k hk ↦ by
    have hm := integral_add4_le (hgrad_diff_int i k)
      ((hloc_int i k).const_mul (6 * L ^ 2)) ((hQ_int i k).const_mul (6 * L ^ 2))
      ((hcon_int i).const_mul (3 * L ^ 2)) (hdev_int.const_mul (3 * L ^ 2))
      (fun ω ↦ hpt_grad ω i k hk)
    rwa [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hm
  have hw_nonneg : ∀ k, 0 ≤ localWeight η_l lam K k / γ := fun k ↦
    div_nonneg (localWeight_nonneg hη.le hlam hle K k) hγ_pos.le
  have hw_sum : ∑ k ∈ Finset.range K, localWeight η_l lam K k / γ = 1 :=
    sum_localWeight_div_totalWeight hγ_pos.ne'
  have havg_bound : (1 / 2 : ℝ) * ∫ ω, ‖u ω - gw ω‖ ^ 2 ∂μ ≤
      6 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (localWeight η_l lam K k / γ) *
          ∫ ω, ‖localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
            clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ) +
      6 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (localWeight η_l lam K k / γ) * ∫ ω, Q ω i k ∂μ) +
      3 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖clientModel W η_l lam K (x₀ ω) (g ω) t i -
          avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ∂μ) +
      3 * L ^ 2 * ∫ ω, ‖w ω - avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ∂μ := by
    have hsum1 : (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
          (localWeight η_l lam K k / γ) *
            ∫ ω, ‖gradF i (xEval ω t i k) - gradF i (w ω)‖ ^ 2 ∂μ ≤
        6 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
          (localWeight η_l lam K k / γ) *
            ∫ ω, ‖localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
              clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ) +
        6 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
          (localWeight η_l lam K k / γ) * ∫ ω, Q ω i k ∂μ) +
        3 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖clientModel W η_l lam K (x₀ ω) (g ω) t i -
            avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ∂μ) +
        3 * L ^ 2 * ∫ ω, ‖w ω - avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ∂μ := by
      have hterm := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
          Finset.sum_le_sum (s := Finset.range K) fun k hk ↦
            mul_le_mul_of_nonneg_left (hint_ik i k hk) (hw_nonneg k))
        (inv_nonneg.mpr hm_pos.le)
      refine hterm.trans_eq ?_
      simp only [mul_add, Finset.sum_add_distrib]
      have hs1 : ∑ i : Fin m, ∑ k ∈ Finset.range K,
            localWeight η_l lam K k / γ * (6 * L ^ 2 *
              ∫ ω, ‖localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
                clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ) =
          6 * L ^ 2 * ∑ i : Fin m, ∑ k ∈ Finset.range K,
            (localWeight η_l lam K k / γ) *
              ∫ ω, ‖localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
                clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ := by
        simp_rw [mul_left_comm (localWeight η_l lam K _ / γ) (6 * L ^ 2), ← Finset.mul_sum]
      have hs2 : ∑ i : Fin m, ∑ k ∈ Finset.range K,
            localWeight η_l lam K k / γ * (6 * L ^ 2 * ∫ ω, Q ω i k ∂μ) =
          6 * L ^ 2 * ∑ i : Fin m, ∑ k ∈ Finset.range K,
            (localWeight η_l lam K k / γ) * ∫ ω, Q ω i k ∂μ := by
        simp_rw [mul_left_comm (localWeight η_l lam K _ / γ) (6 * L ^ 2), ← Finset.mul_sum]
      have hs3 : ∑ i : Fin m, ∑ _k ∈ Finset.range K,
            localWeight η_l lam K _k / γ * (3 * L ^ 2 *
              ∫ ω, ‖clientModel W η_l lam K (x₀ ω) (g ω) t i -
                avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ∂μ) =
          3 * L ^ 2 * ∑ i : Fin m,
            ∫ ω, ‖clientModel W η_l lam K (x₀ ω) (g ω) t i -
              avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ∂μ := by
        simp only [← Finset.sum_mul, hw_sum, one_mul, ← Finset.mul_sum]
      have hs4 : ∑ _i : Fin m, ∑ _k ∈ Finset.range K,
            localWeight η_l lam K _k / γ * (3 * L ^ 2 *
              ∫ ω, ‖w ω - avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ∂μ) =
          (m : ℝ) * (3 * L ^ 2 *
              ∫ ω, ‖w ω - avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ∂μ) := by
        simp only [← Finset.sum_mul, hw_sum, one_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
      rw [hs1, hs2, hs3, hs4]
      field_simp [hm_pos.ne']
    have hnonneg_sum : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (localWeight η_l lam K k / γ) *
          ∫ ω, ‖gradF i (xEval ω t i k) - gradF i (w ω)‖ ^ 2 ∂μ :=
      mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_nonneg k)
          (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _))
    have hhalf_le : (1 / 2 : ℝ) * ∫ ω, ‖u ω - gw ω‖ ^ 2 ∂μ ≤
        (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
          (localWeight η_l lam K k / γ) *
            ∫ ω, ‖gradF i (xEval ω t i k) - gradF i (w ω)‖ ^ 2 ∂μ := by
      linarith [hint2]
    exact hhalf_le.trans hsum1
  have hL6 := weighted_avg_integral_norm_localIterModel_sub_clientModel_sq_le (W := W)
    σ_g hStoch hGrad hη hlam hle hK t
  have hL7 := avg_integral_norm_clientModel_sub_avgModel_sq_le
    hW hx₀_cons σ_g hStoch hGrad hη hlam hle hK t
  have hL9 := integral_norm_auxSeqW_sub_avgModel_sq_le
    hW.col_sum_eq_one hStoch hGrad hη hlam hle hK t
  have h6L2 : 0 ≤ 6 * L ^ 2 := by positivity
  have h3L2 : 0 ≤ 3 * L ^ 2 := by positivity
  have hA1 : 6 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (localWeight η_l lam K k / γ) *
          ∫ ω, ‖localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
            clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ) ≤
      96 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) +
        288 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i)‖ ^ 2 ∂μ) := by
    have h1 := mul_le_mul_of_nonneg_left hL6 h6L2
    rw [localDriftBoundC0_def] at h1
    linarith
  have hA2 : 6 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (localWeight η_l lam K k / γ) * ∫ ω, Q ω i k ∂μ) ≤ 6 * L ^ 2 * P :=
    mul_le_mul_of_nonneg_left hQ_bound h6L2
  have hA3 : 3 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖clientModel W η_l lam K (x₀ ω) (g ω) t i -
          avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ∂μ) ≤
      6 * L ^ 2 * consensusDriftBoundC2 η_l lam K σ_g σ_l B /
        (1 - spectralRadiusPsi hW) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hL7 h3L2
    refine h1.trans_eq ?_; ring
  have hA4 : 3 * L ^ 2 * ∫ ω, ‖w ω - avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ∂μ ≤
      6 * L ^ 2 * lam ^ 2 * (γ - 1) ^ 2 *
        (1 + (γ - 1) ^ 2 / γ ^ 2) * (σ_l ^ 2 + B ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hL9 h3L2
    refine h1.trans_eq ?_; dsimp only [γ]; ring
  have hcomb : ∫ ω, ⟪gw ω, gw ω - u ω⟫_ℝ ∂μ ≤
      (96 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) +
        288 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i)‖ ^ 2 ∂μ) +
        6 * L ^ 2 * consensusDriftBoundC2 η_l lam K σ_g σ_l B /
          (1 - spectralRadiusPsi hW) ^ 2 +
        6 * L ^ 2 * lam ^ 2 * (γ - 1) ^ 2 *
          (1 + (γ - 1) ^ 2 / γ ^ 2) * (σ_l ^ 2 + B ^ 2) +
        (1 / 2 : ℝ) * ∫ ω, ‖gw ω‖ ^ 2 ∂μ + 6 * L ^ 2 * P) := by
    linarith [hint1, havg_bound, hA1, hA2, hA3, hA4]
  have hmul := mul_le_mul_of_nonneg_left hcomb hlam.le
  simp only [u, weightedClientGradMean, clientMean_def, γ] at hmul
  refine hmul.trans_eq ?_
  ring

/-- Appendix `Bounded R2` for any perturbation envelope `Q` with weighted expected bound `P`. -/
theorem bounded_R2_of_pertBound {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {η_l lam : ℝ} {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {L σ_l B : ℝ} (σ_g : ℝ)
    (hL : IsLSmooth L f gradF)
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (t : ℕ)
    (Q : Ω → Fin m → ℕ → ℝ) (P : ℝ)
    (hQ_int : ∀ i : Fin m, ∀ k : ℕ, MeasureTheory.Integrable (fun ω ↦ Q ω i k) μ)
    (hQ_pt : ∀ ω, ∀ i : Fin m, ∀ k ∈ Finset.range K,
      ‖xEval ω t i k - localIterModel W η_l lam K (x₀ ω) (g ω) t i k‖ ^ 2 ≤ Q ω i k)
    (hQ_bound : (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
      (localWeight η_l lam K k / totalWeight η_l lam K) * ∫ ω, Q ω i k ∂μ ≤ P) :
    ∫ ω, ⟪globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t),
        auxSeqW W η_l lam K (x₀ ω) (g ω) (t + 1) -
          auxSeqW W η_l lam K (x₀ ω) (g ω) t⟫_ℝ ∂μ ≤
      96 * lam * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) +
        288 * lam * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i)‖ ^ 2 ∂μ) +
        6 * lam * L ^ 2 * consensusDriftBoundC2 η_l lam K σ_g σ_l B /
          (1 - spectralRadiusPsi hW) ^ 2 +
        6 * lam * L ^ 2 * lam ^ 2 * (totalWeight η_l lam K - 1) ^ 2 *
          (1 + (totalWeight η_l lam K - 1) ^ 2 / totalWeight η_l lam K ^ 2) *
          (σ_l ^ 2 + B ^ 2) -
        (1 / 2 : ℝ) * lam * ∫ ω, ‖globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ +
        6 * lam * L ^ 2 * P := by
  have heq := integral_inner_globalGrad_auxSeqW_succ_sub_eq
    hW.col_sum_eq_one hL hStoch hη hlam hle hK t
  have h21 := bounded_R21_of_pertBound hW hx₀_cons σ_g hL hStoch hGrad hη hlam hle hK t
    Q P hQ_int hQ_pt hQ_bound
  linarith

/-! ### Appendix Section 2.1.3: Eq. (23) and One-Round Descent -/

/-- Appendix Eq. (23):
$\frac{1}{m}\sum_{i=1}^m \mathbb{E}\|\nabla f(x_i^t)\|^2 \le
\frac{4 L^2 C_2}{(1-\psi)^2} + 8 L^2 \lambda^2 (\gamma - 1)^2
\bigl(1 + \frac{(\gamma - 1)^2}{\gamma^2}\bigr)(\sigma_l^2 + B^2) +
4\mathbb{E}\|\nabla f(w^t)\|^2$. -/
theorem avg_integral_norm_globalGrad_clientModel_sq_le {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {η_l lam : ℝ} {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {L σ_l B : ℝ} (σ_g : ℝ)
    (hL : IsLSmooth L f gradF)
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (t : ℕ) :
    (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i)‖ ^ 2 ∂μ ≤
      4 * L ^ 2 * consensusDriftBoundC2 η_l lam K σ_g σ_l B /
          (1 - spectralRadiusPsi hW) ^ 2 +
        8 * L ^ 2 * lam ^ 2 * (totalWeight η_l lam K - 1) ^ 2 *
          (1 + (totalWeight η_l lam K - 1) ^ 2 / totalWeight η_l lam K ^ 2) *
          (σ_l ^ 2 + B ^ 2) +
        4 * ∫ ω, ‖globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  let w : Ω → E := fun ω ↦ auxSeqW W η_l lam K (x₀ ω) (g ω) t
  let avg : Ω → E := fun ω ↦ avgModel W η_l lam K (x₀ ω) (g ω) t
  have hgw_int : MeasureTheory.Integrable (fun ω ↦ ‖globalGrad gradF (w ω)‖ ^ 2) μ :=
    (hL.memLp_globalGrad_comp
      (memLp_auxSeqW W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t)).norm.integrable_sq
  have hdev_int : MeasureTheory.Integrable (fun ω ↦ ‖w ω - avg ω‖ ^ 2) μ :=
    ((memLp_auxSeqW W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t).sub
      (memLp_avgModel W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t)).norm.integrable_sq
  have hi_le : ∀ i : Fin m,
      ∫ ω, ‖globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i)‖ ^ 2 ∂μ ≤
        2 * L ^ 2 * ∫ ω, ‖clientModel W η_l lam K (x₀ ω) (g ω) t i - avg ω‖ ^ 2 ∂μ +
          4 * L ^ 2 * ∫ ω, ‖w ω - avg ω‖ ^ 2 ∂μ +
          4 * ∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ := fun i ↦ by
    have hxi_int : MeasureTheory.Integrable
        (fun ω ↦ ‖globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i)‖ ^ 2) μ :=
      (hL.memLp_globalGrad_comp
        (memLp_clientModel W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t i)).norm.integrable_sq
    have hcon_int : MeasureTheory.Integrable
        (fun ω ↦ ‖clientModel W η_l lam K (x₀ ω) (g ω) t i - avg ω‖ ^ 2) μ :=
      ((memLp_clientModel W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t i).sub
        (memLp_avgModel W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t)).norm.integrable_sq
    have hpt : ∀ ω, ‖globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i)‖ ^ 2 ≤
        2 * L ^ 2 * ‖clientModel W η_l lam K (x₀ ω) (g ω) t i - avg ω‖ ^ 2 +
          4 * L ^ 2 * ‖w ω - avg ω‖ ^ 2 + 4 * ‖globalGrad gradF (w ω)‖ ^ 2 := fun ω ↦ by
      have hsp1 : globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i) =
          (globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i) -
            globalGrad gradF (avg ω)) +
          ((globalGrad gradF (avg ω) - globalGrad gradF (w ω)) + globalGrad gradF (w ω)) := by
        module
      have h1 := norm_add_sq_le_two
        (globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i) - globalGrad gradF (avg ω))
        ((globalGrad gradF (avg ω) - globalGrad gradF (w ω)) + globalGrad gradF (w ω))
      have h2 := norm_add_sq_le_two
        (globalGrad gradF (avg ω) - globalGrad gradF (w ω)) (globalGrad gradF (w ω))
      have hlip1 := pow_le_pow_left₀ (norm_nonneg _) (hL.lipschitz_globalGrad
        (clientModel W η_l lam K (x₀ ω) (g ω) t i) (avg ω)) 2
      have hlip2 := pow_le_pow_left₀ (norm_nonneg _)
        (hL.lipschitz_globalGrad (avg ω) (w ω)) 2
      rw [mul_pow] at hlip1 hlip2
      rw [norm_sub_rev (avg ω) (w ω)] at hlip2
      rw [hsp1]
      linarith
    have hm :
        ∫ ω, ‖globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i)‖ ^ 2 ∂μ ≤
          ∫ ω, (2 * L ^ 2 * ‖clientModel W η_l lam K (x₀ ω) (g ω) t i - avg ω‖ ^ 2 +
              4 * L ^ 2 * ‖w ω - avg ω‖ ^ 2) +
            4 * ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ :=
      MeasureTheory.integral_mono hxi_int
        (((hcon_int.const_mul (2 * L ^ 2)).add (hdev_int.const_mul (4 * L ^ 2))).add
          (hgw_int.const_mul 4)) hpt
    have ha1 := MeasureTheory.integral_add
      ((hcon_int.const_mul (2 * L ^ 2)).add (hdev_int.const_mul (4 * L ^ 2)))
      (hgw_int.const_mul 4)
    have ha2 := MeasureTheory.integral_add
      (hcon_int.const_mul (2 * L ^ 2)) (hdev_int.const_mul (4 * L ^ 2))
    simp only [Pi.add_apply, MeasureTheory.integral_const_mul] at ha1 ha2
    linarith
  have havg : (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i)‖ ^ 2 ∂μ ≤
      2 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖clientModel W η_l lam K (x₀ ω) (g ω) t i - avg ω‖ ^ 2 ∂μ) +
      4 * L ^ 2 * ∫ ω, ‖w ω - avg ω‖ ^ 2 ∂μ + 4 * ∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ := by
    have hterm := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hi_le i)
      (inv_nonneg.mpr hm_pos.le)
    refine hterm.trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_add]
    have h1 : (m : ℝ)⁻¹ * (4 * L ^ 2 * ((m : ℝ) * ∫ ω, ‖w ω - avg ω‖ ^ 2 ∂μ)) =
        4 * L ^ 2 * ∫ ω, ‖w ω - avg ω‖ ^ 2 ∂μ := by field_simp [hm_pos.ne']
    have h2 : (m : ℝ)⁻¹ * (4 * ((m : ℝ) * ∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ)) =
        4 * ∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ := by field_simp [hm_pos.ne']
    rw [h1, h2]; ring
  have hL7 := avg_integral_norm_clientModel_sub_avgModel_sq_le
    hW hx₀_cons σ_g hStoch hGrad hη hlam hle hK t
  have hL9 := integral_norm_auxSeqW_sub_avgModel_sq_le
    hW.col_sum_eq_one hStoch hGrad hη hlam hle hK t
  have h2L2 : 0 ≤ 2 * L ^ 2 := by positivity
  have h4L2 : 0 ≤ 4 * L ^ 2 := by positivity
  have hA := mul_le_mul_of_nonneg_left hL7 h2L2
  have hB := mul_le_mul_of_nonneg_left hL9 h4L2
  have hA' : 2 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖clientModel W η_l lam K (x₀ ω) (g ω) t i - avg ω‖ ^ 2 ∂μ) ≤
      4 * L ^ 2 * consensusDriftBoundC2 η_l lam K σ_g σ_l B /
        (1 - spectralRadiusPsi hW) ^ 2 := by
    linarith [hA, show 2 * L ^ 2 * (2 * consensusDriftBoundC2 η_l lam K σ_g σ_l B /
        (1 - spectralRadiusPsi hW) ^ 2) =
      4 * L ^ 2 * consensusDriftBoundC2 η_l lam K σ_g σ_l B /
        (1 - spectralRadiusPsi hW) ^ 2 by ring]
  have hB' : 4 * L ^ 2 * ∫ ω, ‖w ω - avg ω‖ ^ 2 ∂μ ≤
      8 * L ^ 2 * lam ^ 2 * (totalWeight η_l lam K - 1) ^ 2 *
        (1 + (totalWeight η_l lam K - 1) ^ 2 / totalWeight η_l lam K ^ 2) *
        (σ_l ^ 2 + B ^ 2) := by
    linarith [hB, show 4 * L ^ 2 * (2 * lam ^ 2 * (totalWeight η_l lam K - 1) ^ 2 *
          (1 + (totalWeight η_l lam K - 1) ^ 2 / totalWeight η_l lam K ^ 2) *
          (σ_l ^ 2 + B ^ 2)) =
        8 * L ^ 2 * lam ^ 2 * (totalWeight η_l lam K - 1) ^ 2 *
          (1 + (totalWeight η_l lam K - 1) ^ 2 / totalWeight η_l lam K ^ 2) *
          (σ_l ^ 2 + B ^ 2) by ring]
  linarith [havg, hA', hB']

/-- One-round descent inequality on the auxiliary sequence $\mathbf{w}^t$
(Appendix `\label{L-smoth}` through lines 415–430). -/
theorem one_round_descent_auxSeqW_of_pertBound {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {η_l lam : ℝ} {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {L σ_l B : ℝ} (σ_g : ℝ)
    (hL : IsLSmooth L f gradF)
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K)
    (hK_ratio : lam / η_l ≤ (K : ℝ)) (t : ℕ)
    (Q : Ω → Fin m → ℕ → ℝ) (P : ℝ)
    (hQ_int : ∀ i : Fin m, ∀ k : ℕ, MeasureTheory.Integrable (fun ω ↦ Q ω i k) μ)
    (hQ_pt : ∀ ω, ∀ i : Fin m, ∀ k ∈ Finset.range K,
      ‖xEval ω t i k - localIterModel W η_l lam K (x₀ ω) (g ω) t i k‖ ^ 2 ≤ Q ω i k)
    (hQ_bound : (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
      (localWeight η_l lam K k / totalWeight η_l lam K) * ∫ ω, Q ω i k ∂μ ≤ P) :
    lam * kappaConst L η_l K *
        ∫ ω, ‖globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ ≤
      (∫ ω, globalObj f (auxSeqW W η_l lam K (x₀ ω) (g ω) t) ∂μ -
        ∫ ω, globalObj f (auxSeqW W η_l lam K (x₀ ω) (g ω) (t + 1)) ∂μ) +
      96 * lam * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) +
      3 * lam ^ 3 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) +
      (L / 2) * lam ^ 2 * (σ_l ^ 2 + B ^ 2) +
      6 * lam * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
        consensusDriftBoundC2 η_l lam K σ_g σ_l B / (1 - spectralRadiusPsi hW) ^ 2 +
      6 * lam * L ^ 2 * P := by
  let w : Ω → E := fun ω ↦ auxSeqW W η_l lam K (x₀ ω) (g ω) t
  let wNext : Ω → E := fun ω ↦ auxSeqW W η_l lam K (x₀ ω) (g ω) (t + 1)
  have hw_lp : MeasureTheory.MemLp w 2 μ :=
    memLp_auxSeqW W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t
  have hwNext_lp : MeasureTheory.MemLp wNext 2 μ :=
    memLp_auxSeqW W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g (t + 1)
  have hf_int : MeasureTheory.Integrable (fun ω ↦ globalObj f (w ω)) μ :=
    hL.integrable_globalObj_comp hw_lp
  have hfNext_int : MeasureTheory.Integrable (fun ω ↦ globalObj f (wNext ω)) μ :=
    hL.integrable_globalObj_comp hwNext_lp
  have hgw_lp : MeasureTheory.MemLp (fun ω ↦ globalGrad gradF (w ω)) 2 μ :=
    hL.memLp_globalGrad_comp hw_lp
  have hinner_int : MeasureTheory.Integrable
      (fun ω ↦ ⟪globalGrad gradF (w ω), wNext ω - w ω⟫_ℝ) μ :=
    memLp_two_integrable_inner hgw_lp (hwNext_lp.sub hw_lp)
  have hdiff_sq_int : MeasureTheory.Integrable (fun ω ↦ ‖wNext ω - w ω‖ ^ 2) μ :=
    (hwNext_lp.sub hw_lp).norm.integrable_sq
  have hsmooth : ∫ ω, globalObj f (wNext ω) ∂μ ≤
      (∫ ω, globalObj f (w ω) ∂μ) + (∫ ω, ⟪globalGrad gradF (w ω), wNext ω - w ω⟫_ℝ ∂μ) +
        (L / 2) * ∫ ω, ‖wNext ω - w ω‖ ^ 2 ∂μ := by
    have hm : ∫ ω, globalObj f (wNext ω) ∂μ ≤
        ∫ ω, globalObj f (w ω) + ⟪globalGrad gradF (w ω), wNext ω - w ω⟫_ℝ +
          (L / 2) * ‖wNext ω - w ω‖ ^ 2 ∂μ :=
      MeasureTheory.integral_mono hfNext_int
        ((hf_int.add hinner_int).add (hdiff_sq_int.const_mul (L / 2)))
        (fun ω ↦ hL.globalObj_descent_le (w ω) (wNext ω))
    have ha1 := MeasureTheory.integral_add (hf_int.add hinner_int) (hdiff_sq_int.const_mul (L / 2))
    have ha2 := MeasureTheory.integral_add hf_int hinner_int
    simp only [Pi.add_apply, MeasureTheory.integral_const_mul] at ha1 ha2
    linarith
  have hR1 := half_L_integral_norm_auxSeqW_succ_sub_sq_le
    hW.col_sum_eq_one hL hStoch hGrad hη hlam hle hK t
  have hR2 := bounded_R2_of_pertBound hW hx₀_cons σ_g hL hStoch hGrad hη hlam hle hK t
    Q P hQ_int hQ_pt hQ_bound
  have h20 := avg_integral_norm_globalGrad_clientModel_sq_le
    hW hx₀_cons σ_g hL hStoch hGrad hη hlam hle hK t
  have hc288 : 0 ≤ 288 * lam * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 := by positivity
  have h20' := mul_le_mul_of_nonneg_left h20 hc288
  have hdecay := totalWeight_decay_factor_le_half hη hlam hle hK_ratio
  have hfactor : 0 ≤ 6 * lam ^ 3 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
      (σ_l ^ 2 + B ^ 2) := by positivity
  have hdecay' : 6 * lam ^ 3 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
      ((totalWeight η_l lam K - 1) ^ 2 *
        (1 + ((totalWeight η_l lam K - 1) / totalWeight η_l lam K) ^ 2)) *
      (σ_l ^ 2 + B ^ 2) ≤
      3 * lam ^ 3 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hdecay hfactor
    linarith
  have halg : 6 * lam * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
        consensusDriftBoundC2 η_l lam K σ_g σ_l B / (1 - spectralRadiusPsi hW) ^ 2 =
      6 * lam * L ^ 2 * consensusDriftBoundC2 η_l lam K σ_g σ_l B /
          (1 - spectralRadiusPsi hW) ^ 2 +
        288 * lam * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 *
          (4 * L ^ 2 * consensusDriftBoundC2 η_l lam K σ_g σ_l B /
            (1 - spectralRadiusPsi hW) ^ 2) := by
    ring
  have halg2 : 6 * lam ^ 3 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
        ((totalWeight η_l lam K - 1) ^ 2 *
          (1 + ((totalWeight η_l lam K - 1) / totalWeight η_l lam K) ^ 2)) *
        (σ_l ^ 2 + B ^ 2) =
      6 * lam * L ^ 2 * lam ^ 2 * (totalWeight η_l lam K - 1) ^ 2 *
          (1 + (totalWeight η_l lam K - 1) ^ 2 / totalWeight η_l lam K ^ 2) *
          (σ_l ^ 2 + B ^ 2) +
        288 * lam * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 *
          (8 * L ^ 2 * lam ^ 2 * (totalWeight η_l lam K - 1) ^ 2 *
            (1 + (totalWeight η_l lam K - 1) ^ 2 / totalWeight η_l lam K ^ 2) *
            (σ_l ^ 2 + B ^ 2)) := by
    rw [div_pow]; ring
  rw [kappaConst_def, halg]
  linarith [hsmooth, hR1, hR2, h20', hdecay', halg2]

end Papers.arxiv_2308_08290
