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

public import Papers.arxiv_2308_08290.CorollaryRates
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Asymptotic $\mathcal{O}(\cdot)$ Convergence Rates and $\mathcal{O}(\epsilon^{-2})$ Complexity

This module formalizes the asymptotic $\mathcal{O}(\cdot)$ statements of Section 4 Corollary 1
and the dominant rate and $\mathcal{O}(\epsilon^{-2})$
communication-round complexity bounds of Remark 1 in *DFedADMM: Dual Constraints Controlled Model
Inconsistency for Decentralized Federated Learning* (`arXiv:2308.08290v1`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2308_08290.coro_dfedAdmmSam_isBigO`,
  `Papers.arxiv_2308_08290.coro_dfedAdmmSamUnnorm_isBigO`,
  `Papers.arxiv_2308_08290.coro_dfedAdmm_isBigO`:
  exact $\mathcal{O}(\cdot)$ convergence rates of Corollary 1 for any
  $\rho = \mathcal{O}(1 / \sqrt{T})$ and for DFedADMM ($\rho = 0$).
- `Papers.arxiv_2308_08290.coro_dfedAdmmSam_isBigO_one_div_sqrt`,
  `Papers.arxiv_2308_08290.coro_dfedAdmmSamUnnorm_isBigO_one_div_sqrt`,
  `Papers.arxiv_2308_08290.coro_dfedAdmm_isBigO_one_div_sqrt`,
  `Papers.arxiv_2308_08290.coro_dfedAdmmSam_isBigO_dominant`,
  `Papers.arxiv_2308_08290.coro_dfedAdmmSamUnnorm_isBigO_dominant`,
  `Papers.arxiv_2308_08290.coro_dfedAdmm_isBigO_dominant`:
  Remark 1 dominant $\mathcal{O}(1 / \sqrt{T})$ and truncated rates.
- `Papers.arxiv_2308_08290.coro_dfedAdmmSam_comm_rounds_le_eps`,
  `Papers.arxiv_2308_08290.coro_dfedAdmmSamUnnorm_comm_rounds_le_eps`,
  `Papers.arxiv_2308_08290.coro_dfedAdmm_comm_rounds_le_eps`:
  Remark 1 $\mathcal{O}(\epsilon^{-2})$ communication-round complexity bounds for reaching
  stationarity error at most $\epsilon \in (0, 1]$.

## Source correspondence

- Section 4, Corollary `\label{coro_DFedADMM}` (Corollary 1):
  `coro_dfedAdmmSam_isBigO`, `coro_dfedAdmmSamUnnorm_isBigO`, `coro_dfedAdmm_isBigO`
- Section 4, Remark 1 (`tex/4-convergence_analysis.tex:95-98`):
  `coro_dfedAdmmSam_isBigO_one_div_sqrt`, `coro_dfedAdmmSamUnnorm_isBigO_one_div_sqrt`,
  `coro_dfedAdmm_isBigO_one_div_sqrt`, `coro_dfedAdmmSam_isBigO_dominant`,
  `coro_dfedAdmmSamUnnorm_isBigO_dominant`, `coro_dfedAdmm_isBigO_dominant`,
  `coro_dfedAdmmSam_comm_rounds_le_eps`, `coro_dfedAdmmSamUnnorm_comm_rounds_le_eps`,
  `coro_dfedAdmm_comm_rounds_le_eps`

## Source notes

- Corollary 1 (`tex/4-convergence_analysis.tex:83`) omits the $L\sqrt{K}$ factor from
  $(f(\mathbf{w}^0) - f^*)/\sqrt{T}$. Because $L\sqrt{K}/c_2$ is constant in $T$, the asymptotic
  `=O[Filter.atTop]` statement in $T$ holds directly via `coroBaseBound_le_two_term` and
  `coro_isBigO_of_bound`.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2308_08290

open MeasureTheory

/-! ### Section 4, Corollary 1 Big-O Convergence Rates -/

private noncomputable def coroTailConst (σ_l σ_g B c₁ c₂ gap : ℝ) (K : ℕ) : ℝ :=
  (8 / 3 : ℝ) * (96 * c₁ ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) +
    3 * c₂ ^ 2 * (1 + 384 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) / (K : ℝ) +
    96 * c₁ ^ 2 * (1 + 192 * c₁ ^ 2) * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) / gap ^ 2 +
    6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) / ((K : ℝ) * gap ^ 2))

private theorem coroTailConst_nonneg (σ_l σ_g B c₁ c₂ gap : ℝ) (K : ℕ) :
    0 ≤ coroTailConst σ_l σ_g B c₁ c₂ gap K := by
  unfold coroTailConst; positivity

private theorem coroBaseBound_le_two_term {L σ_l σ_g B c₁ c₂ Δ₀ gap : ℝ} {K T : ℕ}
    (hc₂ : 0 < c₂) :
    coroBaseBound L σ_l σ_g B c₁ c₂ Δ₀ gap K T ≤
      ((8 / 3 : ℝ) * L * Real.sqrt K / c₂) * Δ₀ / Real.sqrt T +
        ((4 / 3 : ℝ) * c₂) * ((Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2)) / Real.sqrt T +
        coroTailConst σ_l σ_g B c₁ c₂ gap K / (T : ℝ) := by
  rw [coroBaseBound_def, coroTailConst]
  have h1 : (8 / 3 : ℝ) * (L * Real.sqrt K * Δ₀ / (c₂ * Real.sqrt T)) =
      ((8 / 3 : ℝ) * L * Real.sqrt K / c₂) * Δ₀ / Real.sqrt T := by
    field_simp [hc₂.ne']
  have h2 : (8 / 3 : ℝ) * (c₂ * (B ^ 2 + σ_l ^ 2) / (2 * Real.sqrt K * Real.sqrt T)) =
      ((4 / 3 : ℝ) * c₂) * ((Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2)) / Real.sqrt T := by
    rw [inv_eq_one_div]; ring
  have h3 : (8 / 3 : ℝ) *
      (96 * c₁ ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) / (T : ℝ) +
        3 * c₂ ^ 2 * (1 + 384 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * (K : ℝ)) +
        96 * c₁ ^ 2 * (1 + 192 * c₁ ^ 2) * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) /
          ((T : ℝ) * gap ^ 2) +
        6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * (K : ℝ) * gap ^ 2)) =
      (8 / 3 : ℝ) * (96 * c₁ ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) +
        3 * c₂ ^ 2 * (1 + 384 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) / (K : ℝ) +
        96 * c₁ ^ 2 * (1 + 192 * c₁ ^ 2) * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) / gap ^ 2 +
        6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) / ((K : ℝ) * gap ^ 2)) / (T : ℝ) := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  linarith

private theorem avg_norm_globalGrad_sq_nonneg {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {W : Matrix (Fin m) (Fin m) ℝ} {η_l lam : ℕ → ℝ} {K : ℕ}
    {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E} {g : ℕ → Ω → ℕ → Fin m → ℕ → E}
    (T : ℕ) :
    0 ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖globalGrad gradF (auxSeqW W (η_l T) (lam T) K (x₀ ω) (g T ω) t)‖ ^ 2 ∂μ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)

private theorem avg_norm_globalGrad_sq_eq_zero_of_B_zero {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {W : Matrix (Fin m) (Fin m) ℝ} {η_l lam : ℕ → ℝ} {K : ℕ}
    {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E} {g : ℕ → Ω → ℕ → Fin m → ℕ → E}
    (hGrad : IsBoundedGrad 0 gradF) (T : ℕ) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖globalGrad gradF (auxSeqW W (η_l T) (lam T) K (x₀ ω) (g T ω) t)‖ ^ 2 ∂μ = 0 := by
  have hzero : ∀ x : E, globalGrad gradF x = 0 := fun x ↦ by
    have hnorm := hGrad.norm_globalGrad_le x
    exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
  simp_rw [hzero]
  simp

private theorem coro_isBigO_of_bound {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hLower : IsGlobalLowerBound f fStar)
    {L σ_l B : ℝ} (σ_g : ℝ)
    (hL : IsLSmooth L f gradF)
    (hx₀_lp : ∀ i : Fin m, MeasureTheory.MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hK : 1 ≤ K)
    (lhs : ℕ → ℝ)
    (hlhs_nonneg : ∀ T, 0 ≤ lhs T)
    (α β A : ℝ) (hα : 0 ≤ α) (hA : 0 ≤ A)
    (hbound : ∀ᶠ T : ℕ in Filter.atTop,
      lhs T ≤ α * (∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ - fStar) / Real.sqrt T +
        β * ((Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2)) / Real.sqrt T +
        A / (T : ℝ))
    (C₁ C₂ C₃ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (rhs : ℕ → ℝ)
    (hrhs_eq : ∀ T : ℕ, rhs T =
      (∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ - fStar +
          (Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2)) / Real.sqrt T +
        C₁ * (B ^ 2 + σ_l ^ 2 + σ_g ^ 2) / ((T : ℝ) * (1 - spectralRadiusPsi hW) ^ 2) +
        C₂ * L * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * Real.sqrt T * Real.sqrt K) +
        C₃ * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * (K : ℝ) * (1 - spectralRadiusPsi hW) ^ 2))
    (hlhs_zero : B = 0 → σ_l = 0 → ∀ T : ℕ, 1 ≤ T → lhs T = 0) :
    lhs =O[Filter.atTop] rhs := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
  have hL_nn : 0 ≤ L := hL.nonneg
  have hgap_pos : 0 < 1 - spectralRadiusPsi hW := by
    rw [← spectralGap_def]; exact spectralGap_pos hW
  set Δ₀ := ∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ - fStar
  have hΔ₀_nonneg : 0 ≤ Δ₀ := by
    have hint := hL.integrable_globalObj_comp (memLp_clientMean hx₀_lp)
    have hconst : fStar = ∫ _ω, fStar ∂μ := by simp
    have hm : fStar ≤ ∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ := by
      rw [hconst]
      exact MeasureTheory.integral_mono (MeasureTheory.integrable_const fStar) hint
        fun ω ↦ hLower.le_globalObj _
    linarith
  by_cases hzero : B = 0 ∧ σ_l = 0
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with T hT
    rw [hlhs_zero hzero.1 hzero.2 T hT, norm_zero, zero_mul]
  · have hpos_sum : 0 < B ^ 2 + σ_l ^ 2 := by
      rcases not_and_or.mp hzero with hB | hσ
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hB) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hσ)
    let L₀ := Δ₀ + (Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2)
    have hL₀_pos : 0 < L₀ :=
      add_pos_of_nonneg_of_pos hΔ₀_nonneg (mul_pos (inv_pos.mpr hsK_pos) hpos_sum)
    let M := max α β
    have hM_nn : 0 ≤ M := le_trans hα (le_max_left α β)
    let C := M + A / L₀
    have hC_nn : 0 ≤ C := add_nonneg hM_nn (div_nonneg hA hL₀_pos.le)
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hbound, Filter.eventually_ge_atTop 1] with T hT hT1
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hsT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
    have hsT_ge_one : (1 : ℝ) ≤ Real.sqrt T := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hT1)
    have hT_ge_sT : Real.sqrt T ≤ (T : ℝ) := by
      have hsq : Real.sqrt T ≤ Real.sqrt T * Real.sqrt T :=
        le_mul_of_one_le_right hsT_pos.le hsT_ge_one
      rwa [Real.mul_self_sqrt hT_pos.le] at hsq
    have hinvT : (T : ℝ)⁻¹ ≤ (Real.sqrt T)⁻¹ := inv_anti₀ hsT_pos hT_ge_sT
    have hrhs_ge : L₀ / Real.sqrt T ≤ rhs T := by
      rw [hrhs_eq T]
      have ha : 0 ≤ C₁ * (B ^ 2 + σ_l ^ 2 + σ_g ^ 2) /
          ((T : ℝ) * (1 - spectralRadiusPsi hW) ^ 2) := by positivity
      have hb : 0 ≤ C₂ * L * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * Real.sqrt T * Real.sqrt K) := by
        positivity
      have hc : 0 ≤ C₃ * (B ^ 2 + σ_l ^ 2) /
          ((T : ℝ) * (K : ℝ) * (1 - spectralRadiusPsi hW) ^ 2) := by positivity
      dsimp only [L₀]; linarith
    have hrhs_nonneg : 0 ≤ rhs T := le_trans (div_nonneg hL₀_pos.le hsT_pos.le) hrhs_ge
    rw [Real.norm_of_nonneg (hlhs_nonneg T), Real.norm_of_nonneg hrhs_nonneg]
    have h1 : α * Δ₀ / Real.sqrt T + β * ((Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2)) / Real.sqrt T ≤
        M * (L₀ / Real.sqrt T) := by
      have hM1 : α ≤ M := le_max_left α β
      have hM2 : β ≤ M := le_max_right α β
      have h1a := mul_le_mul_of_nonneg_right hM1 hΔ₀_nonneg
      have h1b := mul_le_mul_of_nonneg_right hM2
        (show 0 ≤ (Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2) by positivity)
      have hsum := div_le_div_of_nonneg_right (add_le_add h1a h1b) hsT_pos.le
      calc
        α * Δ₀ / Real.sqrt T + β * ((Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2)) / Real.sqrt T
          = (α * Δ₀ + β * ((Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2))) / Real.sqrt T :=
            (add_div _ _ _).symm
        _ ≤ (M * Δ₀ + M * ((Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2))) / Real.sqrt T := hsum
        _ = M * (L₀ / Real.sqrt T) := by dsimp only [L₀]; ring
    have h2 : A / (T : ℝ) ≤ (A / L₀) * (L₀ / Real.sqrt T) := by
      have hEq : (A / L₀) * (L₀ / Real.sqrt T) = A / Real.sqrt T := by
        field_simp [hL₀_pos.ne', hsT_pos.ne']
      rw [hEq, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinvT hA
    calc
      lhs T ≤ α * Δ₀ / Real.sqrt T +
            β * ((Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2)) / Real.sqrt T + A / (T : ℝ) := hT
      _ ≤ M * (L₀ / Real.sqrt T) + (A / L₀) * (L₀ / Real.sqrt T) := add_le_add h1 h2
      _ = C * (L₀ / Real.sqrt T) := by dsimp only [C]; ring
      _ ≤ C * rhs T := mul_le_mul_of_nonneg_left hrhs_ge hC_nn

private theorem eventually_bound_sam_of_isBigO {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g₁ g : ℕ → Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ : ℝ} (σ_g : ℝ)
    (ρ : ℕ → ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hρ : ρ =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹)
    (hStoch : ∀ᶠ T : ℕ in Filter.atTop, IsAdaptedStochasticGrad μ (ℱ T) (ℱ_eval T) K gradF x₀
      (fun ω t i k ↦ samEvalModel W (coroEta L c₁ K T) (coroLambda L c₂ K T)
        (ρ T) K (x₀ ω) (g₁ T ω) (g T ω) t i k) (g T) σ_l)
    (hGrad : IsBoundedGrad B gradF) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℕ in Filter.atTop,
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF
          (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g T ω) t)‖ ^ 2 ∂μ ≤
      ((8 / 3 : ℝ) * L * Real.sqrt K / c₂) *
          (∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ - fStar) / Real.sqrt T +
        ((4 / 3 : ℝ) * c₂) * ((Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2)) / Real.sqrt T +
        A / (T : ℝ) := by
  rw [Asymptotics.isBigO_iff] at hρ
  obtain ⟨c₃raw, hc₃_ev⟩ := hρ
  let c₃ := max c₃raw 0
  let A := coroTailConst σ_l σ_g B c₁ c₂ (1 - spectralRadiusPsi hW) K + 16 * L ^ 2 * c₃ ^ 2
  have hA_nn : 0 ≤ A :=
    add_nonneg (coroTailConst_nonneg σ_l σ_g B c₁ c₂ (1 - spectralRadiusPsi hW) K) (by positivity)
  refine ⟨A, hA_nn, ?_⟩
  filter_upwards [hStoch, hc₃_ev, Filter.eventually_ge_atTop 1] with T hStochT hρT hT1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  obtain ⟨hη_pos, hlam_pos, hle, _, _⟩ :=
    coro_step_params hL_pos hK hT1 hc₁ hc₂ hc₁_step hc₁₂ hc₂₁
  have hγ_pos : 0 < totalWeight (coroEta L c₁ K T) (coroLambda L c₂ K T) K :=
    totalWeight_pos hη_pos hlam_pos hle hK
  have hρ_sq : (ρ T) ^ 2 ≤ c₃ ^ 2 / (T : ℝ) := by
    have hnorm : |ρ T| ≤ c₃ * (Real.sqrt T)⁻¹ := by
      have h1 : ‖ρ T‖ ≤ c₃raw * ‖(Real.sqrt T)⁻¹‖ := hρT
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr hsT_pos.le)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hsT_pos.le))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hnorm 2
    rw [sq_abs, mul_pow, inv_pow, Real.sq_sqrt hT_pos.le, ← div_eq_mul_inv] at hsq
    exact hsq
  have haux := coro_nonasymptotic_aux hW hx₀_cons σ_g hLower hL hL_pos hK hT1 hc₁ hc₂ hc₁_step
    hc₁₂ hc₂₁ hStochT hGrad (fun _ _ _ _ ↦ (ρ T) ^ 2) (c₃ ^ 2 / (T : ℝ))
    (fun _ _ _ _ ↦ MeasureTheory.integrable_const _)
    (fun t _ ω i k _ ↦ by rw [samEvalModel_def]; exact norm_samPerturb_sub_sq_le _ _ _)
    (fun _ _ ↦ by
      simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul,
        ← Finset.sum_mul, sum_localWeight_div_totalWeight hγ_pos.ne', Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc (m : ℝ)⁻¹ (m : ℝ) ((ρ T) ^ 2), inv_mul_cancel₀ hm_pos.ne', one_mul]
      exact hρ_sq)
  have h2 := coroBaseBound_le_two_term (L := L) (σ_l := σ_l) (σ_g := σ_g) (B := B)
    (c₁ := c₁) (c₂ := c₂) (Δ₀ := ∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ - fStar)
    (gap := 1 - spectralRadiusPsi hW) (K := K) (T := T) hc₂
  have hsam_eq :
      (8 / 3 : ℝ) * (6 * L ^ 2 * (c₃ ^ 2 / (T : ℝ))) = 16 * L ^ 2 * c₃ ^ 2 / (T : ℝ) := by
    ring
  have hadd : coroTailConst σ_l σ_g B c₁ c₂ (1 - spectralRadiusPsi hW) K / (T : ℝ) +
      16 * L ^ 2 * c₃ ^ 2 / (T : ℝ) = A / (T : ℝ) := by
    dsimp only [A]; rw [add_div]
  linarith

private theorem eventually_bound_samUnnorm_of_isBigO {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_pert : ℕ → ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g₁ g : ℕ → Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ : ℝ} (σ_g : ℝ)
    (ρ : ℕ → ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hρ : ρ =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹)
    (hSam : ∀ᶠ T : ℕ in Filter.atTop, IsSamStochasticGrad μ (ℱ T) (ℱ_pert T) W
      (coroEta L c₁ K T) (coroLambda L c₂ K T) K gradF x₀
      (fun ω t i k ↦ samEvalModelUnnorm W (coroEta L c₁ K T) (coroLambda L c₂ K T)
        (ρ T) K (x₀ ω) (g₁ T ω) (g T ω) t i k) (g₁ T) (g T) σ_l)
    (hGrad : IsBoundedGrad B gradF) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℕ in Filter.atTop,
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF
          (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g T ω) t)‖ ^ 2 ∂μ ≤
      ((8 / 3 : ℝ) * L * Real.sqrt K / c₂) *
          (∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ - fStar) / Real.sqrt T +
        ((4 / 3 : ℝ) * c₂) * ((Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2)) / Real.sqrt T +
        A / (T : ℝ) := by
  rw [Asymptotics.isBigO_iff] at hρ
  obtain ⟨c₃raw, hc₃_ev⟩ := hρ
  let c₃ := max c₃raw 0
  let A := coroTailConst σ_l σ_g B c₁ c₂ (1 - spectralRadiusPsi hW) K +
    16 * L ^ 2 * c₃ ^ 2 * (B ^ 2 + σ_l ^ 2)
  have hA_nn : 0 ≤ A :=
    add_nonneg (coroTailConst_nonneg σ_l σ_g B c₁ c₂ (1 - spectralRadiusPsi hW) K) (by positivity)
  refine ⟨A, hA_nn, ?_⟩
  filter_upwards [hSam, hc₃_ev, Filter.eventually_ge_atTop 1] with T hSamT hρT hT1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  obtain ⟨hη_pos, hlam_pos, hle, _, _⟩ :=
    coro_step_params hL_pos hK hT1 hc₁ hc₂ hc₁_step hc₁₂ hc₂₁
  have hγ_pos : 0 < totalWeight (coroEta L c₁ K T) (coroLambda L c₂ K T) K :=
    totalWeight_pos hη_pos hlam_pos hle hK
  have hρ_sq : (ρ T) ^ 2 ≤ c₃ ^ 2 / (T : ℝ) := by
    have hnorm : |ρ T| ≤ c₃ * (Real.sqrt T)⁻¹ := by
      have h1 : ‖ρ T‖ ≤ c₃raw * ‖(Real.sqrt T)⁻¹‖ := hρT
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr hsT_pos.le)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hsT_pos.le))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hnorm 2
    rw [sq_abs, mul_pow, inv_pow, Real.sq_sqrt hT_pos.le, ← div_eq_mul_inv] at hsq
    exact hsq
  have haux := coro_nonasymptotic_aux hW hx₀_cons σ_g hLower hL hL_pos hK hT1 hc₁ hc₂ hc₁_step
    hc₁₂ hc₂₁ hSamT.descent hGrad
    (fun t ω i k ↦ (ρ T) ^ 2 * ‖g₁ T ω t i k‖ ^ 2)
    ((c₃ ^ 2 / (T : ℝ)) * (σ_l ^ 2 + B ^ 2))
    (fun t _ i k ↦ (hSamT.memLp_g₁ t i k).norm.integrable_sq.const_mul _)
    (fun t _ ω i k _ ↦ by rw [samEvalModelUnnorm_def, norm_samPerturbUnnorm_sub_sq])
    (fun t _ ↦ by
      have hsub : ∑ i : Fin m, ∑ k ∈ Finset.range K,
            (localWeight (coroEta L c₁ K T) (coroLambda L c₂ K T) K k /
              totalWeight (coroEta L c₁ K T) (coroLambda L c₂ K T) K) *
              ∫ ω, (ρ T) ^ 2 * ‖g₁ T ω t i k‖ ^ 2 ∂μ ≤
          ∑ _i : Fin m, ∑ k ∈ Finset.range K,
            (localWeight (coroEta L c₁ K T) (coroLambda L c₂ K T) K k /
              totalWeight (coroEta L c₁ K T) (coroLambda L c₂ K T) K) *
              ((c₃ ^ 2 / (T : ℝ)) * (σ_l ^ 2 + B ^ 2)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left ?_
            (div_nonneg (localWeight_nonneg hη_pos.le hlam_pos hle K k) hγ_pos.le)
        rw [MeasureTheory.integral_const_mul]
        exact mul_le_mul hρ_sq (hSamT.integral_norm_g₁_sq_le hGrad t i k)
          (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hm_pos.le)
      refine hmul.trans_eq ?_
      simp only [← Finset.sum_mul, sum_localWeight_div_totalWeight hγ_pos.ne', one_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne'])
  have h2 := coroBaseBound_le_two_term (L := L) (σ_l := σ_l) (σ_g := σ_g) (B := B)
    (c₁ := c₁) (c₂ := c₂) (Δ₀ := ∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ - fStar)
    (gap := 1 - spectralRadiusPsi hW) (K := K) (T := T) hc₂
  have hsam_eq : (8 / 3 : ℝ) * (6 * L ^ 2 * ((c₃ ^ 2 / (T : ℝ)) * (σ_l ^ 2 + B ^ 2))) =
      16 * L ^ 2 * c₃ ^ 2 * (B ^ 2 + σ_l ^ 2) / (T : ℝ) := by ring
  have hadd : coroTailConst σ_l σ_g B c₁ c₂ (1 - spectralRadiusPsi hW) K / (T : ℝ) +
      16 * L ^ 2 * c₃ ^ 2 * (B ^ 2 + σ_l ^ 2) / (T : ℝ) = A / (T : ℝ) := by
    dsimp only [A]; rw [add_div]
  linarith

private theorem eventually_bound_dfedAdmm_of_isBigO {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g : ℕ → Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ : ℝ} (σ_g : ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hStoch : ∀ᶠ T : ℕ in Filter.atTop, IsAdaptedStochasticGrad μ (ℱ T) (ℱ_eval T) K gradF x₀
      (fun ω t i k ↦ localIterModel W (coroEta L c₁ K T) (coroLambda L c₂ K T) K
        (x₀ ω) (g T ω) t i k) (g T) σ_l)
    (hGrad : IsBoundedGrad B gradF) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℕ in Filter.atTop,
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF
          (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g T ω) t)‖ ^ 2 ∂μ ≤
      ((8 / 3 : ℝ) * L * Real.sqrt K / c₂) *
          (∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ - fStar) / Real.sqrt T +
        ((4 / 3 : ℝ) * c₂) * ((Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2)) / Real.sqrt T +
        A / (T : ℝ) := by
  have hStoch' : ∀ᶠ T : ℕ in Filter.atTop, IsAdaptedStochasticGrad μ (ℱ T) (ℱ_eval T) K gradF x₀
      (fun ω t i k ↦ samEvalModel W (coroEta L c₁ K T) (coroLambda L c₂ K T)
        (0 : ℝ) K (x₀ ω) (g T ω) (g T ω) t i k) (g T) σ_l := by
    filter_upwards [hStoch] with T hT
    simpa only [samEvalModel_zero_rho] using hT
  exact eventually_bound_sam_of_isBigO hW hx₀_cons σ_g (fun _ ↦ 0) hLower hL hL_pos hK
    hc₁ hc₂ hc₁_step hc₁₂ hc₂₁ (Asymptotics.isBigO_zero _ _) hStoch' hGrad

/-- Corollary 1 asymptotic convergence rate for normalized DFedADMM-SAM
when $\rho = \mathcal{O}(1 / \sqrt{T})$. -/
theorem coro_dfedAdmmSam_isBigO {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g₁ g : ℕ → Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ : ℝ} (σ_g : ℝ)
    (ρ : ℕ → ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hρ : ρ =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹)
    (hStoch : ∀ᶠ T : ℕ in Filter.atTop, IsAdaptedStochasticGrad μ (ℱ T) (ℱ_eval T) K gradF x₀
      (fun ω t i k ↦ samEvalModel W (coroEta L c₁ K T) (coroLambda L c₂ K T)
        (ρ T) K (x₀ ω) (g₁ T ω) (g T ω) t i k) (g T) σ_l)
    (hGrad : IsBoundedGrad B gradF) :
    (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖globalGrad gradF
        (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g T ω) t)‖ ^ 2 ∂μ)
    =O[Filter.atTop]
    (fun T : ℕ ↦
      ((∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ - fStar) +
          (Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2)) / Real.sqrt T +
        (B ^ 2 + σ_l ^ 2 + σ_g ^ 2) / ((T : ℝ) * (1 - spectralRadiusPsi hW) ^ 2) +
        L * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * Real.sqrt T * Real.sqrt K) +
        (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * (K : ℝ) * (1 - spectralRadiusPsi hW) ^ 2)) := by
  obtain ⟨_, hS0⟩ := hStoch.exists
  obtain ⟨A, hA_nn, hbound⟩ := eventually_bound_sam_of_isBigO hW hx₀_cons σ_g ρ hLower hL
    hL_pos hK hc₁ hc₂ hc₁_step hc₁₂ hc₂₁ hρ hStoch hGrad
  exact coro_isBigO_of_bound hW hLower σ_g hL hS0.memLp_x₀ hK _
    avg_norm_globalGrad_sq_nonneg ((8 / 3 : ℝ) * L * Real.sqrt K / c₂) ((4 / 3 : ℝ) * c₂) A
    (by positivity) hA_nn hbound 1 1 1 zero_le_one zero_le_one zero_le_one _
    (fun T ↦ by simp only [one_mul])
    (fun hB _ T _ ↦ avg_norm_globalGrad_sq_eq_zero_of_B_zero (hB ▸ hGrad) T)

/-- Corollary 1 asymptotic convergence rate for unnormalized DFedADMM-SAM
when $\rho = \mathcal{O}(1 / \sqrt{T})$. -/
theorem coro_dfedAdmmSamUnnorm_isBigO {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_pert : ℕ → ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g₁ g : ℕ → Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ : ℝ} (σ_g : ℝ)
    (ρ : ℕ → ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hρ : ρ =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹)
    (hSam : ∀ᶠ T : ℕ in Filter.atTop, IsSamStochasticGrad μ (ℱ T) (ℱ_pert T) W
      (coroEta L c₁ K T) (coroLambda L c₂ K T) K gradF x₀
      (fun ω t i k ↦ samEvalModelUnnorm W (coroEta L c₁ K T) (coroLambda L c₂ K T)
        (ρ T) K (x₀ ω) (g₁ T ω) (g T ω) t i k) (g₁ T) (g T) σ_l)
    (hGrad : IsBoundedGrad B gradF) :
    (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖globalGrad gradF
        (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g T ω) t)‖ ^ 2 ∂μ)
    =O[Filter.atTop]
    (fun T : ℕ ↦
      ((∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ - fStar) +
          (Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2)) / Real.sqrt T +
        (B ^ 2 + σ_l ^ 2 + σ_g ^ 2) / ((T : ℝ) * (1 - spectralRadiusPsi hW) ^ 2) +
        L * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * Real.sqrt T * Real.sqrt K) +
        (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * (K : ℝ) * (1 - spectralRadiusPsi hW) ^ 2)) := by
  obtain ⟨_, hS0⟩ := hSam.exists
  obtain ⟨A, hA_nn, hbound⟩ := eventually_bound_samUnnorm_of_isBigO hW hx₀_cons σ_g ρ hLower hL
    hL_pos hK hc₁ hc₂ hc₁_step hc₁₂ hc₂₁ hρ hSam hGrad
  exact coro_isBigO_of_bound hW hLower σ_g hL hS0.descent.memLp_x₀ hK _
    avg_norm_globalGrad_sq_nonneg ((8 / 3 : ℝ) * L * Real.sqrt K / c₂) ((4 / 3 : ℝ) * c₂) A
    (by positivity) hA_nn hbound 1 1 1 zero_le_one zero_le_one zero_le_one _
    (fun T ↦ by simp only [one_mul])
    (fun hB _ T _ ↦ avg_norm_globalGrad_sq_eq_zero_of_B_zero (hB ▸ hGrad) T)

/-- Corollary 1 asymptotic convergence rate for DFedADMM ($\rho = 0$). -/
theorem coro_dfedAdmm_isBigO {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g : ℕ → Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ : ℝ} (σ_g : ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hStoch : ∀ᶠ T : ℕ in Filter.atTop, IsAdaptedStochasticGrad μ (ℱ T) (ℱ_eval T) K gradF x₀
      (fun ω t i k ↦ localIterModel W (coroEta L c₁ K T) (coroLambda L c₂ K T) K
        (x₀ ω) (g T ω) t i k) (g T) σ_l)
    (hGrad : IsBoundedGrad B gradF) :
    (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖globalGrad gradF
        (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g T ω) t)‖ ^ 2 ∂μ)
    =O[Filter.atTop]
    (fun T : ℕ ↦
      ((∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ - fStar) +
          (Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2)) / Real.sqrt T +
        (B ^ 2 + σ_l ^ 2 + σ_g ^ 2) / ((T : ℝ) * (1 - spectralRadiusPsi hW) ^ 2) +
        (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * (K : ℝ) * (1 - spectralRadiusPsi hW) ^ 2)) := by
  obtain ⟨_, hS0⟩ := hStoch.exists
  obtain ⟨A, hA_nn, hbound⟩ := eventually_bound_dfedAdmm_of_isBigO hW hx₀_cons σ_g hLower hL
    hL_pos hK hc₁ hc₂ hc₁_step hc₁₂ hc₂₁ hStoch hGrad
  exact coro_isBigO_of_bound hW hLower σ_g hL hS0.memLp_x₀ hK _
    avg_norm_globalGrad_sq_nonneg ((8 / 3 : ℝ) * L * Real.sqrt K / c₂) ((4 / 3 : ℝ) * c₂) A
    (by positivity) hA_nn hbound 1 0 1 zero_le_one le_rfl zero_le_one _
    (fun T ↦ by simp only [one_mul, zero_mul, zero_div, add_zero])
    (fun hB _ T _ ↦ avg_norm_globalGrad_sq_eq_zero_of_B_zero (hB ▸ hGrad) T)

/-! ### Section 4, Remark 1: Dominant Rates and $\mathcal{O}(\epsilon^{-2})$ Complexity -/

private theorem coro_isBigO_one_div_sqrt_of_bound {α₀ A : ℝ}
    (hA : 0 ≤ A) (lhs : ℕ → ℝ) (hlhs_nonneg : ∀ T, 0 ≤ lhs T)
    (hbound : ∀ᶠ T : ℕ in Filter.atTop, lhs T ≤ α₀ / Real.sqrt T + A / (T : ℝ)) :
    lhs =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹ := by
  refine Asymptotics.IsBigO.of_bound (α₀ + A) ?_
  filter_upwards [hbound, Filter.eventually_ge_atTop 1] with T hT hT1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hsT_ge_one : (1 : ℝ) ≤ Real.sqrt T := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hT1)
  have hT_ge_sT : Real.sqrt T ≤ (T : ℝ) := by
    have hsq := le_mul_of_one_le_right hsT_pos.le hsT_ge_one
    rwa [Real.mul_self_sqrt hT_pos.le] at hsq
  have hinvT : (T : ℝ)⁻¹ ≤ (Real.sqrt T)⁻¹ := inv_anti₀ hsT_pos hT_ge_sT
  rw [Real.norm_of_nonneg (hlhs_nonneg T), Real.norm_of_nonneg (inv_nonneg.mpr hsT_pos.le)]
  have hmul : A * (T : ℝ)⁻¹ ≤ A * (Real.sqrt T)⁻¹ := mul_le_mul_of_nonneg_left hinvT hA
  have h1 : α₀ / Real.sqrt T + A / (T : ℝ) ≤ (α₀ + A) * (Real.sqrt T)⁻¹ := by
    rw [div_eq_mul_inv, div_eq_mul_inv, add_mul]
    linarith
  exact hT.trans h1

private theorem coro_comm_rounds_of_bound {α₀ A : ℝ}
    (hα₀ : 0 ≤ α₀) (hA : 0 ≤ A) (lhs : ℕ → ℝ)
    (hbound : ∀ᶠ T : ℕ in Filter.atTop, lhs T ≤ α₀ / Real.sqrt T + A / (T : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ T : ℕ, C / ε ^ 2 ≤ (T : ℝ) → lhs T ≤ ε := by
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨T₀, hT₀⟩ := hbound
  let C : ℝ := max (max 1 (T₀ : ℝ)) (max (4 * α₀ ^ 2) (2 * A))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C, hC_pos, fun ε hε T hT ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le_one : ε ≤ 1 := hε.2
  have hε_sq_le_one : ε ^ 2 ≤ 1 := by nlinarith
  have hε_sq_le_ε : ε ^ 2 ≤ ε := by nlinarith
  have hT₀_le : T₀ ≤ T := by
    have h1 : (T₀ : ℝ) ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : (T₀ : ℝ) ≤ C / ε ^ 2 := (le_div_iff₀ (sq_pos_of_pos hε_pos)).mpr
      (by nlinarith [Nat.cast_nonneg (α := ℝ) T₀])
    exact_mod_cast h2.trans hT
  have hT_pos : (0 : ℝ) < T := by
    have h1 : (1 : ℝ) ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : (1 : ℝ) ≤ C / ε ^ 2 := (le_div_iff₀ (sq_pos_of_pos hε_pos)).mpr (by nlinarith)
    linarith
  have hsT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hpart1 : α₀ / Real.sqrt T ≤ ε / 2 := by
    have h4 : 4 * α₀ ^ 2 / ε ^ 2 ≤ (T : ℝ) :=
      (div_le_div_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
        (sq_nonneg ε)).trans hT
    have hmul : (2 * α₀) ^ 2 ≤ ε ^ 2 * (T : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h4 (sq_nonneg ε)
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hε_pos).ne'] at hm
      linarith
    have hsqrt := Real.sqrt_le_sqrt hmul
    rw [Real.sqrt_sq (by linarith), Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε_pos.le] at hsqrt
    rw [div_le_div_iff₀ hsT_pos (by norm_num)]
    linarith
  have hpart2 : A / (T : ℝ) ≤ ε / 2 := by
    have h2A : 2 * A / ε ≤ (T : ℝ) := by
      have h1 : 2 * A / ε ^ 2 ≤ C / ε ^ 2 :=
        div_le_div_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (sq_nonneg ε)
      have h2 : 2 * A / ε ≤ 2 * A / ε ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hε_pos) hε_sq_le_ε
      exact (h2.trans h1).trans hT
    rw [div_le_div_iff₀ hT_pos (by norm_num)]
    have hm := mul_le_mul_of_nonneg_right h2A hε_pos.le
    rw [div_mul_cancel₀ _ hε_pos.ne'] at hm
    linarith
  linarith [hT₀ T hT₀_le, hpart1, hpart2]

private theorem isBigO_one_div_sqrt_of_le_add_terms {m : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {σ_l σ_g B c₃ : ℝ} (hc₃ : 0 ≤ c₃) (lhs : ℕ → ℝ)
    (h1 : lhs =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹) :
    lhs =O[Filter.atTop] fun T : ℕ ↦
      (Real.sqrt T)⁻¹ + (B ^ 2 + σ_l ^ 2 + σ_g ^ 2) / ((T : ℝ) * (1 - spectralRadiusPsi hW) ^ 2) +
        c₃ / ((T : ℝ) * Real.sqrt T) := by
  refine h1.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hgap_pos : 0 < 1 - spectralRadiusPsi hW := by
    rw [← spectralGap_def]; exact spectralGap_pos hW
  have ha : 0 ≤ (B ^ 2 + σ_l ^ 2 + σ_g ^ 2) / ((T : ℝ) * (1 - spectralRadiusPsi hW) ^ 2) := by
    positivity
  have hb : 0 ≤ c₃ / ((T : ℝ) * Real.sqrt T) := by positivity
  have hrhs_nn : 0 ≤ (Real.sqrt T)⁻¹ +
      (B ^ 2 + σ_l ^ 2 + σ_g ^ 2) / ((T : ℝ) * (1 - spectralRadiusPsi hW) ^ 2) +
      c₃ / ((T : ℝ) * Real.sqrt T) := by
    linarith [inv_nonneg.mpr hsT_pos.le]
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hsT_pos.le), Real.norm_of_nonneg hrhs_nn, one_mul]
  linarith

private theorem delta0_nonneg {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ} {x₀ : Ω → Fin m → E}
    (hLower : IsGlobalLowerBound f fStar) {L : ℝ} (hL : IsLSmooth L f gradF)
    (hx₀_lp : ∀ i : Fin m, MeasureTheory.MemLp (fun ω ↦ x₀ ω i) 2 μ) :
    0 ≤ ∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ - fStar := by
  have hint := hL.integrable_globalObj_comp (memLp_clientMean hx₀_lp)
  have hconst : fStar = ∫ _ω, fStar ∂μ := by simp
  have hm : fStar ≤ ∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ := by
    rw [hconst]
    exact MeasureTheory.integral_mono (MeasureTheory.integrable_const fStar) hint
      fun ω ↦ hLower.le_globalObj _
  linarith

private theorem coro_collapse_sqrt_bound {L σ_l B c₂ Δ₀ A : ℝ} {K : ℕ}
    (hL : 0 ≤ L) (hc₂ : 0 < c₂) (hΔ₀ : 0 ≤ Δ₀)
    (lhs : ℕ → ℝ)
    (hbound : ∀ᶠ T : ℕ in Filter.atTop,
      lhs T ≤ ((8 / 3 : ℝ) * L * Real.sqrt K / c₂) * Δ₀ / Real.sqrt T +
        ((4 / 3 : ℝ) * c₂) * ((Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2)) / Real.sqrt T +
        A / (T : ℝ)) :
    let α₀ := ((8 / 3 : ℝ) * L * Real.sqrt K / c₂) * Δ₀ +
      ((4 / 3 : ℝ) * c₂) * ((Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2))
    0 ≤ α₀ ∧ ∀ᶠ T : ℕ in Filter.atTop, lhs T ≤ α₀ / Real.sqrt T + A / (T : ℝ) := by
  have hsK_nn : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hα₀ : 0 ≤ ((8 / 3 : ℝ) * L * Real.sqrt K / c₂) * Δ₀ +
      ((4 / 3 : ℝ) * c₂) * ((Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2)) := by
    positivity
  refine ⟨hα₀, ?_⟩
  filter_upwards [hbound] with T hT
  calc
    lhs T ≤ ((8 / 3 : ℝ) * L * Real.sqrt K / c₂) * Δ₀ / Real.sqrt T +
          ((4 / 3 : ℝ) * c₂) * ((Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2)) / Real.sqrt T +
          A / (T : ℝ) := hT
    _ = (((8 / 3 : ℝ) * L * Real.sqrt K / c₂) * Δ₀ +
          ((4 / 3 : ℝ) * c₂) * ((Real.sqrt K)⁻¹ * (B ^ 2 + σ_l ^ 2))) / Real.sqrt T +
          A / (T : ℝ) := by rw [add_div]

/-- Remark 1: normalized DFedADMM-SAM achieves the dominant $\mathcal{O}(1 / \sqrt{T})$ rate. -/
theorem coro_dfedAdmmSam_isBigO_one_div_sqrt {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g₁ g : ℕ → Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ : ℝ} (σ_g : ℝ)
    (ρ : ℕ → ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hρ : ρ =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹)
    (hStoch : ∀ᶠ T : ℕ in Filter.atTop, IsAdaptedStochasticGrad μ (ℱ T) (ℱ_eval T) K gradF x₀
      (fun ω t i k ↦ samEvalModel W (coroEta L c₁ K T) (coroLambda L c₂ K T)
        (ρ T) K (x₀ ω) (g₁ T ω) (g T ω) t i k) (g T) σ_l)
    (hGrad : IsBoundedGrad B gradF) :
    (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖globalGrad gradF
        (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g T ω) t)‖ ^ 2 ∂μ)
    =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹ := by
  obtain ⟨_, hS0⟩ := hStoch.exists
  obtain ⟨A, hA_nn, hbound⟩ := eventually_bound_sam_of_isBigO hW hx₀_cons σ_g ρ hLower hL
    hL_pos hK hc₁ hc₂ hc₁_step hc₁₂ hc₂₁ hρ hStoch hGrad
  obtain ⟨_, hbound'⟩ := coro_collapse_sqrt_bound hL_pos.le hc₂
    (delta0_nonneg hLower hL hS0.memLp_x₀) _ hbound
  exact coro_isBigO_one_div_sqrt_of_bound hA_nn _ avg_norm_globalGrad_sq_nonneg hbound'

/-- Remark 1: normalized DFedADMM-SAM rate is $\mathcal{O}\bigl(\frac{1}{\sqrt{T}} +
\frac{B^2 + \sigma_l^2 + \sigma_g^2}{T(1 - \psi)^2} + \frac{1}{T^{3/2}}\bigr)$. -/
theorem coro_dfedAdmmSam_isBigO_dominant {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g₁ g : ℕ → Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ : ℝ} (σ_g : ℝ)
    (ρ : ℕ → ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hρ : ρ =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹)
    (hStoch : ∀ᶠ T : ℕ in Filter.atTop, IsAdaptedStochasticGrad μ (ℱ T) (ℱ_eval T) K gradF x₀
      (fun ω t i k ↦ samEvalModel W (coroEta L c₁ K T) (coroLambda L c₂ K T)
        (ρ T) K (x₀ ω) (g₁ T ω) (g T ω) t i k) (g T) σ_l)
    (hGrad : IsBoundedGrad B gradF) :
    (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖globalGrad gradF
        (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g T ω) t)‖ ^ 2 ∂μ)
    =O[Filter.atTop] fun T : ℕ ↦
      (Real.sqrt T)⁻¹ + (B ^ 2 + σ_l ^ 2 + σ_g ^ 2) / ((T : ℝ) * (1 - spectralRadiusPsi hW) ^ 2) +
        1 / ((T : ℝ) * Real.sqrt T) :=
  isBigO_one_div_sqrt_of_le_add_terms hW zero_le_one _
    (coro_dfedAdmmSam_isBigO_one_div_sqrt hW hx₀_cons σ_g ρ hLower hL hL_pos hK hc₁ hc₂ hc₁_step
      hc₁₂ hc₂₁ hρ hStoch hGrad)

/-- Remark 1: unnormalized DFedADMM-SAM achieves the dominant $\mathcal{O}(1 / \sqrt{T})$ rate. -/
theorem coro_dfedAdmmSamUnnorm_isBigO_one_div_sqrt {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_pert : ℕ → ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g₁ g : ℕ → Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ : ℝ} (σ_g : ℝ)
    (ρ : ℕ → ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hρ : ρ =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹)
    (hSam : ∀ᶠ T : ℕ in Filter.atTop, IsSamStochasticGrad μ (ℱ T) (ℱ_pert T) W
      (coroEta L c₁ K T) (coroLambda L c₂ K T) K gradF x₀
      (fun ω t i k ↦ samEvalModelUnnorm W (coroEta L c₁ K T) (coroLambda L c₂ K T)
        (ρ T) K (x₀ ω) (g₁ T ω) (g T ω) t i k) (g₁ T) (g T) σ_l)
    (hGrad : IsBoundedGrad B gradF) :
    (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖globalGrad gradF
        (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g T ω) t)‖ ^ 2 ∂μ)
    =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹ := by
  obtain ⟨_, hS0⟩ := hSam.exists
  obtain ⟨A, hA_nn, hbound⟩ := eventually_bound_samUnnorm_of_isBigO hW hx₀_cons σ_g ρ hLower hL
    hL_pos hK hc₁ hc₂ hc₁_step hc₁₂ hc₂₁ hρ hSam hGrad
  obtain ⟨_, hbound'⟩ := coro_collapse_sqrt_bound hL_pos.le hc₂
    (delta0_nonneg hLower hL hS0.descent.memLp_x₀) _ hbound
  exact coro_isBigO_one_div_sqrt_of_bound hA_nn _ avg_norm_globalGrad_sq_nonneg hbound'

/-- Remark 1: unnormalized DFedADMM-SAM rate is $\mathcal{O}\bigl(\frac{1}{\sqrt{T}} +
\frac{B^2 + \sigma_l^2 + \sigma_g^2}{T(1 - \psi)^2} + \frac{1}{T^{3/2}}\bigr)$. -/
theorem coro_dfedAdmmSamUnnorm_isBigO_dominant {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_pert : ℕ → ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g₁ g : ℕ → Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ : ℝ} (σ_g : ℝ)
    (ρ : ℕ → ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hρ : ρ =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹)
    (hSam : ∀ᶠ T : ℕ in Filter.atTop, IsSamStochasticGrad μ (ℱ T) (ℱ_pert T) W
      (coroEta L c₁ K T) (coroLambda L c₂ K T) K gradF x₀
      (fun ω t i k ↦ samEvalModelUnnorm W (coroEta L c₁ K T) (coroLambda L c₂ K T)
        (ρ T) K (x₀ ω) (g₁ T ω) (g T ω) t i k) (g₁ T) (g T) σ_l)
    (hGrad : IsBoundedGrad B gradF) :
    (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖globalGrad gradF
        (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g T ω) t)‖ ^ 2 ∂μ)
    =O[Filter.atTop] fun T : ℕ ↦
      (Real.sqrt T)⁻¹ + (B ^ 2 + σ_l ^ 2 + σ_g ^ 2) / ((T : ℝ) * (1 - spectralRadiusPsi hW) ^ 2) +
        1 / ((T : ℝ) * Real.sqrt T) :=
  isBigO_one_div_sqrt_of_le_add_terms hW zero_le_one _
    (coro_dfedAdmmSamUnnorm_isBigO_one_div_sqrt hW hx₀_cons σ_g ρ hLower hL hL_pos hK hc₁ hc₂
      hc₁_step hc₁₂ hc₂₁ hρ hSam hGrad)

/-- Remark 1: DFedADMM ($\rho = 0$) achieves the dominant $\mathcal{O}(1 / \sqrt{T})$ rate. -/
theorem coro_dfedAdmm_isBigO_one_div_sqrt {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g : ℕ → Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ : ℝ} (σ_g : ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hStoch : ∀ᶠ T : ℕ in Filter.atTop, IsAdaptedStochasticGrad μ (ℱ T) (ℱ_eval T) K gradF x₀
      (fun ω t i k ↦ localIterModel W (coroEta L c₁ K T) (coroLambda L c₂ K T) K
        (x₀ ω) (g T ω) t i k) (g T) σ_l)
    (hGrad : IsBoundedGrad B gradF) :
    (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖globalGrad gradF
        (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g T ω) t)‖ ^ 2 ∂μ)
    =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹ := by
  obtain ⟨_, hS0⟩ := hStoch.exists
  obtain ⟨A, hA_nn, hbound⟩ := eventually_bound_dfedAdmm_of_isBigO hW hx₀_cons σ_g hLower hL
    hL_pos hK hc₁ hc₂ hc₁_step hc₁₂ hc₂₁ hStoch hGrad
  obtain ⟨_, hbound'⟩ := coro_collapse_sqrt_bound hL_pos.le hc₂
    (delta0_nonneg hLower hL hS0.memLp_x₀) _ hbound
  exact coro_isBigO_one_div_sqrt_of_bound hA_nn _ avg_norm_globalGrad_sq_nonneg hbound'

/-- Remark 1: DFedADMM ($\rho = 0$) rate is $\mathcal{O}\bigl(\frac{1}{\sqrt{T}} +
\frac{B^2 + \sigma_l^2 + \sigma_g^2}{T(1 - \psi)^2}\bigr)$. -/
theorem coro_dfedAdmm_isBigO_dominant {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g : ℕ → Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ : ℝ} (σ_g : ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hStoch : ∀ᶠ T : ℕ in Filter.atTop, IsAdaptedStochasticGrad μ (ℱ T) (ℱ_eval T) K gradF x₀
      (fun ω t i k ↦ localIterModel W (coroEta L c₁ K T) (coroLambda L c₂ K T) K
        (x₀ ω) (g T ω) t i k) (g T) σ_l)
    (hGrad : IsBoundedGrad B gradF) :
    (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖globalGrad gradF
        (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g T ω) t)‖ ^ 2 ∂μ)
    =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹ +
      (B ^ 2 + σ_l ^ 2 + σ_g ^ 2) / ((T : ℝ) * (1 - spectralRadiusPsi hW) ^ 2) := by
  simpa only [zero_div, add_zero] using isBigO_one_div_sqrt_of_le_add_terms hW le_rfl _
    (coro_dfedAdmm_isBigO_one_div_sqrt hW hx₀_cons σ_g hLower hL hL_pos hK hc₁ hc₂ hc₁_step
      hc₁₂ hc₂₁ hStoch hGrad)

/-- Remark 1: $\mathcal{O}(\epsilon^{-2})$ communication-round complexity for normalized
DFedADMM-SAM. -/
theorem coro_dfedAdmmSam_comm_rounds_le_eps {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g₁ g : ℕ → Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ : ℝ} (σ_g : ℝ)
    (ρ : ℕ → ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hρ : ρ =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹)
    (hStoch : ∀ᶠ T : ℕ in Filter.atTop, IsAdaptedStochasticGrad μ (ℱ T) (ℱ_eval T) K gradF x₀
      (fun ω t i k ↦ samEvalModel W (coroEta L c₁ K T) (coroLambda L c₂ K T)
        (ρ T) K (x₀ ω) (g₁ T ω) (g T ω) t i k) (g T) σ_l)
    (hGrad : IsBoundedGrad B gradF) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ T : ℕ, C / ε ^ 2 ≤ (T : ℝ) →
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF
          (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g T ω) t)‖ ^ 2 ∂μ ≤ ε := by
  obtain ⟨_, hS0⟩ := hStoch.exists
  obtain ⟨A, hA_nn, hbound⟩ := eventually_bound_sam_of_isBigO hW hx₀_cons σ_g ρ hLower hL
    hL_pos hK hc₁ hc₂ hc₁_step hc₁₂ hc₂₁ hρ hStoch hGrad
  obtain ⟨hα₀, hbound'⟩ := coro_collapse_sqrt_bound hL_pos.le hc₂
    (delta0_nonneg hLower hL hS0.memLp_x₀) _ hbound
  exact coro_comm_rounds_of_bound hα₀ hA_nn _ hbound'

/-- Remark 1: $\mathcal{O}(\epsilon^{-2})$ communication-round complexity for unnormalized
DFedADMM-SAM. -/
theorem coro_dfedAdmmSamUnnorm_comm_rounds_le_eps {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_pert : ℕ → ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g₁ g : ℕ → Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ : ℝ} (σ_g : ℝ)
    (ρ : ℕ → ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hρ : ρ =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹)
    (hSam : ∀ᶠ T : ℕ in Filter.atTop, IsSamStochasticGrad μ (ℱ T) (ℱ_pert T) W
      (coroEta L c₁ K T) (coroLambda L c₂ K T) K gradF x₀
      (fun ω t i k ↦ samEvalModelUnnorm W (coroEta L c₁ K T) (coroLambda L c₂ K T)
        (ρ T) K (x₀ ω) (g₁ T ω) (g T ω) t i k) (g₁ T) (g T) σ_l)
    (hGrad : IsBoundedGrad B gradF) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ T : ℕ, C / ε ^ 2 ≤ (T : ℝ) →
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF
          (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g T ω) t)‖ ^ 2 ∂μ ≤ ε := by
  obtain ⟨_, hS0⟩ := hSam.exists
  obtain ⟨A, hA_nn, hbound⟩ := eventually_bound_samUnnorm_of_isBigO hW hx₀_cons σ_g ρ hLower hL
    hL_pos hK hc₁ hc₂ hc₁_step hc₁₂ hc₂₁ hρ hSam hGrad
  obtain ⟨hα₀, hbound'⟩ := coro_collapse_sqrt_bound hL_pos.le hc₂
    (delta0_nonneg hLower hL hS0.descent.memLp_x₀) _ hbound
  exact coro_comm_rounds_of_bound hα₀ hA_nn _ hbound'

/-- Remark 1: $\mathcal{O}(\epsilon^{-2})$ communication-round complexity for DFedADMM
($\rho = 0$). -/
theorem coro_dfedAdmm_comm_rounds_le_eps {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g : ℕ → Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ : ℝ} (σ_g : ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hStoch : ∀ᶠ T : ℕ in Filter.atTop, IsAdaptedStochasticGrad μ (ℱ T) (ℱ_eval T) K gradF x₀
      (fun ω t i k ↦ localIterModel W (coroEta L c₁ K T) (coroLambda L c₂ K T) K
        (x₀ ω) (g T ω) t i k) (g T) σ_l)
    (hGrad : IsBoundedGrad B gradF) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ T : ℕ, C / ε ^ 2 ≤ (T : ℝ) →
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF
          (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g T ω) t)‖ ^ 2 ∂μ ≤ ε := by
  obtain ⟨_, hS0⟩ := hStoch.exists
  obtain ⟨A, hA_nn, hbound⟩ := eventually_bound_dfedAdmm_of_isBigO hW hx₀_cons σ_g hLower hL
    hL_pos hK hc₁ hc₂ hc₁_step hc₁₂ hc₂₁ hStoch hGrad
  obtain ⟨hα₀, hbound'⟩ := coro_collapse_sqrt_bound hL_pos.le hc₂
    (delta0_nonneg hLower hL hS0.memLp_x₀) _ hbound
  exact coro_comm_rounds_of_bound hα₀ hA_nn _ hbound'

end Papers.arxiv_2308_08290
