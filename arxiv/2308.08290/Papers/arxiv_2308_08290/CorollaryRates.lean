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

public import Papers.arxiv_2308_08290.ConvergenceAnalysis

/-!
# Corollary 1 Non-Asymptotic Bounds and Hyperparameter / Topology Monotonicity

This module formalizes the non-asymptotic convergence bounds of Section 4 Corollary 1 together
with the spectral-radius ($\psi$) and local-epoch ($K$)
monotonicity properties of Remark 1 in *DFedADMM: Dual Constraints Controlled Model
Inconsistency for Decentralized Federated Learning* (`arXiv:2308.08290v1`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2308_08290.coroEta`, `Papers.arxiv_2308_08290.coroLambda`,
  `Papers.arxiv_2308_08290.coroRho`, `Papers.arxiv_2308_08290.coroBaseBound`:
  Corollary 1 adaptive hyperparameters $\eta_l = c_1 / (L K \sqrt{T})$,
  $\lambda = c_2 / (L \sqrt{K T})$, $\rho = c_3 / \sqrt{T}$, and the base 6-term non-asymptotic
  bound.
- `Papers.arxiv_2308_08290.coro_dfedAdmmSam_nonasymptotic`,
  `Papers.arxiv_2308_08290.coro_dfedAdmmSamUnnorm_nonasymptotic`,
  `Papers.arxiv_2308_08290.coro_dfedAdmm_nonasymptotic`:
  explicit non-asymptotic Corollary 1 bounds for normalized DFedADMM-SAM, unnormalized
  DFedADMM-SAM, and DFedADMM ($\rho = 0$).
- `Papers.arxiv_2308_08290.coroBaseBound_mono_psi`,
  `Papers.arxiv_2308_08290.theorem1_rhs_mono_psi`,
  `Papers.arxiv_2308_08290.coroBaseBound_variance_terms_anti_K`,
  `Papers.arxiv_2308_08290.coroBaseBound_init_term_strictMono_K`:
  Remark 1 monotonicity with respect to the spectral radius $\psi$ and local iteration count $K$.

## Source correspondence

- Section 4, Corollary `\label{coro_DFedADMM}` (Corollary 1):
  `coroEta`, `coroLambda`, `coroRho`, `coroBaseBound`, `coro_dfedAdmmSam_nonasymptotic`,
  `coro_dfedAdmmSamUnnorm_nonasymptotic`, `coro_dfedAdmm_nonasymptotic`
- Section 4, Remark 1 (`tex/4-convergence_analysis.tex:95-98`):
  `coroBaseBound_mono_psi`, `theorem1_rhs_mono_psi`, `coroBaseBound_variance_terms_anti_K`,
  `coroBaseBound_init_term_strictMono_K`

## Source notes

- Corollary 1 (`tex/4-convergence_analysis.tex:83`) omits the $L\sqrt{K}$ factor from
  $(f(\mathbf{w}^0) - f^*)/\sqrt{T}$ arising from $\lambda = c_2/(L\sqrt{KT})$. In
  `coroBaseBound`, the variance and consensus terms are antitone in $K \ge 1$
  (`coroBaseBound_variance_terms_anti_K`), whereas the initial suboptimality term grows strictly
  with $\sqrt{K}$ when $L, \Delta_0 > 0$ (`coroBaseBound_init_term_strictMono_K`).
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2308_08290

open MeasureTheory

/-! ### Corollary 1 Hyperparameters and Non-Asymptotic Bounds -/

/-- Adaptive local learning rate $\eta_l = \frac{c_1}{L K \sqrt{T}}$ of Corollary 1. -/
noncomputable def coroEta (L c₁ : ℝ) (K T : ℕ) : ℝ :=
  c₁ / (L * (K : ℝ) * Real.sqrt T)

theorem coroEta_def (L c₁ : ℝ) (K T : ℕ) :
    coroEta L c₁ K T = c₁ / (L * (K : ℝ) * Real.sqrt T) := by rfl

/-- Adaptive ADMM penalty parameter $\lambda = \frac{c_2}{L \sqrt{K T}}$ of Corollary 1. -/
noncomputable def coroLambda (L c₂ : ℝ) (K T : ℕ) : ℝ :=
  c₂ / (L * Real.sqrt ((K : ℝ) * (T : ℝ)))

theorem coroLambda_def (L c₂ : ℝ) (K T : ℕ) :
    coroLambda L c₂ K T = c₂ / (L * Real.sqrt ((K : ℝ) * (T : ℝ))) := by rfl

/-- Adaptive SAM perturbation radius $\rho = \frac{c_3}{\sqrt{T}}$ of Corollary 1. -/
noncomputable def coroRho (c₃ : ℝ) (T : ℕ) : ℝ :=
  c₃ / Real.sqrt T

theorem coroRho_def (c₃ : ℝ) (T : ℕ) :
    coroRho c₃ T = c₃ / Real.sqrt T := by rfl

/-- Base 6-term non-asymptotic convergence bound of Corollary 1 ($\rho = 0$). -/
noncomputable def coroBaseBound (L σ_l σ_g B c₁ c₂ Δ₀ gap : ℝ) (K T : ℕ) : ℝ :=
  (8 / 3 : ℝ) * (L * Real.sqrt K * Δ₀ / (c₂ * Real.sqrt T) +
    c₂ * (B ^ 2 + σ_l ^ 2) / (2 * Real.sqrt K * Real.sqrt T) +
    96 * c₁ ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) / (T : ℝ) +
    3 * c₂ ^ 2 * (1 + 384 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * (K : ℝ)) +
    96 * c₁ ^ 2 * (1 + 192 * c₁ ^ 2) * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) /
      ((T : ℝ) * gap ^ 2) +
    6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * (K : ℝ) * gap ^ 2))

theorem coroBaseBound_def (L σ_l σ_g B c₁ c₂ Δ₀ gap : ℝ) (K T : ℕ) :
    coroBaseBound L σ_l σ_g B c₁ c₂ Δ₀ gap K T =
      (8 / 3 : ℝ) * (L * Real.sqrt K * Δ₀ / (c₂ * Real.sqrt T) +
        c₂ * (B ^ 2 + σ_l ^ 2) / (2 * Real.sqrt K * Real.sqrt T) +
        96 * c₁ ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) / (T : ℝ) +
        3 * c₂ ^ 2 * (1 + 384 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * (K : ℝ)) +
        96 * c₁ ^ 2 * (1 + 192 * c₁ ^ 2) * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) /
          ((T : ℝ) * gap ^ 2) +
        6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) /
          ((T : ℝ) * (K : ℝ) * gap ^ 2)) := by
  rfl

/-- Verify that Corollary 1's adaptive step sizes `coroEta` and `coroLambda` satisfy all
nonnegativity, monotonicity, and $96 K L \eta_l \le 1$ requirements of Theorem 1. -/
theorem coro_step_params {L c₁ c₂ : ℝ} {K T : ℕ}
    (hL_pos : 0 < L) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K) :
    0 < coroEta L c₁ K T ∧ 0 < coroLambda L c₂ K T ∧ coroEta L c₁ K T ≤ coroLambda L c₂ K T ∧
      coroLambda L c₂ K T / coroEta L c₁ K T ≤ (K : ℝ) ∧
      96 * (K : ℝ) * L * coroEta L c₁ K T ≤ 1 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
  have hsT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hsKT_eq : Real.sqrt ((K : ℝ) * (T : ℝ)) = Real.sqrt K * Real.sqrt T :=
    Real.sqrt_mul hK_pos.le (T : ℝ)
  have hη_pos : 0 < coroEta L c₁ K T := by rw [coroEta_def]; positivity
  have hlam_pos : 0 < coroLambda L c₂ K T := by rw [coroLambda_def]; positivity
  have hle : coroEta L c₁ K T ≤ coroLambda L c₂ K T := by
    rw [coroEta_def, coroLambda_def, hsKT_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      c₁ * (L * (Real.sqrt K * Real.sqrt T))
        ≤ (c₂ * Real.sqrt K) * (L * (Real.sqrt K * Real.sqrt T)) :=
          mul_le_mul_of_nonneg_right hc₁₂ (by positivity)
      _ = c₂ * (L * (Real.sqrt K * Real.sqrt K) * Real.sqrt T) := by ring
      _ = c₂ * (L * (K : ℝ) * Real.sqrt T) := by rw [Real.mul_self_sqrt hK_pos.le]
  have hK_ratio : coroLambda L c₂ K T / coroEta L c₁ K T ≤ (K : ℝ) := by
    have hdiv : coroLambda L c₂ K T / coroEta L c₁ K T = c₂ * Real.sqrt K / c₁ := by
      rw [coroEta_def, coroLambda_def, hsKT_eq]
      calc
        (c₂ / (L * (Real.sqrt K * Real.sqrt T))) / (c₁ / (L * (K : ℝ) * Real.sqrt T))
          = (c₂ * (K : ℝ)) / (c₁ * Real.sqrt K) := by
            field_simp [hL_pos.ne', hsK_pos.ne', hsT_pos.ne', hc₁.ne']
        _ = (c₂ * (Real.sqrt K * Real.sqrt K)) / (c₁ * Real.sqrt K) := by
            rw [Real.mul_self_sqrt hK_pos.le]
        _ = c₂ * Real.sqrt K / c₁ := by field_simp [hsK_pos.ne', hc₁.ne']
    rw [hdiv, div_le_iff₀ hc₁]
    calc
      c₂ * Real.sqrt K ≤ (c₁ * Real.sqrt K) * Real.sqrt K :=
        mul_le_mul_of_nonneg_right hc₂₁ hsK_pos.le
      _ = c₁ * (Real.sqrt K * Real.sqrt K) := by ring
      _ = (K : ℝ) * c₁ := by rw [Real.mul_self_sqrt hK_pos.le]; ring
  have hsT_ge_one : (1 : ℝ) ≤ Real.sqrt T := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
  have hstep : 96 * (K : ℝ) * L * coroEta L c₁ K T ≤ 1 := by
    rw [coroEta_def]
    have heq : 96 * (K : ℝ) * L * (c₁ / (L * (K : ℝ) * Real.sqrt T)) = 96 * c₁ / Real.sqrt T := by
      field_simp [hL_pos.ne', hK_pos.ne', hsT_pos.ne']
    rw [heq, div_le_one hsT_pos]
    linarith
  exact ⟨hη_pos, hlam_pos, hle, hK_ratio, hstep⟩

/-- General non-asymptotic Corollary 1 bound parameterized by an evaluation perturbation bound `P`.
-/
theorem coro_nonasymptotic_aux {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K T : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ : ℝ} (σ_g : ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (Q : ℕ → Ω → Fin m → ℕ → ℝ) (P : ℝ)
    (hQ_int : ∀ t < T, ∀ i : Fin m, ∀ k : ℕ, MeasureTheory.Integrable (fun ω ↦ Q t ω i k) μ)
    (hQ_pt : ∀ t < T, ∀ ω, ∀ i : Fin m, ∀ k ∈ Finset.range K,
      ‖xEval ω t i k -
          localIterModel W (coroEta L c₁ K T) (coroLambda L c₂ K T) K
            (x₀ ω) (g ω) t i k‖ ^ 2 ≤ Q t ω i k)
    (hQ_bound : ∀ t < T, (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
      (localWeight (coroEta L c₁ K T) (coroLambda L c₂ K T) K k /
        totalWeight (coroEta L c₁ K T) (coroLambda L c₂ K T) K) * ∫ ω, Q t ω i k ∂μ ≤ P) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF
          (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ ≤
      coroBaseBound L σ_l σ_g B c₁ c₂ (∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ - fStar)
          (1 - spectralRadiusPsi hW) K T +
        (8 / 3 : ℝ) * (6 * L ^ 2 * P) := by
  set η_l := coroEta L c₁ K T
  set lam := coroLambda L c₂ K T
  set Δ₀ := ∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ - fStar
  set gap := 1 - spectralRadiusPsi hW
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
  have hsT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hsKT_eq : Real.sqrt ((K : ℝ) * (T : ℝ)) = Real.sqrt K * Real.sqrt T :=
    Real.sqrt_mul hK_pos.le (T : ℝ)
  obtain ⟨hη_pos, hlam_pos, hle, hK_ratio, hstep⟩ :=
    coro_step_params hL_pos hK hT hc₁ hc₂ hc₁_step hc₁₂ hc₂₁
  have hconv := convergence_of_pertBound hW hx₀_cons σ_g hLower hL hStoch hGrad hη_pos hlam_pos
    hle hK hT hstep hK_ratio Q P hQ_int hQ_pt hQ_bound
  have hκ_ge : (3 / 8 : ℝ) ≤ kappaConst L η_l K :=
    kappaConst_ge_three_eighths hL_pos.le hη_pos.le hstep
  have hκ_pos : 0 < kappaConst L η_l K := by linarith
  have hinv_κ : (kappaConst L η_l K)⁻¹ ≤ (8 / 3 : ℝ) := by
    rw [inv_le_comm₀ hκ_pos (by norm_num)]; linarith
  have hw₀ : ∫ ω, globalObj f (auxSeqW W η_l lam K (x₀ ω) (g ω) 0) ∂μ - fStar = Δ₀ := by
    simp [auxSeqW_zero, avgModel_def, Δ₀]
  have hΔ₀_nonneg : 0 ≤ Δ₀ := by
    have hint : MeasureTheory.Integrable (fun ω ↦ globalObj f (clientMean (x₀ ω))) μ :=
      hL.integrable_globalObj_comp (memLp_clientMean hStoch.memLp_x₀)
    have hconst : fStar = ∫ _ω, fStar ∂μ := by simp
    have hmono : fStar ≤ ∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ := by
      rw [hconst]
      exact MeasureTheory.integral_mono (MeasureTheory.integrable_const fStar) hint
        fun ω ↦ hLower.le_globalObj _
    linarith
  have hP_nonneg : 0 ≤ P := by
    have h0 : (0 : ℝ) ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (localWeight η_l lam K k / totalWeight η_l lam K) * ∫ ω, Q 0 ω i k ∂μ := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
      have hγ_pos : 0 < totalWeight η_l lam K := totalWeight_pos hη_pos hlam_pos hle hK
      refine mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun k hk ↦ mul_nonneg
          (div_nonneg (localWeight_nonneg hη_pos.le hlam_pos hle K k) hγ_pos.le)
          (MeasureTheory.integral_nonneg fun ω ↦ (sq_nonneg _).trans (hQ_pt 0 (by omega) ω i k hk)))
    exact h0.trans (hQ_bound 0 (by omega))
  have hgap_pos : 0 < gap := by dsimp only [gap]; rw [← spectralGap_def]; exact spectralGap_pos hW
  have hT_sq : (Real.sqrt T) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
  have hK_sq : (Real.sqrt K) ^ 2 = (K : ℝ) := Real.sq_sqrt hK_pos.le
  have hLηK_eq : L * η_l * (K : ℝ) = c₁ / Real.sqrt T := by
    dsimp only [η_l]; rw [coroEta_def]; field_simp [hL_pos.ne', hK_pos.ne', hsT_pos.ne']
  have hLηK_sq : L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 = c₁ ^ 2 / (T : ℝ) := by
    calc
      L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 = (L * η_l * (K : ℝ)) ^ 2 := by ring
      _ = (c₁ / Real.sqrt T) ^ 2 := by rw [hLηK_eq]
      _ = c₁ ^ 2 / (T : ℝ) := by rw [div_pow, hT_sq]
  have hLηK_le_c1 : L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 ≤ c₁ ^ 2 := by
    rw [hLηK_sq]; exact div_le_self (sq_nonneg c₁) (by exact_mod_cast hT)
  have hLlam_eq : L * lam = c₂ / (Real.sqrt K * Real.sqrt T) := by
    dsimp only [lam]; rw [coroLambda_def, hsKT_eq]
    field_simp [hL_pos.ne', hsK_pos.ne', hsT_pos.ne']
  have hLlam_sq : lam ^ 2 * L ^ 2 = c₂ ^ 2 / ((T : ℝ) * (K : ℝ)) := by
    calc
      lam ^ 2 * L ^ 2 = (L * lam) ^ 2 := by ring
      _ = (c₂ / (Real.sqrt K * Real.sqrt T)) ^ 2 := by rw [hLlam_eq]
      _ = c₂ ^ 2 / ((Real.sqrt K) ^ 2 * (Real.sqrt T) ^ 2) := by rw [div_pow, mul_pow]
      _ = c₂ ^ 2 / ((T : ℝ) * (K : ℝ)) := by rw [hK_sq, hT_sq]; ring
  have hterm1 : (∫ ω, globalObj f (auxSeqW W η_l lam K (x₀ ω) (g ω) 0) ∂μ - fStar) /
        (lam * kappaConst L η_l K * (T : ℝ)) ≤
      (8 / 3 : ℝ) * (L * Real.sqrt K * Δ₀ / (c₂ * Real.sqrt T)) := by
    rw [hw₀]
    have heq : Δ₀ / (lam * kappaConst L η_l K * (T : ℝ)) =
        (kappaConst L η_l K)⁻¹ * (L * Real.sqrt K * Δ₀ / (c₂ * Real.sqrt T)) := by
      dsimp only [lam]; rw [coroLambda_def, hsKT_eq]
      calc
        Δ₀ / (c₂ / (L * (Real.sqrt K * Real.sqrt T)) * kappaConst L η_l K * (T : ℝ))
          = (kappaConst L η_l K)⁻¹ *
              (L * Real.sqrt K * Δ₀ * Real.sqrt T / (c₂ * (T : ℝ))) := by
            field_simp [hL_pos.ne', hsK_pos.ne', hsT_pos.ne', hc₂.ne', hκ_pos.ne']
        _ = (kappaConst L η_l K)⁻¹ *
              (L * Real.sqrt K * Δ₀ * Real.sqrt T / (c₂ * (Real.sqrt T * Real.sqrt T))) := by
            rw [Real.mul_self_sqrt hT_pos.le]
        _ = (kappaConst L η_l K)⁻¹ * (L * Real.sqrt K * Δ₀ / (c₂ * Real.sqrt T)) := by
            field_simp [hsT_pos.ne', hc₂.ne', hκ_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hinv_κ (by positivity)
  have hterm2 : 96 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) /
        kappaConst L η_l K ≤
      (8 / 3 : ℝ) * (96 * c₁ ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) / (T : ℝ)) := by
    have hnum : 96 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) =
        96 * c₁ ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) / (T : ℝ) := by
      rw [show 96 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 = 96 * (L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) by ring,
        hLηK_sq]
      ring
    calc
      96 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K
        = (kappaConst L η_l K)⁻¹ *
            (96 * c₁ ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) / (T : ℝ)) := by
          rw [hnum, div_eq_mul_inv, mul_comm]
      _ ≤ (8 / 3 : ℝ) * (96 * c₁ ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) / (T : ℝ)) :=
          mul_le_mul_of_nonneg_right hinv_κ (by positivity)
  have hterm3 : 3 * lam ^ 2 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
        (σ_l ^ 2 + B ^ 2) / kappaConst L η_l K ≤
      (8 / 3 : ℝ) *
        (3 * c₂ ^ 2 * (1 + 384 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * (K : ℝ))) := by
    have hnum_le : 3 * lam ^ 2 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
          (σ_l ^ 2 + B ^ 2) ≤
        3 * c₂ ^ 2 * (1 + 384 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * (K : ℝ)) := by
      rw [show 3 * lam ^ 2 * L ^ 2 = 3 * (lam ^ 2 * L ^ 2) by ring, hLlam_sq]
      have h1 : 1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 ≤ 1 + 384 * c₁ ^ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 * (c₂ ^ 2 / ((T : ℝ) * (K : ℝ))) by
        positivity)
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ σ_l ^ 2 + B ^ 2 by positivity)
      linarith [h3, show 3 * (c₂ ^ 2 / ((T : ℝ) * (K : ℝ))) * (1 + 384 * c₁ ^ 2) *
          (σ_l ^ 2 + B ^ 2) =
        3 * c₂ ^ 2 * (1 + 384 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * (K : ℝ)) by ring]
    calc
      3 * lam ^ 2 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
          (σ_l ^ 2 + B ^ 2) / kappaConst L η_l K
        = (3 * lam ^ 2 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
            (σ_l ^ 2 + B ^ 2)) * (kappaConst L η_l K)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (3 * c₂ ^ 2 * (1 + 384 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * (K : ℝ))) *
            (8 / 3 : ℝ) :=
          mul_le_mul hnum_le hinv_κ (inv_nonneg.mpr hκ_pos.le) (by positivity)
      _ = (8 / 3 : ℝ) *
            (3 * c₂ ^ 2 * (1 + 384 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * (K : ℝ))) := by ring
  have hterm4 : L * lam * (σ_l ^ 2 + B ^ 2) / (2 * kappaConst L η_l K) ≤
      (8 / 3 : ℝ) * (c₂ * (B ^ 2 + σ_l ^ 2) / (2 * Real.sqrt K * Real.sqrt T)) := by
    rw [div_eq_mul_inv, hLlam_eq]
    have heq : c₂ / (Real.sqrt K * Real.sqrt T) * (σ_l ^ 2 + B ^ 2) * (2 * kappaConst L η_l K)⁻¹ =
        (c₂ * (B ^ 2 + σ_l ^ 2) / (2 * Real.sqrt K * Real.sqrt T)) *
          (kappaConst L η_l K)⁻¹ := by
      rw [mul_inv]; ring
    rw [heq]
    linarith [mul_le_mul_of_nonneg_left hinv_κ
      (show 0 ≤ c₂ * (B ^ 2 + σ_l ^ 2) / (2 * Real.sqrt K * Real.sqrt T) by positivity)]
  have hterm5 : 96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
        (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) / (kappaConst L η_l K * gap ^ 2) ≤
      (8 / 3 : ℝ) * (96 * c₁ ^ 2 * (1 + 192 * c₁ ^ 2) *
        (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) / ((T : ℝ) * gap ^ 2)) := by
    have hnum_le : 96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 *
          (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) ≤
        96 * (c₁ ^ 2 / (T : ℝ)) * (1 + 192 * c₁ ^ 2) *
          (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) := by
      rw [show 96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 = 96 * (L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) by ring,
        hLηK_sq]
      have h1 : 1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 ≤ 1 + 192 * c₁ ^ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 96 * (c₁ ^ 2 / (T : ℝ)) by positivity)
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    calc
      96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
          (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) / (kappaConst L η_l K * gap ^ 2)
        = (96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
            (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) / gap ^ 2) * (kappaConst L η_l K)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (96 * (c₁ ^ 2 / (T : ℝ)) * (1 + 192 * c₁ ^ 2) *
            (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) / gap ^ 2) * (8 / 3 : ℝ) :=
          mul_le_mul (div_le_div_of_nonneg_right hnum_le (sq_nonneg _)) hinv_κ
            (inv_nonneg.mpr hκ_pos.le) (by positivity)
      _ = (8 / 3 : ℝ) * (96 * c₁ ^ 2 * (1 + 192 * c₁ ^ 2) *
            (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) / ((T : ℝ) * gap ^ 2)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
  have hterm6 : 6 * lam ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
        (σ_l ^ 2 + B ^ 2) / (kappaConst L η_l K * gap ^ 2) ≤
      (8 / 3 : ℝ) * (6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) /
        ((T : ℝ) * (K : ℝ) * gap ^ 2)) := by
    have hnum_le : 6 * lam ^ 2 * L ^ 2 *
          (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) ≤
        6 * (c₂ ^ 2 / ((T : ℝ) * (K : ℝ))) * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) := by
      rw [show 6 * lam ^ 2 * L ^ 2 = 6 * (lam ^ 2 * L ^ 2) by ring, hLlam_sq]
      have h1 : 1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 ≤ 1 + 192 * c₁ ^ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 6 * (c₂ ^ 2 / ((T : ℝ) * (K : ℝ))) by
        positivity)
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ σ_l ^ 2 + B ^ 2 by positivity)
      linarith
    calc
      6 * lam ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
          (σ_l ^ 2 + B ^ 2) / (kappaConst L η_l K * gap ^ 2)
        = (6 * lam ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
            (σ_l ^ 2 + B ^ 2) / gap ^ 2) * (kappaConst L η_l K)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (6 * (c₂ ^ 2 / ((T : ℝ) * (K : ℝ))) * (1 + 192 * c₁ ^ 2) *
            (B ^ 2 + σ_l ^ 2) / gap ^ 2) * (8 / 3 : ℝ) :=
          mul_le_mul (div_le_div_of_nonneg_right hnum_le (sq_nonneg _)) hinv_κ
            (inv_nonneg.mpr hκ_pos.le) (by positivity)
      _ = (8 / 3 : ℝ) *
            (6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) /
              ((T : ℝ) * (K : ℝ) * gap ^ 2)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
  have hterm7 : 6 * L ^ 2 * P / kappaConst L η_l K ≤ (8 / 3 : ℝ) * (6 * L ^ 2 * P) := by
    calc
      6 * L ^ 2 * P / kappaConst L η_l K
        = (kappaConst L η_l K)⁻¹ * (6 * L ^ 2 * P) := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ (8 / 3 : ℝ) * (6 * L ^ 2 * P) := mul_le_mul_of_nonneg_right hinv_κ (by positivity)
  rw [coroBaseBound_def]
  dsimp only [Δ₀, gap]
  linarith [hconv, hterm1, hterm2, hterm3, hterm4, hterm5, hterm6, hterm7]

/-- Non-asymptotic Corollary 1 for normalized DFedADMM-SAM under
$\eta_l = \frac{c_1}{L K \sqrt{T}}$, $\lambda = \frac{c_2}{L \sqrt{K T}}$,
$\rho = \frac{c_3}{\sqrt{T}}$. -/
theorem coro_dfedAdmmSam_nonasymptotic {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K T : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g₁ g : Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ c₃ : ℝ} (σ_g : ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀
      (fun ω t i k ↦ samEvalModel W (coroEta L c₁ K T) (coroLambda L c₂ K T)
        (coroRho c₃ T) K (x₀ ω) (g₁ ω) (g ω) t i k) g σ_l)
    (hGrad : IsBoundedGrad B gradF) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF
          (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ ≤
      coroBaseBound L σ_l σ_g B c₁ c₂ (∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ - fStar)
          (1 - spectralRadiusPsi hW) K T +
        16 * L ^ 2 * c₃ ^ 2 / (T : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  obtain ⟨hη_pos, hlam_pos, hle, _, _⟩ :=
    coro_step_params hL_pos hK hT hc₁ hc₂ hc₁_step hc₁₂ hc₂₁
  have hγ_pos : 0 < totalWeight (coroEta L c₁ K T) (coroLambda L c₂ K T) K :=
    totalWeight_pos hη_pos hlam_pos hle hK
  have h := coro_nonasymptotic_aux hW hx₀_cons σ_g hLower hL hL_pos hK hT hc₁ hc₂ hc₁_step
    hc₁₂ hc₂₁ hStoch hGrad (fun _ _ _ _ ↦ (coroRho c₃ T) ^ 2) (c₃ ^ 2 / (T : ℝ))
    (fun _ _ _ _ ↦ MeasureTheory.integrable_const _)
    (fun t _ ω i k _ ↦ by
      rw [samEvalModel_def]
      exact norm_samPerturb_sub_sq_le _ _ _)
    (fun _ _ ↦ by
      simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul,
        ← Finset.sum_mul, sum_localWeight_div_totalWeight hγ_pos.ne', Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc (m : ℝ)⁻¹ (m : ℝ) ((coroRho c₃ T) ^ 2), inv_mul_cancel₀ hm_pos.ne',
        one_mul, coroRho_def, div_pow, Real.sq_sqrt hT_pos.le])
  linarith [h, show (8 / 3 : ℝ) * (6 * L ^ 2 * (c₃ ^ 2 / (T : ℝ))) =
    16 * L ^ 2 * c₃ ^ 2 / (T : ℝ) by ring]

/-- Non-asymptotic Corollary 1 for unnormalized DFedADMM-SAM under
$\eta_l = \frac{c_1}{L K \sqrt{T}}$, $\lambda = \frac{c_2}{L \sqrt{K T}}$,
$\rho = \frac{c_3}{\sqrt{T}}$. -/
theorem coro_dfedAdmmSamUnnorm_nonasymptotic {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_pert : ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K T : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g₁ g : Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ c₃ : ℝ} (σ_g : ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hSam : IsSamStochasticGrad μ ℱ ℱ_pert W (coroEta L c₁ K T) (coroLambda L c₂ K T) K gradF x₀
      (fun ω t i k ↦ samEvalModelUnnorm W (coroEta L c₁ K T) (coroLambda L c₂ K T)
        (coroRho c₃ T) K (x₀ ω) (g₁ ω) (g ω) t i k) g₁ g σ_l)
    (hGrad : IsBoundedGrad B gradF) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF
          (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ ≤
      coroBaseBound L σ_l σ_g B c₁ c₂ (∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ - fStar)
          (1 - spectralRadiusPsi hW) K T +
        16 * L ^ 2 * c₃ ^ 2 * (B ^ 2 + σ_l ^ 2) / (T : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  obtain ⟨hη_pos, hlam_pos, hle, _, _⟩ :=
    coro_step_params hL_pos hK hT hc₁ hc₂ hc₁_step hc₁₂ hc₂₁
  have hγ_pos : 0 < totalWeight (coroEta L c₁ K T) (coroLambda L c₂ K T) K :=
    totalWeight_pos hη_pos hlam_pos hle hK
  have h := coro_nonasymptotic_aux hW hx₀_cons σ_g hLower hL hL_pos hK hT hc₁ hc₂ hc₁_step
    hc₁₂ hc₂₁ hSam.descent hGrad
    (fun t ω i k ↦ (coroRho c₃ T) ^ 2 * ‖g₁ ω t i k‖ ^ 2)
    ((c₃ ^ 2 / (T : ℝ)) * (σ_l ^ 2 + B ^ 2))
    (fun t _ i k ↦ (hSam.memLp_g₁ t i k).norm.integrable_sq.const_mul _)
    (fun t _ ω i k _ ↦ by rw [samEvalModelUnnorm_def, norm_samPerturbUnnorm_sub_sq])
    (fun t _ ↦ by
      have hsub : ∑ i : Fin m, ∑ k ∈ Finset.range K,
            (localWeight (coroEta L c₁ K T) (coroLambda L c₂ K T) K k /
              totalWeight (coroEta L c₁ K T) (coroLambda L c₂ K T) K) *
              ∫ ω, (coroRho c₃ T) ^ 2 * ‖g₁ ω t i k‖ ^ 2 ∂μ ≤
          ∑ _i : Fin m, ∑ k ∈ Finset.range K,
            (localWeight (coroEta L c₁ K T) (coroLambda L c₂ K T) K k /
              totalWeight (coroEta L c₁ K T) (coroLambda L c₂ K T) K) *
              ((c₃ ^ 2 / (T : ℝ)) * (σ_l ^ 2 + B ^ 2)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left ?_
            (div_nonneg (localWeight_nonneg hη_pos.le hlam_pos hle K k) hγ_pos.le)
        rw [MeasureTheory.integral_const_mul, coroRho_def, div_pow, Real.sq_sqrt hT_pos.le]
        exact mul_le_mul_of_nonneg_left (hSam.integral_norm_g₁_sq_le hGrad t i k) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hm_pos.le)
      refine hmul.trans_eq ?_
      simp only [← Finset.sum_mul, sum_localWeight_div_totalWeight hγ_pos.ne', one_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne'])
  linarith [h, show (8 / 3 : ℝ) * (6 * L ^ 2 * ((c₃ ^ 2 / (T : ℝ)) * (σ_l ^ 2 + B ^ 2))) =
    16 * L ^ 2 * c₃ ^ 2 * (B ^ 2 + σ_l ^ 2) / (T : ℝ) by ring]

/-- Non-asymptotic Corollary 1 specialized to DFedADMM ($\rho = 0$). -/
theorem coro_dfedAdmm_nonasymptotic {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {K T : ℕ}
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {fStar : ℝ}
    {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {g : Ω → ℕ → Fin m → ℕ → E} {L σ_l B c₁ c₂ : ℝ} (σ_g : ℝ)
    (hLower : IsGlobalLowerBound f fStar)
    (hL : IsLSmooth L f gradF)
    (hL_pos : 0 < L) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁_step : c₁ ≤ 1 / 96)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt K) (hc₂₁ : c₂ ≤ c₁ * Real.sqrt K)
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀
      (fun ω t i k ↦ localIterModel W (coroEta L c₁ K T) (coroLambda L c₂ K T) K
        (x₀ ω) (g ω) t i k) g σ_l)
    (hGrad : IsBoundedGrad B gradF) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad gradF
          (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ ≤
      coroBaseBound L σ_l σ_g B c₁ c₂ (∫ ω, globalObj f (clientMean (x₀ ω)) ∂μ - fStar)
        (1 - spectralRadiusPsi hW) K T := by
  have hStoch' : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀
      (fun ω t i k ↦ samEvalModel W (coroEta L c₁ K T) (coroLambda L c₂ K T)
        (coroRho 0 T) K (x₀ ω) (g ω) (g ω) t i k) g σ_l := by
    simpa only [coroRho_def, zero_div, samEvalModel_zero_rho] using hStoch
  have h := coro_dfedAdmmSam_nonasymptotic hW hx₀_cons σ_g hLower hL hL_pos hK hT hc₁ hc₂
    hc₁_step hc₁₂ hc₂₁ hStoch' hGrad (c₃ := 0)
  simpa only [zero_pow two_ne_zero, mul_zero, zero_div, add_zero] using h

/-! ### Section 4, Remark 1: Monotonicity in $\psi$ and Local Iteration Count $K$ -/

private theorem inv_gap_sq_mono {ψ₁ ψ₂ : ℝ} (hψ₁₂ : ψ₁ ≤ ψ₂) (hψ₂ : ψ₂ < 1) :
    ((1 - ψ₁) ^ 2)⁻¹ ≤ ((1 - ψ₂) ^ 2)⁻¹ := by
  have hg₂_pos : 0 < 1 - ψ₂ := sub_pos.mpr hψ₂
  have hg_le : 1 - ψ₂ ≤ 1 - ψ₁ := sub_le_sub_left hψ₁₂ 1
  exact inv_anti₀ (sq_pos_of_pos hg₂_pos) (pow_le_pow_left₀ hg₂_pos.le hg_le 2)

/-- Remark 1: smaller spectral radius $\psi$ yields a tighter Corollary 1 base bound. -/
theorem coroBaseBound_mono_psi {L σ_l σ_g B c₁ c₂ Δ₀ ψ₁ ψ₂ : ℝ} {K T : ℕ}
    (hψ₁₂ : ψ₁ ≤ ψ₂) (hψ₂ : ψ₂ < 1) :
    coroBaseBound L σ_l σ_g B c₁ c₂ Δ₀ (1 - ψ₁) K T ≤
      coroBaseBound L σ_l σ_g B c₁ c₂ Δ₀ (1 - ψ₂) K T := by
  rw [coroBaseBound_def, coroBaseBound_def]
  have hinv := inv_gap_sq_mono hψ₁₂ hψ₂
  have h5 : 96 * c₁ ^ 2 * (1 + 192 * c₁ ^ 2) * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) /
        ((T : ℝ) * (1 - ψ₁) ^ 2) ≤
      96 * c₁ ^ 2 * (1 + 192 * c₁ ^ 2) * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) /
        ((T : ℝ) * (1 - ψ₂) ^ 2) := by
    have hinvT := mul_le_mul_of_nonneg_right hinv (inv_nonneg.mpr (Nat.cast_nonneg T))
    have hmul := mul_le_mul_of_nonneg_left hinvT
      (show 0 ≤ 96 * c₁ ^ 2 * (1 + 192 * c₁ ^ 2) * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) by
        positivity)
    calc
      96 * c₁ ^ 2 * (1 + 192 * c₁ ^ 2) * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) /
          ((T : ℝ) * (1 - ψ₁) ^ 2)
        = (96 * c₁ ^ 2 * (1 + 192 * c₁ ^ 2) * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2)) *
            (((1 - ψ₁) ^ 2)⁻¹ * (T : ℝ)⁻¹) := by simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (96 * c₁ ^ 2 * (1 + 192 * c₁ ^ 2) * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2)) *
            (((1 - ψ₂) ^ 2)⁻¹ * (T : ℝ)⁻¹) := hmul
      _ = 96 * c₁ ^ 2 * (1 + 192 * c₁ ^ 2) * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) /
            ((T : ℝ) * (1 - ψ₂) ^ 2) := by simp only [div_eq_mul_inv, mul_inv]; ring
  have h6 : 6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) /
        ((T : ℝ) * (K : ℝ) * (1 - ψ₁) ^ 2) ≤
      6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) /
        ((T : ℝ) * (K : ℝ) * (1 - ψ₂) ^ 2) := by
    have hinvTK := mul_le_mul_of_nonneg_right hinv
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) (inv_nonneg.mpr (Nat.cast_nonneg K)))
    have hmul := mul_le_mul_of_nonneg_left hinvTK
      (show 0 ≤ 6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) by positivity)
    calc
      6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * (K : ℝ) * (1 - ψ₁) ^ 2)
        = (6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2)) *
            (((1 - ψ₁) ^ 2)⁻¹ * ((T : ℝ)⁻¹ * (K : ℝ)⁻¹)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2)) *
            (((1 - ψ₂) ^ 2)⁻¹ * ((T : ℝ)⁻¹ * (K : ℝ)⁻¹)) := hmul
      _ = 6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) /
            ((T : ℝ) * (K : ℝ) * (1 - ψ₂) ^ 2) := by simp only [div_eq_mul_inv, mul_inv]; ring
  linarith

/-- Remark 1: smaller spectral radius $\psi$ yields a tighter Theorem 1 bound. -/
theorem theorem1_rhs_mono_psi {L η_l lam σ_l σ_g B P Δ₀ ψ₁ ψ₂ : ℝ} {K T : ℕ}
    (hκ : 0 < kappaConst L η_l K) (hψ₁₂ : ψ₁ ≤ ψ₂) (hψ₂ : ψ₂ < 1) :
    Δ₀ / (lam * kappaConst L η_l K * (T : ℝ)) +
        96 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        3 * lam ^ 2 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        L * lam * (σ_l ^ 2 + B ^ 2) / (2 * kappaConst L η_l K) +
        96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
          (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) /
          (kappaConst L η_l K * (1 - ψ₁) ^ 2) +
        6 * lam ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          (kappaConst L η_l K * (1 - ψ₁) ^ 2) +
        6 * L ^ 2 * P / kappaConst L η_l K ≤
      Δ₀ / (lam * kappaConst L η_l K * (T : ℝ)) +
        96 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        3 * lam ^ 2 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        L * lam * (σ_l ^ 2 + B ^ 2) / (2 * kappaConst L η_l K) +
        96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
          (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) /
          (kappaConst L η_l K * (1 - ψ₂) ^ 2) +
        6 * lam ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          (kappaConst L η_l K * (1 - ψ₂) ^ 2) +
        6 * L ^ 2 * P / kappaConst L η_l K := by
  have hinv := inv_gap_sq_mono hψ₁₂ hψ₂
  have hinvκ := mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr hκ.le)
  have h5 : 96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
        (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) / (kappaConst L η_l K * (1 - ψ₁) ^ 2) ≤
      96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
        (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) / (kappaConst L η_l K * (1 - ψ₂) ^ 2) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    exact mul_le_mul_of_nonneg_left hinvκ (by positivity)
  have h6 : 6 * lam ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
        (kappaConst L η_l K * (1 - ψ₁) ^ 2) ≤
      6 * lam ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
        (kappaConst L η_l K * (1 - ψ₂) ^ 2) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    exact mul_le_mul_of_nonneg_left hinvκ (by positivity)
  linarith

/-- Remark 1: the variance, local drift, and consensus-drift terms of `coroBaseBound` (at
$\Delta_0 = 0$) are antitone in the local iteration count $K \ge 1$. -/
theorem coroBaseBound_variance_terms_anti_K {L σ_l σ_g B c₁ c₂ gap : ℝ} {K₁ K₂ T : ℕ}
    (hc₂ : 0 < c₂) (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) :
    coroBaseBound L σ_l σ_g B c₁ c₂ 0 gap K₂ T ≤
      coroBaseBound L σ_l σ_g B c₁ c₂ 0 gap K₁ T := by
  rw [coroBaseBound_def, coroBaseBound_def]
  have hK₁_pos : (0 : ℝ) < K₁ := Nat.cast_pos.mpr (by omega)
  have hK_le : (K₁ : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hK₁₂
  have hsK_pos : 0 < Real.sqrt K₁ := Real.sqrt_pos.mpr hK₁_pos
  have hsK_le : Real.sqrt K₁ ≤ Real.sqrt K₂ := Real.sqrt_le_sqrt hK_le
  have hinv_K : (K₂ : ℝ)⁻¹ ≤ (K₁ : ℝ)⁻¹ := inv_anti₀ hK₁_pos hK_le
  have hinv_sK : (Real.sqrt K₂)⁻¹ ≤ (Real.sqrt K₁)⁻¹ := inv_anti₀ hsK_pos hsK_le
  have ht2 : c₂ * (B ^ 2 + σ_l ^ 2) / (2 * Real.sqrt K₂ * Real.sqrt T) ≤
      c₂ * (B ^ 2 + σ_l ^ 2) / (2 * Real.sqrt K₁ * Real.sqrt T) := by
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hinv_sK
        (mul_nonneg (inv_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2))
          (inv_nonneg.mpr (Real.sqrt_nonneg T))))
      (show 0 ≤ c₂ * (B ^ 2 + σ_l ^ 2) by positivity)
    calc
      c₂ * (B ^ 2 + σ_l ^ 2) / (2 * Real.sqrt K₂ * Real.sqrt T)
        = (c₂ * (B ^ 2 + σ_l ^ 2)) * ((Real.sqrt K₂)⁻¹ * ((2 : ℝ)⁻¹ * (Real.sqrt T)⁻¹)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (c₂ * (B ^ 2 + σ_l ^ 2)) * ((Real.sqrt K₁)⁻¹ * ((2 : ℝ)⁻¹ * (Real.sqrt T)⁻¹)) := hmul
      _ = c₂ * (B ^ 2 + σ_l ^ 2) / (2 * Real.sqrt K₁ * Real.sqrt T) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
  have ht4 : 3 * c₂ ^ 2 * (1 + 384 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * (K₂ : ℝ)) ≤
      3 * c₂ ^ 2 * (1 + 384 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * (K₁ : ℝ)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hinv_K (inv_nonneg.mpr (Nat.cast_nonneg T))) (by positivity)
  have ht6 : 6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) /
        ((T : ℝ) * (K₂ : ℝ) * gap ^ 2) ≤
      6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) /
        ((T : ℝ) * (K₁ : ℝ) * gap ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hinv_K
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) (inv_nonneg.mpr (sq_nonneg gap))))
      (show 0 ≤ 6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) by positivity)
    calc
      6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) / ((T : ℝ) * (K₂ : ℝ) * gap ^ 2)
        = (6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2)) *
            ((K₂ : ℝ)⁻¹ * ((T : ℝ)⁻¹ * (gap ^ 2)⁻¹)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2)) *
            ((K₁ : ℝ)⁻¹ * ((T : ℝ)⁻¹ * (gap ^ 2)⁻¹)) := hmul
      _ = 6 * c₂ ^ 2 * (1 + 192 * c₁ ^ 2) * (B ^ 2 + σ_l ^ 2) /
            ((T : ℝ) * (K₁ : ℝ) * gap ^ 2) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
  simp only [mul_zero, zero_div, zero_add]
  linarith

/-- Remark 1: under $\lambda = \frac{c_2}{L\sqrt{KT}}$, the initial-suboptimality term of
`coroBaseBound` is strictly increasing in $K$ whenever $L, \Delta_0 > 0$ and $T \ge 1$. -/
theorem coroBaseBound_init_term_strictMono_K {L c₂ Δ₀ : ℝ} {K₁ K₂ T : ℕ}
    (hL : 0 < L) (hc₂ : 0 < c₂) (hΔ₀ : 0 < Δ₀) (hT : 1 ≤ T) (hK₁₂ : K₁ < K₂) :
    (8 / 3 : ℝ) * (L * Real.sqrt K₁ * Δ₀ / (c₂ * Real.sqrt T)) <
      (8 / 3 : ℝ) * (L * Real.sqrt K₂ * Δ₀ / (c₂ * Real.sqrt T)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hsK_lt : Real.sqrt K₁ < Real.sqrt K₂ :=
    Real.sqrt_lt_sqrt (Nat.cast_nonneg K₁) (by exact_mod_cast hK₁₂)
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsK_lt hL) hΔ₀)
      (mul_pos hc₂ hsT_pos))
    (by norm_num)

end Papers.arxiv_2308_08290
