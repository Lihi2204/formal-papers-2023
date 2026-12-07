module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Jongeneel, Daniel Kuhn, Mengmeng Li,
   "A Large Deviations Perspective on Policy Gradient Algorithms", arXiv:2311.07411v3,
   https://arxiv.org/abs/2311.07411v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07411.ShiftScheduleBridge

/-!
# Finite-Horizon Exponential Dual Recursion and Remainder Bounds for Theorem 1

This module constructs the canonical exponential-tail scale `limitingK`, the quadratic-growth
modulus `plQuadGrowthConst`, the outer truncation threshold `outerTruncationRadius`, and the
Step 2 remainder `limitingLMGFRemainder`, and proves the finite-horizon conditional MGF unrolling
(`lintegral_exp_inner_rowCentered_pref_le`, Steps 1–5 of `lem:cumulant:LMGF`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2311_07411.limitingK`, `Papers.arxiv_2311_07411.plQuadGrowthConst`,
  `Papers.arxiv_2311_07411.plQuadGrowthConst_pos`,
  `Papers.arxiv_2311_07411.plQuadGrowthConst_le`.
- `Papers.arxiv_2311_07411.outerTruncationRadius`,
  `Papers.arxiv_2311_07411.limitingLMGFRemainder`,
  `Papers.arxiv_2311_07411.limitingLMGFRemainder_nonneg`,
  `Papers.arxiv_2311_07411.limitingLMGFRemainder_zero`,
  `Papers.arxiv_2311_07411.limitingLMGFRemainder_le_cubic`.
- `Papers.arxiv_2311_07411.lintegral_exp_inner_rowCentered_pref_le`.

## Source correspondence

- `mainVDec9.tex`: Section 4, Theorem 1 (`\label{lem:cumulant:LMGF}`,
  lines 460–575), Steps 1–5.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2311_07411

/-! ### 1. Limiting Scale, Quadratic Growth Modulus, and Step 2 Remainder -/

section LimitingScaleAndRemainder
variable {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ}
variable (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)

/-- Canonical `K` scale satisfying `hK_B₀`, `hK_init`, and `hK_unif` in Lemma 3 and Theorem 1
whenever `ht₀_pl` holds. -/
def limitingK (σ η t₀ L₁ μ Δ : ℝ) : ℝ :=
  let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
  let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
  let C₀ := 2 * L₁ * σ ^ 2
  max (2 * η ^ 2 * L₁ * C_M)
    (max ((t₀ + 1) * ((L₁ / 2) * Δ ^ 2))
      ((2 * η ^ 2 * L₁ * C_M) / ((μ * η - 1) - B₀ * C₀ * η ^ 2 - μ * η ^ 2 * L₁ / (t₀ + 2))))

omit [Nonempty S] [Nonempty A] in
lemma limitingK_def (σ η t₀ L₁ μ Δ : ℝ) :
    limitingK (S := S) (A := A) σ η t₀ L₁ μ Δ =
      let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      max (2 * η ^ 2 * L₁ * C_M)
        (max ((t₀ + 1) * ((L₁ / 2) * Δ ^ 2))
          ((2 * η ^ 2 * L₁ * C_M) /
            ((μ * η - 1) - B₀ * C₀ * η ^ 2 - μ * η ^ 2 * L₁ / (t₀ + 2)))) := by
  rw [limitingK]

/-- Global quadratic growth modulus on `{θ | μ ≤ softmaxPlConst ... θ}` (`c_QG > 0` for `μ > 0`).
-/
def plQuadGrowthConst {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ) : ℝ :=
  (exists_quadGrowth_rowCentered_of_softmaxPlConst_ge P c hγ₀ hγ₁ hτ hρ hμ).choose

lemma plQuadGrowthConst_pos {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ) :
    0 < plQuadGrowthConst P c hγ₀ hγ₁ hτ ρ hρ hμ :=
  (exists_quadGrowth_rowCentered_of_softmaxPlConst_ge P c hγ₀ hγ₁ hτ hρ hμ).choose_spec.1

lemma plQuadGrowthConst_le {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    (θ : EuclideanSpace ℝ (S × A)) (hθ : μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ) :
    plQuadGrowthConst P c hγ₀ hγ₁ hτ ρ hρ hμ *
        ‖rowCenterLogits θ - softmaxOptLogits P c hγ₀ hγ₁ hτ‖ ^ 2 ≤
      mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ -
        mdpRegCostValue P c τ hγ₀ hγ₁
          (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ :=
  (exists_quadGrowth_rowCentered_of_softmaxPlConst_ge P c hγ₀ hγ₁ hτ hρ hμ).choose_spec.2 θ hθ

private def taylorModulusAtRadius (R : ℝ) : ℝ :=
  (exists_taylor_residual_softmaxOptLogits_rowCenterLogits_le_sq P c hγ₀ hγ₁ hτ ρ
    (le_max_left 0 R)).choose

omit [Nonempty S] in
private lemma taylorModulusAtRadius_nonneg (R : ℝ) :
    0 ≤ taylorModulusAtRadius P c hγ₀ hγ₁ hτ ρ R :=
  (exists_taylor_residual_softmaxOptLogits_rowCenterLogits_le_sq P c hγ₀ hγ₁ hτ ρ
    (le_max_left 0 R)).choose_spec.1

omit [Nonempty S] in
private lemma taylorModulusAtRadius_le (R : ℝ) (θ : EuclideanSpace ℝ (S × A))
    (hθ : ‖rowCenterLogits θ - softmaxOptLogits P c hγ₀ hγ₁ hτ‖ ≤ R) :
    ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ -
        softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (θ - softmaxOptLogits P c hγ₀ hγ₁ hτ)‖ ≤
      taylorModulusAtRadius P c hγ₀ hγ₁ hτ ρ R *
        ‖rowCenterLogits θ - softmaxOptLogits P c hγ₀ hγ₁ hτ‖ ^ 2 :=
  (exists_taylor_residual_softmaxOptLogits_rowCenterLogits_le_sq P c hγ₀ hγ₁ hτ ρ
    (le_max_left 0 R)).choose_spec.2 θ (hθ.trans (le_max_right 0 R))

/-- Outer truncation threshold $\bar\delta(\lambda) = C_{\mathrm{outer}} \|P_0 \lambda\|_2$
balancing Step 4's quadratic ball-tail exponent against Step 0's dual-vector growth. -/
def outerTruncationRadius {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    (σ η t₀ L₁ Δ : ℝ) (lam : EuclideanSpace ℝ (S × A)) : ℝ :=
  let K := limitingK (S := S) (A := A) σ η t₀ L₁ μ Δ
  let c_QG := plQuadGrowthConst P c hγ₀ hγ₁ hτ ρ hρ hμ
  let C_idx := 2 * (1 + 2 / (t₀ + 1))
  (4 * C_idx * K / c_QG) * ‖rowCenterLogits lam‖

/-- Explicit Step 2 remainder $r(\lambda) = O(\|\lambda\|^3)$ combining conditional LMGF
regularity and the local quadratic Taylor remainder of `softmaxRegGrad` at `softmaxOptLogits`. -/
def limitingLMGFRemainder {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    (σ η t₀ L₁ L_Λ Δ : ℝ) (lam : EuclideanSpace ℝ (S × A)) : ℝ :=
  let C_step := 4 * η
  let δ_lam := outerTruncationRadius P c hγ₀ hγ₁ hτ ρ hρ hμ σ η t₀ L₁ Δ lam
  let K := limitingK (S := S) (A := A) σ η t₀ L₁ μ Δ
  let c_QG := plQuadGrowthConst P c hγ₀ hγ₁ hτ ρ hρ hμ
  let C_idx := 2 * (1 + 2 / (t₀ + 1))
  let C_outer := 4 * C_idx * K / c_QG
  let M := if ‖rowCenterLogits lam‖ ≤ 1 then
      taylorModulusAtRadius P c hγ₀ hγ₁ hτ ρ C_outer
    else
      taylorModulusAtRadius P c hγ₀ hγ₁ hτ ρ δ_lam
  L_Λ * (C_step * ‖rowCenterLogits lam‖) ^ 2 * δ_lam +
    C_step * ‖rowCenterLogits lam‖ * M * δ_lam ^ 2

theorem limitingLMGFRemainder_nonneg {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    {σ η t₀ L₁ L_Λ Δ : ℝ} (hη : 0 ≤ η) (ht₀ : -1 < t₀) (hL₁ : 0 ≤ L₁)
    (hL_Λ : 0 ≤ L_Λ) (lam : EuclideanSpace ℝ (S × A)) :
    0 ≤ limitingLMGFRemainder P c hγ₀ hγ₁ hτ ρ hρ hμ σ η t₀ L₁ L_Λ Δ lam := by
  let K := limitingK (S := S) (A := A) σ η t₀ L₁ μ Δ
  let c_QG := plQuadGrowthConst P c hγ₀ hγ₁ hτ ρ hρ hμ
  let C_idx := 2 * (1 + 2 / (t₀ + 1))
  let C_outer := 4 * C_idx * K / c_QG
  let δ_lam := outerTruncationRadius P c hγ₀ hγ₁ hτ ρ hρ hμ σ η t₀ L₁ Δ lam
  have hc_QG := plQuadGrowthConst_pos P c hγ₀ hγ₁ hτ ρ hρ hμ
  have hC_idx : 0 ≤ C_idx := by
    have : 0 < t₀ + 1 := by linarith
    dsimp only [C_idx]; positivity
  have hK : 0 ≤ K := by dsimp only [K, limitingK]; positivity
  have hδ : 0 ≤ δ_lam := by dsimp only [δ_lam, outerTruncationRadius]; positivity
  have hM : 0 ≤ if ‖rowCenterLogits lam‖ ≤ 1 then
      taylorModulusAtRadius P c hγ₀ hγ₁ hτ ρ C_outer
    else taylorModulusAtRadius P c hγ₀ hγ₁ hτ ρ δ_lam := by
    split_ifs
    · exact taylorModulusAtRadius_nonneg P c hγ₀ hγ₁ hτ ρ C_outer
    · exact taylorModulusAtRadius_nonneg P c hγ₀ hγ₁ hτ ρ δ_lam
  change 0 ≤ L_Λ * (4 * η * ‖rowCenterLogits lam‖) ^ 2 * δ_lam +
    4 * η * ‖rowCenterLogits lam‖ * _ * δ_lam ^ 2
  positivity

@[simp]
theorem limitingLMGFRemainder_zero {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    (σ η t₀ L₁ L_Λ Δ : ℝ) :
    limitingLMGFRemainder P c hγ₀ hγ₁ hτ ρ hρ hμ σ η t₀ L₁ L_Λ Δ 0 = 0 := by
  simp [limitingLMGFRemainder, outerTruncationRadius]

theorem limitingLMGFRemainder_le_cubic {μ : ℝ} (hρ : ∀ s : S, 0 < (ρ s).toReal) (hμ : 0 < μ)
    (σ η t₀ L₁ L_Λ Δ : ℝ) :
    ∃ C_r ≥ 0, ∀ lam : EuclideanSpace ℝ (S × A), ‖rowCenterLogits lam‖ ≤ 1 →
      limitingLMGFRemainder P c hγ₀ hγ₁ hτ ρ hρ hμ σ η t₀ L₁ L_Λ Δ lam ≤
        C_r * ‖rowCenterLogits lam‖ ^ 3 := by
  let K := limitingK (S := S) (A := A) σ η t₀ L₁ μ Δ
  let c_QG := plQuadGrowthConst P c hγ₀ hγ₁ hτ ρ hρ hμ
  let C_idx := 2 * (1 + 2 / (t₀ + 1))
  let C_outer := 4 * C_idx * K / c_QG
  let M₁ := taylorModulusAtRadius P c hγ₀ hγ₁ hτ ρ C_outer
  let C_r := max 0 (L_Λ * (4 * η) ^ 2 * C_outer + (4 * η) * M₁ * C_outer ^ 2)
  refine ⟨C_r, le_max_left 0 _, fun lam hlam ↦ ?_⟩
  dsimp only [limitingLMGFRemainder, outerTruncationRadius]
  rw [ite_eq_left hlam]
  have heq : L_Λ * (4 * η * ‖rowCenterLogits lam‖) ^ 2 * (C_outer * ‖rowCenterLogits lam‖) +
      4 * η * ‖rowCenterLogits lam‖ * M₁ * (C_outer * ‖rowCenterLogits lam‖) ^ 2 =
      (L_Λ * (4 * η) ^ 2 * C_outer + (4 * η) * M₁ * C_outer ^ 2) *
        ‖rowCenterLogits lam‖ ^ 3 := by ring
  change L_Λ * (4 * η * ‖rowCenterLogits lam‖) ^ 2 * (C_outer * ‖rowCenterLogits lam‖) +
      4 * η * ‖rowCenterLogits lam‖ * M₁ * (C_outer * ‖rowCenterLogits lam‖) ^ 2 ≤ _
  rw [heq]
  exact mul_le_mul_of_nonneg_right (le_max_right 0 _) (pow_nonneg (norm_nonneg _) 3)

end LimitingScaleAndRemainder

/-! ### 2. Finite-Horizon Prefix MGF Unrolling (Steps 1–5) -/

section FiniteHorizonLMGFBounds

private lemma outer_tail_set_bound_aux {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    [IsProbabilityMeasure prob] [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ L₁ μ K c_QG : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hη : 0 < η)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hK_B₀ : 2 * η ^ 2 * L₁ * (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2 ≤ K)
    (hK_init : ∀ ω : Ω, (t₀ + 1) * (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (θ₁ ω)) ρ -
      mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ) ≤ K)
    (hK_unif : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      (2 * η ^ 2 * L₁ * C_M) / ((μ * η - 1) - B₀ * C₀ * η ^ 2 - μ * η ^ 2 * L₁ / (t₀ + 2)) ≤ K)
    (hc_QG_pos : 0 < c_QG)
    (hc_QG : ∀ θ : EuclideanSpace ℝ (S × A), μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ →
      c_QG * ‖rowCenterLogits θ - softmaxOptLogits P c hγ₀ hγ₁ hτ‖ ^ 2 ≤
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ -
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ)
    (k : ℕ) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hδ_ge : 0 < β → 2 * β / (((k : ℝ) + 1 + t₀) * c_QG / K) ≤ δ) :
    ∫⁻ ω in plPrefixEvent P c hγ₀ hγ₁ hτ ρ (spgStepSize η t₀) θ₁ Z μ k ∩
        {ω | δ ≤ ‖rowCenterLogits (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z k ω) -
          softmaxOptLogits P c hγ₀ hγ₁ hτ‖},
      ENNReal.ofReal (Real.exp (β * ‖rowCenterLogits
        (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z k ω) -
        softmaxOptLogits P c hγ₀ hγ₁ hτ‖)) ∂prob ≤
      ENNReal.ofReal (2 * Real.exp 1) := by
  let θ₀ := softmaxOptLogits P c hγ₀ hγ₁ hτ
  let ηSeq := spgStepSize η t₀
  let θSeq := spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z
  let R : Ω → ℝ := fun ω ↦ ‖rowCenterLogits (θSeq k ω) - θ₀‖
  let A_k := plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ k
  have hAk_meas := measurableSet_plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq hZM.measurable_init
    hZM.measurable_noise μ k
  have hR_meas : Measurable R := continuous_norm.measurable.comp
    ((rowCenterLogits.continuous.measurable.comp
      (measurable_spgIterate P c τ hγ₀ hγ₁ ρ ηSeq hZM.measurable_init
        hZM.measurable_noise k)).sub measurable_const)
  have hE_meas : MeasurableSet (A_k ∩ {ω | δ ≤ R ω}) :=
    hAk_meas.inter (measurableSet_le measurable_const hR_meas)
  have hσ := hSG.pos_sigma
  have hK_pos : 0 < K := by
    have : 0 < (Fintype.card (S × A) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact lt_of_lt_of_le (by positivity) hK_B₀
  obtain ⟨_, ht₀_gt, _, _, _⟩ :=
    rec_coeff_lt_one_and_ratio_le Fintype.card_pos hσ hL₁ hη ht₀_pl.1 ht₀_pl.2.1 0
  have hα_pos : 0 < ((k : ℝ) + 1 + t₀) * c_QG / K := by
    have : 0 < (k : ℝ) + 1 + t₀ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity
  refine outer_tail_lintegral_le_two_mul_exp_one prob hE_meas hR_meas hα_pos hβ hδ ?_ ?_ hδ_ge
  · intro u hu
    have hsub : (A_k ∩ {ω | δ ≤ R ω}) ∩ {ω | u ≤ R ω} ⊆ A_k ∩ {ω | u ≤ R ω} :=
      Set.inter_subset_inter_left _ Set.inter_subset_left
    exact (measureReal_mono hsub (measure_ne_top prob _)).trans
      ((exp_rowCentered_ball_tail_bound P c hγ₀ hγ₁ hτ ρ hWarm hZM hSG hL₁ hLip hη ht₀_pl hK_B₀
        hK_init hK_unif hc_QG_pos hc_QG k (hδ.trans hu)).trans_eq (by congr 2; ring))
  · exact fun ω hω ↦ hω.2

/-- Non-asymptotic finite-horizon scaled LMGF upper bound on `plPrefixEvent ... t` for `t ≥ 2`
(`mainVDec9.tex`, Steps 1–5 of Theorem 1). -/
theorem lintegral_exp_inner_rowCentered_pref_le
    {S A Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ σ η t₀ L₁ L_Λ μ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    (hZM : IsMarkovZeroMeanNoise prob
      (spgIterate P c τ hγ₀ hγ₁ ρ (spgStepSize η t₀) θ₁ Z) θ₁ Z κ)
    (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ))
    (hCLMGF : IsLipschitzCondLMGF κ L_Λ)
    (hκ_shift : L_Λ = 0 ∨ ∀ v θ, condLMGF κ v (rowCenterLogits θ) = condLMGF κ v θ)
    (hη : 0 < η)
    (ht₀_pl : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      σ ^ 2 / C_M < μ * η - 1 ∧
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧ L₁ * η - 2 ≤ t₀)
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    (hμ_pos : 0 < μ) (ht₀_gt : -1 < t₀)
    (hK_unif : let C_M := (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      (2 * η ^ 2 * L₁ * C_M) / ((μ * η - 1) - B₀ * C₀ * η ^ 2 - μ * η ^ 2 * L₁ / (t₀ + 2)) ≤
        limitingK (S := S) (A := A) σ η t₀ L₁ μ Δ)
    (lam : EuclideanSpace ℝ (S × A)) {t : ℕ} (ht : 2 ≤ t) :
    let θ₀ := softmaxOptLogits P c hγ₀ hγ₁ hτ
    let ηSeq := spgStepSize η t₀
    let ΔSeq : ℕ → Ω → EuclideanSpace ℝ (S × A) :=
      fun n ω ↦ rowCenterLogits (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω) - θ₀
    let M₀_max := Real.exp (4 * (t₀ + 2) * ‖rowCenterLogits lam‖ * Δ)
    let c_outer := 2 * Real.exp 1 *
      Real.exp ((1 / 2 : ℝ) * σ ^ 2 * (4 * η * ‖rowCenterLogits lam‖) ^ 2)
    let r_lam := limitingLMGFRemainder P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos σ η t₀ L₁ L_Λ Δ lam
    ∫⁻ ω in plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ t,
      ENNReal.ofReal (Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ) ∂prob ≤
      ENNReal.ofReal ((M₀_max + (t : ℝ) * c_outer) * Real.exp ((t : ℝ) * r_lam +
        ∑ j ∈ Finset.range t, condLMGF κ (ηSeq j •
          hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (j + 1) lam) θ₀)) := by
  classical
  have _ := hZM.isMarkovKernel
  let θ₀ := softmaxOptLogits P c hγ₀ hγ₁ hτ
  let ηSeq := spgStepSize η t₀
  let θSeq := spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z
  let ΔSeq : ℕ → Ω → EuclideanSpace ℝ (S × A) := fun n ω ↦ rowCenterLogits (θSeq n ω) - θ₀
  let A_ev := plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ
  let K := limitingK (S := S) (A := A) σ η t₀ L₁ μ Δ
  let c_QG := plQuadGrowthConst P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos
  have hc_QG_pos := plQuadGrowthConst_pos P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos
  have hK_B₀ : 2 * η ^ 2 * L₁ * (2 * σ * √(Fintype.card (S × A) : ℝ)) ^ 2 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by
    have hσ := hSG.pos_sigma
    have : 0 < (Fintype.card (S × A) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact lt_of_lt_of_le (by positivity) hK_B₀
  have hsmooth := abs_mdpRegCostValue_sub_inner_le_of_lipschitzWith P c τ hγ₀ hγ₁ ρ hLip
  have hK_init : ∀ ω : Ω, (t₀ + 1) * (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (θ₁ ω)) ρ -
      mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₀) ρ) ≤ K := fun ω ↦ by
    have hsub := subopt_init_le_half_lipschitz_mul_sq P c hγ₀ hγ₁ hτ ρ hL₁.le hWarm hsmooth
      (softmaxOptLogits_mem_optimalParamSet P c hγ₀ hγ₁ hτ ρ) ω
    have h1 := mul_le_mul_of_nonneg_left hsub (by linarith : 0 ≤ t₀ + 1)
    exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hη₀ : spgStepSize η t₀ 0 ≤ (L₁ : ℝ)⁻¹ := by
    rw [spgStepSize_apply, Nat.cast_zero, zero_add,
      div_le_iff₀ (by linarith : (0 : ℝ) < 1 + t₀ + 1),
      ← mul_le_mul_iff_right₀ hL₁, mul_inv_cancel_left₀ hL₁.ne']
    linarith [ht₀_pl.2.2]
  let ζ : ℕ → EuclideanSpace ℝ (S × A) := fun n ↦ hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t n lam
  let M₀_max := Real.exp (4 * (t₀ + 2) * ‖rowCenterLogits lam‖ * Δ)
  let c_outer := 2 * Real.exp 1 *
    Real.exp ((1 / 2 : ℝ) * σ ^ 2 * (4 * η * ‖rowCenterLogits lam‖) ^ 2)
  let r_lam := limitingLMGFRemainder P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos σ η t₀ L₁ L_Λ Δ lam
  let φ : ℕ → ℝ := fun k ↦ condLMGF κ (ηSeq k • ζ (k + 1)) θ₀ + r_lam
  have hφ_nn : ∀ k : ℕ, 0 ≤ φ k := fun k ↦ by
    have h1 := condLMGF_nonneg (hSG.integrable_exp_inner (ηSeq k • ζ (k + 1)) θ₀)
      (hZM.integrable_id θ₀) (hZM.integral_eq_zero θ₀)
    have h2 := limitingLMGFRemainder_nonneg P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos
      (σ := σ) (Δ := Δ) hη.le ht₀_gt hL₁.le hCLMGF.nonneg lam
    exact add_nonneg h1 h2
  let δ_lam := outerTruncationRadius P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos σ η t₀ L₁ Δ lam
  have hδ_nn : 0 ≤ δ_lam := by
    dsimp only [δ_lam, outerTruncationRadius]; have : 0 < t₀ + 1 := by linarith
    positivity
  let C_step := 4 * η
  let C_idx := 2 * (1 + 2 / (t₀ + 1))
  let C_outer := 4 * C_idx * K / c_QG
  let M_tay := if ‖rowCenterLogits lam‖ ≤ 1 then
      taylorModulusAtRadius P c hγ₀ hγ₁ hτ ρ C_outer
    else taylorModulusAtRadius P c hγ₀ hγ₁ hτ ρ δ_lam
  have hstep_rec : ∀ k : ℕ, k < t →
      ∫⁻ ω in A_ev (k + 1), ENNReal.ofReal (Real.exp ⟪ζ (k + 1), ΔSeq (k + 1) ω⟫_ℝ) ∂prob ≤
        ENNReal.ofReal (Real.exp (φ k)) *
          ∫⁻ ω in A_ev k, ENNReal.ofReal (Real.exp ⟪ζ k, ΔSeq k ω⟫_ℝ) ∂prob +
        ENNReal.ofReal c_outer := fun k hk ↦ by
    have hk_pos : 0 < ηSeq k := by
      dsimp only [ηSeq]; rw [spgStepSize_apply]
      exact div_pos hη (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hk_le_inv : ηSeq k ≤ L₁⁻¹ := by
      refine le_trans ?_ hη₀
      simp only [ηSeq, spgStepSize_apply]
      have hden_le : ((0 : ℕ) : ℝ) + 1 + t₀ + 1 ≤ (k : ℝ) + 1 + t₀ + 1 := by
        rw [Nat.cast_zero]; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_le_div_of_nonneg_left hη.le (by rw [Nat.cast_zero]; linarith) hden_le
    have hη_ζ_bd : ‖ηSeq k • ζ (k + 1)‖ ≤ C_step * ‖rowCenterLogits lam‖ := by
      rw [norm_smul, Real.norm_of_nonneg hk_pos.le]
      exact spgStepSize_mul_norm_hessStepDualVec_succ_unif_le P c hγ₀ hγ₁ hτ ρ hLip
        hL₁ hη ht₀_gt hη₀ hη_eig ht k lam
    have hAk_meas := measurableSet_plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq hZM.measurable_init
      hZM.measurable_noise μ k
    have hΔk_meas : Measurable (ΔSeq k) :=
      (rowCenterLogits.continuous.measurable.comp
        (measurable_spgIterate P c τ hγ₀ hγ₁ ρ ηSeq hZM.measurable_init
          hZM.measurable_noise k)).sub measurable_const
    let S_in : Set Ω := A_ev k ∩ {ω | ‖ΔSeq k ω‖ ≤ δ_lam}
    let S_out : Set Ω := A_ev k ∩ {ω | δ_lam < ‖ΔSeq k ω‖}
    have hSin_meas : MeasurableSet S_in :=
      hAk_meas.inter (measurableSet_le (continuous_norm.measurable.comp hΔk_meas) measurable_const)
    have hSout_meas : MeasurableSet S_out :=
      hAk_meas.inter (measurableSet_lt measurable_const (continuous_norm.measurable.comp hΔk_meas))
    have hdisj : Disjoint S_in S_out := Set.disjoint_left.mpr fun ω h1 h2 ↦
      not_lt.mpr h1.2 (Set.mem_ofPred.mp h2.2)
    have hunion : A_ev k = S_in ∪ S_out := by
      ext ω; simp only [S_in, S_out, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred]
      constructor
      · intro hA; rcases le_or_gt ‖ΔSeq k ω‖ δ_lam with h | h
        · exact Or.inl ⟨hA, h⟩
        · exact Or.inr ⟨hA, h⟩
      · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
    have hsplit_set :
        ∫⁻ ω in A_ev (k + 1), ENNReal.ofReal (Real.exp ⟪ζ (k + 1), ΔSeq (k + 1) ω⟫_ℝ) ∂prob ≤
          ∫⁻ ω in S_in, ENNReal.ofReal (Real.exp ⟪ζ (k + 1), ΔSeq (k + 1) ω⟫_ℝ) ∂prob +
          ∫⁻ ω in S_out, ENNReal.ofReal (Real.exp ⟪ζ (k + 1), ΔSeq (k + 1) ω⟫_ℝ) ∂prob := by
      refine (lintegral_mono_set
        (plPrefixEvent_succ_subset P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ k)).trans_eq ?_
      change ∫⁻ ω in A_ev k, _ ∂prob = _
      rw [hunion, lintegral_union hSout_meas hdisj]
    have hnoise_eq : ∀ ω : Ω, ⟪ηSeq k • ζ (k + 1), rowCenterLogits (Z k ω)⟫_ℝ =
        ⟪ηSeq k • ζ (k + 1), Z k ω⟫_ℝ := fun ω ↦ by
      rw [inner_smul_left, inner_smul_left, conj_trivial, real_inner_comm,
        inner_rowCenterLogits_left, rowCenterLogits_hessStepDualVec, real_inner_comm]
    have hΔ_succ : ∀ ω : Ω,
        ΔSeq (k + 1) ω = ΔSeq k ω - ηSeq k • softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq k ω) +
          ηSeq k • rowCenterLogits (Z k ω) := fun ω ↦ by
      dsimp only [ΔSeq, θSeq]
      rw [spgIterate_succ, map_add, map_sub, map_smul, map_smul, rowCenterLogits_softmaxRegGrad]
      abel
    have hZ_cond_in : ∫⁻ ω in S_in, ENNReal.ofReal (Real.exp ⟪ζ (k + 1), ΔSeq (k + 1) ω⟫_ℝ) ∂prob ≤
        ENNReal.ofReal (Real.exp (φ k)) *
          ∫⁻ ω in A_ev k, ENNReal.ofReal (Real.exp ⟪ζ k, ΔSeq k ω⟫_ℝ) ∂prob := by
      obtain ⟨B_k, hBk_meas, hBk_eq⟩ := exists_measurable_plPrefixEvent_eq_spgHistory P c hγ₀ hγ₁ hτ
        ρ ηSeq θ₁ Z μ k
      obtain ⟨fn_k, hfn_meas, hfn_eq⟩ := exists_measurable_spgIterate_eq_spgHistory P c τ hγ₀ hγ₁
        ρ ηSeq θ₁ Z k
      let Hk := EuclideanSpace ℝ (S × A) × (Fin k → EuclideanSpace ℝ (S × A))
      let B_in : Set Hk := B_k ∩ {h | ‖rowCenterLogits (fn_k h) - θ₀‖ ≤ δ_lam}
      have hBin_meas : MeasurableSet B_in := hBk_meas.inter
        (measurableSet_le (continuous_norm.measurable.comp
          ((rowCenterLogits.continuous.measurable.comp hfn_meas).sub measurable_const))
          measurable_const)
      have hSin_eq : S_in = (spgHistory θ₁ Z k) ⁻¹' B_in := by
        ext ω; dsimp only [S_in, B_in, A_ev, ΔSeq, θSeq]
        rw [Set.mem_preimage, Set.mem_inter_iff, hBk_eq, Set.mem_inter_iff]
        exact and_congr_right fun _ ↦ by
          change ‖rowCenterLogits (θSeq k ω) - θ₀‖ ≤ δ_lam ↔
            ‖rowCenterLogits (fn_k (spgHistory θ₁ Z k ω)) - θ₀‖ ≤ δ_lam
          dsimp only [θSeq]; rw [hfn_eq]
      let rem_fn : Hk → ℝ := fun h ↦
        ⟪ζ k, rowCenterLogits (fn_k h) - θ₀⟫_ℝ -
          ηSeq k * ⟪ζ (k + 1), softmaxRegGrad P c τ hγ₀ hγ₁ ρ (fn_k h) -
            softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (fn_k h - θ₀)⟫_ℝ
      have hrem_meas : Measurable rem_fn :=
        (continuous_const.inner continuous_id).measurable.comp
          ((rowCenterLogits.continuous.measurable.comp hfn_meas).sub measurable_const) |>.sub
        (measurable_const.mul ((continuous_const.inner continuous_id).measurable.comp
          ((hLip.continuous.measurable.comp hfn_meas).sub
            ((softmaxOptHessian P c hγ₀ hγ₁ hτ ρ).continuous.measurable.comp
              (hfn_meas.sub measurable_const)))))
      let ψ_in : Hk × EuclideanSpace ℝ (S × A) → ℝ≥0∞ := fun p ↦
        if p.1 ∈ B_in then
          ENNReal.ofReal (Real.exp (rem_fn p.1)) *
            ENNReal.ofReal (Real.exp ⟪ηSeq k • ζ (k + 1), p.2⟫_ℝ)
        else 0
      have hψ_meas : Measurable ψ_in := Measurable.ite (hBin_meas.preimage measurable_fst)
        ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (hrem_meas.comp measurable_fst))).mul
          (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            ((continuous_const.inner continuous_id).measurable.comp measurable_snd))))
        measurable_const
      have hid_inner : ∀ ω : Ω,
          ⟪ζ (k + 1), ΔSeq (k + 1) ω⟫_ℝ =
            rem_fn (spgHistory θ₁ Z k ω) + ⟪ηSeq k • ζ (k + 1), Z k ω⟫_ℝ := fun ω ↦ by
        have hH_rc : softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (θSeq k ω - θ₀) =
            softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (ΔSeq k ω) := by
          rw [← softmaxOptHessian_rowCenterLogits, map_sub, rowCenterLogits_softmaxOptLogits]
        have hsym : ⟪ζ (k + 1), softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (ΔSeq k ω)⟫_ℝ =
            ⟪softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (ζ (k + 1)), ΔSeq k ω⟫_ℝ :=
          (isSymm_softmaxOptHessian P c hγ₀ hγ₁ hτ ρ _ _).symm
        have hζ_rec :
            ζ k = ζ (k + 1) - ηSeq k • softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (ζ (k + 1)) :=
          hessStepDualVec_eq_sub_hessian_succ P c hγ₀ hγ₁ hτ ρ η t₀ hk lam
        have hns : ⟪ζ (k + 1), ηSeq k • rowCenterLogits (Z k ω)⟫_ℝ =
            ⟪ηSeq k • ζ (k + 1), Z k ω⟫_ℝ := by
          rw [inner_smul_right, ← hnoise_eq, inner_smul_left, conj_trivial]
        have hrem_eq : rem_fn (spgHistory θ₁ Z k ω) = ⟪ζ k, ΔSeq k ω⟫_ℝ -
            ηSeq k * ⟪ζ (k + 1), softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq k ω) -
              softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (θSeq k ω - θ₀)⟫_ℝ := by
          dsimp only [rem_fn]; rw [← hfn_eq ω]
        have hLHS_step : ⟪ζ (k + 1), ΔSeq (k + 1) ω⟫_ℝ =
            ⟪ζ (k + 1), ΔSeq k ω⟫_ℝ -
              ηSeq k * ⟪ζ (k + 1), softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq k ω)⟫_ℝ +
              ⟪ηSeq k • ζ (k + 1), Z k ω⟫_ℝ := by
          rw [hΔ_succ, inner_add_right, inner_sub_right, inner_smul_right, hns]
        have hgrad_split : ⟪ζ (k + 1), softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq k ω)⟫_ℝ =
            ⟪softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (ζ (k + 1)), ΔSeq k ω⟫_ℝ +
              ⟪ζ (k + 1), softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq k ω) -
                softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (θSeq k ω - θ₀)⟫_ℝ := by
          rw [← hsym, ← hH_rc, ← inner_add_right, add_sub_cancel]
        have hζk_eq : ⟪ζ k, ΔSeq k ω⟫_ℝ = ⟪ζ (k + 1), ΔSeq k ω⟫_ℝ -
            ηSeq k * ⟪softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (ζ (k + 1)), ΔSeq k ω⟫_ℝ := by
          rw [hζ_rec, inner_sub_left, inner_smul_left, conj_trivial]
        rw [hLHS_step, hgrad_split, hrem_eq, hζk_eq]; ring
      have hLHS_eq :
          ∫⁻ ω in S_in, ENNReal.ofReal (Real.exp ⟪ζ (k + 1), ΔSeq (k + 1) ω⟫_ℝ) ∂prob =
            ∫⁻ ω, ψ_in (spgHistory θ₁ Z k ω, Z k ω) ∂prob := by
        rw [← lintegral_indicator hSin_meas]
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : ω ∈ S_in
        · have hωB : spgHistory θ₁ Z k ω ∈ B_in := by simpa [hSin_eq] using hω
          rw [Set.indicator_of_mem hω]; dsimp only [ψ_in]; rw [ite_eq_left hωB]
          rw [hid_inner, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        · have hωB : spgHistory θ₁ Z k ω ∉ B_in := by simpa [hSin_eq] using hω
          rw [Set.indicator_of_notMem hω]; dsimp only [ψ_in]; rw [ite_eq_right hωB]
      rw [hLHS_eq, hZM.lintegral_history_cond k hψ_meas]
      have hRHS_eq : ENNReal.ofReal (Real.exp (φ k)) *
          ∫⁻ ω in A_ev k, ENNReal.ofReal (Real.exp ⟪ζ k, ΔSeq k ω⟫_ℝ) ∂prob =
          ∫⁻ ω, (A_ev k).indicator (fun ω ↦ ENNReal.ofReal (Real.exp (φ k)) *
            ENNReal.ofReal (Real.exp ⟪ζ k, ΔSeq k ω⟫_ℝ)) ω ∂prob := by
        have hm : Measurable ((A_ev k).indicator
            fun ω ↦ ENNReal.ofReal (Real.exp ⟪ζ k, ΔSeq k ω⟫_ℝ)) :=
          (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            ((continuous_const.inner continuous_id).measurable.comp
              hΔk_meas))).indicator hAk_meas
        rw [← lintegral_indicator hAk_meas, ← lintegral_const_mul _ hm]
        congr 1; ext ω; simp only [Set.indicator]; split_ifs <;> simp
      rw [hRHS_eq]
      refine lintegral_mono fun ω ↦ ?_
      by_cases hω : ω ∈ S_in
      · have hωA : ω ∈ A_ev k := hω.1
        have hωB : spgHistory θ₁ Z k ω ∈ B_in := by simpa [hSin_eq] using hω
        have hm_exp : Measurable (fun z : EuclideanSpace ℝ (S × A) ↦
            ENNReal.ofReal (Real.exp ⟪ηSeq k • ζ (k + 1), z⟫_ℝ)) :=
          ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (continuous_const.inner continuous_id).measurable)
        have hpull : ∫⁻ z, ψ_in (spgHistory θ₁ Z k ω, z) ∂(κ (θSeq k ω)) =
            ENNReal.ofReal (Real.exp (rem_fn (spgHistory θ₁ Z k ω))) *
              ENNReal.ofReal (Real.exp (condLMGF κ (ηSeq k • ζ (k + 1)) (θSeq k ω))) := by
          rw [show (fun z ↦ ψ_in (spgHistory θ₁ Z k ω, z)) = fun z ↦
              ENNReal.ofReal (Real.exp (rem_fn (spgHistory θ₁ Z k ω))) *
                ENNReal.ofReal (Real.exp ⟪ηSeq k • ζ (k + 1), z⟫_ℝ) from funext fun z ↦ by
              dsimp only [ψ_in]; rw [ite_eq_left hωB],
            lintegral_const_mul _ hm_exp,
            ← ofReal_integral_eq_lintegral_ofReal (hSG.integrable_exp_inner _ _)
              (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
            ← Real.exp_log (integral_exp_pos (hSG.integrable_exp_inner _ _)), ← condLMGF_def]
        have hrem_bd : rem_fn (spgHistory θ₁ Z k ω) ≤
            ⟪ζ k, ΔSeq k ω⟫_ℝ + C_step * ‖rowCenterLogits lam‖ * M_tay * δ_lam ^ 2 := by
          dsimp only [rem_fn, θSeq]; rw [← hfn_eq ω]
          have hnorm_res : ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq k ω) -
              softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (θSeq k ω - θ₀)‖ ≤ M_tay * δ_lam ^ 2 := by
            by_cases h1 : ‖rowCenterLogits lam‖ ≤ 1
            · have hC_outer_nn : 0 ≤ C_outer := by
                have : 0 < t₀ + 1 := by linarith
                dsimp only [C_outer, C_idx]; positivity
              have hle : ‖ΔSeq k ω‖ ≤ C_outer := hω.2.trans (by
                change C_outer * ‖rowCenterLogits lam‖ ≤ C_outer
                exact mul_le_of_le_one_right hC_outer_nn h1)
              have h_t := (taylorModulusAtRadius_le P c hγ₀ hγ₁ hτ ρ C_outer (θSeq k ω) hle).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hω.2 2)
                  (taylorModulusAtRadius_nonneg P c hγ₀ hγ₁ hτ ρ C_outer))
              simpa [M_tay, h1] using h_t
            · have h_t := (taylorModulusAtRadius_le P c hγ₀ hγ₁ hτ ρ δ_lam (θSeq k ω) hω.2).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hω.2 2)
                  (taylorModulusAtRadius_nonneg P c hγ₀ hγ₁ hτ ρ δ_lam))
              simpa [M_tay, h1] using h_t
          have hinner_bd : -⟪ηSeq k • ζ (k + 1), softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq k ω) -
                softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (θSeq k ω - θ₀)⟫_ℝ ≤
              C_step * ‖rowCenterLogits lam‖ * M_tay * δ_lam ^ 2 := by
            calc -⟪ηSeq k • ζ (k + 1), _⟫_ℝ
                ≤ |⟪ηSeq k • ζ (k + 1), _⟫_ℝ| := neg_le_abs _
              _ ≤ ‖ηSeq k • ζ (k + 1)‖ * ‖_‖ := abs_real_inner_le_norm _ _
              _ ≤ (C_step * ‖rowCenterLogits lam‖) * (M_tay * δ_lam ^ 2) :=
                  mul_le_mul hη_ζ_bd hnorm_res (norm_nonneg _) (by positivity)
              _ = _ := by ring
          have hsm : ηSeq k * ⟪ζ (k + 1), softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq k ω) -
                softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (θSeq k ω - θ₀)⟫_ℝ =
              ⟪ηSeq k • ζ (k + 1), softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq k ω) -
                softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (θSeq k ω - θ₀)⟫_ℝ := by
            rw [inner_smul_left, conj_trivial]
          change ⟪ζ k, ΔSeq k ω⟫_ℝ - _ ≤ _
          rw [hsm]; linarith
        have hcond_bd : condLMGF κ (ηSeq k • ζ (k + 1)) (θSeq k ω) ≤
            condLMGF κ (ηSeq k • ζ (k + 1)) θ₀ +
              L_Λ * (C_step * ‖rowCenterLogits lam‖) ^ 2 * δ_lam := by
          rcases hκ_shift with rfl | hinv
          · have h0 := hCLMGF.abs_sub_le (ηSeq k • ζ (k + 1)) (θSeq k ω) θ₀
            simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at h0
            rw [h0, zero_mul, zero_mul, add_zero]
          · rw [← hinv (ηSeq k • ζ (k + 1)) (θSeq k ω)]
            have hlip := (abs_le.mp (hCLMGF.abs_sub_le (ηSeq k • ζ (k + 1))
              (rowCenterLogits (θSeq k ω)) θ₀)).2
            have h1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hη_ζ_bd 2) hω.2 (norm_nonneg _)
              (by positivity)
            nlinarith [mul_le_mul_of_nonneg_left h1 hCLMGF.nonneg]
        rw [Set.indicator_of_mem hωA, hpull, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hr_eq : r_lam = L_Λ * (C_step * ‖rowCenterLogits lam‖) ^ 2 * δ_lam +
            C_step * ‖rowCenterLogits lam‖ * M_tay * δ_lam ^ 2 := rfl
        dsimp only [φ]; linarith [hr_eq]
      · have hωB : spgHistory θ₁ Z k ω ∉ B_in := by simpa [hSin_eq] using hω
        rw [show (fun z ↦ ψ_in (spgHistory θ₁ Z k ω, z)) = fun _ ↦ 0 from
          funext fun _ ↦ by dsimp only [ψ_in]; rw [ite_eq_right hωB], lintegral_zero]
        exact bot_le
    have hZ_cond_out :
        ∫⁻ ω in S_out, ENNReal.ofReal (Real.exp ⟪ζ (k + 1), ΔSeq (k + 1) ω⟫_ℝ) ∂prob ≤
          ENNReal.ofReal c_outer := by
      obtain ⟨B_k, hBk_meas, hBk_eq⟩ := exists_measurable_plPrefixEvent_eq_spgHistory P c hγ₀ hγ₁ hτ
        ρ ηSeq θ₁ Z μ k
      obtain ⟨fn_k, hfn_meas, hfn_eq⟩ := exists_measurable_spgIterate_eq_spgHistory P c τ hγ₀ hγ₁
        ρ ηSeq θ₁ Z k
      let Hk := EuclideanSpace ℝ (S × A) × (Fin k → EuclideanSpace ℝ (S × A))
      let B_out : Set Hk := B_k ∩ {h | δ_lam < ‖rowCenterLogits (fn_k h) - θ₀‖}
      have hBout_meas : MeasurableSet B_out := hBk_meas.inter
        (measurableSet_lt measurable_const (continuous_norm.measurable.comp
          ((rowCenterLogits.continuous.measurable.comp hfn_meas).sub measurable_const)))
      have hSout_eq : S_out = (spgHistory θ₁ Z k) ⁻¹' B_out := by
        ext ω; dsimp only [S_out, B_out, A_ev, ΔSeq, θSeq]
        rw [Set.mem_preimage, Set.mem_inter_iff, hBk_eq, Set.mem_inter_iff]
        exact and_congr_right fun _ ↦ by
          change δ_lam < ‖rowCenterLogits (θSeq k ω) - θ₀‖ ↔
            δ_lam < ‖rowCenterLogits (fn_k (spgHistory θ₁ Z k ω)) - θ₀‖
          dsimp only [θSeq]; rw [hfn_eq]
      let rem_out : Hk → ℝ := fun h ↦
        ⟪ζ (k + 1), rowCenterLogits (fn_k h) - θ₀ -
          ηSeq k • softmaxRegGrad P c τ hγ₀ hγ₁ ρ (fn_k h)⟫_ℝ
      have hrem_meas : Measurable rem_out :=
        (continuous_const.inner continuous_id).measurable.comp
          (((rowCenterLogits.continuous.measurable.comp hfn_meas).sub measurable_const).sub
            ((hLip.continuous.measurable.comp hfn_meas).const_smul (ηSeq k)))
      let ψ_out : Hk × EuclideanSpace ℝ (S × A) → ℝ≥0∞ := fun p ↦
        if p.1 ∈ B_out then
          ENNReal.ofReal (Real.exp (rem_out p.1)) *
            ENNReal.ofReal (Real.exp ⟪ηSeq k • ζ (k + 1), p.2⟫_ℝ)
        else 0
      have hψ_meas : Measurable ψ_out := Measurable.ite (hBout_meas.preimage measurable_fst)
        ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (hrem_meas.comp measurable_fst))).mul
          (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            ((continuous_const.inner continuous_id).measurable.comp measurable_snd))))
        measurable_const
      have hLHS_eq :
          ∫⁻ ω in S_out, ENNReal.ofReal (Real.exp ⟪ζ (k + 1), ΔSeq (k + 1) ω⟫_ℝ) ∂prob =
            ∫⁻ ω, ψ_out (spgHistory θ₁ Z k ω, Z k ω) ∂prob := by
        rw [← lintegral_indicator hSout_meas]
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : ω ∈ S_out
        · have hωB : spgHistory θ₁ Z k ω ∈ B_out := by simpa [hSout_eq] using hω
          rw [Set.indicator_of_mem hω]; dsimp only [ψ_out]; rw [ite_eq_left hωB]
          have hns : ⟪ζ (k + 1), ηSeq k • rowCenterLogits (Z k ω)⟫_ℝ =
              ⟪ηSeq k • ζ (k + 1), Z k ω⟫_ℝ := by
            rw [inner_smul_right, ← hnoise_eq, inner_smul_left, conj_trivial]
          have heq : ⟪ζ (k + 1), ΔSeq (k + 1) ω⟫_ℝ =
              rem_out (spgHistory θ₁ Z k ω) + ⟪ηSeq k • ζ (k + 1), Z k ω⟫_ℝ := by
            rw [hΔ_succ, inner_add_right, hns]
            dsimp only [rem_out, ΔSeq, θSeq]
            rw [← hfn_eq ω]
          rw [heq, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        · have hωB : spgHistory θ₁ Z k ω ∉ B_out := by simpa [hSout_eq] using hω
          rw [Set.indicator_of_notMem hω]; dsimp only [ψ_out]; rw [ite_eq_right hωB]
      rw [hLHS_eq, hZM.lintegral_history_cond k hψ_meas]
      let E_tail : Set Ω := A_ev k ∩ {ω | δ_lam ≤ ‖ΔSeq k ω‖}
      have hSub_tail : S_out ⊆ E_tail :=
        Set.inter_subset_inter_right _ fun _ h ↦ le_of_lt (Set.mem_ofPred.mp h)
      have hstep1 : ∫⁻ ω, ∫⁻ z, ψ_out (spgHistory θ₁ Z k ω, z) ∂(κ (θSeq k ω)) ∂prob ≤
          ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * σ ^ 2 * (C_step * ‖rowCenterLogits lam‖) ^ 2)) *
            ∫⁻ ω in E_tail, ENNReal.ofReal (Real.exp (2 * ‖ζ (k + 1)‖ * ‖ΔSeq k ω‖)) ∂prob := by
        have hm_r : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (2 * ‖ζ (k + 1)‖ * ‖ΔSeq k ω‖))) :=
          ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul (continuous_norm.measurable.comp hΔk_meas)))
        have hEt_meas : MeasurableSet E_tail := hAk_meas.inter
          (measurableSet_le measurable_const (continuous_norm.measurable.comp hΔk_meas))
        rw [← lintegral_indicator hEt_meas, ← lintegral_const_mul _ (hm_r.indicator hEt_meas)]
        refine lintegral_mono fun ω ↦ ?_
        by_cases hω : ω ∈ S_out
        · have hωB : spgHistory θ₁ Z k ω ∈ B_out := by simpa [hSout_eq] using hω
          have hm_exp : Measurable (fun z : EuclideanSpace ℝ (S × A) ↦
              ENNReal.ofReal (Real.exp ⟪ηSeq k • ζ (k + 1), z⟫_ℝ)) :=
            ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (continuous_const.inner continuous_id).measurable)
          have hpull : ∫⁻ z, ψ_out (spgHistory θ₁ Z k ω, z) ∂(κ (θSeq k ω)) =
              ENNReal.ofReal (Real.exp (rem_out (spgHistory θ₁ Z k ω))) *
                ENNReal.ofReal (Real.exp (condLMGF κ (ηSeq k • ζ (k + 1)) (θSeq k ω))) := by
            rw [show (fun z ↦ ψ_out (spgHistory θ₁ Z k ω, z)) = fun z ↦
                ENNReal.ofReal (Real.exp (rem_out (spgHistory θ₁ Z k ω))) *
                  ENNReal.ofReal (Real.exp ⟪ηSeq k • ζ (k + 1), z⟫_ℝ) from funext fun z ↦ by
                dsimp only [ψ_out]; rw [ite_eq_left hωB],
              lintegral_const_mul _ hm_exp,
              ← ofReal_integral_eq_lintegral_ofReal (hSG.integrable_exp_inner _ _)
                (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
              ← Real.exp_log (integral_exp_pos (hSG.integrable_exp_inner _ _)), ← condLMGF_def]
          have hrem_bd : rem_out (spgHistory θ₁ Z k ω) ≤ 2 * ‖ζ (k + 1)‖ * ‖ΔSeq k ω‖ := by
            dsimp only [rem_out]; rw [← hfn_eq ω]
            have hg_bd : ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq k ω)‖ ≤ L₁ * ‖ΔSeq k ω‖ := by
              have h1 := hLip.dist_le_mul (rowCenterLogits (θSeq k ω)) θ₀
              rw [dist_eq_norm, dist_eq_norm, softmaxRegGrad_rowCenterLogits,
                softmaxRegGrad_softmaxOptLogits, sub_zero] at h1
              exact h1
            have hnorm_sub :
                ‖ΔSeq k ω - ηSeq k • softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq k ω)‖ ≤
                  2 * ‖ΔSeq k ω‖ := by
              calc ‖ΔSeq k ω - ηSeq k • softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq k ω)‖
                  ≤ ‖ΔSeq k ω‖ + ‖ηSeq k • softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq k ω)‖ :=
                    norm_sub_le _ _
                _ = ‖ΔSeq k ω‖ + ηSeq k * ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq k ω)‖ := by
                    rw [norm_smul, Real.norm_of_nonneg hk_pos.le]
                _ ≤ ‖ΔSeq k ω‖ + L₁⁻¹ * (L₁ * ‖ΔSeq k ω‖) :=
                    add_le_add le_rfl (mul_le_mul hk_le_inv hg_bd (norm_nonneg _)
                      (inv_nonneg.mpr hL₁.le))
                _ = 2 * ‖ΔSeq k ω‖ := by rw [← mul_assoc, inv_mul_cancel₀ hL₁.ne', one_mul]; ring
            calc ⟪ζ (k + 1), ΔSeq k ω - ηSeq k • softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq k ω)⟫_ℝ
                ≤ |⟪ζ (k + 1), _⟫_ℝ| := le_abs_self _
              _ ≤ ‖ζ (k + 1)‖ * ‖ΔSeq k ω - ηSeq k • softmaxRegGrad P c τ hγ₀ hγ₁ ρ (θSeq k ω)‖ :=
                  abs_real_inner_le_norm _ _
              _ ≤ ‖ζ (k + 1)‖ * (2 * ‖ΔSeq k ω‖) :=
                  mul_le_mul_of_nonneg_left hnorm_sub (norm_nonneg _)
              _ = 2 * ‖ζ (k + 1)‖ * ‖ΔSeq k ω‖ := by ring
          have hcond_bd : condLMGF κ (ηSeq k • ζ (k + 1)) (θSeq k ω) ≤
              (1 / 2 : ℝ) * σ ^ 2 * (C_step * ‖rowCenterLogits lam‖) ^ 2 :=
            (hSG.condLMGF_le _ _).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hη_ζ_bd 2) (by positivity))
          rw [Set.indicator_of_mem (hSub_tail hω)]
          change _ ≤ ENNReal.ofReal
              (Real.exp ((1 / 2 : ℝ) * σ ^ 2 * (C_step * ‖rowCenterLogits lam‖) ^ 2)) *
            ENNReal.ofReal (Real.exp (2 * ‖ζ (k + 1)‖ * ‖ΔSeq k ω‖))
          rw [hpull, mul_comm (ENNReal.ofReal (Real.exp (rem_out _)))]
          exact mul_le_mul (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hcond_bd))
            (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hrem_bd)) bot_le bot_le
        · have hωB : spgHistory θ₁ Z k ω ∉ B_out := by simpa [hSout_eq] using hω
          rw [show (fun z ↦ ψ_out (spgHistory θ₁ Z k ω, z)) = fun _ ↦ 0 from
            funext fun _ ↦ by dsimp only [ψ_out]; rw [ite_eq_right hωB], lintegral_zero]
          exact bot_le
      have htail_bd := outer_tail_set_bound_aux P c hγ₀ hγ₁ hτ ρ hWarm hZM hSG hL₁ hLip hη ht₀_pl
        hK_B₀ hK_init hK_unif hc_QG_pos
        (fun θ hθ ↦ plQuadGrowthConst_le P c hγ₀ hγ₁ hτ ρ hWarm.pos_rho hμ_pos θ hθ)
        k (by positivity : 0 ≤ 2 * ‖ζ (k + 1)‖) hδ_nn
        (fun hβ_pos ↦ by
          have hk0 : 0 < (k : ℝ) + 1 + t₀ := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hkn1 : ((k : ℝ) + 1 + t₀ + 2) / ((k : ℝ) + 1 + t₀) ≤ 1 + 2 / (t₀ + 1) := by
            have heq : ((k : ℝ) + 1 + t₀ + 2) / ((k : ℝ) + 1 + t₀) =
                1 + 2 / ((k : ℝ) + 1 + t₀) := by field_simp [hk0.ne']
            rw [heq]
            exact add_le_add le_rfl (div_le_div_of_nonneg_left zero_le_two
              (by linarith : 0 < t₀ + 1) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
          have hζ_le : ‖ζ (k + 1)‖ ≤ C_idx * ((k : ℝ) + 1 + t₀) * ‖rowCenterLogits lam‖ := by
            have h1 := norm_hessStepDualVec_unif_of_one_le P c hγ₀ hγ₁ hτ ρ hLip hL₁
              hη ht₀_gt hη₀ hη_eig ht (Nat.succ_pos k) lam
            have hcast : ((k + 1 : ℕ) : ℝ) + 1 + t₀ + 1 = (k : ℝ) + 1 + t₀ + 2 := by
              push_cast; ring
            rw [hcast] at h1
            have hidx : 2 * ((k : ℝ) + 1 + t₀ + 2) ≤ C_idx * ((k : ℝ) + 1 + t₀) :=
              (mul_le_mul_of_nonneg_left ((div_le_iff₀ hk0).mp hkn1) zero_le_two).trans_eq
                (by dsimp only [C_idx]; ring)
            calc ‖ζ (k + 1)‖ ≤ 2 * ((k : ℝ) + 1 + t₀ + 2) * ‖rowCenterLogits lam‖ := h1
              _ ≤ C_idx * ((k : ℝ) + 1 + t₀) * ‖rowCenterLogits lam‖ :=
                  mul_le_mul_of_nonneg_right hidx (norm_nonneg _)
          have hnum : 2 * (2 * ‖ζ (k + 1)‖) ≤
              4 * C_idx * ((k : ℝ) + 1 + t₀) * ‖rowCenterLogits lam‖ := by linarith
          have hden_pos : 0 < ((k : ℝ) + 1 + t₀) * c_QG / K := by positivity
          calc 2 * (2 * ‖ζ (k + 1)‖) / (((k : ℝ) + 1 + t₀) * c_QG / K)
              ≤ (4 * C_idx * ((k : ℝ) + 1 + t₀) * ‖rowCenterLogits lam‖) /
                  (((k : ℝ) + 1 + t₀) * c_QG / K) :=
                div_le_div_of_nonneg_right hnum hden_pos.le
            _ = δ_lam := by
                dsimp only [δ_lam, outerTruncationRadius, C_idx, K, c_QG]
                field_simp [hk0.ne', hc_QG_pos.ne', hK_pos.ne'])
      calc ∫⁻ ω, ∫⁻ z, ψ_out (spgHistory θ₁ Z k ω, z) ∂(κ (θSeq k ω)) ∂prob
          ≤ ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * σ ^ 2 * (C_step * ‖rowCenterLogits lam‖) ^ 2)) *
              ENNReal.ofReal (2 * Real.exp 1) :=
            hstep1.trans (mul_le_mul_of_nonneg_left htail_bd bot_le)
        _ = ENNReal.ofReal c_outer := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    exact hsplit_set.trans (add_le_add hZ_cond_in hZ_cond_out)
  have hunroll : ∀ m : ℕ, m ≤ t →
      ∫⁻ ω in A_ev m, ENNReal.ofReal (Real.exp ⟪ζ m, ΔSeq m ω⟫_ℝ) ∂prob ≤
        ENNReal.ofReal (Real.exp (∑ j ∈ Finset.range m, φ j) * M₀_max +
          c_outer * ∑ j ∈ Finset.range m, Real.exp (∑ i ∈ Finset.Ico (j + 1) m, φ i)) := by
    intro m; induction m with
    | zero =>
      intro _
      rw [Finset.range_zero, Finset.sum_empty, Real.exp_zero, one_mul, Finset.sum_empty, mul_zero,
        add_zero]
      have h0_bd : ‖ζ 0‖ ≤ 4 * (t₀ + 2) * ‖rowCenterLogits lam‖ :=
        (norm_hessStepDualVec_unif_le P c hγ₀ hγ₁ hτ ρ hLip hL₁ hη ht₀_gt
          hη₀ hη_eig ht 0 lam).trans_eq (by rw [Nat.cast_zero]; ring)
      have hbase_pt : ∀ ω : Ω, Real.exp ⟪ζ 0, ΔSeq 0 ω⟫_ℝ ≤ M₀_max := fun ω ↦ by
        refine Real.exp_le_exp.mpr ((real_inner_le_norm _ _).trans ?_)
        have hΔ0 : ‖ΔSeq 0 ω‖ ≤ Δ := by
          dsimp only [ΔSeq, θSeq]; rw [spgIterate_zero]
          exact hWarm.norm_rowCenterLogits_sub_le hτ ω
        have hcoef_nn : 0 ≤ 4 * (t₀ + 2) * ‖rowCenterLogits lam‖ := by
          have : 0 < t₀ + 2 := by linarith
          positivity
        exact mul_le_mul h0_bd hΔ0 (norm_nonneg _) hcoef_nn
      calc ∫⁻ ω in A_ev 0, ENNReal.ofReal (Real.exp ⟪ζ 0, ΔSeq 0 ω⟫_ℝ) ∂prob
          ≤ ∫⁻ _ω in A_ev 0, ENNReal.ofReal M₀_max ∂prob :=
            lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hbase_pt ω)
        _ = ENNReal.ofReal M₀_max * prob (A_ev 0) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal M₀_max * 1 := mul_le_mul_of_nonneg_left prob_le_one bot_le
        _ = ENNReal.ofReal M₀_max := mul_one _
    | succ m ih =>
      intro hm
      have hih := ih (Nat.le_of_lt hm)
      have hstep := hstep_rec m hm
      have hS1 : ENNReal.ofReal (Real.exp (φ m)) *
            ENNReal.ofReal (Real.exp (∑ j ∈ Finset.range m, φ j) * M₀_max +
              c_outer * ∑ j ∈ Finset.range m, Real.exp (∑ i ∈ Finset.Ico (j + 1) m, φ i)) +
            ENNReal.ofReal c_outer =
          ENNReal.ofReal (Real.exp (∑ j ∈ Finset.range (m + 1), φ j) * M₀_max +
            c_outer * ∑ j ∈ Finset.range (m + 1),
              Real.exp (∑ i ∈ Finset.Ico (j + 1) (m + 1), φ i)) := by
        have hnn1 : 0 ≤ Real.exp (∑ j ∈ Finset.range m, φ j) * M₀_max +
            c_outer * ∑ j ∈ Finset.range m, Real.exp (∑ i ∈ Finset.Ico (j + 1) m, φ i) := by
          have : 0 ≤ c_outer := by dsimp only [c_outer]; positivity
          exact add_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            (mul_nonneg this (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity)
          (by dsimp only [c_outer]; positivity)]
        congr 1
        have hsum_ico :
            ∑ j ∈ Finset.range (m + 1), Real.exp (∑ i ∈ Finset.Ico (j + 1) (m + 1), φ i) =
            Real.exp (φ m) *
              ∑ j ∈ Finset.range m, Real.exp (∑ i ∈ Finset.Ico (j + 1) m, φ i) + 1 := by
          rw [Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, Real.exp_zero,
            Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [← Real.exp_add, add_comm (φ m), Finset.sum_Ico_succ_top (Finset.mem_range.mp hj)]
        rw [Finset.sum_range_succ (n := m), Real.exp_add (∑ j ∈ Finset.range m, φ j) (φ m),
          hsum_ico]
        ring
      exact (hstep.trans (add_le_add (mul_le_mul_of_nonneg_left hih bot_le) le_rfl)).trans_eq hS1
  have hfin := hunroll t le_rfl
  have hζ_t : ζ t = (t : ℝ) • rowCenterLogits lam :=
    hessStepDualVec_self P c hγ₀ hγ₁ hτ ρ η t₀ t lam
  have hinner_t : ∀ ω : Ω, ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ = ⟪ζ t, ΔSeq t ω⟫_ℝ := fun ω ↦ by
    rw [hζ_t, inner_smul_left, inner_smul_left, conj_trivial, inner_rowCenterLogits_left]
    have hrc : rowCenterLogits (ΔSeq t ω) = ΔSeq t ω := by
      dsimp only [ΔSeq]; rw [map_sub, rowCenterLogits_idem, rowCenterLogits_softmaxOptLogits]
    rw [hrc]
  have hlint_eq :
      ∫⁻ ω in A_ev t, ENNReal.ofReal (Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ) ∂prob =
      ∫⁻ ω in A_ev t, ENNReal.ofReal (Real.exp ⟪ζ t, ΔSeq t ω⟫_ℝ) ∂prob :=
    lintegral_congr fun ω ↦ by rw [hinner_t ω]
  refine (le_of_eq hlint_eq).trans (hfin.trans (ENNReal.ofReal_le_ofReal ?_))
  have hsum_le : ∑ j ∈ Finset.range t, Real.exp (∑ i ∈ Finset.Ico (j + 1) t, φ i) ≤
      (t : ℝ) * Real.exp (∑ i ∈ Finset.range t, φ i) := by
    calc ∑ j ∈ Finset.range t, Real.exp (∑ i ∈ Finset.Ico (j + 1) t, φ i)
        ≤ ∑ _j ∈ Finset.range t, Real.exp (∑ i ∈ Finset.range t, φ i) :=
          Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr
            (Finset.sum_le_sum_of_subset_of_nonneg
              (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) fun i _ _ ↦ hφ_nn i)
      _ = (t : ℝ) * Real.exp (∑ i ∈ Finset.range t, φ i) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_φ : ∑ j ∈ Finset.range t, φ j = (t : ℝ) * r_lam +
      ∑ j ∈ Finset.range t, condLMGF κ (ηSeq j • ζ (j + 1)) θ₀ := by
    dsimp only [φ]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hc_outer_nn : 0 ≤ c_outer := by dsimp only [c_outer]; positivity
  calc Real.exp (∑ j ∈ Finset.range t, φ j) * M₀_max +
        c_outer * ∑ j ∈ Finset.range t, Real.exp (∑ i ∈ Finset.Ico (j + 1) t, φ i)
      ≤ Real.exp (∑ j ∈ Finset.range t, φ j) * M₀_max +
          c_outer * ((t : ℝ) * Real.exp (∑ i ∈ Finset.range t, φ i)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le hc_outer_nn)
    _ = (M₀_max + (t : ℝ) * c_outer) * Real.exp (∑ j ∈ Finset.range t, φ j) := by ring
    _ = (M₀_max + (t : ℝ) * c_outer) * Real.exp ((t : ℝ) * r_lam +
          ∑ j ∈ Finset.range t, condLMGF κ (ηSeq j • ζ (j + 1)) θ₀) := by rw [hsum_φ]

end FiniteHorizonLMGFBounds

end Papers.arxiv_2311_07411

end
end
