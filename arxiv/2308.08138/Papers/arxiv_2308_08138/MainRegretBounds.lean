module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Yongxin Chen, "Data-Driven
   Adversarial Online Control for Unknown Linear Systems", arXiv:2308.08138 (v1),
   https://arxiv.org/abs/2308.08138. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08138.CleanTrajectoryRegret

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Explore-Then-Commit High-Probability $\tilde{\mathcal{O}}(T^{2/3})$ Regret (Theorem 3)

This module formalizes Theorem 3 of Liu and Chen (`arXiv:2308.08138v1`, `paper.tex:422-427`,
`\label{thm: final result}`): `etcADACPolicy_regret_bound_of_estError` and
`etcADACPolicy_regret_high_prob`, combining Stage 1 exploration, clean-trajectory estimation
concentration (Lemma 4), and Stage 2 regret decomposition (Lemmas 7 and 8, together with the
shift bounds in `CleanTrajectoryRegret`) to establish
$\mathrm{rgt}_T(\mathcal{A}, \Pi^{\mathrm{ADAC}}) \le C_{\mathrm{reg}}(1 + \delta) T^{2/3}$
with probability at least $1 - 4\exp(-\delta^2)$.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2308_08138

open Filter Matrix MeasureTheory Optimization ProbabilityTheory Real
open scoped ENNReal NNReal Matrix.Norms.L2Operator InnerProductSpace ProbabilityTheory

/-! ### Explore-Then-Commit Regret Bounds (Theorem 3) -/

section ETCRegretBounds

/-- Single-step Stage 1 regret constant bounding $c_t(u_t, x_t) - c_t(u^*_t, x^*_t)$ during
Rademacher exploration. -/
noncomputable def etcStage1StepConstant (G D ρ ε normB : ℝ) (L m : ℕ) : ℝ :=
  G * ((Real.sqrt m + (L : ℝ) * D * ε / (1 - ρ)) +
    ((normB * Real.sqrt m + ε) / (1 - ρ) + stage2StateBoundC5 ρ ε normB D L))

/-- Horizon-independent transient regret constant absorbing the Stage 1 $\to$ Stage 2 initial
state $A^s x_{T_s}$ and the $L$-step disturbance-window warmup between $w$ and $w(T_s + \cdot)$. -/
noncomputable def etcTransientConstant (G D ρ ε normB : ℝ) (L m : ℕ) : ℝ :=
  G * ((normB * Real.sqrt m + ε) / (1 - ρ) ^ 2 +
    ((L : ℝ) ^ 2 * D * ε / (1 - ρ) + (L : ℝ) * D * ε / (1 - ρ) ^ 2) +
    (normB / (1 - ρ)) * ((L : ℝ) ^ 2 * D * ε / (1 - ρ) + (L : ℝ) * D * ε / (1 - ρ) ^ 2) +
    stage2StateBoundC5 ρ ε normB D L / (1 - ρ))

/-- Uniform Stage 2 $R_1$ constant $C_6^{\mathrm{unif}}$ valid for all $\delta_d \le 1/2$,
$C_H \delta_d \le (1 - \rho^{L-1}) / 4$, and $2 N I_0 \le T$. -/
noncomputable def etcUniformR1Constant (G D ρ ε normB σ_min_inv : ℝ) (L m n N : ℕ) : ℝ :=
  let h : ℝ := (N : ℝ) + (N : ℝ) * normB / (1 - ρ)
  let C₄ : ℝ := stage2ErrorConstantC4 ρ ε normB D h σ_min_inv L
  let Bw : ℝ := ε / (1 - ρ) + C₄ / 2
  let BH1 : ℝ := normB / (1 - ρ) + 1 / 4
  let BH0 : ℝ := 1 / 4
  let r : ℝ := (3 + ρ ^ (L - 1)) / 4
  let Gogd : ℝ := stage2OGDGradBound G Bw BH1 BH0 r L
  stage2RegretR1Constant G D Bw BH1 Gogd r (Real.sqrt 2) L m n

/-- Uniform Stage 2 estimation-error slope $C_{\mathrm{est}}$ combining the $\hat{H}_0$ simulator
term from Lemma 7 and $C_7$ from Lemma 8 for all $\delta_d \le 1/2$ and
$C_H \delta_d \le (1 - \rho^{L-1}) / 4$. -/
noncomputable def etcUniformEstSlopeConstant (G D ρ ε normB σ_min_inv : ℝ) (L N : ℕ) : ℝ :=
  let h : ℝ := (N : ℝ) + (N : ℝ) * normB / (1 - ρ)
  let C₄ : ℝ := stage2ErrorConstantC4 ρ ε normB D h σ_min_inv L
  let C_H : ℝ := hankelPredictorConstant h σ_min_inv
  let Bw : ℝ := ε / (1 - ρ) + C₄ / 2
  let H1norm : ℝ := normB / (1 - ρ)
  let BH1 : ℝ := H1norm + C_H / 2
  let r : ℝ := (3 + ρ ^ (L - 1)) / 4
  2 * G * C_H * (L : ℝ) * D * Bw / (1 - r) +
    stage2RegretR2Constant G D Bw H1norm BH1 C₄ C_H r L

/-- Minimum exploration sample steps $T_s = N I_0$ ensuring that the high-probability clean
trajectory estimation bound `estErrorBound` satisfies all small-perturbation stability and
concentration thresholds (`paper.tex:496-498`, Eq. `(16)`). -/
noncomputable def etcMinExplorationSteps (C₁ C₂ ρ ε normB D σ_min_inv normHux δ : ℝ)
    (L m n N : ℕ) : ℝ :=
  let h : ℝ := (N : ℝ) + (N : ℝ) * normB / (1 - ρ)
  let C_H : ℝ := hankelPredictorConstant h σ_min_inv
  let C₃ : ℝ := stage2ErrorConstantC3 ρ normB D h σ_min_inv L
  let Cx0 : ℝ :=
    (C₁ * ε * Real.sqrt N * (Real.sqrt (m * N) + Real.sqrt (n * N) + 1) +
      C₂ * normB * (N : ℝ) * (Real.sqrt (m * N) + 1)) / (1 - ρ)
  let B_est : ℝ := Cx0 * Real.sqrt N * (1 + δ)
  max ((2 * B_est) ^ 2)
    (max ((4 * (2 * normHux + 1) * σ_min_inv * B_est) ^ 2)
      (max ((B_est / C₃) ^ 2)
        ((4 * C_H * B_est / (1 - ρ ^ (L - 1))) ^ 2)))

/-- Overall high-probability $\tilde{\mathcal{O}}(T^{2/3})$ regret constant $C_{\mathrm{reg}}$
for Algorithm 4 (`etcADACPolicy`, Theorem 3, `paper.tex:424-425`) under the Explore-Then-Commit
schedule $T^{2/3} \le N I_0 \le 2 T^{2/3}$. -/
noncomputable def etcADACRegretConstant (C₁ C₂ G D ρ ε normB σ_min_inv : ℝ)
    (L m n N : ℕ) : ℝ :=
  let Cx0 : ℝ :=
    (C₁ * ε * Real.sqrt N * (Real.sqrt (m * N) + Real.sqrt (n * N) + 1) +
      C₂ * normB * (N : ℝ) * (Real.sqrt (m * N) + 1)) / (1 - ρ)
  etcTransientConstant G D ρ ε normB L m +
    etcStage1StepConstant G D ρ ε normB L m * 2 +
    etcUniformR1Constant G D ρ ε normB σ_min_inv L m n N +
    etcUniformEstSlopeConstant G D ρ ε normB σ_min_inv L N * Cx0 * Real.sqrt N

private lemma etcStage1_and_transient_bound {n m I₀ L N T : ℕ}
    {lti : LTIMatrices n m} {c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {w : ℕ → Fin n → ℝ} {ρ ε D G : ℝ}
    (hab : IsControllableStable lti ρ) (hw : IsBoundedDisturbance w ε)
    (hc : IsAdversarialConvexCost c G)
    (hL : 0 < L) (hNpos : 0 < N) (hHalfT : 2 * (N * I₀) ≤ T)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)}
    (hM : IsConvexControllerSet L Mset D)
    {uRollouts : Fin I₀ → ℕ → Fin m → ℝ} {xRollouts : Fin I₀ → ℕ → Fin n → ℝ}
    (huRad : ∀ (k : Fin I₀) (t : Fin N) (j : Fin m), uRollouts k t.1 j ∈ ({-1, 1} : Set ℝ))
    (uData : ℕ → Fin m → ℝ)
    {MStar : Fin L → Matrix (Fin m) (Fin n) ℝ} (hMStar : MStar ∈ Mset) :
    let T_s : ℕ := N * I₀
    let T₂ : ℕ := T - T_s
    let uAlg := etcADACPolicy lti c w T I₀ L N hL hNpos hM G uRollouts xRollouts uData
    let xHatData := estimatedCleanTrajectory N I₀ xRollouts uRollouts uData
    let cShift : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ := fun s ↦ c (T_s + s)
    let wShift : ℕ → Fin n → ℝ := fun s ↦ w (T_s + s)
    let uStage2 := cleanTrajADACPolicy lti cShift wShift T L N hL hM G uData xHatData
    let xStage2 := noisyTrajectory lti 0 uStage2 wShift
    let uStar := adacPolicyControl MStar (accDisturbance lti.A w)
    let xStar := adacPolicyState lti w MStar (accDisturbance lti.A w)
    let uStage2Star := adacPolicyControl MStar (accDisturbance lti.A wShift)
    let xStage2Star := adacPolicyState lti wShift MStar (accDisturbance lti.A wShift)
    totalCost c uAlg (noisyTrajectory lti 0 uAlg w) T - totalCost c uStar xStar T ≤
      etcTransientConstant G D ρ ε ‖lti.B‖ L m +
        etcStage1StepConstant G D ρ ε ‖lti.B‖ L m * (T_s : ℝ) +
        (∑ s ∈ Finset.range T₂,
          (cShift s (uStage2 s) (xStage2 s) - cShift s (uStage2Star s) (xStage2Star s))) := by
  intro T_s T₂ uAlg xHatData cShift wShift
    uStage2 xStage2 uStar xStar uStage2Star xStage2Star
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hab.2.rho_lt_one
  have hDpos : 0 < D := hM.2.2.2.1
  have hGpos : 0 < G := hc.1
  have hε := hw.1
  have huStage1 : ∀ t < T_s, euclideanVecNorm (uAlg t) ≤ Real.sqrt m := by
    intro t ht
    have hdef : uAlg t = uRollouts ⟨t / N, (Nat.div_lt_iff_lt_mul hNpos).mpr
        (by simpa [Nat.mul_comm, T_s] using ht)⟩ (t % N) := by
      simp [uAlg, etcADACPolicy_def, T_s, ht]
    rw [hdef]
    exact rademacher_vec_norm_le fun j ↦ huRad _ ⟨t % N, Nat.mod_lt t hNpos⟩ j
  have hxStage1 : ∀ t ≤ T_s,
      euclideanVecNorm (noisyTrajectory lti 0 uAlg w t) ≤
        (‖lti.B‖ * Real.sqrt m + ε) / (1 - ρ) :=
    fun t ht ↦ noisyTrajectory_norm_le_of_bound lti hab.2 hw (Real.sqrt_nonneg m) huStage1 ht
  have huStarBound : ∀ t : ℕ, euclideanVecNorm (uStar t) ≤ (L : ℝ) * D * (ε / (1 - ρ)) :=
    fun t ↦ adacPolicyControl_norm_le hDpos.le (by positivity)
      (hM.2.2.2.2 MStar hMStar) (euclideanVecNorm_accDisturbance_le hab.2 hw) t
  have hxStarBound : ∀ t : ℕ, euclideanVecNorm (xStar t) ≤ stage2StateBoundC5 ρ ε ‖lti.B‖ D L :=
    fun t ↦ adacPolicyState_norm_le lti hab.2 hw hM hMStar t
  have h5num : 0 < ‖lti.B‖ * (L : ℝ) * D + 1 - ρ := by
    have hProd : 0 ≤ ‖lti.B‖ * (L : ℝ) * D := by positivity
    linarith
  have hC5nn : 0 ≤ stage2StateBoundC5 ρ ε ‖lti.B‖ D L := by
    rw [stage2StateBoundC5_def]; positivity
  have hSumSplit :
      totalCost c uAlg (noisyTrajectory lti 0 uAlg w) T - totalCost c uStar xStar T =
      (∑ t ∈ Finset.range T_s, (c t (uAlg t) (noisyTrajectory lti 0 uAlg w t) -
        c t (uStar t) (xStar t))) +
      (∑ s ∈ Finset.range T₂,
        (c (T_s + s) (uAlg (T_s + s)) (noisyTrajectory lti 0 uAlg w (T_s + s)) -
          c (T_s + s) (uStar (T_s + s)) (xStar (T_s + s)))) := by
    have hT : T_s + T₂ = T := Nat.add_sub_of_le (by omega)
    rw [totalCost_def, totalCost_def, ← Finset.sum_sub_distrib, ← hT, Finset.sum_range_add]
  have hStage1Bound :
      (∑ t ∈ Finset.range T_s, (c t (uAlg t) (noisyTrajectory lti 0 uAlg w t) -
        c t (uStar t) (xStar t))) ≤
      etcStage1StepConstant G D ρ ε ‖lti.B‖ L m * (T_s : ℝ) := by
    calc _ ≤ ∑ _t ∈ Finset.range T_s, etcStage1StepConstant G D ρ ε ‖lti.B‖ L m := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have htLt : t < T_s := Finset.mem_range.mp ht
          have hlip := hc.abs_sub_le t (uAlg t) (uStar t)
            (noisyTrajectory lti 0 uAlg w t) (xStar t)
          have hdu : euclideanVecNorm (uAlg t - uStar t) ≤
              Real.sqrt m + (L : ℝ) * D * ε / (1 - ρ) := by
            calc _ ≤ euclideanVecNorm (uAlg t) + euclideanVecNorm (uStar t) :=
                  euclideanVecNorm_sub_le _ _
              _ ≤ Real.sqrt m + (L : ℝ) * D * (ε / (1 - ρ)) :=
                  add_le_add (huStage1 t htLt) (huStarBound t)
              _ = Real.sqrt m + (L : ℝ) * D * ε / (1 - ρ) := by ring
          have hdx : euclideanVecNorm (noisyTrajectory lti 0 uAlg w t - xStar t) ≤
              (‖lti.B‖ * Real.sqrt m + ε) / (1 - ρ) + stage2StateBoundC5 ρ ε ‖lti.B‖ D L :=
            (euclideanVecNorm_sub_le _ _).trans
              (add_le_add (hxStage1 t htLt.le) (hxStarBound t))
          have hsum : euclideanVecNorm (uAlg t - uStar t) +
              euclideanVecNorm (noisyTrajectory lti 0 uAlg w t - xStar t) ≤
              (Real.sqrt m + (L : ℝ) * D * ε / (1 - ρ)) +
                ((‖lti.B‖ * Real.sqrt m + ε) / (1 - ρ) + stage2StateBoundC5 ρ ε ‖lti.B‖ D L) :=
            add_le_add hdu hdx
          exact (le_abs_self _).trans
            (hlip.trans (mul_le_mul_of_nonneg_left hsum hGpos.le))
      _ = etcStage1StepConstant G D ρ ε ‖lti.B‖ L m * (T_s : ℝ) := by
          simp [etcStage1StepConstant, mul_comm]
  have huAlgShift : ∀ s : ℕ, uAlg (T_s + s) = uStage2 s := by
    intro s
    simp [uAlg, etcADACPolicy_def, T_s, uStage2, cShift, wShift, xHatData]
  have hrewrite :
      (∑ s ∈ Finset.range T₂,
        (c (T_s + s) (uAlg (T_s + s)) (noisyTrajectory lti 0 uAlg w (T_s + s)) -
          c (T_s + s) (uStar (T_s + s)) (xStar (T_s + s)))) -
      (∑ s ∈ Finset.range T₂,
        (cShift s (uStage2 s) (xStage2 s) - cShift s (uStage2Star s) (xStage2Star s))) =
      (∑ s ∈ Finset.range T₂,
        (c (T_s + s) (uAlg (T_s + s)) (noisyTrajectory lti 0 uAlg w (T_s + s)) -
          c (T_s + s) (uStage2 s) (xStage2 s))) +
      (∑ s ∈ Finset.range T₂,
        (c (T_s + s) (uStage2Star s) (xStage2Star s) -
          c (T_s + s) (uStar (T_s + s)) (xStar (T_s + s)))) := by
    simp only [cShift, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hAlgTrans :
      (∑ s ∈ Finset.range T₂,
        (c (T_s + s) (uAlg (T_s + s)) (noisyTrajectory lti 0 uAlg w (T_s + s)) -
          c (T_s + s) (uStage2 s) (xStage2 s))) ≤
      G * ((‖lti.B‖ * Real.sqrt m + ε) / (1 - ρ) ^ 2) := by
    calc _ ≤ ∑ s ∈ Finset.range T₂,
            G * (ρ ^ s * ((‖lti.B‖ * Real.sqrt m + ε) / (1 - ρ))) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have hlip := hc.abs_sub_le (T_s + s) (uAlg (T_s + s)) (uStage2 s)
            (noisyTrajectory lti 0 uAlg w (T_s + s)) (xStage2 s)
          have hxdiff : euclideanVecNorm (noisyTrajectory lti 0 uAlg w (T_s + s) - xStage2 s) ≤
              ρ ^ s * ((‖lti.B‖ * Real.sqrt m + ε) / (1 - ρ)) := by
            have hsh := noisyTrajectory_shift_eq_add lti uAlg w T_s s
            have hsu : noisyTrajectory lti 0 (fun k ↦ uAlg (T_s + k)) wShift s = xStage2 s :=
              congrArg (fun u ↦ noisyTrajectory lti 0 u wShift s) (funext huAlgShift)
            rw [hsh, hsu, add_sub_cancel_right]
            exact (euclideanVecNorm_mulVec_le _ _).trans
              (mul_le_mul (hab.2.norm_pow_le_one s) (hxStage1 T_s le_rfl)
                (euclideanVecNorm_nonneg _) (pow_nonneg hab.2.rho_pos.le s))
          have hsum : euclideanVecNorm (uAlg (T_s + s) - uStage2 s) +
              euclideanVecNorm (noisyTrajectory lti 0 uAlg w (T_s + s) - xStage2 s) ≤
              ρ ^ s * ((‖lti.B‖ * Real.sqrt m + ε) / (1 - ρ)) := by
            rw [huAlgShift s, sub_self, euclideanVecNorm_zero, zero_add]
            exact hxdiff
          exact (le_abs_self _).trans
            (hlip.trans (mul_le_mul_of_nonneg_left hsum hGpos.le))
      _ = G * ((∑ s ∈ Finset.range T₂, ρ ^ s) * ((‖lti.B‖ * Real.sqrt m + ε) / (1 - ρ))) := by
          rw [← Finset.mul_sum, Finset.sum_mul]
      _ ≤ G * ((1 / (1 - ρ)) * ((‖lti.B‖ * Real.sqrt m + ε) / (1 - ρ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (geom_sum_range_le hab.2.rho_pos.le hab.2.rho_lt_one T₂) (by positivity))
            hGpos.le
      _ = G * ((‖lti.B‖ * Real.sqrt m + ε) / (1 - ρ) ^ 2) := by
          field_simp [h1ρ.ne']
  have hUStarSum :
      ∑ s ∈ Finset.range T₂, euclideanVecNorm (uStage2Star s - uStar (T_s + s)) ≤
        (L : ℝ) ^ 2 * D * ε / (1 - ρ) + (L : ℝ) * D * ε / (1 - ρ) ^ 2 := by
    have hcomm : ∀ s : ℕ,
        euclideanVecNorm (uStage2Star s - uStar (T_s + s)) =
          euclideanVecNorm (uStar (T_s + s) - uStage2Star s) := by
      intro s
      have hsub : WithLp.toLp 2 (uStage2Star s - uStar (T_s + s)) =
          -(WithLp.toLp 2 (uStar (T_s + s) - uStage2Star s)) := by
        ext i; simp
      rw [euclideanVecNorm_def, euclideanVecNorm_def, hsub, norm_neg]
    simp_rw [hcomm]
    exact sum_stage2_control_shift_diff_le hab.2 hw hDpos.le
      (hM.2.2.2.2 MStar hMStar) T_s T₂
  have hXStarSum :
      ∑ s ∈ Finset.range T₂, euclideanVecNorm (xStage2Star s - xStar (T_s + s)) ≤
        stage2StateBoundC5 ρ ε ‖lti.B‖ D L / (1 - ρ) +
          (‖lti.B‖ / (1 - ρ)) *
            ((L : ℝ) ^ 2 * D * ε / (1 - ρ) + (L : ℝ) * D * ε / (1 - ρ) ^ 2) := by
    have hxStep : ∀ s : ℕ,
        euclideanVecNorm (xStage2Star s - xStar (T_s + s)) ≤
          ρ ^ s * stage2StateBoundC5 ρ ε ‖lti.B‖ D L +
            ∑ j ∈ Finset.range s, ρ ^ (s - 1 - j) * ‖lti.B‖ *
              euclideanVecNorm (uStage2Star j - uStar (T_s + j)) := by
      intro s
      have hsh := noisyTrajectory_shift_eq_add lti uStar w T_s s
      have hdiff : xStage2Star s - xStar (T_s + s) =
          (xStage2Star s - noisyTrajectory lti 0 (fun k ↦ uStar (T_s + k)) wShift s) -
            (lti.A ^ s) *ᵥ xStar T_s := by
        dsimp [xStar]; rw [adacPolicyState_def]
        rw [hsh]; abel
      rw [hdiff]
      refine (euclideanVecNorm_sub_le _ _).trans ?_
      rw [add_comm]
      refine add_le_add ?_ ?_
      · exact (euclideanVecNorm_mulVec_le _ _).trans
          (mul_le_mul (hab.2.norm_pow_le_one s) (hxStarBound T_s)
            (euclideanVecNorm_nonneg _) (pow_nonneg hab.2.rho_pos.le s))
      · exact noisyTrajectory_control_diff_norm_le lti hab.2 s
    calc _ ≤ ∑ s ∈ Finset.range T₂,
            (ρ ^ s * stage2StateBoundC5 ρ ε ‖lti.B‖ D L +
              ∑ j ∈ Finset.range s, ρ ^ (s - 1 - j) * ‖lti.B‖ *
                euclideanVecNorm (uStage2Star j - uStar (T_s + j))) :=
          Finset.sum_le_sum fun s _ ↦ hxStep s
      _ = (∑ s ∈ Finset.range T₂, ρ ^ s) * stage2StateBoundC5 ρ ε ‖lti.B‖ D L +
            ∑ s ∈ Finset.range T₂, ∑ j ∈ Finset.range s,
              ρ ^ (s - 1 - j) * (‖lti.B‖ * euclideanVecNorm (uStage2Star j - uStar (T_s + j))) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (1 / (1 - ρ)) * stage2StateBoundC5 ρ ε ‖lti.B‖ D L +
            (1 / (1 - ρ)) * ∑ j ∈ Finset.range T₂,
              (‖lti.B‖ * euclideanVecNorm (uStage2Star j - uStar (T_s + j))) :=
          add_le_add
            (mul_le_mul_of_nonneg_right
              (geom_sum_range_le hab.2.rho_pos.le hab.2.rho_lt_one T₂) hC5nn)
            (sum_range_convolution_le hab.2.rho_pos.le hab.2.rho_lt_one
              (fun j ↦ ‖lti.B‖ * euclideanVecNorm (uStage2Star j - uStar (T_s + j)))
              (fun j ↦ mul_nonneg (norm_nonneg _) (euclideanVecNorm_nonneg _)) T₂)
      _ = (1 / (1 - ρ)) * stage2StateBoundC5 ρ ε ‖lti.B‖ D L +
            (‖lti.B‖ / (1 - ρ)) *
              ∑ j ∈ Finset.range T₂, euclideanVecNorm (uStage2Star j - uStar (T_s + j)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ stage2StateBoundC5 ρ ε ‖lti.B‖ D L / (1 - ρ) +
            (‖lti.B‖ / (1 - ρ)) *
              ((L : ℝ) ^ 2 * D * ε / (1 - ρ) + (L : ℝ) * D * ε / (1 - ρ) ^ 2) := by
          have h1 : (1 / (1 - ρ)) * stage2StateBoundC5 ρ ε ‖lti.B‖ D L =
              stage2StateBoundC5 ρ ε ‖lti.B‖ D L / (1 - ρ) := by ring
          rw [h1]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hUStarSum (by positivity))
  have hStarTrans :
      (∑ s ∈ Finset.range T₂,
        (c (T_s + s) (uStage2Star s) (xStage2Star s) -
          c (T_s + s) (uStar (T_s + s)) (xStar (T_s + s)))) ≤
      G * (((L : ℝ) ^ 2 * D * ε / (1 - ρ) + (L : ℝ) * D * ε / (1 - ρ) ^ 2) +
        (stage2StateBoundC5 ρ ε ‖lti.B‖ D L / (1 - ρ) +
          (‖lti.B‖ / (1 - ρ)) *
            ((L : ℝ) ^ 2 * D * ε / (1 - ρ) + (L : ℝ) * D * ε / (1 - ρ) ^ 2))) := by
    calc _ ≤ ∑ s ∈ Finset.range T₂,
            G * (euclideanVecNorm (uStage2Star s - uStar (T_s + s)) +
              euclideanVecNorm (xStage2Star s - xStar (T_s + s))) :=
          Finset.sum_le_sum fun s _ ↦
            (le_abs_self _).trans (hc.abs_sub_le (T_s + s) (uStage2Star s) (uStar (T_s + s))
              (xStage2Star s) (xStar (T_s + s)))
      _ = G * ((∑ s ∈ Finset.range T₂, euclideanVecNorm (uStage2Star s - uStar (T_s + s))) +
            (∑ s ∈ Finset.range T₂, euclideanVecNorm (xStage2Star s - xStar (T_s + s)))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hUStarSum hXStarSum) hGpos.le
  have hTransGap :
      (∑ s ∈ Finset.range T₂,
        (c (T_s + s) (uAlg (T_s + s)) (noisyTrajectory lti 0 uAlg w (T_s + s)) -
          c (T_s + s) (uStar (T_s + s)) (xStar (T_s + s)))) -
      (∑ s ∈ Finset.range T₂,
        (cShift s (uStage2 s) (xStage2 s) - cShift s (uStage2Star s) (xStage2Star s))) ≤
      etcTransientConstant G D ρ ε ‖lti.B‖ L m := by
    rw [hrewrite]
    calc _ ≤ G * ((‖lti.B‖ * Real.sqrt m + ε) / (1 - ρ) ^ 2) +
            G * (((L : ℝ) ^ 2 * D * ε / (1 - ρ) + (L : ℝ) * D * ε / (1 - ρ) ^ 2) +
              (stage2StateBoundC5 ρ ε ‖lti.B‖ D L / (1 - ρ) +
                (‖lti.B‖ / (1 - ρ)) *
                  ((L : ℝ) ^ 2 * D * ε / (1 - ρ) + (L : ℝ) * D * ε / (1 - ρ) ^ 2))) :=
          add_le_add hAlgTrans hStarTrans
      _ = etcTransientConstant G D ρ ε ‖lti.B‖ L m := by
          dsimp [etcTransientConstant]; ring
  linarith

private lemma etcStage2_uniform_bound {n m L N T T₂ : ℕ}
    {lti : LTIMatrices n m} {c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {w : ℕ → Fin n → ℝ} {ρ ε D G : ℝ}
    (hab : IsControllableStable lti ρ) (hw : IsBoundedDisturbance w ε)
    (hc : IsAdversarialConvexCost c G)
    (hL2 : 2 ≤ L) (hN : L + 2 * n ≤ N) (hT₂pos : 0 < T₂) (hT₂le : T₂ ≤ T) (hHalfT₂ : T ≤ 2 * T₂)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)}
    (hM : IsConvexControllerSet L Mset D)
    {xClean xHatData : ℕ → Fin n → ℝ}
    {uCleanIn : ℕ → Fin m → ℝ}
    (huCleanData : ∑ t : Fin N, euclideanVecNorm (uCleanIn t.1) ^ 2 ≤ 1)
    (hxClean0 : xClean 0 = 0)
    (hxCleanTraj : IsCleanLTITrajectory lti.A lti.B N uCleanIn xClean)
    (hpe : IsSeqPersistentlyExciting (L + 2 * n) N uCleanIn)
    (hδHalf : euclideanVecNorm (stackTraj N xHatData - stackTraj N xClean) ≤ 1 / 2)
    (hSmall :
      let hL : 0 < L := by omega
      let δ_d := euclideanVecNorm (stackTraj N xHatData - stackTraj N xClean)
      (2 * ‖hankelStackedUI L N hL uCleanIn xClean‖ * δ_d + δ_d ^ 2) *
        ‖((hankelStackedUI L N hL uCleanIn xClean) *
          (hankelStackedUI L N hL uCleanIn xClean)ᵀ)⁻¹‖ ≤ 1 / 2)
    (hC3 :
      let hL : 0 < L := by omega
      let δ_d := euclideanVecNorm (stackTraj N xHatData - stackTraj N xClean)
      δ_d ≤ stage2ErrorConstantC3 ρ ‖lti.B‖ D
        ((N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ))
        ‖((hankelStackedUI L N hL uCleanIn xClean) *
          (hankelStackedUI L N hL uCleanIn xClean)ᵀ)⁻¹‖ L)
    (hRadius :
      let hL : 0 < L := by omega
      let δ_d := euclideanVecNorm (stackTraj N xHatData - stackTraj N xClean)
      let h : ℝ := (N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ)
      let σ_min_inv : ℝ := ‖((hankelStackedUI L N hL uCleanIn xClean) *
        (hankelStackedUI L N hL uCleanIn xClean)ᵀ)⁻¹‖
      hankelPredictorConstant h σ_min_inv * δ_d ≤ (1 - ρ ^ (L - 1)) / 4)
    {MStar : Fin L → Matrix (Fin m) (Fin n) ℝ} (hMStar : MStar ∈ Mset) :
    let hL : 0 < L := by omega
    let σ_min_inv : ℝ := ‖((hankelStackedUI L N hL uCleanIn xClean) *
      (hankelStackedUI L N hL uCleanIn xClean)ᵀ)⁻¹‖
    let δ_d : ℝ := euclideanVecNorm (stackTraj N xHatData - stackTraj N xClean)
    let uStage2 := cleanTrajADACPolicy lti c w T L N hL hM G uCleanIn xHatData
    let xStage2 := noisyTrajectory lti 0 uStage2 w
    let uStage2Star := adacPolicyControl MStar (accDisturbance lti.A w)
    let xStage2Star := adacPolicyState lti w MStar (accDisturbance lti.A w)
    (∑ s ∈ Finset.range T₂,
      (c s (uStage2 s) (xStage2 s) - c s (uStage2Star s) (xStage2Star s))) ≤
      etcUniformR1Constant G D ρ ε ‖lti.B‖ σ_min_inv L m n N * Real.sqrt T₂ +
        etcUniformEstSlopeConstant G D ρ ε ‖lti.B‖ σ_min_inv L N * δ_d * (T₂ : ℝ) := by
  intro hL σ_min_inv δ_d uStage2 xStage2 uStage2Star xStage2Star
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hab.2.rho_lt_one
  have hDpos : 0 < D := hM.2.2.2.1
  have hGpos : 0 < G := hc.1
  have hε : 0 ≤ ε := hw.1
  have hLN : L ≤ N := by omega
  have hP := isUnit_hankelStackedUI_mul_transpose hab hL hN hxCleanTraj hpe
  have hρnn : 0 ≤ ρ := hab.2.rho_pos.le
  let h : ℝ := (N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ)
  let C_H : ℝ := hankelPredictorConstant h σ_min_inv
  let C₄ : ℝ := stage2ErrorConstantC4 ρ ε ‖lti.B‖ D h σ_min_inv L
  have hσnn : 0 ≤ σ_min_inv := norm_nonneg _
  have hhnn : 0 ≤ h := by dsimp [h]; positivity
  have hCHnn : 0 ≤ C_H := by
    dsimp [C_H]; rw [hankelPredictorConstant_def]; positivity
  have hC₄nn : 0 ≤ C₄ := by
    dsimp [C₄]; rw [stage2ErrorConstantC4_def, stage2PinvBound_def]; positivity
  have hC₃nn : 0 ≤ stage2ErrorConstantC3 ρ ‖lti.B‖ D h σ_min_inv L := by
    rw [stage2ErrorConstantC3_def, stage2PinvBound_def]; positivity
  have hδnn : 0 ≤ δ_d := euclideanVecNorm_nonneg _
  have hPowLtOne : ρ ^ (L - 1) < 1 := pow_lt_one₀ hρnn hab.2.rho_lt_one (by omega)
  have h1ρPow : 0 < 1 - ρ ^ (L - 1) := sub_pos.mpr hPowLtOne
  have hHDiff : ‖hankelPredictor L N hL uCleanIn xHatData -
      hankelPredictor L N hL uCleanIn xClean‖ ≤ C_H * δ_d :=
    (hankelPredictor_sub_norm_le hab.2 hL hLN huCleanData hxClean0 hxCleanTraj hP hδHalf hSmall).2.2
  have hH0Zero : predictorH0 L N hL uCleanIn xClean = 0 :=
    (hankelPredictor_blocks_eq hab hL hN hxCleanTraj hpe).2.2.1
  have hRad2 : C_H * δ_d ≤ (1 - ρ ^ (L - 1)) / 2 := by
    have hrad : C_H * δ_d ≤ (1 - ρ ^ (L - 1)) / 4 := hRadius
    linarith
  have hwHatDiff : ∀ s : ℕ,
      euclideanVecNorm
        ((cleanTrajADACHistory lti c w T L N hL hM G uCleanIn xHatData (s + 1)).2.2.1 s -
          accDisturbance lti.A w s) ≤ C₄ * δ_d := fun s ↦
    (accDisturbance_est_error_and_state_bound (c := c) (T := T) (G := G)
      hab.2 hw hL2 hLN hM huCleanData hxClean0 hxCleanTraj hP hδHalf hSmall hC3 s).1
  have hH2HatNorm : ‖predictorH2 L N hL uCleanIn xHatData‖ ≤ (1 + ρ ^ (L - 1)) / 2 := by
    have hRad := closed_loop_stability_radius hab.2 hL2 hLN hxCleanTraj hP
      ((hankelPredictorStateBlock_sub_norm_le L N hL uCleanIn xHatData xClean).trans hHDiff) hRad2
    dsimp only at hRad
    have hLm1Pos : (0 : ℝ) < (L - 1 : ℝ) := by
      have : (1 : ℝ) ≤ (L - 1 : ℕ) := by exact_mod_cast (show 1 ≤ L - 1 by omega)
      have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hBasePos : 0 < (1 + ρ ^ (L - 1)) / 2 := by linarith [pow_pos hab.2.rho_pos (L - 1)]
    have hϱPow :
        (((1 + ρ ^ (L - 1)) / 2) ^ (1 / (L - 1 : ℝ))) ^ (L - 1) =
          (1 + ρ ^ (L - 1)) / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hBasePos.le, Nat.cast_sub (by omega),
        Nat.cast_one, one_div_mul_cancel hLm1Pos.ne', Real.rpow_one]
    rw [← hϱPow]
    exact hRad.2.2
  have hH0Diff : ‖predictorH0 L N hL uCleanIn xHatData - predictorH0 L N hL uCleanIn xClean‖ ≤
      C_H * δ_d :=
    (predictorH0_sub_norm_le hL uCleanIn xHatData xClean).trans hHDiff
  have hH0Norm : ‖predictorH0 L N hL uCleanIn xHatData‖ ≤ C_H * δ_d := by
    simpa [hH0Zero] using hH0Diff
  have hR1 := stage2_regret_R1_bound_of_wHat (T := T) (T₂ := T₂)
    hab.2 hw hc hL2 hT₂pos hT₂le hM hδnn hC₄nn hH2HatNorm hH0Norm hwHatDiff hMStar
  have hR2 := stage2_regret_R2_bound (T := T) (T₂ := T₂)
    hab.2 hw hc hL2 hLN hM huCleanData hxClean0 hxCleanTraj hP
    hδHalf hSmall hC3 rfl hHDiff hRad2 hMStar
  have hHistEq : ∀ t : ℕ,
      (cleanTrajADACHistory lti c w T L N hL hM G uCleanIn xHatData t).1 t =
        xStage2 t :=
    fun t ↦ cleanTrajADACHistory_state_eq_noisyTrajectory lti c w hL hM G uCleanIn xHatData t
  have hStarEq : ∀ t : ℕ,
      lStepPolicyState (predictorH1 L N hL uCleanIn xClean) (predictorH2 L N hL uCleanIn xClean)
        uStage2Star (accDisturbance lti.A w) t = xStage2Star t :=
    fun t ↦ lStepPolicyState_eq_noisyTrajectory hab hL hL2 hN hxCleanTraj hpe uStage2Star w t
  have hStage2Eq :
      (∑ s ∈ Finset.range T₂,
        (c s (uStage2 s) (xStage2 s) - c s (uStage2Star s) (xStage2Star s))) =
      (∑ t ∈ Finset.range T₂,
        (c t ((cleanTrajADACHistory lti c w T L N hL hM G uCleanIn xHatData (t + 1)).2.1 t)
            ((cleanTrajADACHistory lti c w T L N hL hM G uCleanIn xHatData t).1 t) -
          c t (adacPolicyControl MStar (accDisturbance lti.A w) t)
            (lStepPolicyState (predictorH1 L N hL uCleanIn xClean)
              (predictorH2 L N hL uCleanIn xClean)
              (adacPolicyControl MStar (accDisturbance lti.A w))
              (accDisturbance lti.A w) t))) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hHistEq t, hStarEq t]
    rfl
  have hR1R2Split :
      (∑ s ∈ Finset.range T₂,
        (c s (uStage2 s) (xStage2 s) - c s (uStage2Star s) (xStage2Star s))) ≤
      (∑ t ∈ Finset.range T₂,
        (c t ((cleanTrajADACHistory lti c w T L N hL hM G uCleanIn xHatData (t + 1)).2.1 t)
            ((cleanTrajADACHistory lti c w T L N hL hM G uCleanIn xHatData t).1 t) -
          c t (adacPolicyControl MStar
              (fun k ↦
                (cleanTrajADACHistory lti c w T L N hL hM G uCleanIn xHatData (k + 1)).2.2.1 k) t)
            (lStepPolicyState (predictorH1 L N hL uCleanIn xHatData)
              (predictorH2 L N hL uCleanIn xHatData)
              (adacPolicyControl MStar
                (fun k ↦
                  (cleanTrajADACHistory lti c w T L N hL hM G uCleanIn xHatData (k + 1)).2.2.1 k))
              (fun k ↦
                (cleanTrajADACHistory lti c w T L N hL hM G uCleanIn xHatData (k + 1)).2.2.1 k)
              t))) +
      (∑ t ∈ Finset.range T₂,
        (c t (adacPolicyControl MStar
              (fun k ↦
                (cleanTrajADACHistory lti c w T L N hL hM G uCleanIn xHatData (k + 1)).2.2.1 k) t)
            (lStepPolicyState (predictorH1 L N hL uCleanIn xHatData)
              (predictorH2 L N hL uCleanIn xHatData)
              (adacPolicyControl MStar
                (fun k ↦
                  (cleanTrajADACHistory lti c w T L N hL hM G uCleanIn xHatData (k + 1)).2.2.1 k))
              (fun k ↦
                (cleanTrajADACHistory lti c w T L N hL hM G uCleanIn xHatData (k + 1)).2.2.1 k)
              t) -
          c t (adacPolicyControl MStar (accDisturbance lti.A w) t)
            (lStepPolicyState (predictorH1 L N hL uCleanIn xClean)
              (predictorH2 L N hL uCleanIn xClean)
              (adacPolicyControl MStar (accDisturbance lti.A w))
              (accDisturbance lti.A w) t))) := by
    rw [hStage2Eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ by linarith
  have hH1CleanNorm : ‖predictorH1 L N hL uCleanIn xClean‖ ≤ ‖lti.B‖ / (1 - ρ) :=
    norm_predictorH1_le hab hL hN hxCleanTraj hpe
  have hH1Diff : ‖predictorH1 L N hL uCleanIn xHatData - predictorH1 L N hL uCleanIn xClean‖ ≤
      C_H * δ_d := by
    change ‖hankelPredictorInputBlock L N hL uCleanIn xHatData -
      hankelPredictorInputBlock L N hL uCleanIn xClean‖ ≤ C_H * δ_d
    exact (hankelPredictorInputBlock_sub_norm_le L N hL uCleanIn xHatData xClean).trans hHDiff
  have hH1HatNorm : ‖predictorH1 L N hL uCleanIn xHatData‖ ≤ ‖lti.B‖ / (1 - ρ) + C_H * δ_d := by
    calc ‖predictorH1 L N hL uCleanIn xHatData‖
        = ‖predictorH1 L N hL uCleanIn xClean +
            (predictorH1 L N hL uCleanIn xHatData - predictorH1 L N hL uCleanIn xClean)‖ := by
          congr 1; abel
      _ ≤ ‖predictorH1 L N hL uCleanIn xClean‖ +
            ‖predictorH1 L N hL uCleanIn xHatData - predictorH1 L N hL uCleanIn xClean‖ :=
          norm_add_le _ _
      _ ≤ ‖lti.B‖ / (1 - ρ) + C_H * δ_d := add_le_add hH1CleanNorm hH1Diff
  have hrLe : (1 + ρ ^ (L - 1)) / 2 ≤ (3 + ρ ^ (L - 1)) / 4 := by linarith
  have hr0 : 0 ≤ (1 + ρ ^ (L - 1)) / 2 := by
    have := pow_nonneg hρnn (L - 1)
    positivity
  have hrUnif1 : (3 + ρ ^ (L - 1)) / 4 < 1 := by linarith
  have h1rUnif : 0 < 1 - (3 + ρ ^ (L - 1)) / 4 := sub_pos.mpr hrUnif1
  have hδHalf' : δ_d ≤ 1 / 2 := hδHalf
  have hBwLe : ε / (1 - ρ) + C₄ * δ_d ≤ ε / (1 - ρ) + C₄ / 2 :=
    add_le_add le_rfl (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hδHalf' hC₄nn)
  have hBH1UnifLe : ‖predictorH1 L N hL uCleanIn xHatData‖ ≤ ‖lti.B‖ / (1 - ρ) + 1 / 4 := by
    have hrad : C_H * δ_d ≤ (1 - ρ ^ (L - 1)) / 4 := hRadius
    have := pow_nonneg hρnn (L - 1)
    linarith
  have hBH1EstLe : ‖predictorH1 L N hL uCleanIn xHatData‖ ≤ ‖lti.B‖ / (1 - ρ) + C_H / 2 :=
    hH1HatNorm.trans (add_le_add le_rfl
      (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hδHalf' hCHnn))
  have hBH0UnifLe : ‖predictorH0 L N hL uCleanIn xHatData‖ ≤ 1 / 4 := by
    have hrad : C_H * δ_d ≤ (1 - ρ ^ (L - 1)) / 4 := hRadius
    have := pow_nonneg hρnn (L - 1)
    linarith
  have hSqrtRatio : Real.sqrt T / Real.sqrt T₂ ≤ Real.sqrt 2 := by
    have hT2posReal : (0 : ℝ) < T₂ := Nat.cast_pos.mpr hT₂pos
    have hTle2 : (T : ℝ) ≤ 2 * (T₂ : ℝ) := by exact_mod_cast hHalfT₂
    rw [← Real.sqrt_div (Nat.cast_nonneg T), Real.sqrt_le_sqrt_iff (by norm_num)]
    rw [div_le_iff₀ hT2posReal]
    linarith
  have hR1Unif :
      stage2RegretR1Constant G D (ε / (1 - ρ) + C₄ * δ_d) ‖predictorH1 L N hL uCleanIn xHatData‖
        (stage2OGDGradBound G (ε / (1 - ρ) + C₄ * δ_d) ‖predictorH1 L N hL uCleanIn xHatData‖
          ‖predictorH0 L N hL uCleanIn xHatData‖ ((1 + ρ ^ (L - 1)) / 2) L)
        ((1 + ρ ^ (L - 1)) / 2) (Real.sqrt T / Real.sqrt T₂) L m n ≤
      etcUniformR1Constant G D ρ ε ‖lti.B‖ σ_min_inv L m n N :=
    stage2RegretR1Constant_mono hGpos hDpos.le
      (add_nonneg (div_nonneg hε h1ρ.le) (mul_nonneg hC₄nn hδnn)) hBwLe
      (norm_nonneg _) hBH1UnifLe (norm_nonneg _) hBH0UnifLe
      hrLe hrUnif1 (by positivity) hSqrtRatio
  have hEstUnif :
      (2 * G * C_H * (L : ℝ) * D * (ε / (1 - ρ) + C₄ * δ_d) /
          (1 - (1 + ρ ^ (L - 1)) / 2)) * δ_d * (T₂ : ℝ) +
        stage2RegretR2Constant G D (ε / (1 - ρ) + C₄ * δ_d)
          ‖predictorH1 L N hL uCleanIn xClean‖ ‖predictorH1 L N hL uCleanIn xHatData‖ C₄ C_H
          ((1 + ρ ^ (L - 1)) / 2) L * δ_d * (T₂ : ℝ) ≤
      etcUniformEstSlopeConstant G D ρ ε ‖lti.B‖ σ_min_inv L N * δ_d * (T₂ : ℝ) := by
    have hterm1 :
        2 * G * C_H * (L : ℝ) * D * (ε / (1 - ρ) + C₄ * δ_d) /
            (1 - (1 + ρ ^ (L - 1)) / 2) ≤
          2 * G * C_H * (L : ℝ) * D * (ε / (1 - ρ) + C₄ / 2) /
            (1 - (3 + ρ ^ (L - 1)) / 4) := by
      gcongr
    have hterm2 :
        stage2RegretR2Constant G D (ε / (1 - ρ) + C₄ * δ_d)
            ‖predictorH1 L N hL uCleanIn xClean‖ ‖predictorH1 L N hL uCleanIn xHatData‖ C₄ C_H
            ((1 + ρ ^ (L - 1)) / 2) L ≤
          stage2RegretR2Constant G D (ε / (1 - ρ) + C₄ / 2)
            (‖lti.B‖ / (1 - ρ)) (‖lti.B‖ / (1 - ρ) + C_H / 2) C₄ C_H
            ((3 + ρ ^ (L - 1)) / 4) L :=
      stage2RegretR2Constant_mono hGpos.le hDpos.le
        (add_nonneg (div_nonneg hε h1ρ.le) (mul_nonneg hC₄nn hδnn)) hBwLe
        (norm_nonneg _) hH1CleanNorm (norm_nonneg _) hBH1EstLe
        hC₄nn hCHnn hrLe hrUnif1
    have hprod1 :
        (2 * G * C_H * (L : ℝ) * D * (ε / (1 - ρ) + C₄ * δ_d) /
            (1 - (1 + ρ ^ (L - 1)) / 2)) * δ_d * (T₂ : ℝ) ≤
          (2 * G * C_H * (L : ℝ) * D * (ε / (1 - ρ) + C₄ / 2) /
            (1 - (3 + ρ ^ (L - 1)) / 4)) * δ_d * (T₂ : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hterm1 hδnn) (Nat.cast_nonneg T₂)
    have hprod2 :
        stage2RegretR2Constant G D (ε / (1 - ρ) + C₄ * δ_d)
            ‖predictorH1 L N hL uCleanIn xClean‖ ‖predictorH1 L N hL uCleanIn xHatData‖ C₄ C_H
            ((1 + ρ ^ (L - 1)) / 2) L * δ_d * (T₂ : ℝ) ≤
          stage2RegretR2Constant G D (ε / (1 - ρ) + C₄ / 2)
            (‖lti.B‖ / (1 - ρ)) (‖lti.B‖ / (1 - ρ) + C_H / 2) C₄ C_H
            ((3 + ρ ^ (L - 1)) / 4) L * δ_d * (T₂ : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hterm2 hδnn) (Nat.cast_nonneg T₂)
    have hslopeDef :
        etcUniformEstSlopeConstant G D ρ ε ‖lti.B‖ σ_min_inv L N =
          2 * G * C_H * (L : ℝ) * D * (ε / (1 - ρ) + C₄ / 2) /
            (1 - (3 + ρ ^ (L - 1)) / 4) +
          stage2RegretR2Constant G D (ε / (1 - ρ) + C₄ / 2)
            (‖lti.B‖ / (1 - ρ)) (‖lti.B‖ / (1 - ρ) + C_H / 2) C₄ C_H
            ((3 + ρ ^ (L - 1)) / 4) L := rfl
    rw [hslopeDef, add_mul, add_mul]
    exact add_le_add hprod1 hprod2
  have hR1' := mul_le_mul_of_nonneg_right hR1Unif (Real.sqrt_nonneg T₂)
  dsimp only at hR1 hR2
  have hR1R2 : _ ≤ _ := add_le_add hR1 hR2
  have hSum : _ ≤ _ := add_le_add hR1' hEstUnif
  rw [← add_assoc] at hSum
  refine hR1R2Split.trans ?_
  convert hR1R2.trans hSum using 1

/-- Comparison between the zero-prepended trajectory estimate `estimatedCleanTrajectory` and the
shifted 1-step output `estimateCleanTrajectory` on $[0, N)$. -/
lemma euclideanVecNorm_stackTraj_estimatedCleanTrajectory_sub_le {m n N I₀ : ℕ}
    (xRollouts : Fin I₀ → ℕ → Fin n → ℝ) (uRollouts : Fin I₀ → ℕ → Fin m → ℝ)
    (uData : ℕ → Fin m → ℝ) {xData : ℕ → Fin n → ℝ} (hxData0 : xData 0 = 0) :
    euclideanVecNorm
        (stackTraj N (estimatedCleanTrajectory N I₀ xRollouts uRollouts uData) -
          stackTraj N xData) ≤
      euclideanVecNorm
        (stackTraj N (estimateCleanTrajectory N I₀ xRollouts uRollouts uData) -
          stackTraj N (fun t ↦ xData (t + 1))) := by
  have hsq :
      euclideanVecNorm
          (stackTraj N (estimatedCleanTrajectory N I₀ xRollouts uRollouts uData) -
            stackTraj N xData) ^ 2 ≤
        euclideanVecNorm
          (stackTraj N (estimateCleanTrajectory N I₀ xRollouts uRollouts uData) -
            stackTraj N (fun t ↦ xData (t + 1))) ^ 2 := by
    rw [euclideanVecNorm_def, euclideanVecNorm_def,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Equiv.sum_comp finProdFinEquiv, ← Equiv.sum_comp finProdFinEquiv,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Pi.sub_apply, stackTraj_apply,
      Real.norm_eq_abs, sq_abs]
    cases N with
    | zero => simp
    | succ N' =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
        estimatedCleanTrajectory_zero, hxData0, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add,
        estimatedCleanTrajectory_succ]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact (sq_le_sq₀ (euclideanVecNorm_nonneg _) (euclideanVecNorm_nonneg _)).mp hsq

/-- Deterministic finite-horizon regret decomposition (`paper.tex:540`, Eq. `(19)`) for Algorithm 4
(`etcADACPolicy`) on any exploration realization whose clean-trajectory estimation error $\delta_d$
satisfies the small-perturbation stability conditions. -/
theorem etcADACPolicy_regret_bound_of_estError {n m I₀ L N T : ℕ}
    {lti : LTIMatrices n m} {c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {w : ℕ → Fin n → ℝ} {ρ ε D G : ℝ}
    (hab : IsControllableStable lti ρ) (hw : IsBoundedDisturbance w ε)
    (hc : IsAdversarialConvexCost c G)
    (hL2 : 2 ≤ L) (hN : L + 2 * n ≤ N) (hI₀ : 0 < I₀) (hHalfT : 2 * (N * I₀) ≤ T)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)}
    (hM : IsConvexControllerSet L Mset D)
    {uRollouts : Fin I₀ → ℕ → Fin m → ℝ} {xRollouts : Fin I₀ → ℕ → Fin n → ℝ}
    (huRad : ∀ (k : Fin I₀) (t : Fin N) (j : Fin m), uRollouts k t.1 j ∈ ({-1, 1} : Set ℝ))
    {uData : ℕ → Fin m → ℝ} {xData : ℕ → Fin n → ℝ}
    (huData : ∑ t : Fin N, euclideanVecNorm (uData t.1) ^ 2 ≤ 1)
    (hxData0 : xData 0 = 0)
    (hxDataClean : IsCleanLTITrajectory lti.A lti.B (N + 1) uData xData)
    (hpe : IsSeqPersistentlyExciting (L + 2 * n) N uData)
    (hδHalf :
      euclideanVecNorm
          (stackTraj N (estimatedCleanTrajectory N I₀ xRollouts uRollouts uData) -
            stackTraj N xData) ≤ 1 / 2)
    (hSmall :
      let hL : 0 < L := by omega
      let δ_d := euclideanVecNorm
        (stackTraj N (estimatedCleanTrajectory N I₀ xRollouts uRollouts uData) -
          stackTraj N xData)
      (2 * ‖hankelStackedUI L N hL uData xData‖ * δ_d + δ_d ^ 2) *
        ‖((hankelStackedUI L N hL uData xData) *
          (hankelStackedUI L N hL uData xData)ᵀ)⁻¹‖ ≤ 1 / 2)
    (hC3 :
      let hL : 0 < L := by omega
      let δ_d := euclideanVecNorm
        (stackTraj N (estimatedCleanTrajectory N I₀ xRollouts uRollouts uData) -
          stackTraj N xData)
      δ_d ≤ stage2ErrorConstantC3 ρ ‖lti.B‖ D
        ((N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ))
        ‖((hankelStackedUI L N hL uData xData) *
          (hankelStackedUI L N hL uData xData)ᵀ)⁻¹‖ L)
    (hRadius :
      let hL : 0 < L := by omega
      let δ_d := euclideanVecNorm
        (stackTraj N (estimatedCleanTrajectory N I₀ xRollouts uRollouts uData) -
          stackTraj N xData)
      let h : ℝ := (N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ)
      let σ_min_inv : ℝ := ‖((hankelStackedUI L N hL uData xData) *
        (hankelStackedUI L N hL uData xData)ᵀ)⁻¹‖
      hankelPredictorConstant h σ_min_inv * δ_d ≤ (1 - ρ ^ (L - 1)) / 4) :
    let hL : 0 < L := by omega
    let hNpos : 0 < N := by omega
    let σ_min_inv : ℝ := ‖((hankelStackedUI L N hL uData xData) *
      (hankelStackedUI L N hL uData xData)ᵀ)⁻¹‖
    let δ_d : ℝ := euclideanVecNorm
      (stackTraj N (estimatedCleanTrajectory N I₀ xRollouts uRollouts uData) -
        stackTraj N xData)
    let T_s : ℕ := N * I₀
    let uAlg := etcADACPolicy lti c w T I₀ L N hL hNpos hM G uRollouts xRollouts uData
    policyRegret c uAlg (noisyTrajectory lti 0 uAlg w) (adacTrajectorySet lti w Mset) T ≤
      etcTransientConstant G D ρ ε ‖lti.B‖ L m +
        etcStage1StepConstant G D ρ ε ‖lti.B‖ L m * (T_s : ℝ) +
        etcUniformR1Constant G D ρ ε ‖lti.B‖ σ_min_inv L m n N * Real.sqrt (T - T_s) +
        etcUniformEstSlopeConstant G D ρ ε ‖lti.B‖ σ_min_inv L N * δ_d * ((T - T_s : ℕ) : ℝ) := by
  intro hL hNpos σ_min_inv δ_d T_s uAlg
  refine policyRegret_adacTrajectorySet_le_of_forall hab.2 hw hc hM _ _ fun MStar hMStar ↦ ?_
  have hxDataCleanN : IsCleanLTITrajectory lti.A lti.B N uData xData :=
    fun t ht ↦ hxDataClean t (by omega)
  have h1 := etcStage1_and_transient_bound (xRollouts := xRollouts)
    hab hw hc hL hNpos hHalfT hM huRad uData hMStar
  have hTsPos : 0 < T_s := Nat.mul_pos hNpos hI₀
  have h2 := etcStage2_uniform_bound (c := fun s ↦ c (T_s + s)) (T := T) (T₂ := T - T_s)
    (uCleanIn := uData)
    hab ⟨hw.1, fun s ↦ hw.2 (T_s + s)⟩
    ⟨hc.1, fun s u x ↦ hc.2.1 (T_s + s) u x, fun s ↦ hc.2.2 (T_s + s)⟩
    hL2 hN (by omega) (Nat.sub_le T T_s) (by omega) hM
    huData hxData0 hxDataCleanN hpe hδHalf hSmall hC3 hRadius hMStar
  dsimp only at h1 h2
  refine (h1.trans (add_le_add_right h2
    (etcTransientConstant G D ρ ε ‖lti.B‖ L m +
      etcStage1StepConstant G D ρ ε ‖lti.B‖ L m * ↑(N * I₀)))).trans_eq ?_
  rw [Nat.cast_sub (by omega)]
  dsimp only [T_s, σ_min_inv, δ_d]
  ring

private lemma estErrorBound_le_mul_sqrt_div {C₁ C₂ ρ ε normB δ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hρ : ρ < 1) (hε : 0 ≤ ε) (hB : 0 ≤ normB) (hδ : 0 < δ)
    {m n N I₀ : ℕ} (hN : 0 < N) (hI₀ : 0 < I₀) :
    estErrorBound C₁ C₂ ρ ε normB m n N I₀ δ ≤
      ((C₁ * ε * Real.sqrt N * (Real.sqrt (m * N) + Real.sqrt (n * N) + 1) +
        C₂ * normB * (N : ℝ) * (Real.sqrt (m * N) + 1)) / (1 - ρ)) *
        Real.sqrt N * (1 + δ) / Real.sqrt (N * I₀) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hNPosR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hI₀Pos : (0 : ℝ) < I₀ := Nat.cast_pos.mpr hI₀
  have h1 : Real.sqrt ((m : ℝ) * (N : ℝ)) + Real.sqrt ((n : ℝ) * (N : ℝ)) + δ ≤
      (Real.sqrt ((m : ℝ) * (N : ℝ)) + Real.sqrt ((n : ℝ) * (N : ℝ)) + 1) * (1 + δ) := by
    nlinarith [Real.sqrt_nonneg ((m : ℝ) * (N : ℝ)), Real.sqrt_nonneg ((n : ℝ) * (N : ℝ))]
  have h2 : Real.sqrt ((m : ℝ) * (N : ℝ)) + δ ≤
      (Real.sqrt ((m : ℝ) * (N : ℝ)) + 1) * (1 + δ) := by
    nlinarith [Real.sqrt_nonneg ((m : ℝ) * (N : ℝ))]
  have hnum : C₁ * ε * Real.sqrt N * (Real.sqrt (m * N) + Real.sqrt (n * N) + δ) +
      C₂ * normB * (N : ℝ) * (Real.sqrt (m * N) + δ) ≤
      (C₁ * ε * Real.sqrt N * (Real.sqrt (m * N) + Real.sqrt (n * N) + 1) +
        C₂ * normB * (N : ℝ) * (Real.sqrt (m * N) + 1)) * (1 + δ) := by
    have ha : 0 ≤ C₁ * ε * Real.sqrt N := by positivity
    have hb : 0 ≤ C₂ * normB * (N : ℝ) := by positivity
    have htermA : C₁ * ε * Real.sqrt N * (Real.sqrt (m * N) + Real.sqrt (n * N) + δ) ≤
        C₁ * ε * Real.sqrt N * ((Real.sqrt (m * N) + Real.sqrt (n * N) + 1) * (1 + δ)) :=
      mul_le_mul_of_nonneg_left h1 ha
    have htermB : C₂ * normB * (N : ℝ) * (Real.sqrt (m * N) + δ) ≤
        C₂ * normB * (N : ℝ) * ((Real.sqrt (m * N) + 1) * (1 + δ)) :=
      mul_le_mul_of_nonneg_left h2 hb
    linarith [show (C₁ * ε * Real.sqrt N * (Real.sqrt (m * N) + Real.sqrt (n * N) + 1) +
        C₂ * normB * (N : ℝ) * (Real.sqrt (m * N) + 1)) * (1 + δ) =
      C₁ * ε * Real.sqrt N * ((Real.sqrt (m * N) + Real.sqrt (n * N) + 1) * (1 + δ)) +
        C₂ * normB * (N : ℝ) * ((Real.sqrt (m * N) + 1) * (1 + δ)) by ring]
  have hsqrtTs : Real.sqrt ((N : ℝ) * (I₀ : ℝ)) = Real.sqrt N * Real.sqrt I₀ :=
    Real.sqrt_mul (Nat.cast_nonneg N) I₀
  calc estErrorBound C₁ C₂ ρ ε normB m n N I₀ δ
      = (C₁ * ε * Real.sqrt N * (Real.sqrt (m * N) + Real.sqrt (n * N) + δ) +
          C₂ * normB * (N : ℝ) * (Real.sqrt (m * N) + δ)) /
          ((1 - ρ) * Real.sqrt I₀) := by rw [estErrorBound_def]
    _ ≤ ((C₁ * ε * Real.sqrt N * (Real.sqrt (m * N) + Real.sqrt (n * N) + 1) +
          C₂ * normB * (N : ℝ) * (Real.sqrt (m * N) + 1)) * (1 + δ)) /
          ((1 - ρ) * Real.sqrt I₀) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = ((C₁ * ε * Real.sqrt N * (Real.sqrt (m * N) + Real.sqrt (n * N) + 1) +
          C₂ * normB * (N : ℝ) * (Real.sqrt (m * N) + 1)) / (1 - ρ)) *
          Real.sqrt N * (1 + δ) / Real.sqrt (N * I₀) := by
        rw [hsqrtTs]
        field_simp [h1ρ.ne', Real.sqrt_ne_zero'.mpr hNPosR, Real.sqrt_ne_zero'.mpr hI₀Pos]

private lemma etcMinExplorationSteps_bounds {C₁ C₂ ρ ε normB D σ_min_inv normHux δ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε : 0 ≤ ε) (hB : 0 ≤ normB) (hD : 0 < D) (hσ : 0 ≤ σ_min_inv)
    (hHux : 0 ≤ normHux) (hδ : 0 < δ) {L m n N I₀ : ℕ}
    (hL2 : 2 ≤ L) (hN : 0 < N) (hI₀ : 0 < I₀)
    (hExpMin : etcMinExplorationSteps C₁ C₂ ρ ε normB D σ_min_inv normHux δ L m n N ≤
      ((N * I₀ : ℕ) : ℝ)) :
    let h : ℝ := (N : ℝ) + (N : ℝ) * normB / (1 - ρ)
    let C_H : ℝ := hankelPredictorConstant h σ_min_inv
    let C₃ : ℝ := stage2ErrorConstantC3 ρ normB D h σ_min_inv L
    let δ_est : ℝ := estErrorBound C₁ C₂ ρ ε normB m n N I₀ δ
    δ_est ≤ 1 / 2 ∧
    (2 * normHux * δ_est + δ_est ^ 2) * σ_min_inv ≤ 1 / 2 ∧
    δ_est ≤ C₃ ∧
    C_H * δ_est ≤ (1 - ρ ^ (L - 1)) / 4 := by
  intro h C_H C₃ δ_est
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hPowLt : ρ ^ (L - 1) < 1 := pow_lt_one₀ hρ0 hρ1 (by omega)
  have h1ρPow : 0 < 1 - ρ ^ (L - 1) := sub_pos.mpr hPowLt
  have hC3pos : 0 < C₃ := by
    dsimp [C₃, h]; rw [stage2ErrorConstantC3_def, stage2PinvBound_def]; positivity
  have hCHnn : 0 ≤ C_H := by
    dsimp [C_H, h]; rw [hankelPredictorConstant_def]; positivity
  let Cx0 : ℝ :=
    (C₁ * ε * Real.sqrt N * (Real.sqrt (m * N) + Real.sqrt (n * N) + 1) +
      C₂ * normB * (N : ℝ) * (Real.sqrt (m * N) + 1)) / (1 - ρ)
  let B_est : ℝ := Cx0 * Real.sqrt N * (1 + δ)
  have hBnn : 0 ≤ B_est := by dsimp [B_est, Cx0]; positivity
  have hTsPos : (0 : ℝ) < ((N * I₀ : ℕ) : ℝ) := by positivity
  have hSqrtTsPos : 0 < Real.sqrt ((N * I₀ : ℕ) : ℝ) := Real.sqrt_pos.mpr hTsPos
  have hδLe : δ_est ≤ B_est / Real.sqrt ((N * I₀ : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul] using
      estErrorBound_le_mul_sqrt_div hC₁ hC₂ hρ1 hε hB hδ hN hI₀
  have hδnn : 0 ≤ δ_est := by
    dsimp [δ_est]; rw [estErrorBound_def]; positivity
  have h1 : (2 * B_est) ^ 2 ≤ ((N * I₀ : ℕ) : ℝ) :=
    (le_max_left _ _).trans hExpMin
  have h2 : (4 * (2 * normHux + 1) * σ_min_inv * B_est) ^ 2 ≤ ((N * I₀ : ℕ) : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hExpMin
  have h3 : (B_est / C₃) ^ 2 ≤ ((N * I₀ : ℕ) : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hExpMin
  have h4 : (4 * C_H * B_est / (1 - ρ ^ (L - 1))) ^ 2 ≤ ((N * I₀ : ℕ) : ℝ) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hExpMin
  have h1s : 2 * B_est ≤ Real.sqrt ((N * I₀ : ℕ) : ℝ) := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at this
  have h2s : 4 * (2 * normHux + 1) * σ_min_inv * B_est ≤ Real.sqrt ((N * I₀ : ℕ) : ℝ) := by
    have := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (by positivity)] at this
  have h3s : B_est / C₃ ≤ Real.sqrt ((N * I₀ : ℕ) : ℝ) := by
    have := Real.sqrt_le_sqrt h3
    rwa [Real.sqrt_sq (by positivity)] at this
  have h4s : 4 * C_H * B_est / (1 - ρ ^ (L - 1)) ≤ Real.sqrt ((N * I₀ : ℕ) : ℝ) := by
    have := Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_sq (by positivity)] at this
  have hδHalf : δ_est ≤ 1 / 2 := by
    calc δ_est ≤ B_est / Real.sqrt ((N * I₀ : ℕ) : ℝ) := hδLe
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hSqrtTsPos (by norm_num)]; linarith
  have hSmall : (2 * normHux * δ_est + δ_est ^ 2) * σ_min_inv ≤ 1 / 2 := by
    have hq : 2 * normHux * δ_est + δ_est ^ 2 ≤ (2 * normHux + 1) * δ_est := by nlinarith
    have hm : (2 * normHux + 1) * δ_est * σ_min_inv ≤ 1 / 4 := by
      calc (2 * normHux + 1) * δ_est * σ_min_inv
          ≤ (2 * normHux + 1) * (B_est / Real.sqrt ((N * I₀ : ℕ) : ℝ)) * σ_min_inv := by gcongr
        _ = (2 * normHux + 1) * σ_min_inv * B_est / Real.sqrt ((N * I₀ : ℕ) : ℝ) := by ring
        _ ≤ 1 / 4 := by rw [div_le_div_iff₀ hSqrtTsPos (by norm_num)]; linarith
    have hmul := mul_le_mul_of_nonneg_right hq hσ
    linarith
  have hC3 : δ_est ≤ C₃ := by
    calc δ_est ≤ B_est / Real.sqrt ((N * I₀ : ℕ) : ℝ) := hδLe
      _ ≤ C₃ := by
          rw [div_le_iff₀ hSqrtTsPos]
          rw [div_le_iff₀ hC3pos] at h3s
          linarith
  have hRad : C_H * δ_est ≤ (1 - ρ ^ (L - 1)) / 4 := by
    calc C_H * δ_est ≤ C_H * (B_est / Real.sqrt ((N * I₀ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hδLe hCHnn
      _ = C_H * B_est / Real.sqrt ((N * I₀ : ℕ) : ℝ) := by ring
      _ ≤ (1 - ρ ^ (L - 1)) / 4 := by
          rw [div_le_div_iff₀ hSqrtTsPos (by norm_num)]
          rw [div_le_iff₀ h1ρPow] at h4s
          linarith
  exact ⟨hδHalf, hSmall, hC3, hRad⟩

private lemma etcHighProb_algebra_combine {C₁ C₂ G D ρ ε normB σ_min_inv δ δ_d : ℝ}
    {L m n N I₀ T : ℕ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hG : 0 ≤ G) (hD : 0 ≤ D)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 ≤ ε) (hB : 0 ≤ normB) (hσ : 0 ≤ σ_min_inv)
    (hδ : 0 < δ) (hL2 : 2 ≤ L) (hN : 0 < N) (hI₀ : 0 < I₀) (hT : 0 < T) (hLeT : N * I₀ ≤ T)
    (hδLe : δ_d ≤ estErrorBound C₁ C₂ ρ ε normB m n N I₀ δ)
    (hSchedLow : (T : ℝ) ^ ((2 : ℝ) / 3) ≤ ((N * I₀ : ℕ) : ℝ))
    (hSchedHigh : ((N * I₀ : ℕ) : ℝ) ≤ 2 * (T : ℝ) ^ ((2 : ℝ) / 3)) :
    etcTransientConstant G D ρ ε normB L m +
      etcStage1StepConstant G D ρ ε normB L m * ((N * I₀ : ℕ) : ℝ) +
      etcUniformR1Constant G D ρ ε normB σ_min_inv L m n N * Real.sqrt (T - N * I₀) +
      etcUniformEstSlopeConstant G D ρ ε normB σ_min_inv L N * δ_d * ((T - N * I₀ : ℕ) : ℝ) ≤
    etcADACRegretConstant C₁ C₂ G D ρ ε normB σ_min_inv L m n N *
      ((1 + δ) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hTge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hPow23ge1 : (1 : ℝ) ≤ (T : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hTge1 (by norm_num)
  have hFactorGe1 : (1 : ℝ) ≤ (1 + δ) * (T : ℝ) ^ ((2 : ℝ) / 3) := by nlinarith
  set T_s : ℕ := N * I₀
  set T₂ : ℕ := T - T_s
  let Cx0 : ℝ :=
    (C₁ * ε * Real.sqrt N * (Real.sqrt (m * N) + Real.sqrt (n * N) + 1) +
      C₂ * normB * (N : ℝ) * (Real.sqrt (m * N) + 1)) / (1 - ρ)
  have hCx0nn : 0 ≤ Cx0 := by dsimp [Cx0]; positivity
  have hTsPosR : (0 : ℝ) < T_s := by dsimp [T_s]; positivity
  have hδEstBound : estErrorBound C₁ C₂ ρ ε normB m n N I₀ δ ≤
      Cx0 * Real.sqrt N * (1 + δ) / Real.sqrt T_s := by
    simpa only [T_s, Nat.cast_mul] using
      estErrorBound_le_mul_sqrt_div (normB := normB) (m := m) (n := n)
        hC₁ hC₂ hρ1 hε hB hδ hN hI₀
  have h5num : 0 < normB * (L : ℝ) * D + 1 - ρ := by
    have : 0 < normB * (L : ℝ) * D + (1 - ρ) := by positivity
    linarith
  have hTransNN : 0 ≤ etcTransientConstant G D ρ ε normB L m := by
    dsimp [etcTransientConstant]; rw [stage2StateBoundC5_def]; positivity
  have hStage1NN : 0 ≤ etcStage1StepConstant G D ρ ε normB L m := by
    dsimp [etcStage1StepConstant]; rw [stage2StateBoundC5_def]; positivity
  have hPowNN : 0 ≤ ρ ^ (L - 1) := pow_nonneg hρ0 (L - 1)
  have hPowLt : ρ ^ (L - 1) < 1 := pow_lt_one₀ hρ0 hρ1 (by omega)
  have h1rUnif : 0 < 1 - (3 + ρ ^ (L - 1)) / 4 := by linarith
  have hC4UnifNN : 0 ≤ stage2ErrorConstantC4 ρ ε normB D
      ((N : ℝ) + (N : ℝ) * normB / (1 - ρ)) σ_min_inv L := by
    rw [stage2ErrorConstantC4_def, stage2PinvBound_def]; positivity
  have hCHUnifNN : 0 ≤
      hankelPredictorConstant ((N : ℝ) + (N : ℝ) * normB / (1 - ρ)) σ_min_inv := by
    rw [hankelPredictorConstant_def]; positivity
  have hR1NN : 0 ≤ etcUniformR1Constant G D ρ ε normB σ_min_inv L m n N := by
    dsimp [etcUniformR1Constant]
    rw [stage2RegretR1Constant_def, stage2OGDGradBound_def]
    positivity
  have hEstSlopeNN : 0 ≤ etcUniformEstSlopeConstant G D ρ ε normB σ_min_inv L N := by
    dsimp [etcUniformEstSlopeConstant]; rw [stage2RegretR2Constant_def]
    positivity
  have hHor : (T_s : ℝ) ≤ 2 * ((1 + δ) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by
    have h1 : (T : ℝ) ^ ((2 : ℝ) / 3) ≤ (1 + δ) * (T : ℝ) ^ ((2 : ℝ) / 3) :=
      le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg T) _) (by linarith)
    linarith
  have hSamp : (T₂ : ℝ) ≤ Real.sqrt T_s * (T : ℝ) ^ ((2 : ℝ) / 3) := by
    have hSqrtLow : (T : ℝ) ^ ((1 : ℝ) / 3) ≤ Real.sqrt T_s := by
      have hSq : ((T : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 ≤ (Real.sqrt T_s) ^ 2 := by
        rw [Real.sq_sqrt hTsPosR.le, ← Real.rpow_natCast ((T : ℝ) ^ ((1 : ℝ) / 3)) 2,
          ← Real.rpow_mul (Nat.cast_nonneg T)]
        norm_num
        exact hSchedLow
      exact (sq_le_sq₀ (Real.rpow_nonneg (Nat.cast_nonneg T) _) (Real.sqrt_nonneg _)).mp hSq
    calc (T₂ : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T T_s
      _ = (T : ℝ) ^ ((1 : ℝ) / 3 + (2 : ℝ) / 3) := by norm_num
      _ = (T : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) :=
          Real.rpow_add (Nat.cast_pos.mpr hT) _ _
      _ ≤ Real.sqrt T_s * (T : ℝ) ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hSqrtLow (Real.rpow_nonneg (Nat.cast_nonneg T) _)
  have hT1 : etcTransientConstant G D ρ ε normB L m ≤
      etcTransientConstant G D ρ ε normB L m * ((1 + δ) * (T : ℝ) ^ ((2 : ℝ) / 3)) :=
    le_mul_of_one_le_right hTransNN hFactorGe1
  have hT2 : etcStage1StepConstant G D ρ ε normB L m * (T_s : ℝ) ≤
      etcStage1StepConstant G D ρ ε normB L m * 2 *
        ((1 + δ) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hHor hStage1NN
  have hSqrtT2Le : Real.sqrt T₂ ≤ (1 + δ) * (T : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : Real.sqrt T₂ ≤ Real.sqrt T :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le T T_s)
    have h2 : Real.sqrt T = (T : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (T : ℝ)
    have h3 : (T : ℝ) ^ ((1 : ℝ) / 2) ≤ (T : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hTge1 (by norm_num)
    have h4 : (T : ℝ) ^ ((2 : ℝ) / 3) ≤ (1 + δ) * (T : ℝ) ^ ((2 : ℝ) / 3) :=
      le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg T) _) (by linarith)
    linarith
  have hT3 : etcUniformR1Constant G D ρ ε normB σ_min_inv L m n N * Real.sqrt T₂ ≤
      etcUniformR1Constant G D ρ ε normB σ_min_inv L m n N *
        ((1 + δ) * (T : ℝ) ^ ((2 : ℝ) / 3)) :=
    mul_le_mul_of_nonneg_left hSqrtT2Le hR1NN
  have hT4 : etcUniformEstSlopeConstant G D ρ ε normB σ_min_inv L N * δ_d * (T₂ : ℝ) ≤
      etcUniformEstSlopeConstant G D ρ ε normB σ_min_inv L N * Cx0 *
        Real.sqrt N * ((1 + δ) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by
    have hδT₂ : δ_d * (T₂ : ℝ) ≤
        Cx0 * Real.sqrt N * ((1 + δ) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by
      calc δ_d * (T₂ : ℝ) ≤ estErrorBound C₁ C₂ ρ ε normB m n N I₀ δ * (T₂ : ℝ) :=
            mul_le_mul_of_nonneg_right hδLe (Nat.cast_nonneg T₂)
        _ ≤ (Cx0 * Real.sqrt N * (1 + δ) / Real.sqrt T_s) *
              (Real.sqrt T_s * (T : ℝ) ^ ((2 : ℝ) / 3)) :=
            mul_le_mul hδEstBound hSamp (Nat.cast_nonneg T₂) (by positivity)
        _ = Cx0 * Real.sqrt N * ((1 + δ) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by
            field_simp [Real.sqrt_ne_zero'.mpr hTsPosR]
    calc _ = etcUniformEstSlopeConstant G D ρ ε normB σ_min_inv L N * (δ_d * (T₂ : ℝ)) := by ring
      _ ≤ etcUniformEstSlopeConstant G D ρ ε normB σ_min_inv L N *
            (Cx0 * Real.sqrt N * ((1 + δ) * (T : ℝ) ^ ((2 : ℝ) / 3))) :=
          mul_le_mul_of_nonneg_left hδT₂ hEstSlopeNN
      _ = etcUniformEstSlopeConstant G D ρ ε normB σ_min_inv L N * Cx0 *
            Real.sqrt N * ((1 + δ) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by ring
  have hSumRhs :
      etcTransientConstant G D ρ ε normB L m +
        etcStage1StepConstant G D ρ ε normB L m * (T_s : ℝ) +
        etcUniformR1Constant G D ρ ε normB σ_min_inv L m n N * Real.sqrt T₂ +
        etcUniformEstSlopeConstant G D ρ ε normB σ_min_inv L N * δ_d * (T₂ : ℝ) ≤
      etcADACRegretConstant C₁ C₂ G D ρ ε normB σ_min_inv L m n N *
        ((1 + δ) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by
    dsimp [etcADACRegretConstant, Cx0]
    linarith
  have hT2Eq : ((T - N * I₀ : ℕ) : ℝ) = (T₂ : ℝ) := rfl
  have hSqrtT2Cast : Real.sqrt ((T : ℝ) - (N : ℝ) * (I₀ : ℝ)) = Real.sqrt (T₂ : ℝ) := by
    dsimp [T₂, T_s]
    rw [Nat.cast_sub hLeT, Nat.cast_mul]
  rw [hT2Eq, hSqrtT2Cast]
  exact hSumRhs

/-- Theorem 3 (`paper.tex:422-427`, `\label{thm: final result}`): under controllability and
$(1, \rho)$-stability of $(A, B)$, bounded disturbances, smooth convex globally Lipschitz stage
costs, horizon regime `IsHorizonRegime m n L N T`, persistently exciting clean reference
trajectory $(u^d, x^d)$ of order $L + 2n$, and Explore-Then-Commit exploration length
$T_s = N I_0 \in [T^{2/3}, 2 T^{2/3}]$ above `etcMinExplorationSteps`, Algorithm 4
(`etcADACPolicy`) achieves
$\mathrm{rgt}_T(\mathcal{A}, \Pi^{\mathrm{ADAC}}) \le C_{\mathrm{reg}}(1 + \delta) T^{2/3}$
with probability at least $1 - 4\exp(-\delta^2)$ for universal constants $C_1, C_2 > 0$. -/
theorem etcADACPolicy_regret_high_prob :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n m I₀ L N T : ℕ} {lti : LTIMatrices n m}
        {c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
        {w : ℕ → Fin n → ℝ} {ρ ε D G : ℝ},
        IsControllableStable lti ρ →
        IsBoundedDisturbance w ε →
        IsAdversarialConvexCost c G →
        IsHorizonRegime m n L N T →
        2 ≤ L → 0 < I₀ → 2 * (N * I₀) ≤ T →
        ∀ {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)},
          (hM : IsConvexControllerSet L Mset D) →
          ∀ {uRollouts : Ω → Fin I₀ → ℕ → Fin m → ℝ}
            {wRollouts : Ω → Fin I₀ → ℕ → Fin n → ℝ}
            {xRollouts : Ω → Fin I₀ → ℕ → Fin n → ℝ},
            (∀ (k : Fin I₀) (t : Fin N) (j : Fin m), Measurable (fun ω ↦ uRollouts ω k t.1 j)) →
            (∀ (k : Fin I₀) (t : Fin N) (r : Fin n), Measurable (fun ω ↦ wRollouts ω k t.1 r)) →
            iIndepFun
              (fun idx : Fin I₀ × Fin N × Fin m ↦ fun ω ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2) P →
            (∀ (k : Fin I₀) (t : Fin N) (j : Fin m),
              (∀ ω, uRollouts ω k t.1 j ∈ ({-1, 1} : Set ℝ)) ∧ ∫ ω, uRollouts ω k t.1 j ∂P = 0) →
            IndepFun
              (fun ω (idx : Fin I₀ × Fin N × Fin m) ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2)
              (fun ω (idx : Fin I₀ × Fin N × Fin n) ↦ wRollouts ω idx.1 idx.2.1.1 idx.2.2) P →
            (∀ ω, ∀ k : Fin I₀, IsBoundedDisturbance (wRollouts ω k) ε) →
            (∀ ω, ∀ k : Fin I₀, xRollouts ω k 0 = 0) →
            (∀ ω, ∀ k : Fin I₀, ∀ t : ℕ,
              xRollouts ω k (t + 1) =
                lti.A *ᵥ xRollouts ω k t + lti.B *ᵥ uRollouts ω k t + wRollouts ω k t) →
            ∀ {uData : ℕ → Fin m → ℝ} {xData : ℕ → Fin n → ℝ},
              (∑ t : Fin N, euclideanVecNorm (uData t.1) ^ 2 ≤ 1) →
              xData 0 = 0 →
              IsCleanLTITrajectory lti.A lti.B (N + 1) uData xData →
              IsSeqPersistentlyExciting (L + 2 * n) N uData →
              ∀ {δ : ℝ}, 0 < δ →
                ∀ {hL : 0 < L} {hNpos : 0 < N},
                  let σ_min_inv : ℝ := ‖((hankelStackedUI L N hL uData xData) *
                    (hankelStackedUI L N hL uData xData)ᵀ)⁻¹‖
                  etcMinExplorationSteps C₁ C₂ ρ ε ‖lti.B‖ D σ_min_inv
                      ‖hankelStackedUI L N hL uData xData‖ δ L m n N ≤ ((N * I₀ : ℕ) : ℝ) →
                    (T : ℝ) ^ ((2 : ℝ) / 3) ≤ ((N * I₀ : ℕ) : ℝ) →
                    ((N * I₀ : ℕ) : ℝ) ≤ 2 * (T : ℝ) ^ ((2 : ℝ) / 3) →
                    P.real {ω |
                      etcADACRegretConstant C₁ C₂ G D ρ ε ‖lti.B‖ σ_min_inv L m n N *
                        ((1 + δ) * (T : ℝ) ^ ((2 : ℝ) / 3)) <
                      policyRegret c
                        (etcADACPolicy lti c w T I₀ L N hL hNpos hM G
                          (uRollouts ω) (xRollouts ω) uData)
                        (noisyTrajectory lti 0
                          (etcADACPolicy lti c w T I₀ L N hL hNpos hM G
                            (uRollouts ω) (xRollouts ω) uData) w)
                        (adacTrajectorySet lti w Mset) T} ≤
                      4 * Real.exp (-δ ^ 2) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hProb⟩ := clean_trajectory_estimation_high_prob
  refine ⟨C₁, hC₁, C₂, hC₂, ?_⟩
  intro Ω _ P _ n m I₀ L N T lti c w ρ ε D G
    hab hw hc hreg hL2 hI₀ hHalfT Mset hM
    uRollouts wRollouts xRollouts
    huMeas hwMeas huIndep huRad huwIndep hwBound hx0 htraj
    uData xData huData hxData0 hxDataClean hpe δ hδ
    hL hNpos σ_min_inv hExpMin hSchedLow hSchedHigh
  have hN : L + 2 * n ≤ N := hreg.L_add_two_mul_le_N (by omega)
  have hmN : m ≤ N := by
    obtain ⟨_, _, hNle, _⟩ := hreg
    nlinarith
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hab.2.rho_lt_one
  have hDpos : 0 < D := hM.2.2.2.1
  have hGpos : 0 < G := hc.1
  have hε := hw.1
  have hTpos : 0 < T := by have := Nat.mul_pos hNpos hI₀; omega
  have hσnn : 0 ≤ σ_min_inv := norm_nonneg _
  let h : ℝ := (N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ)
  let C_H : ℝ := hankelPredictorConstant h σ_min_inv
  let δ_est : ℝ := estErrorBound C₁ C₂ ρ ε ‖lti.B‖ m n N I₀ δ
  have hCHnn : 0 ≤ C_H := by dsimp [C_H]; rw [hankelPredictorConstant_def]; positivity
  obtain ⟨hδHalfEst, hSmallEst, hC₃Est, hRadiusEst⟩ := etcMinExplorationSteps_bounds
    hC₁.le hC₂.le hab.2.rho_pos.le hab.2.rho_lt_one hε (norm_nonneg _) hDpos hσnn
    (norm_nonneg _) hδ hL2 hNpos hI₀ hExpMin
  have hSubEvent :
      {ω | etcADACRegretConstant C₁ C₂ G D ρ ε ‖lti.B‖ σ_min_inv L m n N *
          ((1 + δ) * (T : ℝ) ^ ((2 : ℝ) / 3)) <
        policyRegret c
          (etcADACPolicy lti c w T I₀ L N hL hNpos hM G (uRollouts ω) (xRollouts ω) uData)
          (noisyTrajectory lti 0
            (etcADACPolicy lti c w T I₀ L N hL hNpos hM G (uRollouts ω) (xRollouts ω) uData) w)
          (adacTrajectorySet lti w Mset) T} ⊆
      {ω | δ_est <
        euclideanVecNorm
          (stackTraj N (estimateCleanTrajectory N I₀ (xRollouts ω) (uRollouts ω) uData) -
            stackTraj N (fun t ↦ xData (t + 1)))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hnot
    have hδRawLe :
        euclideanVecNorm
          (stackTraj N (estimateCleanTrajectory N I₀ (xRollouts ω) (uRollouts ω) uData) -
            stackTraj N (fun t ↦ xData (t + 1))) ≤ δ_est := le_of_not_gt hnot
    set δ_d := euclideanVecNorm
      (stackTraj N (estimatedCleanTrajectory N I₀ (xRollouts ω) (uRollouts ω) uData) -
        stackTraj N xData)
    have hδLe : δ_d ≤ δ_est :=
      (euclideanVecNorm_stackTraj_estimatedCleanTrajectory_sub_le
        (xRollouts ω) (uRollouts ω) uData hxData0).trans hδRawLe
    have hSmallω :
        (2 * ‖hankelStackedUI L N hL uData xData‖ * δ_d + δ_d ^ 2) * σ_min_inv ≤ 1 / 2 := by
      have hquad : 2 * ‖hankelStackedUI L N hL uData xData‖ * δ_d + δ_d ^ 2 ≤
          2 * ‖hankelStackedUI L N hL uData xData‖ * δ_est + δ_est ^ 2 := by
        have hδnn : 0 ≤ δ_d := euclideanVecNorm_nonneg _
        nlinarith only [hδLe, hδnn, norm_nonneg (hankelStackedUI L N hL uData xData)]
      exact (mul_le_mul_of_nonneg_right hquad hσnn).trans hSmallEst
    have hDet := etcADACPolicy_regret_bound_of_estError hab hw hc hL2 hN hI₀ hHalfT hM
      (fun k t j ↦ by rcases (huRad k t j).1 ω with h | h <;> simp [h])
      huData hxData0 hxDataClean hpe
      (hδLe.trans hδHalfEst) hSmallω (hδLe.trans hC₃Est)
      ((mul_le_mul_of_nonneg_left hδLe hCHnn).trans hRadiusEst)
    have hComb := etcHighProb_algebra_combine hC₁.le hC₂.le hGpos.le hDpos.le
      hab.2.rho_pos.le hab.2.rho_lt_one hε (norm_nonneg _) hσnn hδ hL2 hNpos hI₀ hTpos
      (by omega) hδLe hSchedLow hSchedHigh
    dsimp only at hDet hComb
    rw [Nat.cast_mul] at hDet hComb
    linarith
  exact (measureReal_mono hSubEvent (measure_ne_top P _)).trans
    (hProb hab.2 hNpos hI₀ hmN huMeas hwMeas huIndep huRad huwIndep hwBound hx0 htraj
      huData hxData0 hxDataClean hδ)

private lemma exists_etc_horizon_expMin_aux
    {C₁ C₂ ρ ε normB D σ_min_inv normHux δ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε : 0 ≤ ε) (hB : 0 ≤ normB) (hD : 0 < D) (hσ : 0 < σ_min_inv)
    (hHux : 0 ≤ normHux) (hδ : 0 < δ) {m n L N : ℕ}
    (hL2 : 2 ≤ L) (hN1 : (1 : ℝ) ≤ (N : ℝ)) (hN2 : (2 : ℝ) ≤ (N : ℝ)) (hNL : (L : ℝ) ≤ (N : ℝ)) :
    let cH_scale : ℝ := 1 + normB / (1 - ρ)
    let c_CH : ℝ := 18 * cH_scale ^ 3 * (σ_min_inv + 1) ^ 2
    let c_invC3 : ℝ :=
      (48 * cH_scale ^ 2 * (σ_min_inv + 1) ^ 2 * ((normB + 1) * D + 1) + 1) / (1 - ρ) ^ 3
    let c_x0 : ℝ :=
      (C₁ * ε * ((m : ℝ) + (n : ℝ) + 3) + C₂ * normB * ((m : ℝ) + 1) ^ 2) / (1 - ρ)
    let c_B : ℝ := c_x0 * (1 + δ)
    let K_poly : ℝ :=
      max ((2 * c_B) ^ 2) (max ((4 * (2 * normHux + 1) * σ_min_inv * c_B) ^ 2)
        (max ((c_B * c_invC3) ^ 2) ((4 * c_CH * c_B / (1 - ρ)) ^ 2)))
    etcMinExplorationSteps C₁ C₂ ρ ε normB D σ_min_inv normHux δ L m n N ≤
      K_poly * (N : ℝ) ^ 14 := by
  intro cH_scale c_CH c_invC3 c_x0 c_B K_poly
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hcH_pos : 0 < cH_scale := by dsimp [cH_scale]; positivity
  dsimp [etcMinExplorationSteps]
  set h : ℝ := (N : ℝ) + (N : ℝ) * normB / (1 - ρ)
  set C_H : ℝ := hankelPredictorConstant h σ_min_inv
  set C₃ : ℝ := stage2ErrorConstantC3 ρ normB D h σ_min_inv L
  set Cx0 : ℝ :=
    (C₁ * ε * Real.sqrt N * (Real.sqrt (m * N) + Real.sqrt (n * N) + 1) +
      C₂ * normB * (N : ℝ) * (Real.sqrt (m * N) + 1)) / (1 - ρ)
  set B_est : ℝ := Cx0 * Real.sqrt N * (1 + δ)
  have hh_eq : h = cH_scale * (N : ℝ) := by dsimp [h, cH_scale]; ring
  have hcH_ge1 : 1 ≤ cH_scale := by
    dsimp [cH_scale]; linarith [show 0 ≤ normB / (1 - ρ) by positivity]
  have hcHN_ge1 : 1 ≤ cH_scale * (N : ℝ) := one_le_mul_of_one_le_of_one_le hcH_ge1 hN1
  have hh_ge1 : 1 ≤ h := by rw [hh_eq]; exact hcHN_ge1
  have h2h1_le : 2 * h + 1 ≤ 3 * cH_scale * (N : ℝ) := by rw [hh_eq]; linarith only [hcHN_ge1]
  have h1_2h1_sig :
      1 + (2 * h + 1) * σ_min_inv ≤ 6 * cH_scale * (N : ℝ) * (σ_min_inv + 1) := by
    calc 1 + (2 * h + 1) * σ_min_inv
        ≤ 3 * cH_scale * (N : ℝ) * 1 + (3 * cH_scale * (N : ℝ)) * (σ_min_inv + 1) := by
          gcongr <;> linarith only [hcHN_ge1]
      _ = 3 * cH_scale * (N : ℝ) * (σ_min_inv + 2) := by ring
      _ ≤ 3 * cH_scale * (N : ℝ) * (2 * (σ_min_inv + 1)) := by gcongr; linarith only [hσ]
      _ = 6 * cH_scale * (N : ℝ) * (σ_min_inv + 1) := by ring
  have hCH_le : C_H ≤ c_CH * (N : ℝ) ^ 3 := by
    dsimp [C_H, c_CH]; rw [hankelPredictorConstant_def]
    have hh_sq : h ≤ h ^ 2 := by simpa using pow_le_pow_right₀ hh_ge1 (show 1 ≤ 2 by decide)
    have hquad5 : 2 * h ^ 2 + 2 * h + 1 ≤ 5 * (cH_scale * (N : ℝ)) ^ 2 := by
      rw [← hh_eq]; linarith only [hh_ge1, hh_sq]
    have h1sq : 1 ≤ (cH_scale * (N : ℝ)) ^ 2 :=
      pow_le_pow_right₀ hcHN_ge1 (show 0 ≤ 2 by decide)
    have hbrac6 : 1 + (2 * h ^ 2 + 2 * h + 1) * σ_min_inv ≤
        6 * (cH_scale * (N : ℝ)) ^ 2 * (σ_min_inv + 1) := by
      calc 1 + (2 * h ^ 2 + 2 * h + 1) * σ_min_inv
          ≤ (cH_scale * (N : ℝ)) ^ 2 + (5 * (cH_scale * (N : ℝ)) ^ 2) * (σ_min_inv + 1) := by
            gcongr; linarith only [h1sq, hquad5]
        _ = (cH_scale * (N : ℝ)) ^ 2 * (5 * σ_min_inv + 6) := by ring
        _ ≤ (cH_scale * (N : ℝ)) ^ 2 * (6 * (σ_min_inv + 1)) := by gcongr; linarith only [hσ]
        _ = 6 * (cH_scale * (N : ℝ)) ^ 2 * (σ_min_inv + 1) := by ring
    calc (2 * h + 1) * σ_min_inv * (1 + (2 * h ^ 2 + 2 * h + 1) * σ_min_inv)
        ≤ (3 * cH_scale * (N : ℝ)) * (σ_min_inv + 1) *
            (6 * (cH_scale * (N : ℝ)) ^ 2 * (σ_min_inv + 1)) := by gcongr; linarith only []
      _ = 18 * cH_scale ^ 3 * (σ_min_inv + 1) ^ 2 * (N : ℝ) ^ 3 := by ring
  have hC3pos : 0 < C₃ := by
    dsimp [C₃]; rw [stage2ErrorConstantC3_def, stage2PinvBound_def]; positivity
  have hinvC3_le : 1 / C₃ ≤ c_invC3 * (N : ℝ) ^ 4 := by
    dsimp [C₃, c_invC3]
    rw [stage2ErrorConstantC3_def, one_div_div, stage2PinvBound_def, div_le_iff₀ (by positivity)]
    have hdiv_cancel :
        (48 * cH_scale ^ 2 * (σ_min_inv + 1) ^ 2 * ((normB + 1) * D + 1) + 1) / (1 - ρ) ^ 3 *
            (N : ℝ) ^ 4 * (1 - ρ) ^ 3 =
          (48 * cH_scale ^ 2 * (σ_min_inv + 1) ^ 2 * ((normB + 1) * D + 1) + 1) *
            (N : ℝ) ^ 4 := by field_simp [h1ρ.ne']
    rw [hdiv_cancel]
    have hpinv : (h + 1 / 2) * σ_min_inv * (1 + (2 * h + 1) * σ_min_inv) ≤
        12 * cH_scale ^ 2 * (σ_min_inv + 1) ^ 2 * (N : ℝ) ^ 2 := by
      have ha : h + 1 / 2 ≤ 2 * cH_scale * (N : ℝ) := by rw [hh_eq]; linarith only [hcHN_ge1]
      calc (h + 1 / 2) * σ_min_inv * (1 + (2 * h + 1) * σ_min_inv)
          ≤ (2 * cH_scale * (N : ℝ)) * (σ_min_inv + 1) *
              (6 * cH_scale * (N : ℝ) * (σ_min_inv + 1)) := by gcongr; linarith only []
        _ = 12 * cH_scale ^ 2 * (σ_min_inv + 1) ^ 2 * (N : ℝ) ^ 2 := by ring
    have hLfac : (1 - ρ) * ((L : ℝ) ^ 2 * D + 1) + normB * (L : ℝ) * D ≤
        ((normB + 1) * D + 1) * (N : ℝ) ^ 2 := by
      have hL2N2 : (L : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) L) hNL 2
      have h1N2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := pow_le_pow_right₀ hN1 (show 0 ≤ 2 by decide)
      have hLN2 : (L : ℝ) ≤ (N : ℝ) ^ 2 :=
        hNL.trans (by simpa using pow_le_pow_right₀ hN1 (show 1 ≤ 2 by decide))
      calc (1 - ρ) * ((L : ℝ) ^ 2 * D + 1) + normB * (L : ℝ) * D
          ≤ 1 * ((N : ℝ) ^ 2 * D + (N : ℝ) ^ 2) + normB * (N : ℝ) ^ 2 * D := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul (by linarith only [hρ0]) (by gcongr) (by positivity) zero_le_one
            · have h1 : normB * (L : ℝ) * D = normB * D * (L : ℝ) := by ring
              have h2 : normB * (N : ℝ) ^ 2 * D = normB * D * (N : ℝ) ^ 2 := by ring
              rw [h1, h2]; exact mul_le_mul_of_nonneg_left hLN2 (by positivity)
        _ = ((normB + 1) * D + 1) * (N : ℝ) ^ 2 := by ring
    have h1N4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (show 0 ≤ 4 by decide)
    calc 2 * ((h + 1 / 2) * σ_min_inv * (1 + (2 * h + 1) * σ_min_inv)) * (1 + ρ) *
          ((1 - ρ) * ((L : ℝ) ^ 2 * D + 1) + normB * (L : ℝ) * D) + 1
        ≤ 2 * (12 * cH_scale ^ 2 * (σ_min_inv + 1) ^ 2 * (N : ℝ) ^ 2) * 2 *
            (((normB + 1) * D + 1) * (N : ℝ) ^ 2) + (N : ℝ) ^ 4 := by
          gcongr; linarith only [hρ1]
      _ = (48 * cH_scale ^ 2 * (σ_min_inv + 1) ^ 2 * ((normB + 1) * D + 1) + 1) *
            (N : ℝ) ^ 4 := by ring
  have hBest_le : B_est ≤ c_B * (N : ℝ) ^ 3 := by
    have hsqrt_le : ∀ x : ℝ, 0 ≤ x → Real.sqrt x ≤ x + 1 := fun x hx ↦
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hx]⟩
    have hsqrtN : Real.sqrt (N : ℝ) ≤ (N : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg N, by nlinarith only [hN1]⟩
    have hsm : Real.sqrt ((m : ℝ) * (N : ℝ)) + 1 ≤ ((m : ℝ) + 1) * (N : ℝ) := by
      have h1 := hsqrt_le ((m : ℝ) * (N : ℝ)) (by positivity); linarith only [h1, hN2]
    have hsn : Real.sqrt ((n : ℝ) * (N : ℝ)) + 1 ≤ ((n : ℝ) + 1) * (N : ℝ) := by
      have h1 := hsqrt_le ((n : ℝ) * (N : ℝ)) (by positivity); linarith only [h1, hN2]
    have hCx0_le : Cx0 ≤ c_x0 * (N : ℝ) ^ 2 := by
      dsimp [Cx0, c_x0]; rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ h1ρ.le
      have ha :
          Real.sqrt N * (Real.sqrt ((m : ℝ) * (N : ℝ)) + Real.sqrt ((n : ℝ) * (N : ℝ)) + 1) ≤
            ((m : ℝ) + (n : ℝ) + 3) * (N : ℝ) ^ 2 := by
        have hsum1 :
            Real.sqrt ((m : ℝ) * (N : ℝ)) + Real.sqrt ((n : ℝ) * (N : ℝ)) + 1 ≤
              ((m : ℝ) + 1) * (N : ℝ) + ((n : ℝ) + 1) * (N : ℝ) := by linarith only [hsm, hsn]
        calc Real.sqrt N * (Real.sqrt ((m : ℝ) * (N : ℝ)) + Real.sqrt ((n : ℝ) * (N : ℝ)) + 1)
            ≤ (N : ℝ) * (((m : ℝ) + 1) * (N : ℝ) + ((n : ℝ) + 1) * (N : ℝ)) :=
              mul_le_mul hsqrtN hsum1 (by positivity) (Nat.cast_nonneg N)
          _ = ((m : ℝ) + (n : ℝ) + 2) * (N : ℝ) ^ 2 := by ring
          _ ≤ ((m : ℝ) + (n : ℝ) + 3) * (N : ℝ) ^ 2 := by gcongr; norm_num
      have hb : (N : ℝ) * (Real.sqrt ((m : ℝ) * (N : ℝ)) + 1) ≤
          ((m : ℝ) + 1) ^ 2 * (N : ℝ) ^ 2 := by
        have hm1le : ((m : ℝ) + 1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        calc (N : ℝ) * (Real.sqrt ((m : ℝ) * (N : ℝ)) + 1)
            ≤ (N : ℝ) * (((m : ℝ) + 1) * (N : ℝ)) := by gcongr
          _ = ((m : ℝ) + 1) * (N : ℝ) ^ 2 := by ring
          _ ≤ ((m : ℝ) + 1) ^ 2 * (N : ℝ) ^ 2 := by gcongr
      calc C₁ * ε * Real.sqrt N *
              (Real.sqrt ((m : ℝ) * (N : ℝ)) + Real.sqrt ((n : ℝ) * (N : ℝ)) + 1) +
            C₂ * normB * (N : ℝ) * (Real.sqrt ((m : ℝ) * (N : ℝ)) + 1)
          = C₁ * ε *
              (Real.sqrt N *
                (Real.sqrt ((m : ℝ) * (N : ℝ)) + Real.sqrt ((n : ℝ) * (N : ℝ)) + 1)) +
              C₂ * normB * ((N : ℝ) * (Real.sqrt ((m : ℝ) * (N : ℝ)) + 1)) := by ring
        _ ≤ C₁ * ε * (((m : ℝ) + (n : ℝ) + 3) * (N : ℝ) ^ 2) +
              C₂ * normB * (((m : ℝ) + 1) ^ 2 * (N : ℝ) ^ 2) := by gcongr
        _ = (C₁ * ε * ((m : ℝ) + (n : ℝ) + 3) + C₂ * normB * ((m : ℝ) + 1) ^ 2) *
              (N : ℝ) ^ 2 := by ring
    dsimp [B_est, c_B]
    calc Cx0 * Real.sqrt (N : ℝ) * (1 + δ)
        ≤ (c_x0 * (N : ℝ) ^ 2) * (N : ℝ) * (1 + δ) := by gcongr
      _ = c_x0 * (1 + δ) * (N : ℝ) ^ 3 := by ring
  have hBest_nn : 0 ≤ B_est := by dsimp [B_est, Cx0]; positivity
  have hCH_nn : 0 ≤ C_H := by dsimp [C_H]; rw [hankelPredictorConstant_def]; positivity
  have h1N14 : ∀ p : ℕ, p ≤ 14 → (N : ℝ) ^ p ≤ (N : ℝ) ^ 14 := fun p hp ↦
    pow_le_pow_right₀ hN1 hp
  have hKnn : 0 ≤ K_poly := le_trans (sq_nonneg _) (le_max_left _ _)
  have hm1 : (2 * B_est) ^ 2 ≤ K_poly * (N : ℝ) ^ 14 := by
    calc (2 * B_est) ^ 2 ≤ (2 * (c_B * (N : ℝ) ^ 3)) ^ 2 := by gcongr
      _ = (2 * c_B) ^ 2 * ((N : ℝ) ^ 3) ^ 2 := by rw [← mul_assoc, mul_pow]
      _ = (2 * c_B) ^ 2 * (N : ℝ) ^ 6 := by rw [← pow_mul]
      _ ≤ K_poly * (N : ℝ) ^ 14 :=
          mul_le_mul (le_max_left _ _) (h1N14 6 (by decide)) (by positivity) hKnn
  have hm2 : (4 * (2 * normHux + 1) * σ_min_inv * B_est) ^ 2 ≤ K_poly * (N : ℝ) ^ 14 := by
    calc (4 * (2 * normHux + 1) * σ_min_inv * B_est) ^ 2
        ≤ (4 * (2 * normHux + 1) * σ_min_inv * (c_B * (N : ℝ) ^ 3)) ^ 2 := by gcongr
      _ = (4 * (2 * normHux + 1) * σ_min_inv * c_B) ^ 2 * ((N : ℝ) ^ 3) ^ 2 := by
          rw [← mul_assoc, mul_pow]
      _ = (4 * (2 * normHux + 1) * σ_min_inv * c_B) ^ 2 * (N : ℝ) ^ 6 := by rw [← pow_mul]
      _ ≤ K_poly * (N : ℝ) ^ 14 :=
          mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
            (h1N14 6 (by decide)) (by positivity) hKnn
  have hm3 : (B_est / C₃) ^ 2 ≤ K_poly * (N : ℝ) ^ 14 := by
    have hdiv : B_est / C₃ ≤ c_B * c_invC3 * (N : ℝ) ^ 7 := by
      rw [div_eq_mul_inv, ← one_div]
      calc B_est * (1 / C₃) ≤ (c_B * (N : ℝ) ^ 3) * (c_invC3 * (N : ℝ) ^ 4) :=
            mul_le_mul hBest_le hinvC3_le (by positivity) (by positivity)
        _ = c_B * c_invC3 * ((N : ℝ) ^ 3 * (N : ℝ) ^ 4) := by ring
        _ = c_B * c_invC3 * (N : ℝ) ^ 7 := by rw [← pow_add]
    have hK3 : (c_B * c_invC3) ^ 2 ≤ K_poly :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    calc (B_est / C₃) ^ 2 ≤ (c_B * c_invC3 * (N : ℝ) ^ 7) ^ 2 := by gcongr
      _ = (c_B * c_invC3) ^ 2 * ((N : ℝ) ^ 7) ^ 2 := by rw [mul_pow]
      _ = (c_B * c_invC3) ^ 2 * (N : ℝ) ^ 14 := by rw [← pow_mul]
      _ ≤ K_poly * (N : ℝ) ^ 14 :=
        mul_le_mul_of_nonneg_right hK3 (pow_nonneg (Nat.cast_nonneg N) 14)
  have hm4 : (4 * C_H * B_est / (1 - ρ ^ (L - 1))) ^ 2 ≤ K_poly * (N : ℝ) ^ 14 := by
    have hPowLe : ρ ^ (L - 1) ≤ ρ := by
      simpa using pow_le_pow_of_le_one hρ0 hρ1.le (show 1 ≤ L - 1 by omega)
    have h1ρPow : 0 < 1 - ρ ^ (L - 1) := by linarith
    have hnum :
        4 * C_H * B_est / (1 - ρ ^ (L - 1)) ≤ (4 * c_CH * c_B / (1 - ρ)) * (N : ℝ) ^ 6 := by
      calc 4 * C_H * B_est / (1 - ρ ^ (L - 1))
          ≤ (4 * (c_CH * (N : ℝ) ^ 3) * (c_B * (N : ℝ) ^ 3)) / (1 - ρ) := by
            refine div_le_div₀ (by positivity) ?_ h1ρ (by linarith); gcongr
        _ = (4 * c_CH * c_B / (1 - ρ)) * ((N : ℝ) ^ 3 * (N : ℝ) ^ 3) := by ring
        _ = (4 * c_CH * c_B / (1 - ρ)) * (N : ℝ) ^ 6 := by rw [← pow_add]
    have hK4 : (4 * c_CH * c_B / (1 - ρ)) ^ 2 ≤ K_poly :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    calc (4 * C_H * B_est / (1 - ρ ^ (L - 1))) ^ 2
        ≤ ((4 * c_CH * c_B / (1 - ρ)) * (N : ℝ) ^ 6) ^ 2 := by gcongr
      _ = (4 * c_CH * c_B / (1 - ρ)) ^ 2 * ((N : ℝ) ^ 6) ^ 2 := by rw [mul_pow]
      _ = (4 * c_CH * c_B / (1 - ρ)) ^ 2 * (N : ℝ) ^ 12 := by rw [← pow_mul]
      _ ≤ K_poly * (N : ℝ) ^ 14 :=
          mul_le_mul hK4 (h1N14 12 (by decide)) (pow_nonneg (Nat.cast_nonneg N) 12) hKnn
  exact max_le hm1 (max_le hm2 (max_le hm3 hm4))

/-- Threshold admissibility (`paper.tex:496-498`, `paper.tex:544`): for every set of system,
noise, cost, and controller parameters, there exist horizon parameters `(L, N, I₀, T)` satisfying
`IsHorizonRegime m n L N T`, `2 * (N * I₀) ≤ T`, the minimum exploration threshold
`etcMinExplorationSteps`, and the Explore-Then-Commit schedule
$T^{2/3} \le N I_0 \le 2 T^{2/3}$. -/
theorem exists_etc_horizon_and_samples {C₁ C₂ ρ ε normB D σ_min_inv normHux δ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε : 0 ≤ ε) (hB : 0 ≤ normB) (hD : 0 < D) (hσ : 0 < σ_min_inv)
    (hHux : 0 ≤ normHux) (hδ : 0 < δ) (m n : ℕ) :
    ∃ (L N I₀ T : ℕ),
      IsHorizonRegime m n L N T ∧
      2 * (N * I₀) ≤ T ∧
      etcMinExplorationSteps C₁ C₂ ρ ε normB D σ_min_inv normHux δ L m n N ≤
        ((N * I₀ : ℕ) : ℝ) ∧
      (T : ℝ) ^ ((2 : ℝ) / 3) ≤ ((N * I₀ : ℕ) : ℝ) ∧
      ((N * I₀ : ℕ) : ℝ) ≤ 2 * (T : ℝ) ^ ((2 : ℝ) / 3) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  let cH_scale : ℝ := 1 + normB / (1 - ρ)
  let c_CH : ℝ := 18 * cH_scale ^ 3 * (σ_min_inv + 1) ^ 2
  let c_invC3 : ℝ :=
    (48 * cH_scale ^ 2 * (σ_min_inv + 1) ^ 2 * ((normB + 1) * D + 1) + 1) / (1 - ρ) ^ 3
  let c_x0 : ℝ :=
    (C₁ * ε * ((m : ℝ) + (n : ℝ) + 3) + C₂ * normB * ((m : ℝ) + 1) ^ 2) / (1 - ρ)
  let c_B : ℝ := c_x0 * (1 + δ)
  let K_poly : ℝ :=
    max ((2 * c_B) ^ 2) (max ((4 * (2 * normHux + 1) * σ_min_inv * c_B) ^ 2)
      (max ((c_B * c_invC3) ^ 2) ((4 * c_CH * c_B / (1 - ρ)) ^ 2)))
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = 90 * (m + n + 1) := ⟨_, rfl⟩
  obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, d + n + 2 ≤ j ∧ Nat.ceil K_poly + 1 ≤ j :=
    ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 30 * j := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = 3 * k := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (m + n + 1) * L := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2 ^ (3 * k) := ⟨_, rfl⟩
  obtain ⟨I₀, hI₀⟩ : ∃ I₀ : ℕ, I₀ = 2 ^ (2 * k) / N + 1 := ⟨_, rfl⟩
  have hL2 : 2 ≤ L := by omega
  have h2leN : 2 ≤ N := by rw [hN]; exact Nat.mul_le_mul (show 1 ≤ m + n + 1 by omega) hL2
  have hNpos : 0 < N := by omega
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
  have hN_ge_two : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2leN
  have hN_ge_L : (L : ℝ) ≤ (N : ℝ) := by
    have : L ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left L (by omega)
    exact_mod_cast this
  have hN_le_pow2j : N ≤ 2 ^ (2 * j) := by
    have h1 : d < 2 ^ d := Nat.lt_two_pow_self
    have h2 : j < 2 ^ j := Nat.lt_two_pow_self
    have hN_le : N ≤ d * j := by
      rw [hN, hL, hk, hd]
      have : (m + n + 1) * (3 * (30 * j)) = 90 * (m + n + 1) * j := by ring
      omega
    calc N ≤ d * j := hN_le
      _ ≤ 2 ^ d * j := Nat.mul_le_mul_right j h1.le
      _ ≤ 2 ^ d * 2 ^ j := Nat.mul_le_mul_left _ h2.le
      _ = 2 ^ (d + j) := (Nat.pow_add 2 d j).symm
      _ ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by decide) (by omega)
  have hPow2k_lt_NI : 2 ^ (2 * k) < N * I₀ := by
    rw [hI₀]; exact Nat.lt_mul_div_succ (2 ^ (2 * k)) hNpos
  have hNI_le_twoPow2k : N * I₀ ≤ 2 * 2 ^ (2 * k) := by
    have hdiv : N * (2 ^ (2 * k) / N) ≤ 2 ^ (2 * k) := Nat.mul_div_le (2 ^ (2 * k)) N
    have hN_le_2k : N ≤ 2 ^ (2 * k) :=
      hN_le_pow2j.trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [hI₀]; linarith [show N * (2 ^ (2 * k) / N + 1) = N * (2 ^ (2 * k) / N) + N by ring]
  have hT_rpow : (T : ℝ) ^ ((2 : ℝ) / 3) = (2 : ℝ) ^ (2 * k) := by
    have hTcast : (T : ℝ) = (2 : ℝ) ^ (3 * k) := by rw [hT]; push_cast; rfl
    rw [hTcast, ← Real.rpow_natCast (2 : ℝ) (3 * k), ← Real.rpow_mul (by norm_num)]
    have hexp : ((3 * k : ℕ) : ℝ) * ((2 : ℝ) / 3) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hReg : IsHorizonRegime m n L N T := by
    refine ⟨by omega, ?_, by rw [hN], ?_⟩
    · have hTcast : (T : ℝ) = (2 : ℝ) ^ (3 * k) := by rw [hT]; push_cast; rfl
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      rw [hTcast, Real.log_pow]
      have hLcast : (L : ℝ) = ((3 * k : ℕ) : ℝ) := by rw [hL]
      rw [hLcast]; exact mul_le_of_le_one_right (by positivity) hlog2
    · rw [hT_rpow]
      have hN_lt_2k : N < 2 ^ (2 * k) :=
        lt_of_le_of_lt hN_le_pow2j (Nat.pow_lt_pow_right (by decide) (by omega))
      exact_mod_cast hN_lt_2k
  have hHalfT : 2 * (N * I₀) ≤ T := by
    have h2k2 : 2 * (2 * 2 ^ (2 * k)) = 2 ^ (2 * k + 2) := by
      rw [Nat.pow_add]; norm_num; ring
    have hle3k : 2 ^ (2 * k + 2) ≤ T := by
      rw [hT]; exact Nat.pow_le_pow_right (by decide) (by omega)
    linarith
  have hSchedLow : (T : ℝ) ^ ((2 : ℝ) / 3) ≤ ((N * I₀ : ℕ) : ℝ) := by
    rw [hT_rpow]; exact_mod_cast hPow2k_lt_NI.le
  have hSchedHigh : ((N * I₀ : ℕ) : ℝ) ≤ 2 * (T : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hT_rpow]; exact_mod_cast hNI_le_twoPow2k
  have hExpMin :
      etcMinExplorationSteps C₁ C₂ ρ ε normB D σ_min_inv normHux δ L m n N ≤
        ((N * I₀ : ℕ) : ℝ) := by
    have hPoly := exists_etc_horizon_expMin_aux hC₁.le hC₂.le hρ0 hρ1 hε hB hD hσ hHux hδ
      hL2 hN_ge_one hN_ge_two hN_ge_L (m := m) (n := n)
    have hK_le_2j : K_poly ≤ (2 : ℝ) ^ (2 * j) := by
      have hK_le_j : K_poly ≤ (j : ℝ) :=
        (Nat.le_ceil K_poly).trans (by exact_mod_cast (show Nat.ceil K_poly ≤ j by omega))
      have hj_le_pow : j ≤ 2 ^ (2 * j) :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      exact hK_le_j.trans (by exact_mod_cast hj_le_pow)
    have hN14_le : (N : ℝ) ^ 14 ≤ (2 : ℝ) ^ (28 * j) := by
      have hN_cast : (N : ℝ) ≤ (2 : ℝ) ^ (2 * j) := by exact_mod_cast hN_le_pow2j
      calc (N : ℝ) ^ 14 ≤ ((2 : ℝ) ^ (2 * j)) ^ 14 := by gcongr
        _ = (2 : ℝ) ^ (28 * j) := by rw [← pow_mul]; congr 1; omega
    have hExp_le_pow2k : K_poly * (N : ℝ) ^ 14 ≤ ((N * I₀ : ℕ) : ℝ) := by
      calc K_poly * (N : ℝ) ^ 14 ≤ (2 : ℝ) ^ (2 * j) * (2 : ℝ) ^ (28 * j) :=
            mul_le_mul hK_le_2j hN14_le (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (30 * j) := by rw [← pow_add]; congr 1; omega
        _ ≤ (2 : ℝ) ^ (2 * k) := by rw [hk]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ ((N * I₀ : ℕ) : ℝ) := by exact_mod_cast hPow2k_lt_NI.le
    exact hPoly.trans hExp_le_pow2k
  exact ⟨L, N, I₀, T, hReg, hHalfT, hExpMin, hSchedLow, hSchedHigh⟩

end ETCRegretBounds

end Papers.arxiv_2308_08138
