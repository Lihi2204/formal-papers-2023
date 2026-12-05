module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Dazhi He, Liang
   Qian, Yin Xu, Meixia Tao, Wenjun Zhang, "CDDM: Channel Denoising Diffusion Models for
   Wireless Communications", arXiv:2305.09161 (v1), https://arxiv.org/abs/2305.09161. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09161.ForwardDiffusion

/-!
# CDDM Reverse Sampling Algorithm and Exact Recovery Analysis

Formalizes Section I (`\label{DDPMforward}`), Section II.C (`\label{B}`, `\label{predictx-0}`,
`\label{sampleCDDM}`), and Section IV (`CDESC-v6.tex:465`) of Tong Wu et al., *CDDM: Channel
Denoising Diffusion Models for Wireless Communications* (`arXiv:2305.09161v1`), including the
special-case DDPM forward reparameterization (`eq. (1)`), the deterministic reverse kernel
(`eq. (26)`) and its forward-marginal preservation, the clean-signal estimate $\hat{\mathbf{x}}_0$,
the reverse transitions (`eqs. (30)–(31)`), `sampleCDDM`, pointwise and pushforward exact recovery,
channel-noise residual elimination, and Rayleigh channel non-vacuity witnesses.

## Source correspondence

* `CDESC-v6.tex`, Section I (`\label{DDPMforward}`), Section II.C
  (`\label{B}`, `\label{predictx-0}`, `\label{sampleCDDM}`), and Section IV (`CDESC-v6.tex:465`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_09161

open MeasureTheory ProbabilityTheory
open scoped NNReal

section ReverseSamplingOperators

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Deterministic posterior mean (`eq. (26)`):
`\sqrt{\bar{\alpha}_{t-1}}\mathbf{x}_0 + \sqrt{1 - \bar{\alpha}_{t-1}}
\frac{\mathbf{x}_t - \sqrt{\bar{\alpha}_t}\mathbf{x}_0}{\sqrt{1 - \bar{\alpha}_t}}`. -/
def posteriorMean (α : ℕ → ℝ) (t : ℕ)
    (x_t x_0 : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  Real.sqrt (alphaBar α (t - 1)) • x_0 +
    Real.sqrt (1 - alphaBar α (t - 1)) •
      ((Real.sqrt (1 - alphaBar α t))⁻¹ • (x_t - Real.sqrt (alphaBar α t) • x_0))

omit [Fintype κ] [DecidableEq κ] in
theorem posteriorMean_def (α : ℕ → ℝ) (t : ℕ) (x_t x_0 : EuclideanSpace ℝ κ) :
    posteriorMean α t x_t x_0 =
      Real.sqrt (alphaBar α (t - 1)) • x_0 +
        Real.sqrt (1 - alphaBar α (t - 1)) •
          ((Real.sqrt (1 - alphaBar α t))⁻¹ • (x_t - Real.sqrt (alphaBar α t) • x_0)) := by
  dsimp [posteriorMean]

/-- Exact inversion of the forward reparameterization (`eq. (27)`):
`\mathbf{x}_0 = \frac{1}{\sqrt{\bar{\alpha}_t}}(\mathbf{x}_t -
\sqrt{1 - \bar{\alpha}_t}\mathbf{W_n}\mathbf{\epsilon})`. -/
theorem forwardDirect_inv (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) {t : ℕ}
    (hpos : 0 < alphaBar α t) (x_0 ε : EuclideanSpace ℝ κ) :
    (Real.sqrt (alphaBar α t))⁻¹ •
        (forwardDirect α W_n t x_0 ε - Real.sqrt (1 - alphaBar α t) • W_n.toEuclideanLin ε) =
      x_0 := by
  have hsqrt_ne : Real.sqrt (alphaBar α t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [forwardDirect_def, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul]

/-- Clean-signal estimate `\hat{\mathbf{x}}_0` from `\mathbf{x}_t` and predicted noise
`\mathbf{\epsilon}_\theta(\mathbf{x}_t, \mathbf{h_r}, t)` (`\label{predictx-0}`). -/
def predictX0 (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r : EuclideanSpace ℝ κ) (t : ℕ) (x_t : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  (Real.sqrt (alphaBar α t))⁻¹ •
    (x_t - Real.sqrt (1 - alphaBar α t) • W_n.toEuclideanLin (ε_θ x_t h_r t))

theorem predictX0_def (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r : EuclideanSpace ℝ κ) (t : ℕ) (x_t : EuclideanSpace ℝ κ) :
    predictX0 α W_n ε_θ h_r t x_t =
      (Real.sqrt (alphaBar α t))⁻¹ •
        (x_t - Real.sqrt (1 - alphaBar α t) • W_n.toEuclideanLin (ε_θ x_t h_r t)) := by
  dsimp [predictX0]

/-- Single reverse sampling transition (`eq. (30)` and Algorithm 2 line 4):
`\mathbf{x}_{t-1} = \sqrt{\bar{\alpha}_{t-1}}\hat{\mathbf{x}}_0 +
\sqrt{1 - \bar{\alpha}_{t-1}}\mathbf{W_n}\mathbf{\epsilon}_\theta(\mathbf{x}_t, \mathbf{h_r},
t)`. -/
def reverseStep (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r : EuclideanSpace ℝ κ) (t : ℕ) (x_t : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  Real.sqrt (alphaBar α (t - 1)) • predictX0 α W_n ε_θ h_r t x_t +
    Real.sqrt (1 - alphaBar α (t - 1)) • W_n.toEuclideanLin (ε_θ x_t h_r t)

theorem reverseStep_def (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r : EuclideanSpace ℝ κ) (t : ℕ) (x_t : EuclideanSpace ℝ κ) :
    reverseStep α W_n ε_θ h_r t x_t =
      Real.sqrt (alphaBar α (t - 1)) • predictX0 α W_n ε_θ h_r t x_t +
        Real.sqrt (1 - alphaBar α (t - 1)) • W_n.toEuclideanLin (ε_θ x_t h_r t) := by
  dsimp [reverseStep]

/-- Terminal reconstruction at `t = 1` (`eq. (31)` and Algorithm 2 line 8):
`\mathbf{y} = \frac{1}{\sqrt{\bar{\alpha}_1}}(\mathbf{x}_1 -
\sqrt{1 - \bar{\alpha}_1}\mathbf{W_n}\mathbf{\epsilon}_\theta(\mathbf{x}_1, \mathbf{h_r}, 1))`. -/
def finalStep (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r : EuclideanSpace ℝ κ) (x_1 : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  predictX0 α W_n ε_θ h_r 1 x_1

theorem finalStep_def (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r : EuclideanSpace ℝ κ) (x_1 : EuclideanSpace ℝ κ) :
    finalStep α W_n ε_θ h_r x_1 = predictX0 α W_n ε_θ h_r 1 x_1 := by
  dsimp [finalStep]

/-- Since `\bar{\alpha}_0 = 1`, `reverseStep` at `t = 1` agrees identically with `finalStep`. -/
theorem reverseStep_one_eq_finalStep (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r x_1 : EuclideanSpace ℝ κ) :
    reverseStep α W_n ε_θ h_r 1 x_1 = finalStep α W_n ε_θ h_r x_1 := by
  simp [reverseStep, finalStep]

/-- Consistency of `posteriorMean` with `reverseStep`: when `0 < 1 - \bar{\alpha}_t`, substituting
`\hat{\mathbf{x}}_0` into `posteriorMean` yields `reverseStep`. -/
theorem posteriorMean_predictX0_eq_reverseStep (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r x_t : EuclideanSpace ℝ κ) {t : ℕ} (hpos : 0 < alphaBar α t) (ht : alphaBar α t < 1) :
    posteriorMean α t x_t (predictX0 α W_n ε_θ h_r t x_t) =
      reverseStep α W_n ε_θ h_r t x_t := by
  have ha_ne : Real.sqrt (alphaBar α t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h1m_pos : 0 < 1 - alphaBar α t := sub_pos.mpr ht
  have hsqrt_ne : Real.sqrt (1 - alphaBar α t) ≠ 0 := (Real.sqrt_pos.mpr h1m_pos).ne'
  dsimp [posteriorMean, reverseStep, predictX0]
  congr 1; congr 1
  rw [smul_smul, mul_inv_cancel₀ ha_ne, one_smul, sub_sub_cancel, smul_smul,
    inv_mul_cancel₀ hsqrt_ne, one_smul]

/-- Single-step perturbation identity along a forward trajectory `\mathbf{x}_t =
\mathrm{forwardDirect}(\mathbf{x}_0, \mathbf{\epsilon}, t)`. -/
theorem reverseStep_sub_forwardDirect (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r x_0 ε : EuclideanSpace ℝ κ) {t : ℕ} (hpos : 0 < alphaBar α t) :
    let x_t := forwardDirect α W_n t x_0 ε
    reverseStep α W_n ε_θ h_r t x_t - forwardDirect α W_n (t - 1) x_0 ε =
      (Real.sqrt (1 - alphaBar α (t - 1)) -
          Real.sqrt (alphaBar α (t - 1)) *
            (Real.sqrt (1 - alphaBar α t) / Real.sqrt (alphaBar α t))) •
        W_n.toEuclideanLin (ε_θ x_t h_r t - ε) := by
  intro x_t
  have ha_ne : Real.sqrt (alphaBar α t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hpred :
      predictX0 α W_n ε_θ h_r t x_t =
        x_0 -
          (Real.sqrt (1 - alphaBar α t) / Real.sqrt (alphaBar α t)) •
            W_n.toEuclideanLin (ε_θ x_t h_r t - ε) := by
    dsimp [predictX0, x_t]; rw [forwardDirect_def]
    ext i; simp [div_eq_inv_mul]; field_simp; ring
  dsimp [reverseStep]; rw [forwardDirect_def, hpred, map_sub]
  ext i; simp [div_eq_inv_mul]; ring

/-- If `\mathbf{\epsilon}_\theta` recovers `\mathbf{\epsilon}` at `\mathbf{x}_t`, then
`reverseStep` maps `forwardDirect α W_n t x_0 ε` to `forwardDirect α W_n (t - 1) x_0 ε`. -/
theorem reverseStep_forwardDirect_of_exact (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r x_0 ε : EuclideanSpace ℝ κ) {t : ℕ} (hpos : 0 < alphaBar α t)
    (hpred : ε_θ (forwardDirect α W_n t x_0 ε) h_r t = ε) :
    reverseStep α W_n ε_θ h_r t (forwardDirect α W_n t x_0 ε) =
      forwardDirect α W_n (t - 1) x_0 ε := by
  have h := reverseStep_sub_forwardDirect α W_n ε_θ h_r x_0 ε hpos
  dsimp only at h
  rw [hpred, sub_self, map_zero, smul_zero, sub_eq_zero] at h
  exact h

/-- Algorithm 2 (`\label{sampleCDDM}`): `m`-step reverse sampling recursion starting from
`\mathbf{x}_m = \mathbf{y_r}`, applying `reverseStep` for `t = m, \dots, 2` and `finalStep`
at `t = 1`. -/
def sampleCDDM (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r : EuclideanSpace ℝ κ) : ℕ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ
  | 0, y_r => y_r
  | 1, y_r => finalStep α W_n ε_θ h_r y_r
  | k + 2, y_r =>
    sampleCDDM α W_n ε_θ h_r (k + 1) (reverseStep α W_n ε_θ h_r (k + 2) y_r)

@[simp] theorem sampleCDDM_zero (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r y_r : EuclideanSpace ℝ κ) : sampleCDDM α W_n ε_θ h_r 0 y_r = y_r := by simp [sampleCDDM]

@[simp] theorem sampleCDDM_one (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r y_r : EuclideanSpace ℝ κ) :
    sampleCDDM α W_n ε_θ h_r 1 y_r = finalStep α W_n ε_θ h_r y_r := by simp [sampleCDDM]

theorem sampleCDDM_succ_succ (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r : EuclideanSpace ℝ κ) (k : ℕ) (y_r : EuclideanSpace ℝ κ) :
    sampleCDDM α W_n ε_θ h_r (k + 2) y_r =
      sampleCDDM α W_n ε_θ h_r (k + 1) (reverseStep α W_n ε_θ h_r (k + 2) y_r) := by
  simp [sampleCDDM]

/-- **Exact Recovery Theorem for Algorithm 2 (`\label{sampleCDDM}`)**: if `\mathbf{y_r}` lies on
the forward diffusion trajectory `\mathbf{y_r} = \sqrt{\bar{\alpha}_m}\mathbf{x}_0 +
\sqrt{1 - \bar{\alpha}_m}\mathbf{W_n}\mathbf{\epsilon}` (`m \ge 1`) and `\mathbf{\epsilon}_\theta`
predicts `\mathbf{\epsilon}` along the trajectory, then `sampleCDDM` recovers `\mathbf{x}_0`. -/
theorem sampleCDDM_exact_of_exact_denoiser (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r x_0 ε : EuclideanSpace ℝ κ) (k : ℕ)
    (hpos : ∀ t ∈ Finset.Icc 1 (k + 1), 0 < alphaBar α t)
    (hpred : ∀ t ∈ Finset.Icc 1 (k + 1), ε_θ (forwardDirect α W_n t x_0 ε) h_r t = ε) :
    sampleCDDM α W_n ε_θ h_r (k + 1) (forwardDirect α W_n (k + 1) x_0 ε) = x_0 := by
  induction k with
  | zero =>
    rw [sampleCDDM_one, ← reverseStep_one_eq_finalStep]
    have h1 : 1 ∈ Finset.Icc 1 1 := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
    simpa [forwardDirect_zero] using
      reverseStep_forwardDirect_of_exact α W_n ε_θ h_r x_0 ε (hpos 1 h1) (hpred 1 h1)
  | succ j ih =>
    rw [sampleCDDM_succ_succ]
    have htop : j + 2 ∈ Finset.Icc 1 (j + 2) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hstep := reverseStep_forwardDirect_of_exact α W_n ε_θ h_r x_0 ε
      (hpos (j + 2) htop) (hpred (j + 2) htop)
    rw [show (j + 2) - 1 = j + 1 by omega] at hstep
    rw [hstep]
    exact ih
      (fun t ht ↦ hpos t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1,
        by have := (Finset.mem_Icc.mp ht).2; omega⟩))
      (fun t ht ↦ hpred t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1,
        by have := (Finset.mem_Icc.mp ht).2; omega⟩))

/-- Classical DDPM forward reparameterization (`eq. (1)`, `\label{DDPMforward}`): setting
`\mathbf{W_n} = \mathbf{I}` reduces `forwardDirect` to
`\mathbf{x}_t = \sqrt{\bar{\alpha}_t}\mathbf{x}_0 + \sqrt{1 - \bar{\alpha}_t}\mathbf{\epsilon}`. -/
theorem ddpmForward_eq (α : ℕ → ℝ) (t : ℕ) (x_0 ε : EuclideanSpace ℝ κ) :
    forwardDirect α 1 t x_0 ε =
      Real.sqrt (alphaBar α t) • x_0 + Real.sqrt (1 - alphaBar α t) • ε := by
  rw [forwardDirect_def]; simp

/-- Channel-noise residual elimination (Section IV, `CDESC-v6.tex:465`): at step `m = k + 1`, the
received vector `\mathbf{y_r} = \mathrm{forwardDirect}(\mathbf{x}_0, \mathbf{\epsilon}, k + 1)`
differs from `\mathbf{x}_0` by the signal attenuation and channel-weighted noise residual
`(\sqrt{\bar{\alpha}_{k+1}} - 1)\mathbf{x}_0 +
\sqrt{1 - \bar{\alpha}_{k+1}}\mathbf{W_n}\mathbf{\epsilon}`, whereas `sampleCDDM` eliminates this
residual completely (`\hat{\mathbf{x}}_0 - \mathbf{x}_0 = 0`) when `\mathbf{\epsilon}_\theta`
recovers `\mathbf{\epsilon}` along the diffusion trajectory. -/
theorem cddm_eliminates_channel_noise_residual (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r x_0 ε : EuclideanSpace ℝ κ) (k : ℕ)
    (hpos : ∀ t ∈ Finset.Icc 1 (k + 1), 0 < alphaBar α t)
    (hpred : ∀ t ∈ Finset.Icc 1 (k + 1), ε_θ (forwardDirect α W_n t x_0 ε) h_r t = ε) :
    let y_r := forwardDirect α W_n (k + 1) x_0 ε
    y_r - x_0 = (Real.sqrt (alphaBar α (k + 1)) - 1) • x_0 +
      Real.sqrt (1 - alphaBar α (k + 1)) • W_n.toEuclideanLin ε ∧
    sampleCDDM α W_n ε_θ h_r (k + 1) y_r - x_0 = 0 := by
  intro y_r
  refine ⟨?_, ?_⟩
  · dsimp only [y_r]
    rw [forwardDirect_def, sub_smul, one_smul]
    abel
  · rw [sampleCDDM_exact_of_exact_denoiser α W_n ε_θ h_r x_0 ε k hpos hpred, sub_self]

end ReverseSamplingOperators

section ReverseDistributions

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma measurable_forwardDirect (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (t : ℕ)
    (x_0 : EuclideanSpace ℝ κ) :
    Measurable (forwardDirect α W_n t x_0) := by
  rw [funext (forwardDirect_def α W_n t x_0)]
  have hlin := (LinearMap.continuous_of_finiteDimensional W_n.toEuclideanLin).measurable
  fun_prop

private lemma measurable_predictX0 (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r : EuclideanSpace ℝ κ) (t : ℕ)
    (hmeas : Measurable (fun x_t ↦ ε_θ x_t h_r t)) :
    Measurable (predictX0 α W_n ε_θ h_r t) := by
  rw [funext (predictX0_def α W_n ε_θ h_r t)]
  have hlin := (LinearMap.continuous_of_finiteDimensional W_n.toEuclideanLin).measurable
  fun_prop

private lemma measurable_reverseStep (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r : EuclideanSpace ℝ κ) (t : ℕ)
    (hmeas : Measurable (fun x_t ↦ ε_θ x_t h_r t)) :
    Measurable (reverseStep α W_n ε_θ h_r t) := by
  rw [funext (reverseStep_def α W_n ε_θ h_r t)]
  have hlin := (LinearMap.continuous_of_finiteDimensional W_n.toEuclideanLin).measurable
  have hp := measurable_predictX0 α W_n ε_θ h_r t hmeas
  fun_prop

private lemma measurable_sampleCDDM (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r : EuclideanSpace ℝ κ) (k : ℕ)
    (hmeas : ∀ t ∈ Finset.Icc 1 (k + 1), Measurable (fun x_t ↦ ε_θ x_t h_r t)) :
    Measurable (sampleCDDM α W_n ε_θ h_r (k + 1)) := by
  induction k with
  | zero =>
    have hfun : sampleCDDM α W_n ε_θ h_r 1 = finalStep α W_n ε_θ h_r :=
      funext (sampleCDDM_one _ _ _ _)
    rw [hfun]
    exact measurable_predictX0 α W_n ε_θ h_r 1 (hmeas 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))
  | succ j ih =>
    have hfun :
        sampleCDDM α W_n ε_θ h_r (j + 2) =
          sampleCDDM α W_n ε_θ h_r (j + 1) ∘ reverseStep α W_n ε_θ h_r (j + 2) :=
      funext (sampleCDDM_succ_succ _ _ _ _ j)
    rw [hfun]
    refine (ih fun t ht ↦ ?_).comp (measurable_reverseStep α W_n ε_θ h_r (j + 2)
      (hmeas (j + 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)))
    have hmem := Finset.mem_Icc.mp ht
    exact hmeas t (Finset.mem_Icc.mpr ⟨hmem.1, by omega⟩)

/-- Deterministic DDIM reverse transition kernel `q(\mathbf{x}_{t-1} \mid \mathbf{x}_t,
\mathbf{x}_0, \mathbf{h_r}) = \mathcal{N}(\mathrm{posteriorMean}(\mathbf{x}_t, \mathbf{x}_0), 0)`
(`eq. (26)`). -/
def ddimReverseKernel (α : ℕ → ℝ) (t : ℕ) (x_0 : EuclideanSpace ℝ κ) :
    Kernel (EuclideanSpace ℝ κ) (EuclideanSpace ℝ κ) :=
  Kernel.mk (fun x_t ↦ multivariateGaussian (posteriorMean α t x_t x_0) 0)
    (ProbabilityTheory.measurable_multivariateGaussian.comp
      ((by rw [funext fun x_t ↦ posteriorMean_def α t x_t x_0]; fun_prop :
        Measurable (fun x_t ↦ posteriorMean α t x_t x_0)).prodMk measurable_const))

theorem ddimReverseKernel_def (α : ℕ → ℝ) (t : ℕ) (x_0 : EuclideanSpace ℝ κ) :
    ddimReverseKernel α t x_0 =
      Kernel.mk (fun x_t ↦ multivariateGaussian (posteriorMean α t x_t x_0) 0)
        (ProbabilityTheory.measurable_multivariateGaussian.comp
          ((by rw [funext fun x_t ↦ posteriorMean_def α t x_t x_0]; fun_prop :
            Measurable (fun x_t ↦ posteriorMean α t x_t x_0)).prodMk measurable_const)) := by
  dsimp [ddimReverseKernel]

@[simp]
theorem ddimReverseKernel_apply (α : ℕ → ℝ) (t : ℕ) (x_0 x_t : EuclideanSpace ℝ κ) :
    ddimReverseKernel α t x_0 x_t = multivariateGaussian (posteriorMean α t x_t x_0) 0 := by
  simp [ddimReverseKernel]

theorem measurable_ddimReverseKernel (α : ℕ → ℝ) (t : ℕ) (x_0 : EuclideanSpace ℝ κ) :
    Measurable (ddimReverseKernel α t x_0) :=
  (ddimReverseKernel α t x_0).measurable

instance isMarkovKernel_ddimReverseKernel (α : ℕ → ℝ) (t : ℕ) (x_0 : EuclideanSpace ℝ κ) :
    IsMarkovKernel (ddimReverseKernel α t x_0) :=
  ⟨fun x_t ↦ by rw [ddimReverseKernel_apply]; infer_instance⟩

/-- Pushing forward `q(\mathbf{x}_t \mid \mathbf{x}_0, \mathbf{h_r})` along `posteriorMean`
recovers `q(\mathbf{x}_{t-1} \mid \mathbf{x}_0, \mathbf{h_r})`. -/
theorem map_posteriorMean_forwardMarginalKernel (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (hWn : W_n.IsSymm) {T t : ℕ} (hα : IsValidNoiseSchedule α T) (ht1 : 1 ≤ t) (htT : t ≤ T)
    (x_0 : EuclideanSpace ℝ κ) :
    (forwardMarginalKernel α W_n t x_0).map (fun x_t ↦ posteriorMean α t x_t x_0) =
      forwardMarginalKernel α W_n (t - 1) x_0 := by
  have ht_lt : alphaBar α t < 1 := alphaBar_lt_one hα ht1 htT
  have ht_prev_le : alphaBar α (t - 1) ≤ 1 := alphaBar_le_one hα (by omega)
  have h1m_pos : 0 < 1 - alphaBar α t := sub_pos.mpr ht_lt
  have h1m_prev_nonneg : 0 ≤ 1 - alphaBar α (t - 1) := sub_nonneg.mpr ht_prev_le
  let a : ℝ := Real.sqrt (1 - alphaBar α (t - 1)) / Real.sqrt (1 - alphaBar α t)
  let L : Matrix κ κ ℝ := a • (1 : Matrix κ κ ℝ)
  let c : EuclideanSpace ℝ κ :=
    (Real.sqrt (alphaBar α (t - 1)) - a * Real.sqrt (alphaBar α t)) • x_0
  have hfun : (fun x_t ↦ posteriorMean α t x_t x_0) = fun x_t ↦ L.toEuclideanLin x_t + c := by
    ext x_t i; simp [posteriorMean, L, c, a, div_eq_mul_inv]; ring
  have hpsd : ((1 - alphaBar α t) • W_n ^ 2).PosSemidef := by
    have hsq : W_n ^ 2 = W_n.conjTranspose * W_n := by
      rw [sq, Matrix.conjTranspose_eq_transpose_of_trivial, hWn.eq]
    rw [hsq]; exact (Matrix.posSemidef_conjTranspose_mul_self W_n).smul h1m_pos.le
  rw [forwardMarginalKernel_def, hfun,
    TauCeti.Probability.map_affine_multivariateGaussian _ hpsd, forwardMarginalKernel_def]
  congr 1
  · ext i; simp [L, c]; ring
  · have ha_sq : a * a * (1 - alphaBar α t) = 1 - alphaBar α (t - 1) := by
      dsimp only [a]
      rw [div_mul_div_comm, Real.mul_self_sqrt h1m_prev_nonneg, Real.mul_self_sqrt h1m_pos.le,
        div_mul_cancel₀ _ h1m_pos.ne']
    ext i j
    simp only [L, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.mul_one, smul_smul, Matrix.smul_apply, smul_eq_mul]
    rw [show a * ((1 - alphaBar α t) * a * (W_n ^ 2) i j) =
      (a * a * (1 - alphaBar α t)) * (W_n ^ 2) i j by ring, ha_sq]

/-- **DDIM Marginal-Preservation Theorem (`eq. (26)`)**: composing the step-`t` forward Gaussian
marginal `q(\mathbf{x}_t \mid \mathbf{x}_0, \mathbf{h_r})` with `ddimReverseKernel` yields the
step-`(t - 1)` forward Gaussian marginal `q(\mathbf{x}_{t-1} \mid \mathbf{x}_0, \mathbf{h_r})`. -/
theorem bind_forwardMarginalKernel_ddimReverseKernel (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (hWn : W_n.IsSymm) {T t : ℕ} (hα : IsValidNoiseSchedule α T) (ht1 : 1 ≤ t) (htT : t ≤ T)
    (x_0 : EuclideanSpace ℝ κ) :
    (forwardMarginalKernel α W_n t x_0).bind (ddimReverseKernel α t x_0) =
      forwardMarginalKernel α W_n (t - 1) x_0 := by
  have hfn :
      (ddimReverseKernel α t x_0 : EuclideanSpace ℝ κ → Measure (EuclideanSpace ℝ κ)) =
        fun x_t ↦ Measure.dirac (posteriorMean α t x_t x_0) := by
    ext x_t; rw [ddimReverseKernel_apply, TauCeti.Probability.multivariateGaussian_zero_right]
  have hmeas_pm : Measurable (fun x_t ↦ posteriorMean α t x_t x_0) := by
    rw [funext fun x_t ↦ posteriorMean_def α t x_t x_0]
    fun_prop
  rw [hfn, Measure.bind_dirac_eq_map _ hmeas_pm,
    map_posteriorMean_forwardMarginalKernel α W_n hWn hα ht1 htT x_0]

/-- Pushing forward `forwardMarginalKernel α W_n t x_0` along an exact single-step denoiser
`reverseStep` produces `forwardMarginalKernel α W_n (t - 1) x_0`.

Note: on the intended nonsingular domain (`W_n` invertible and `alphaBar α t < 1`, as witnessed
by `rayleigh_cddm_nontrivial_nonvacuity`), the exact-denoiser hypothesis `hpred` is genuinely
inhabited; on singular `W_n` (or `alphaBar α t = 1`), `forwardDirect α W_n t x_0` is not
injective in `ε`, so `hpred` is vacuously uninhabited. -/
theorem map_reverseStep_forwardMarginalKernel_of_exact (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (hWn : W_n.IsSymm)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r x_0 : EuclideanSpace ℝ κ) {T t : ℕ} (hα : IsValidNoiseSchedule α T)
    (ht1 : 1 ≤ t) (htT : t ≤ T)
    (hmeas : Measurable (fun x_t ↦ ε_θ x_t h_r t))
    (hpred : ∀ ε, ε_θ (forwardDirect α W_n t x_0 ε) h_r t = ε) :
    (forwardMarginalKernel α W_n t x_0).map (reverseStep α W_n ε_θ h_r t) =
      forwardMarginalKernel α W_n (t - 1) x_0 := by
  rw [← map_forwardDirect_stdGaussian α W_n hWn (alphaBar_le_one hα htT) x_0,
    Measure.map_map (measurable_reverseStep α W_n ε_θ h_r t hmeas)
      (measurable_forwardDirect α W_n t x_0)]
  have hcomp :
      (reverseStep α W_n ε_θ h_r t ∘ forwardDirect α W_n t x_0) =
        forwardDirect α W_n (t - 1) x_0 := by
    funext ε
    exact reverseStep_forwardDirect_of_exact α W_n ε_θ h_r x_0 ε (alphaBar_pos hα htT) (hpred ε)
  rw [hcomp, map_forwardDirect_stdGaussian α W_n hWn (alphaBar_le_one hα (by omega)) x_0]

/-- **Distributional Exact Recovery Theorem for Algorithm 2 (`\label{sampleCDDM}`)**: when
`\mathbf{\epsilon}_\theta` recovers `\mathbf{\epsilon}` along forward trajectories for all
`t \in \{1, \dots, k + 1\}`, pushing forward `q(\mathbf{x}_{k+1} \mid \mathbf{x}_0,
\mathbf{h_r})` along `sampleCDDM` yields the point mass `\delta_{\mathbf{x}_0}`.

Note: on the intended nonsingular domain (`W_n` invertible and `alphaBar α t < 1` for all
`t ∈ Finset.Icc 1 (k + 1)`, as witnessed by `rayleigh_cddm_nontrivial_nonvacuity`), `hpred` is
genuinely inhabited; on singular `W_n` (or `alphaBar α t = 1`), `hpred` is vacuously
uninhabited. -/
theorem map_sampleCDDM_forwardMarginalKernel_of_exact (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (hWn : W_n.IsSymm)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r x_0 : EuclideanSpace ℝ κ) (k : ℕ)
    (hpos : ∀ t ∈ Finset.Icc 1 (k + 1), 0 < alphaBar α t)
    (hle : alphaBar α (k + 1) ≤ 1)
    (hmeas : ∀ t ∈ Finset.Icc 1 (k + 1), Measurable (fun x_t ↦ ε_θ x_t h_r t))
    (hpred : ∀ ε : EuclideanSpace ℝ κ, ∀ t ∈ Finset.Icc 1 (k + 1),
      ε_θ (forwardDirect α W_n t x_0 ε) h_r t = ε) :
    (forwardMarginalKernel α W_n (k + 1) x_0).map (sampleCDDM α W_n ε_θ h_r (k + 1)) =
      Measure.dirac x_0 := by
  rw [← map_forwardDirect_stdGaussian α W_n hWn hle x_0,
    Measure.map_map (measurable_sampleCDDM α W_n ε_θ h_r k hmeas)
      (measurable_forwardDirect α W_n (k + 1) x_0)]
  have hcomp :
      (sampleCDDM α W_n ε_θ h_r (k + 1) ∘ forwardDirect α W_n (k + 1) x_0) =
        fun _ ↦ x_0 := by
    funext ε
    exact sampleCDDM_exact_of_exact_denoiser α W_n ε_θ h_r x_0 ε k hpos (hpred ε)
  rw [hcomp, Measure.map_const]
  have hprob : IsProbabilityMeasure (multivariateGaussian (0 : EuclideanSpace ℝ κ) 1) := by
    infer_instance
  rw [measure_univ, one_smul]

end ReverseDistributions

section NonVacuityWitnesses

/-- Non-trivial intended-domain non-vacuity witness on a 2-subcarrier Rayleigh fading channel
(`Fin 2`) with distinct non-zero channel gains `h_c 0 = 1 + i`, `h_c 1 = 2 - i`, `\sigma = 1/2`,
strictly non-zero `\mathbf{x} \neq 0` and `\mathbf{\epsilon} \neq 0`, paper linear schedule
(`T = 1000`), and an explicit non-constant denoiser recovering `\mathbf{x}_0 \neq 0`. -/
theorem rayleigh_cddm_nontrivial_nonvacuity :
    ∃ (h_c : Fin 2 → ℂ) (σ : ℝ) (α : ℕ → ℝ)
      (x ε : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
      (ε_θ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → ℕ →
        EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)),
      h_c 0 ≠ 0 ∧ h_c 1 ≠ 0 ∧ h_c 0 ≠ h_c 1 ∧ σ ≠ 0 ∧
      x ≠ 0 ∧ ε ≠ 0 ∧
      (∀ i, ‖h_c i‖ ^ 2 + 2 * σ ^ 2 ≠ 0) ∧
      IsValidNoiseSchedule α 1000 ∧
      (let W_s := signalWeightMatrix h_c σ
       let W_n := noiseWeightMatrix h_c σ
       let x_0 := cddmInitialState W_s x
       let h_r : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := WithLp.toLp 2 (channelModulusVec h_c)
       x_0 ≠ 0 ∧
       (∃ x₁ x₂, ε_θ x₁ h_r 1 ≠ ε_θ x₂ h_r 1) ∧
       sampleCDDM α W_n ε_θ h_r 5 (forwardDirect α W_n 5 x_0 ε) = x_0) := by
  let h_c : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 + Complex.I else 2 - Complex.I
  let σ : ℝ := 1 / 2
  let α : ℕ → ℝ := linearNoiseSchedule 1000 0.9999 0.98
  let x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
  let ε : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    WithLp.toLp 2 (fun s ↦ Sum.casesOn s (fun _ ↦ 1) (fun _ ↦ -1))
  let W_s : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := signalWeightMatrix h_c σ
  let W_n : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := noiseWeightMatrix h_c σ
  let W_n_inv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.diagonal (fun s ↦ (noiseWeightVec h_c σ s)⁻¹)
  let x_0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := cddmInitialState W_s x
  let ε_θ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → ℕ →
      EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    fun x_t _ t ↦
      (Real.sqrt (1 - alphaBar α t))⁻¹ •
        (W_n_inv.toEuclideanLin (x_t - Real.sqrt (alphaBar α t) • x_0))
  have hh0 : h_c 0 ≠ 0 := by intro h; have hre := congrArg Complex.re h; simp [h_c] at hre
  have hh1 : h_c 1 ≠ 0 := by intro h; have hre := congrArg Complex.re h; simp [h_c] at hre
  have hh_ne : h_c 0 ≠ h_c 1 := by intro h; have hre := congrArg Complex.re h; simp [h_c] at hre
  have hσ_ne : σ ≠ 0 := by norm_num [σ]
  have hx_ne : x ≠ 0 := by
    intro h; have h0 := congrFun (congrArg WithLp.ofLp h) (Sum.inl 0); simp [x] at h0
  have hε_ne : ε ≠ 0 := by
    intro h; have h0 := congrFun (congrArg WithLp.ofLp h) (Sum.inl 0); simp [ε] at h0
  have hden : ∀ i, ‖h_c i‖ ^ 2 + 2 * σ ^ 2 ≠ 0 := by intro i; positivity
  have hwn_ne : ∀ s, noiseWeightVec h_c σ s ≠ 0 := by
    intro s
    have hi : ∀ i : Fin 2, ‖h_c i‖ ≠ 0 := by
      intro i; fin_cases i
      · exact norm_ne_zero_iff.mpr hh0
      · exact norm_ne_zero_iff.mpr hh1
    rcases s with i | i
    · rw [noiseWeightVec_inl]; exact div_ne_zero (hi i) (hden i)
    · rw [noiseWeightVec_inr]; exact div_ne_zero (hi i) (hden i)
  have hwn_left_inv : ∀ v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2),
      W_n_inv.toEuclideanLin (W_n.toEuclideanLin v) = v := by
    intro v; ext s
    fin_cases s <;>
      (simp [W_n, W_n_inv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal_apply];
       field_simp)
  have hx0_ne : x_0 ≠ 0 := by
    intro h; have h0 := congrFun (congrArg WithLp.ofLp h) (Sum.inl 0)
    dsimp only [x_0] at h0; rw [cddmInitialState_def] at h0
    have h0' : h_c 0 = 0 ∨ ‖h_c 0‖ ^ 2 + 2 * σ ^ 2 = 0 := by
      simpa [W_s, x, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h0
    rcases h0' with h0' | h0'
    · exact hh0 h0'
    · exact hden 0 h0'
  have h1_lt : alphaBar α 1 < 1 :=
    alphaBar_lt_one isValidNoiseSchedule_paper_default le_rfl (by decide)
  have h1_sqrt_ne : Real.sqrt (1 - alphaBar α 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr h1_lt)).ne'
  refine ⟨h_c, σ, α, x, ε, ε_θ, hh0, hh1, hh_ne, hσ_ne, hx_ne, hε_ne, hden,
    isValidNoiseSchedule_paper_default, hx0_ne, ?_, ?_⟩
  · let h_r : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := WithLp.toLp 2 (channelModulusVec h_c)
    refine ⟨forwardDirect α W_n 1 x_0 0, forwardDirect α W_n 1 x_0 ε, ?_⟩
    have h0_eq : ε_θ (forwardDirect α W_n 1 x_0 0) h_r 1 = 0 := by
      dsimp only [ε_θ]
      rw [forwardDirect_def, map_zero, smul_zero, add_zero, sub_self, map_zero, smul_zero]
    have h1_eq : ε_θ (forwardDirect α W_n 1 x_0 ε) h_r 1 = ε := by
      dsimp only [ε_θ]
      rw [forwardDirect_def, add_sub_cancel_left, map_smul, hwn_left_inv, smul_smul,
        inv_mul_cancel₀ h1_sqrt_ne, one_smul]
    rw [h0_eq, h1_eq]; exact hε_ne.symm
  · dsimp only
    refine sampleCDDM_exact_of_exact_denoiser α W_n ε_θ _ x_0 ε 4
      (fun t ht ↦ alphaBar_pos isValidNoiseSchedule_paper_default
        (le_trans (Finset.mem_Icc.mp ht).2 (by decide))) (fun t ht ↦ ?_)
    have ht_lt : alphaBar α t < 1 :=
      alphaBar_lt_one isValidNoiseSchedule_paper_default (Finset.mem_Icc.mp ht).1
        (le_trans (Finset.mem_Icc.mp ht).2 (by decide))
    have hsqrt_ne : Real.sqrt (1 - alphaBar α t) ≠ 0 :=
      (Real.sqrt_pos.mpr (sub_pos.mpr ht_lt)).ne'
    dsimp only [ε_θ]
    rw [forwardDirect_def, add_sub_cancel_left, map_smul, hwn_left_inv, smul_smul,
      inv_mul_cancel₀ hsqrt_ne, one_smul]

/-- Intended-domain non-vacuity sanity check on a 2-subcarrier Rayleigh fading channel (`Fin 2`),
instantiated with the strictly non-zero witness (`\mathbf{x} \neq 0`, `\mathbf{\epsilon} \neq 0`,
`\mathbf{x}_0 \neq 0`) from `rayleigh_cddm_nontrivial_nonvacuity`. -/
theorem rayleigh_cddm_domain_nonvacuity :
    ∃ (h_c : Fin 2 → ℂ) (σ : ℝ) (α : ℕ → ℝ)
      (x ε : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)),
      (∀ i, ‖h_c i‖ ^ 2 + 2 * σ ^ 2 ≠ 0) ∧
      IsValidNoiseSchedule α 1000 ∧
      (let W_s := signalWeightMatrix h_c σ
       let W_n := noiseWeightMatrix h_c σ
       let x_0 := cddmInitialState W_s x
       let h_r : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := WithLp.toLp 2 (channelModulusVec h_c)
       sampleCDDM α W_n (fun _ _ _ ↦ ε) h_r 5 (forwardDirect α W_n 5 x_0 ε) = x_0) := by
  obtain ⟨h_c, σ, α, x, ε, _, _, _, _, _, _, _, hden, hα, _⟩ :=
    rayleigh_cddm_nontrivial_nonvacuity
  refine ⟨h_c, σ, α, x, ε, hden, hα, sampleCDDM_exact_of_exact_denoiser _ _ _ _ _ _ 4
    (fun t ht ↦ alphaBar_pos hα (le_trans (Finset.mem_Icc.mp ht).2 (by decide))) (fun _ _ ↦ rfl)⟩

end NonVacuityWitnesses

end Papers.arxiv_2305_09161
