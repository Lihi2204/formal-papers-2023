module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youcheng Niu, Jinming Xu, Ying Sun, Yan
   Huang, Li Chai, "Distributed Stochastic Bilevel Optimization: Improved Complexity and
   Heterogeneity Analysis", arXiv:2312.14690, https://arxiv.org/abs/2312.14690. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14690.ConvergenceLG

/-!
# Complexity Rates for `LoPA-LG` (Corollaries 1 and 3)

This module establishes the non-asymptotic and uniform condition-number complexity rates for
Algorithm 1 with the local-gradient scheme (`LoPA-LG`, `useGT = false`), under the standard Lean
axioms:

* `lgSigmaP`, `lgSigmaC`, `lgSigmaHat`, `lgVhat0`: inner-level and outer-level variance factors
  `σ_p`, `σ_c`, `σ̂_{LG}`, and the uniform initial Lyapunov upper bound `V̂^0`.
* `co_1_explicit`, `co_1_kappa_rate`: Corollary 1 (`CO-1`, `EQ-a0-a2`, `EQ-rate-1`) explicit
  three-term rate and uniform `(κ, 1 - ρ, m, b, σ)` rate for stochastic `LoPA-LG`.
* `co_3_explicit`, `co_3_kappa_rate`: Corollary 3 (`CO-3`, `EQ-COR-3`) deterministic specialization
  valid for every iteration horizon `K : ℕ` with zero stochastic variance term.
-/

public section

open Filter InnerProductSpace Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_14690

universe u v

/-! ### Variance factors and uniform initial Lyapunov bound for `LoPA-LG` -/

section LGCorollaryDefs

/-- Personalized inner-level variance factor `σ_p` for `LoPA-LG`. -/
def lgSigmaP (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σfθ cLam cBeta : ℝ) : ℝ :=
  Real.sqrt (8 * Cgxθ ^ 2 / (μg * cLam)) * (σfθ + 2 * boundM Cfθ μg * σgθθ) * cLam +
    Real.sqrt ((Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) /
      (omegaTheta μg Lgθ * cBeta)) * σgθ * cBeta

/-- Definitional expansion of `lgSigmaP`. -/
theorem lgSigmaP_def (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σfθ cLam cBeta : ℝ) :
    lgSigmaP μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σfθ cLam cBeta =
      Real.sqrt (8 * Cgxθ ^ 2 / (μg * cLam)) * (σfθ + 2 * boundM Cfθ μg * σgθθ) * cLam +
        Real.sqrt ((Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) /
          (omegaTheta μg Lgθ * cBeta)) * σgθ * cBeta := by rfl

/-- Outer-level consensus variance factor `σ_c` for `LoPA-LG`. -/
def lgSigmaC (μg Cfθ σgxθ σfx cGam : ℝ) : ℝ :=
  Real.sqrt (1 / (2 * cGam)) * (σfx + 2 * boundM Cfθ μg * σgxθ) * cGam

/-- Definitional expansion of `lgSigmaC`. -/
theorem lgSigmaC_def (μg Cfθ σgxθ σfx cGam : ℝ) :
    lgSigmaC μg Cfθ σgxθ σfx cGam =
      Real.sqrt (1 / (2 * cGam)) * (σfx + 2 * boundM Cfθ μg * σgxθ) * cGam := by rfl

/-- Combined variance factor `σ̂_{LG} = √2 σ_p + (√2 / √m) σ_c` in Corollary 1 (`EQ-sigma-r`). -/
def lgSigmaHat (m : ℕ)
    (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σgxθ σfθ σfx cLam cBeta cGam : ℝ) : ℝ :=
  Real.sqrt 2 * lgSigmaP μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σfθ cLam cBeta +
    (Real.sqrt 2 / Real.sqrt m) * lgSigmaC μg Cfθ σgxθ σfx cGam

/-- Definitional expansion of `lgSigmaHat`. -/
theorem lgSigmaHat_def (m : ℕ)
    (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σgxθ σfθ σfx cLam cBeta cGam : ℝ) :
    lgSigmaHat m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σgxθ σfθ σfx cLam cBeta cGam =
      Real.sqrt 2 * lgSigmaP μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σfθ cLam cBeta +
        (Real.sqrt 2 / Real.sqrt m) * lgSigmaC μg Cfθ σgxθ σfx cGam := by rfl

/-- Uniform upper bound `V̂^0` on `V^0 / τ` over all `0 < α ≤ u` in Corollary 1 (`EQ-the1-V0`,
with repaired weights `d̂₄ = 24 φ τ u^2 / ((1 - ρ)^2 c_γ)` and `d̂₅ = 4 φ u / (1 - ρ)`). -/
def lgVhat0 {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (ρ τ cLam cBeta cGam u : ℝ) (init : LoPAState m n p) : ℝ :=
  lopaLyapunov (f := f) hIn
    (1 / τ) (8 * Cgxθ ^ 2 / (μg * cLam))
    ((Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) /
      (omegaTheta μg Lgθ * cBeta))
    (1 / (2 * cGam))
    (24 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * u ^ 2 / ((1 - ρ) ^ 2 * cGam))
    (4 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * u / (τ * (1 - ρ)))
    0 init

/-- Definitional expansion of `lgVhat0`. -/
theorem lgVhat0_def {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (ρ τ cLam cBeta cGam u : ℝ) (init : LoPAState m n p) :
    lgVhat0 (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ τ cLam cBeta cGam u init =
      lopaLyapunov (f := f) hIn
        (1 / τ) (8 * Cgxθ ^ 2 / (μg * cLam))
        ((Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) /
          (omegaTheta μg Lgθ * cBeta))
        (1 / (2 * cGam))
        (24 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * u ^ 2 / ((1 - ρ) ^ 2 * cGam))
        (4 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * u / (τ * (1 - ρ)))
        0 init := by rfl

end LGCorollaryDefs

/-! ### Private helpers for Corollaries 1 and 3 -/

section Helpers

private lemma lg_consts_pos {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hLfx : 0 < Lfx) (hLfθ : 0 < Lfθ) (hCfθ : 0 < Cfθ)
    (hμg : 0 < μg) (hLgθ : 0 < Lgθ) (hLgxθ : 0 < Lgxθ) (hLgθθ : 0 < Lgθθ) (hCgxθ : 0 < Cgxθ) :
    0 < boundM Cfθ μg ∧ 0 < LThetaStar Cgxθ μg ∧ 0 < LvStar Lfθ Cfθ Lgθθ Cgxθ μg ∧
      0 < LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg ∧ 0 < Lfgx Lfx Cfθ μg Lgxθ ∧
      0 < Lfgθ Lfθ Cfθ μg Lgθθ ∧ 0 < omegaTheta μg Lgθ ∧
      0 < Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2 ∧
      0 < lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ := by
  have hM : 0 < boundM Cfθ μg := by rw [boundM_def]; positivity
  have hLθ : 0 < LThetaStar Cgxθ μg := by rw [lThetaStar_def]; positivity
  have hLv : 0 < Lv Lfθ Cfθ Lgθθ μg := by rw [lv_def]; positivity
  have hLvs : 0 < LvStar Lfθ Cfθ Lgθθ Cgxθ μg := by rw [lvStar_def]; positivity
  have hLf : 0 < Lf Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg := by rw [lf_def]; positivity
  have hL : 0 < LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg := by rw [lPhi_def]; positivity
  have hLx : 0 < Lfgx Lfx Cfθ μg Lgxθ := by rw [lfgx_def]; positivity
  have hLth : 0 < Lfgθ Lfθ Cfθ μg Lgθθ := by rw [lfgθ_def]; positivity
  have hω : 0 < omegaTheta μg Lgθ := by rw [omegaTheta_def]; positivity
  have hA : 0 < Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2 := by
    positivity
  have hφ : 0 < lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ := by
    rw [lyapunovPhi_def]; positivity
  exact ⟨hM, hLθ, hLvs, hL, hLx, hLth, hω, hA, hφ⟩

private lemma lg_assOutlevel_mono {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ C₀ : ℝ} (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (hLfx : Lfx ≤ C₀) (hLfθ : Lfθ ≤ C₀) (hCfθ : Cfθ ≤ C₀) :
    AssOutlevel f g C₀ C₀ C₀ := by
  rcases hOut with ⟨⟨h1, _, _⟩, hdiff, hgx, hgθ, hbd⟩
  have hC₀ : 0 < C₀ := lt_of_lt_of_le h1 hLfx
  exact ⟨⟨hC₀, hC₀, hC₀⟩, hdiff,
    fun i x θ x' θ' ↦
      (hgx i x θ x' θ').trans (mul_le_mul_of_nonneg_right hLfx (Real.sqrt_nonneg _)),
    fun i x θ x' θ' ↦
      (hgθ i x θ x' θ').trans (mul_le_mul_of_nonneg_right hLfθ (Real.sqrt_nonneg _)),
    fun i x η hmin ↦ (hbd i x η hmin).trans hCfθ⟩

private lemma lg_assInnerlevel_mono {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ μg' C₀ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hμg' : 0 < μg') (hμg : μg' ≤ μg)
    (hLgθ : Lgθ ≤ C₀) (hLgxθ : Lgxθ ≤ C₀) (hLgθθ : Lgθθ ≤ C₀) (hCgxθ : Cgxθ ≤ C₀) :
    AssInnerlevel g μg' C₀ C₀ C₀ C₀ := by
  rcases hIn with ⟨⟨_, h2, _, _, _⟩, hcd, hsc, hgt, hgx, hgtt, hbd⟩
  have hC₀ : 0 < C₀ := lt_of_lt_of_le h2 hLgθ
  refine ⟨⟨hμg', hC₀, hC₀, hC₀, hC₀⟩, hcd,
    fun i x ↦ ⟨(hsc i x).1, fun a ha b hb s t hs ht hst ↦ ?_⟩,
    fun i x θ x' θ' ↦
      (hgt i x θ x' θ').trans (mul_le_mul_of_nonneg_right hLgθ (Real.sqrt_nonneg _)),
    fun i x θ x' θ' ↦
      (hgx i x θ x' θ').trans (mul_le_mul_of_nonneg_right hLgxθ (Real.sqrt_nonneg _)),
    fun i x θ x' θ' ↦
      (hgtt i x θ x' θ').trans (mul_le_mul_of_nonneg_right hLgθθ (Real.sqrt_nonneg _)),
    fun i x θ ↦ (hbd i x θ).trans hCgxθ⟩
  have h1 := (hsc i x).2 ha hb hs ht hst
  have h2 : s * t * (μg' / 2 * ‖a - b‖ ^ 2) ≤ s * t * (μg / 2 * ‖a - b‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      (mul_nonneg hs ht)
  linarith

private lemma lg_vStar_congr_proof {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μ₁ L₁ L₂ L₃ C₁ μ₂ L₁' L₂' L₃' C₁' : ℝ}
    (h1 : AssInnerlevel g μ₁ L₁ L₂ L₃ C₁) (h2 : AssInnerlevel g μ₂ L₁' L₂' L₃' C₁')
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    vStar (f := f) h1 i x = vStar (f := f) h2 i x := by
  rw [vStar_def, vStar_def, innerHessInvVec_def, innerHessInvVec_def]
  calc innerHessInv h1 i x (thetaStar g i x) (outerGradTheta f i x (thetaStar g i x))
      = innerHessInv h2 i x (thetaStar g i x) (innerHessThetaTheta g i x (thetaStar g i x)
          (innerHessInv h1 i x (thetaStar g i x) (outerGradTheta f i x (thetaStar g i x)))) :=
        (innerHessInv_innerHessThetaTheta_apply h2 i x _ _).symm
    _ = innerHessInv h2 i x (thetaStar g i x) (outerGradTheta f i x (thetaStar g i x)) := by
        rw [innerHessThetaTheta_innerHessInv_apply h1]

private lemma lg_localHypergrad_congr_proof {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μ₁ L₁ L₂ L₃ C₁ μ₂ L₁' L₂' L₃' C₁' : ℝ}
    (h1 : AssInnerlevel g μ₁ L₁ L₂ L₃ C₁) (h2 : AssInnerlevel g μ₂ L₁' L₂' L₃' C₁')
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    localHypergrad (f := f) h1 i x = localHypergrad (f := f) h2 i x := by
  have hv := lg_vStar_congr_proof (f := f) h1 h2 i x
  rw [vStar_def, vStar_def] at hv
  rw [localHypergrad_def, localHypergrad_def, surrogateHypergrad_def, surrogateHypergrad_def, hv]

private lemma lg_globalHypergrad_congr_proof {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μ₁ L₁ L₂ L₃ C₁ μ₂ L₁' L₂' L₃' C₁' : ℝ}
    (h1 : AssInnerlevel g μ₁ L₁ L₂ L₃ C₁) (h2 : AssInnerlevel g μ₂ L₁' L₂' L₃' C₁')
    (x : EuclideanSpace ℝ (Fin n)) :
    globalHypergrad (f := f) h1 x = globalHypergrad (f := f) h2 x := by
  simp only [globalHypergrad_def, lg_localHypergrad_congr_proof h1 h2]

private lemma lg_lyapunov_diff_div_tau_le {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : Matrix (Fin m) (Fin m) ℝ} {Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ : Type u}
    [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂] [MeasurableSpace Ξ₃]
    [MeasurableSpace Sig₁] [MeasurableSpace Sig₂]
    {oracles : LoPAOracles m n p Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂}
    {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {sampleVar : ∀ idx : ℕ × Fin m × StochSlot, Ω → SampleSpace Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ idx.2.2}
    (hm : 0 < m)
    {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ σgθ σgθθ σgxθ σfθ σfx τ cLam cBeta cGam u α phiMin : ℝ}
    (hNet : AssNetwork m W ρ) (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (hlow : ∀ x, phiMin ≤ globalObjective f g x)
    (init : LoPAState m n p) (hαu : α ≤ u)
    (hval : ValidLGStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ
      α (cBeta * α) (cLam * α) (cGam * α) τ) (K : ℕ) :
    (lgLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ
          α (cBeta * α) (cLam * α) (cGam * α) τ init -
        ∫ ω, lgLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ
          α (cBeta * α) (cLam * α) (cGam * α) τ
          (lopaSeq W oracles false α (cBeta * α) (cLam * α) (cGam * α) τ sampleVar init
            (K + 1) ω) ∂μ) / τ ≤
      lgVhat0 (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ τ cLam cBeta cGam u init -
        phiMin / τ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hNet.2.2.2.1.2
  have hμg0 := hIn.1.1; have hCgxθ0 := hIn.1.2.2.2.2
  rcases lg_consts_pos hOut.1.1 hOut.1.2.1 hOut.1.2.2 hμg0 hIn.1.2.1
    hIn.1.2.2.1 hIn.1.2.2.2.1 hCgxθ0 with ⟨_, _, _, _, _, _, hω, hA, hφ⟩
  rcases validLGStepsizes_pos hOut.1.1 hOut.1.2.1 hOut.1.2.2 hμg0 hIn.1.2.1
    hIn.1.2.2.1 hIn.1.2.2.2.1 hCgxθ0 hval with ⟨hlam0, hβ0, hγ0⟩
  rw [validLGStepsizes_iff] at hval
  have hτ0 : 0 < τ := hval.1.1
  have hα0 : 0 < α := hval.1.2.2
  have hcLam0 : 0 < cLam := pos_of_mul_pos_left hlam0 hα0.le
  have hcBeta0 : 0 < cBeta := pos_of_mul_pos_left hβ0 hα0.le
  have hcGam0 : 0 < cGam := pos_of_mul_pos_left hγ0 hα0.le
  let d₁ := lgD1 μg Cgxθ α (cLam * α) τ
  let d₂ := lgD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α (cBeta * α) τ
  let d₃ := lgD3 α (cGam * α) τ
  let d₄ := lgD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α (cGam * α) τ
  let d₅ := lgD5 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α
  have hd₁ : 0 ≤ d₁ := by dsimp only [d₁]; rw [lgD1_def]; positivity
  have hd₂ : 0 ≤ d₂ := by dsimp only [d₂]; rw [lgD2_def]; positivity
  have hd₃ : 0 ≤ d₃ := by dsimp only [d₃]; rw [lgD3_def]; positivity
  have hd₄ : 0 ≤ d₄ := by dsimp only [d₄]; rw [lgD4_def]; positivity
  have hd₅ : 0 ≤ d₅ := by dsimp only [d₅]; rw [lgD5_def]; positivity
  have hd₀ : 0 ≤ lgD0 := by rw [lgD0_def]; norm_num
  have hd₆ : 0 ≤ lgD6 := by rw [lgD6_def]
  have hlb := integral_lopaLyapunov_ge_of_bddBelow (W := W) hm hOut hIn hStoch false
    α (cBeta * α) (cLam * α) (cGam * α) τ init hd₀ hd₁ hd₂ hd₃ hd₄ hd₅ hd₆ hlow (K + 1)
  have hlb' : phiMin ≤ ∫ ω, lgLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ
      α (cBeta * α) (cLam * α) (cGam * α) τ
      (lopaSeq W oracles false α (cBeta * α) (cLam * α) (cGam * α) τ sampleVar init (K + 1) ω) ∂μ :=
    by
    simp_rw [lgLyapunov_def]
    simpa only [lgD0_def, one_mul] using hlb
  have hnum : lgLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ
        α (cBeta * α) (cLam * α) (cGam * α) τ init -
      ∫ ω, lgLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ
        α (cBeta * α) (cLam * α) (cGam * α) τ
        (lopaSeq W oracles false α (cBeta * α) (cLam * α) (cGam * α) τ sampleVar init
          (K + 1) ω) ∂μ ≤
      lgLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ
        α (cBeta * α) (cLam * α) (cGam * α) τ init - phiMin := sub_le_sub_left hlb' _
  refine ((div_le_div_of_nonneg_right hnum hτ0.le).trans_eq (sub_div _ _ _)).trans
    (sub_le_sub_right ?_ _)
  rw [lgLyapunov_def, lgVhat0_def, lopaLyapunov_def, lopaLyapunov_def, lgD0_def, lgD6_def]
  have hd1_eq : d₁ / τ = 8 * Cgxθ ^ 2 / (μg * cLam) := by
    dsimp only [d₁]; rw [lgD1_def]; field_simp [hτ0.ne', hα0.ne', hμg0.ne', hcLam0.ne']
  have hd2_eq : d₂ / τ = (Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) /
      (omegaTheta μg Lgθ * cBeta) := by
    dsimp only [d₂]; rw [lgD2_def]; field_simp [hτ0.ne', hα0.ne', hω.ne', hcBeta0.ne']
  have hd3_eq : d₃ / τ = 1 / (2 * cGam) := by
    dsimp only [d₃]; rw [lgD3_def]; field_simp [hτ0.ne', hα0.ne', hcGam0.ne']
  have hα2 : α ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hα0.le hαu 2
  have hd4_le : d₄ / τ ≤
      24 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * u ^ 2 / ((1 - ρ) ^ 2 * cGam) := by
    dsimp only [d₄]; rw [lgD4_def]
    rw [show 24 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * τ * α ^ 3 /
        ((1 - ρ) ^ 2 * (cGam * α)) / τ =
      24 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * α ^ 2 / ((1 - ρ) ^ 2 * cGam) by
        field_simp [hτ0.ne', hα0.ne', h1ρ.ne', hcGam0.ne']]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hα2 (by positivity)) (by positivity)
  have hd5_le : d₅ / τ ≤ 4 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * u / (τ * (1 - ρ)) :=
    by
    dsimp only [d₅]; rw [lgD5_def, div_div, mul_comm (1 - ρ) τ]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hαu (by positivity)) (by positivity)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm4 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd4_le hm_nn)
    (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
      sq_nonneg ‖localHypergrad (f := f) hIn i (nodeAvg init.x) - init.z i‖)
  have hm5 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd5_le hm_nn)
    (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg ‖init.x i - nodeAvg init.x‖)
  change (1 * globalObjective f g (nodeAvg init.x) +
      d₁ / m * ∑ i : Fin m, ‖init.v i - vStar (f := f) hIn i (nodeAvg init.x)‖ ^ 2 +
      d₂ / m * ∑ i : Fin m, ‖init.θ i - thetaStar g i (nodeAvg init.x)‖ ^ 2 +
      d₃ * ‖globalHypergrad (f := f) hIn (nodeAvg init.x) - nodeAvg init.z‖ ^ 2 +
      d₄ / m * ∑ i : Fin m, ‖localHypergrad (f := f) hIn i (nodeAvg init.x) - init.z i‖ ^ 2 +
      d₅ / m * ∑ i : Fin m, ‖init.x i - nodeAvg init.x‖ ^ 2 +
      0 / m * ∑ i : Fin m, ‖init.y i - nodeAvg init.y‖ ^ 2) / τ ≤ _
  rw [show (1 * globalObjective f g (nodeAvg init.x) +
      d₁ / m * ∑ i : Fin m, ‖init.v i - vStar (f := f) hIn i (nodeAvg init.x)‖ ^ 2 +
      d₂ / m * ∑ i : Fin m, ‖init.θ i - thetaStar g i (nodeAvg init.x)‖ ^ 2 +
      d₃ * ‖globalHypergrad (f := f) hIn (nodeAvg init.x) - nodeAvg init.z‖ ^ 2 +
      d₄ / m * ∑ i : Fin m, ‖localHypergrad (f := f) hIn i (nodeAvg init.x) - init.z i‖ ^ 2 +
      d₅ / m * ∑ i : Fin m, ‖init.x i - nodeAvg init.x‖ ^ 2 +
      0 / m * ∑ i : Fin m, ‖init.y i - nodeAvg init.y‖ ^ 2) / τ =
    1 / τ * globalObjective f g (nodeAvg init.x) +
      d₁ / τ / m * ∑ i : Fin m, ‖init.v i - vStar (f := f) hIn i (nodeAvg init.x)‖ ^ 2 +
      d₂ / τ / m * ∑ i : Fin m, ‖init.θ i - thetaStar g i (nodeAvg init.x)‖ ^ 2 +
      d₃ / τ * ‖globalHypergrad (f := f) hIn (nodeAvg init.x) - nodeAvg init.z‖ ^ 2 +
      d₄ / τ / m * ∑ i : Fin m, ‖localHypergrad (f := f) hIn i (nodeAvg init.x) - init.z i‖ ^ 2 +
      d₅ / τ / m * ∑ i : Fin m, ‖init.x i - nodeAvg init.x‖ ^ 2 +
      0 / m * ∑ i : Fin m, ‖init.y i - nodeAvg init.y‖ ^ 2 by ring,
    hd1_eq, hd2_eq, hd3_eq]
  linarith only [hm4, hm5]

private lemma sigmaLGSq_le_lgSigmaHat_sq {m : ℕ} (hm : 0 < m)
    {μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθ σgθθ σgxθ σfθ σfx α τ cLam cBeta cGam : ℝ}
    (hLfx : 0 < Lfx) (hLfθ : 0 < Lfθ) (hCfθ : 0 < Cfθ)
    (hμg : 0 < μg) (hLgθ : 0 < Lgθ) (hLgxθ : 0 < Lgxθ) (hLgθθ : 0 < Lgθθ) (hCgxθ : 0 < Cgxθ)
    (hρ1 : ρ < 1) (hτ0 : 0 < τ) (hα0 : 0 < α) (hcLam : 0 < cLam) (hcBeta : 0 < cBeta)
    (hcGam : 0 < cGam)
    (hσgθ : 0 ≤ σgθ) (hσgθθ : 0 ≤ σgθθ) (hσgxθ : 0 ≤ σgxθ) (hσfθ : 0 ≤ σfθ) (hσfx : 0 ≤ σfx)
    (hsmall : 48 * (m : ℝ) * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * α ^ 2 ≤
      (1 - ρ) ^ 2) :
    sigmaLGSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθ σgθθ σgxθ σfθ σfx
        α (cBeta * α) (cLam * α) (cGam * α) τ ≤
      (lgSigmaHat m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σgxθ σfθ σfx cLam cBeta cGam) ^ 2 :=
  by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  rcases lg_consts_pos hLfx hLfθ hCfθ hμg hLgθ hLgxθ hLgθθ hCgxθ with
    ⟨hM, _, _, _, _, _, hω, hA, hφ⟩
  set d₁τ := 8 * Cgxθ ^ 2 / (μg * cLam)
  set d₂τ := (Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) /
      (omegaTheta μg Lgθ * cBeta)
  set d₃τ := 1 / (2 * cGam)
  have hd₁τ : 0 ≤ d₁τ := by dsimp only [d₁τ]; positivity
  have hd₂τ : 0 ≤ d₂τ := by dsimp only [d₂τ]; positivity
  have hd₃τ : 0 ≤ d₃τ := by dsimp only [d₃τ]; positivity
  rw [sigmaLGSq_def, lgSigmaHat_def, lgSigmaP_def, lgSigmaC_def]
  rw [show lgD1 μg Cgxθ α (cLam * α) τ / τ = d₁τ by
        rw [lgD1_def]; dsimp only [d₁τ]; field_simp [hτ0.ne', hα0.ne', hμg.ne', hcLam.ne'],
      show lgD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α (cBeta * α) τ / τ = d₂τ by
        rw [lgD2_def]; dsimp only [d₂τ]; field_simp [hτ0.ne', hα0.ne', hω.ne', hcBeta.ne'],
      show lgD3 α (cGam * α) τ / τ = d₃τ by
        rw [lgD3_def]; dsimp only [d₃τ]; field_simp [hτ0.ne', hα0.ne', hcGam.ne'],
      show (cGam * α) ^ 2 / α ^ 2 = cGam ^ 2 by field_simp [hα0.ne'],
      show (cLam * α) ^ 2 / α ^ 2 = cLam ^ 2 by field_simp [hα0.ne'],
      show (cBeta * α) ^ 2 / α ^ 2 = cBeta ^ 2 by field_simp [hα0.ne']]
  have h4le : lgD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α (cGam * α) τ / τ ≤
      (1 / (m : ℝ)) * d₃τ := by
    rw [show lgD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α (cGam * α) τ / τ =
      24 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * α ^ 2 / ((1 - ρ) ^ 2 * cGam) by
        rw [lgD4_def]; field_simp [hτ0.ne', hα0.ne', h1ρ.ne', hcGam.ne']]
    dsimp only [d₃τ]
    rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hcGam]
  let x : ℝ := Real.sqrt 2 * (Real.sqrt d₁τ * (σfθ + 2 * boundM Cfθ μg * σgθθ) * cLam)
  let y : ℝ := Real.sqrt 2 * (Real.sqrt d₂τ * σgθ * cBeta)
  let z : ℝ := (Real.sqrt 2 / Real.sqrt m) *
    (Real.sqrt d₃τ * (σfx + 2 * boundM Cfθ μg * σgxθ) * cGam)
  have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
  have hy_nn : 0 ≤ y := by dsimp only [y]; positivity
  have hz_nn : 0 ≤ z := by dsimp only [z]; positivity
  rw [show Real.sqrt 2 * (Real.sqrt d₁τ * (σfθ + 2 * boundM Cfθ μg * σgθθ) * cLam +
      Real.sqrt d₂τ * σgθ * cBeta) +
      Real.sqrt 2 / Real.sqrt m * (Real.sqrt d₃τ * (σfx + 2 * boundM Cfθ μg * σgxθ) * cGam) =
      x + y + z by dsimp only [x, y, z]; ring]
  have hx_sq : 2 * d₁τ * (σfθ ^ 2 + 2 * (boundM Cfθ μg) ^ 2 * σgθθ ^ 2) * cLam ^ 2 ≤ x ^ 2 := by
    rw [show x ^ 2 = 2 * d₁τ * (σfθ + 2 * boundM Cfθ μg * σgθθ) ^ 2 * cLam ^ 2 by
      dsimp only [x]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt hd₁τ]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by nlinarith only [mul_nonneg hσfθ (mul_nonneg hM.le hσgθθ),
        sq_nonneg (boundM Cfθ μg * σgθθ)])
      (by positivity)) (sq_nonneg cLam)
  have hy_sq : 2 * d₂τ * σgθ ^ 2 * cBeta ^ 2 = y ^ 2 := by
    dsimp only [y]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hd₂τ]
    ring
  have hz_sq : ((1 / (m : ℝ)) * d₃τ +
      lgD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α (cGam * α) τ / τ) *
      (σfx ^ 2 + 2 * (boundM Cfθ μg) ^ 2 * σgxθ ^ 2) * cGam ^ 2 ≤ z ^ 2 := by
    have h4sum : (1 / (m : ℝ)) * d₃τ +
        lgD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α (cGam * α) τ / τ ≤ (2 / (m : ℝ)) * d₃τ := by
      rw [show (2 / (m : ℝ)) * d₃τ = (1 / (m : ℝ)) * d₃τ + (1 / (m : ℝ)) * d₃τ by ring]
      linarith only [h4le]
    rw [show z ^ 2 = (2 / (m : ℝ)) * d₃τ * (σfx + 2 * boundM Cfθ μg * σgxθ) ^ 2 * cGam ^ 2 by
      dsimp only [z]; rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt hm_pos.le, Real.sq_sqrt hd₃τ]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h4sum
      (by nlinarith only [mul_nonneg hσfx (mul_nonneg hM.le hσgxθ),
        sq_nonneg (boundM Cfθ μg * σgxθ)])
      (by positivity) (by positivity)) (sq_nonneg cGam)
  have hsq_exp : (x + y + z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 2 * (x * y + y * z + z * x) := by ring
  have hcross : 0 ≤ x * y + y * z + z * x :=
    add_nonneg (add_nonneg (mul_nonneg hx_nn hy_nn) (mul_nonneg hy_nn hz_nn))
      (mul_nonneg hz_nn hx_nn)
  linarith only [hx_sq, hy_sq, hz_sq, hsq_exp, hcross]

private lemma cubic_opt_identities {a₀ a₂ N : ℝ} (ha₀ : 0 < a₀) (ha₂ : 0 < a₂) (hN : 0 < N) :
    let α₂ : ℝ := (a₀ / (a₂ * N)) ^ ((1 : ℝ) / 3)
    0 < α₂ ∧
      a₂ * α₂ ^ 2 = a₂ ^ ((1 : ℝ) / 3) * (a₀ / N) ^ ((2 : ℝ) / 3) ∧
      a₀ / (α₂ * N) = a₂ ^ ((1 : ℝ) / 3) * (a₀ / N) ^ ((2 : ℝ) / 3) := by
  intro α₂
  have hα₂_pos : 0 < α₂ := Real.rpow_pos_of_pos (by positivity) _
  have hq_pos : 0 < a₀ / N := by positivity
  have hfrac : a₀ / (a₂ * N) = (a₀ / N) / a₂ := by field_simp [ha₂.ne', hN.ne']
  refine ⟨hα₂_pos, ?_, ?_⟩
  · dsimp only [α₂]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show ((1 : ℝ) / 3) * (2 : ℕ) = (2 : ℝ) / 3 by norm_num,
      hfrac, Real.div_rpow hq_pos.le ha₂.le]
    have h1 : a₂ / a₂ ^ ((2 : ℝ) / 3) = a₂ ^ ((1 : ℝ) / 3) := by
      calc a₂ / a₂ ^ ((2 : ℝ) / 3) = a₂ ^ (1 : ℝ) / a₂ ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]
        _ = a₂ ^ ((1 : ℝ) - (2 : ℝ) / 3) := (Real.rpow_sub ha₂ _ _).symm
        _ = a₂ ^ ((1 : ℝ) / 3) := by norm_num
    rw [mul_div_assoc', mul_comm a₂, mul_div_assoc, h1, mul_comm]
  · have hstep : a₀ / (α₂ * N) = (a₀ / N) / α₂ := by field_simp [hN.ne', hα₂_pos.ne']
    rw [hstep]
    dsimp only [α₂]
    rw [hfrac, Real.div_rpow hq_pos.le ha₂.le, div_div_eq_mul_div]
    have h1 : (a₀ / N) / (a₀ / N) ^ ((1 : ℝ) / 3) = (a₀ / N) ^ ((2 : ℝ) / 3) := by
      calc (a₀ / N) / (a₀ / N) ^ ((1 : ℝ) / 3)
          = (a₀ / N) ^ (1 : ℝ) / (a₀ / N) ^ ((1 : ℝ) / 3) := by rw [Real.rpow_one]
        _ = (a₀ / N) ^ ((1 : ℝ) - (1 : ℝ) / 3) := (Real.rpow_sub hq_pos _ _).symm
        _ = (a₀ / N) ^ ((2 : ℝ) / 3) := by norm_num
    rw [mul_div_right_comm, h1, mul_comm]

/-- Pure scalar step-size balancing inequality for the cubic-quadratic-hyperbolic sum
`a₀ / (α N) + a₁ α + a₂ α^2` (`EQ-discussion1`–`EQ-a0-a2`). -/
private lemma lg_balance_cubic {a₀ a₂ u N : ℝ}
    (ha₀ : 0 < a₀) (ha₂ : 0 ≤ a₂) (hu : 0 < u) (hN : 0 < N) :
    ∃ α : ℝ, 0 < α ∧ α ≤ u ∧
      a₀ / (α * N) + a₂ * α ^ 2 ≤
        a₀ / (u * N) + 2 * a₂ ^ ((1 : ℝ) / 3) * (a₀ / N) ^ ((2 : ℝ) / 3) := by
  rcases eq_or_lt_of_le ha₂ with rfl | ha₂_pos
  · refine ⟨u, hu, le_rfl, ?_⟩
    rw [zero_mul, add_zero, Real.zero_rpow (by norm_num), mul_zero, zero_mul, add_zero]
  · let α₂ : ℝ := (a₀ / (a₂ * N)) ^ ((1 : ℝ) / 3)
    rcases cubic_opt_identities ha₀ ha₂_pos hN with ⟨hα₂_pos, hα₂_sq, hα₂_inv⟩
    refine ⟨min u α₂, lt_min hu hα₂_pos, min_le_left _ _, ?_⟩
    rcases le_total u α₂ with hle | hle
    · rw [min_eq_left hle]
      have h2 : a₂ * u ^ 2 ≤ a₂ * α₂ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hle 2) ha₂_pos.le
      rw [hα₂_sq] at h2
      linarith [show 0 ≤ a₂ ^ ((1 : ℝ) / 3) * (a₀ / N) ^ ((2 : ℝ) / 3) by positivity]
    · rw [min_eq_right hle, hα₂_inv, hα₂_sq]
      linarith [show 0 ≤ a₀ / (u * N) by positivity]

private lemma lg_balance_three {a₀ a₁ a₂ u N : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂) (hu : 0 < u) (hN : 0 < N) :
    ∃ α : ℝ, 0 < α ∧ α ≤ u ∧ α ^ 2 ≤ a₀ / (a₁ * N) ∧
      a₀ / (α * N) + a₁ * α + a₂ * α ^ 2 ≤
        a₀ / (u * N) + 2 * Real.sqrt (a₁ * a₀ / N) +
          2 * a₂ ^ ((1 : ℝ) / 3) * (a₀ / N) ^ ((2 : ℝ) / 3) := by
  let α₁ : ℝ := Real.sqrt (a₀ / (a₁ * N))
  have hα₁_pos : 0 < α₁ := Real.sqrt_pos.2 (by positivity)
  have hα₁_sq : α₁ ^ 2 = a₀ / (a₁ * N) := Real.sq_sqrt (by positivity)
  have hα₁_t1 : a₁ * α₁ = Real.sqrt (a₁ * a₀ / N) := by
    have hsq : (a₁ * α₁) ^ 2 = a₁ * a₀ / N := by
      rw [mul_pow, hα₁_sq]; field_simp [ha₁.ne', hN.ne']
    rw [← Real.sqrt_sq (by positivity : 0 ≤ a₁ * α₁), hsq]
  have hα₁_t0 : a₀ / (α₁ * N) = Real.sqrt (a₁ * a₀ / N) := by
    have hsq : (a₀ / (α₁ * N)) ^ 2 = a₁ * a₀ / N := by
      rw [div_pow, mul_pow, hα₁_sq]; field_simp [ha₀.ne', ha₁.ne', hN.ne']
    rw [← Real.sqrt_sq (by positivity : 0 ≤ a₀ / (α₁ * N)), hsq]
  rcases eq_or_lt_of_le ha₂ with rfl | ha₂_pos
  · refine ⟨min u α₁, lt_min hu hα₁_pos, min_le_left _ _,
      (pow_le_pow_left₀ (lt_min hu hα₁_pos).le (min_le_right _ _) 2).trans_eq hα₁_sq, ?_⟩
    rw [zero_mul, add_zero, Real.zero_rpow (by norm_num), mul_zero, zero_mul, add_zero]
    rcases le_total u α₁ with hle | hle
    · rw [min_eq_left hle]
      have h1 : a₁ * u ≤ a₁ * α₁ := mul_le_mul_of_nonneg_left hle ha₁.le
      rw [hα₁_t1] at h1
      linarith [Real.sqrt_nonneg (a₁ * a₀ / N)]
    · rw [min_eq_right hle, hα₁_t0, hα₁_t1]
      linarith [show 0 ≤ a₀ / (u * N) by positivity]
  · let α₂ : ℝ := (a₀ / (a₂ * N)) ^ ((1 : ℝ) / 3)
    rcases cubic_opt_identities ha₀ ha₂_pos hN with ⟨hα₂_pos, hα₂_sq, hα₂_inv⟩
    let α : ℝ := min u (min α₁ α₂)
    have hα_pos : 0 < α := lt_min hu (lt_min hα₁_pos hα₂_pos)
    refine ⟨α, hα_pos, min_le_left _ _,
      (pow_le_pow_left₀ hα_pos.le ((min_le_right _ _).trans (min_le_left _ _)) 2).trans_eq hα₁_sq,
      ?_⟩
    have hT0_nn : 0 ≤ a₀ / (u * N) := by positivity
    have hT1_nn : 0 ≤ Real.sqrt (a₁ * a₀ / N) := Real.sqrt_nonneg _
    have hT2_nn : 0 ≤ a₂ ^ ((1 : ℝ) / 3) * (a₀ / N) ^ ((2 : ℝ) / 3) := by positivity
    rcases le_total u (min α₁ α₂) with hu_min | h12_min
    · rw [show α = u from min_eq_left hu_min]
      have h1 : a₁ * u ≤ Real.sqrt (a₁ * a₀ / N) :=
        (mul_le_mul_of_nonneg_left (hu_min.trans (min_le_left _ _)) ha₁.le).trans_eq hα₁_t1
      have h2 : a₂ * u ^ 2 ≤ a₂ ^ ((1 : ℝ) / 3) * (a₀ / N) ^ ((2 : ℝ) / 3) :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le (hu_min.trans (min_le_right _ _)) 2)
          ha₂_pos.le).trans_eq hα₂_sq
      linarith
    · rw [show α = min α₁ α₂ from min_eq_right h12_min]
      rcases le_total α₁ α₂ with h12 | h21
      · rw [min_eq_left h12, hα₁_t0, hα₁_t1]
        have h2 : a₂ * α₁ ^ 2 ≤ a₂ ^ ((1 : ℝ) / 3) * (a₀ / N) ^ ((2 : ℝ) / 3) :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα₁_pos.le h12 2) ha₂_pos.le).trans_eq
            hα₂_sq
        linarith
      · rw [min_eq_right h21, hα₂_inv, hα₂_sq]
        have h1 : a₁ * α₂ ≤ Real.sqrt (a₁ * a₀ / N) :=
          (mul_le_mul_of_nonneg_left h21 ha₁.le).trans_eq hα₁_t1
        linarith

private lemma four_cubic_const_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * (4 * x) ^ ((1 : ℝ) / 3) * (4 * y) ^ ((2 : ℝ) / 3) =
      8 * x ^ ((1 : ℝ) / 3) * y ^ ((2 : ℝ) / 3) := by
  rw [Real.mul_rpow (by norm_num) hx, Real.mul_rpow (by norm_num) hy]
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 3) * (4 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]; norm_num
  calc 2 * ((4 : ℝ) ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 3)) *
        ((4 : ℝ) ^ ((2 : ℝ) / 3) * y ^ ((2 : ℝ) / 3))
      = 2 * ((4 : ℝ) ^ ((1 : ℝ) / 3) * (4 : ℝ) ^ ((2 : ℝ) / 3)) *
          x ^ ((1 : ℝ) / 3) * y ^ ((2 : ℝ) / 3) := by ring
    _ = 8 * x ^ ((1 : ℝ) / 3) * y ^ ((2 : ℝ) / 3) := by rw [h4]; ring

end Helpers

/-! ### Explicit Corollaries 1 and 3 (`CO-1` and `CO-3`) -/

section ExplicitCorollaries

variable {m n p : ℕ}
  {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
  {W : Matrix (Fin m) (Fin m) ℝ}
  {Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ : Type u}
  [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂] [MeasurableSpace Ξ₃]
  [MeasurableSpace Sig₁] [MeasurableSpace Sig₂]
  {oracles : LoPAOracles m n p Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂}
  {Ω : Type v} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {sampleVar : ∀ idx : ℕ × Fin m × StochSlot, Ω → SampleSpace Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ idx.2.2}
  {σgθ σgθθ σgxθ σfθ σfx : ℝ}

/-- **Corollary 1** (`CO-1`, `EQ-a0-a2`): explicit three-term non-asymptotic convergence rate of
`LoPA-LG` for proportional step sizes `(β, λ, γ) = (cBeta α, cLam α, cGam α)` with `0 < α ≤ u`. -/
theorem co_1_explicit (hm : 0 < m)
    {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ bfSq bgSq τ cLam cBeta cGam u phiMin Δ : ℝ}
    (hNet : AssNetwork m W ρ) (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hHet : AssHeterogeneity f g bfSq bgSq)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (hlow : ∀ x, phiMin ≤ globalObjective f g x)
    (init : LoPAState m n p) (hyz : init.y = init.z)
    (hτ0 : 0 < τ) (hcLam : 0 < cLam) (hcBeta : 0 < cBeta) (hcGam : 0 < cGam) (hu : 0 < u)
    (hu_valid : ∀ α : ℝ, 0 < α → α ≤ u →
      ValidLGStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ
        α (cBeta * α) (cLam * α) (cGam * α) τ)
    (hΔ0 : 0 < Δ)
    (hΔ : lgVhat0 (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ τ cLam cBeta cGam u init -
      phiMin / τ ≤ Δ) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      ∃ α β lam γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < lam ∧ 0 < γ ∧
        (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
            ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg
              (lopaSeq W oracles false α β lam γ τ sampleVar init k ω).x)‖ ^ 2 ∂μ ≤
          4 * Δ / (u * ((K : ℝ) + 1)) +
            8 * lgSigmaHat m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ
                σgθ σgθθ σgxθ σfθ σfx cLam cBeta cGam *
              Real.sqrt Δ / Real.sqrt ((K : ℝ) + 1) +
            8 * ((varthetaLG μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ *
                heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq / (m : ℝ)) ^
                ((1 : ℝ) / 3)) *
              (Δ / ((K : ℝ) + 1)) ^ ((2 : ℝ) / 3) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hNet.2.2.2.1.2
  have hμg0 := hIn.1.1; have hCgxθ0 := hIn.1.2.2.2.2
  rcases hStoch.1 with ⟨hσgθ, hσgθθ, hσgxθ, hσfθ, hσfx⟩
  rcases hHet.1 with ⟨hbf0, hbg0⟩
  rcases lg_consts_pos hOut.1.1 hOut.1.2.1 hOut.1.2.2 hμg0 hIn.1.2.1
    hIn.1.2.2.1 hIn.1.2.2.2.1 hCgxθ0 with ⟨hM, _, _, _, _, _, hω, hA, hφ⟩
  set ϑ := varthetaLG μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ
  set b2 := heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq
  have hϑ_pos : 0 < ϑ := by dsimp only [ϑ]; rw [varthetaLG_def]; positivity
  have hb2_nn : 0 ≤ b2 := by
    dsimp only [b2]; rw [heterogeneityB2_def, heterogeneityC1_def, heterogeneityC2_def]; positivity
  set H := ϑ * b2 / (m : ℝ)
  have hH_nn : 0 ≤ H := by dsimp only [H]; positivity
  set σhat :=
    lgSigmaHat m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σgxθ σfθ σfx cLam cBeta cGam
  have hσhat_nn : 0 ≤ σhat := by
    dsimp only [σhat]; rw [lgSigmaHat_def, lgSigmaP_def, lgSigmaC_def]; positivity
  rcases eq_or_lt_of_le hσhat_nn with hσ0 | hσ_pos
  · have hzero : σgθ = 0 ∧ σgθθ = 0 ∧ σgxθ = 0 ∧ σfθ = 0 ∧ σfx = 0 := by
      have hsum0 : Real.sqrt 2 *
          (Real.sqrt (8 * Cgxθ ^ 2 / (μg * cLam)) * (σfθ + 2 * boundM Cfθ μg * σgθθ) * cLam +
            Real.sqrt ((Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) /
              (omegaTheta μg Lgθ * cBeta)) * σgθ * cBeta) +
          (Real.sqrt 2 / Real.sqrt m) *
            (Real.sqrt (1 / (2 * cGam)) * (σfx + 2 * boundM Cfθ μg * σgxθ) * cGam) = 0 := by
        simpa [σhat, lgSigmaHat_def, lgSigmaP_def, lgSigmaC_def] using hσ0.symm
      have ha_pos : 0 < Real.sqrt 2 * (Real.sqrt (8 * Cgxθ ^ 2 / (μg * cLam)) * cLam) := by
        positivity
      have hb_pos : 0 < Real.sqrt 2 * (Real.sqrt ((Lfgx Lfx Cfθ μg Lgxθ +
          32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) /
            (omegaTheta μg Lgθ * cBeta)) * cBeta) := by positivity
      have hc_pos : 0 < (Real.sqrt 2 / Real.sqrt m) * (Real.sqrt (1 / (2 * cGam)) * cGam) := by
        positivity
      have hrew : Real.sqrt 2 * (Real.sqrt (8 * Cgxθ ^ 2 / (μg * cLam)) * cLam) *
          (σfθ + 2 * boundM Cfθ μg * σgθθ) +
          Real.sqrt 2 * (Real.sqrt ((Lfgx Lfx Cfθ μg Lgxθ +
            32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) /
              (omegaTheta μg Lgθ * cBeta)) * cBeta) * σgθ +
          (Real.sqrt 2 / Real.sqrt m) * (Real.sqrt (1 / (2 * cGam)) * cGam) *
            (σfx + 2 * boundM Cfθ μg * σgxθ) = 0 := by linarith
      have h1_nn : 0 ≤ σfθ + 2 * boundM Cfθ μg * σgθθ := by positivity
      have h3_nn : 0 ≤ σfx + 2 * boundM Cfθ μg * σgxθ := by positivity
      have h1 : σfθ + 2 * boundM Cfθ μg * σgθθ = 0 := by
        nlinarith only [hrew, ha_pos, hb_pos, hc_pos, h1_nn, hσgθ, h3_nn]
      have h2 : σgθ = 0 := by
        nlinarith only [hrew, ha_pos, hb_pos, hc_pos, h1_nn, hσgθ, h3_nn]
      have h3 : σfx + 2 * boundM Cfθ μg * σgxθ = 0 := by
        nlinarith only [hrew, ha_pos, hb_pos, hc_pos, h1_nn, hσgθ, h3_nn]
      exact ⟨h2, by nlinarith only [h1, hσfθ, hM, hσgθθ],
        by nlinarith only [h3, hσfx, hM, hσgxθ],
        by nlinarith only [h1, hσfθ, hM, hσgθθ],
        by nlinarith only [h3, hσfx, hM, hσgxθ]⟩
    refine ⟨0, fun K _ ↦ ?_⟩
    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    obtain ⟨α, hα0, hαu, hbal⟩ :=
      lg_balance_cubic (by positivity : 0 < 4 * Δ) (by positivity : 0 ≤ 4 * H) hu hK1
    have hval := hu_valid α hα0 hαu
    refine ⟨α, cBeta * α, cLam * α, cGam * α, hα0, by positivity, by positivity, by positivity, ?_⟩
    have hth1 := th_1_of_stepsizes (W := W) hm hNet hOut hIn hHet hStoch init hyz hval K
    have hdiff := (lg_lyapunov_diff_div_tau_le (W := W) hm hNet hOut hIn hStoch hlow init hαu
      hval K).trans hΔ
    have hsig0 : sigmaLGSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθ σgθθ σgxθ σfθ σfx
        α (cBeta * α) (cLam * α) (cGam * α) τ = 0 := by
      rw [sigmaLGSq_def, hzero.1, hzero.2.1, hzero.2.2.1, hzero.2.2.2.1, hzero.2.2.2.2]; ring
    dsimp only at hth1
    rw [hsig0, mul_zero, add_zero] at hth1
    rw [← hσ0, mul_zero, zero_mul, zero_div, add_zero]
    have hbase : (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
          ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg
            (lopaSeq W oracles false α (cBeta * α) (cLam * α) (cGam * α) τ sampleVar init k ω).x)‖
              ^ 2 ∂μ ≤
        4 * Δ / (α * ((K : ℝ) + 1)) + 4 * H * α ^ 2 := by
      rw [show ∀ x : ℝ, 4 * x / (τ * α * ((K : ℝ) + 1)) = 4 * (x / τ) / (α * ((K : ℝ) + 1)) from
        fun x ↦ by field_simp [hτ0.ne', hα0.ne', hK1.ne']] at hth1
      have ht1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiff (by norm_num : (0 : ℝ) ≤ 4))
        (by positivity : 0 ≤ α * ((K : ℝ) + 1))
      have hhet_eq : (4 * ϑ / (m : ℝ)) * α ^ 2 * b2 = 4 * H * α ^ 2 := by dsimp only [H]; ring
      linarith
    refine (hbase.trans hbal).trans_eq ?_
    rw [show 4 * Δ / ((K : ℝ) + 1) = 4 * (Δ / ((K : ℝ) + 1)) by ring,
      four_cubic_const_eq hH_nn (by positivity)]
  · set φ := lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ
    let Bα : ℝ := (1 - ρ) ^ 2 / (48 * (m : ℝ) * φ)
    have hBα : 0 < Bα := by dsimp only [Bα]; positivity
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (Δ / (σhat ^ 2 * Bα))
    refine ⟨K₀, fun K hKK₀ ↦ ?_⟩
    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    obtain ⟨α, hα0, hαu, hα_sq, hbal⟩ := lg_balance_three
      (by positivity : 0 < 4 * Δ) (by positivity : 0 < 4 * σhat ^ 2)
      (by positivity : 0 ≤ 4 * H) hu hK1
    have hval := hu_valid α hα0 hαu
    refine ⟨α, cBeta * α, cLam * α, cGam * α, hα0, by positivity, by positivity, by positivity, ?_⟩
    have hth1 := th_1_of_stepsizes (W := W) hm hNet hOut hIn hHet hStoch init hyz hval K
    have hdiff := (lg_lyapunov_diff_div_tau_le (W := W) hm hNet hOut hIn hStoch hlow init hαu
      hval K).trans hΔ
    have hα_sq_B : α ^ 2 ≤ Bα := by
      have hK_ge : Δ / (σhat ^ 2 * Bα) ≤ (K : ℝ) + 1 := by
        linarith [Nat.cast_le (α := ℝ).2 hKK₀]
      rw [div_le_iff₀ (by positivity : 0 < σhat ^ 2 * Bα)] at hK_ge
      have h1 : 4 * Δ / (4 * σhat ^ 2 * ((K : ℝ) + 1)) ≤ Bα := by
        rw [div_le_iff₀ (by positivity : 0 < 4 * σhat ^ 2 * ((K : ℝ) + 1))]; linarith
      exact hα_sq.trans h1
    have hsmall : 48 * (m : ℝ) * φ * α ^ 2 ≤ (1 - ρ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hα_sq_B (by positivity : 0 ≤ 48 * (m : ℝ) * φ)
      exact h1.trans_eq (by dsimp only [Bα]; field_simp [hm_pos.ne', hφ.ne'])
    have hsig_le := sigmaLGSq_le_lgSigmaHat_sq hm hOut.1.1 hOut.1.2.1 hOut.1.2.2 hμg0 hIn.1.2.1
      hIn.1.2.2.1 hIn.1.2.2.2.1 hCgxθ0 hNet.2.2.2.1.2 hτ0 hα0 hcLam hcBeta hcGam
      hσgθ hσgθθ hσgxθ hσfθ hσfx hsmall
    dsimp only at hth1
    have hbase : (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
          ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg
            (lopaSeq W oracles false α (cBeta * α) (cLam * α) (cGam * α) τ sampleVar init k ω).x)‖
              ^ 2 ∂μ ≤
        4 * Δ / (α * ((K : ℝ) + 1)) + 4 * σhat ^ 2 * α + 4 * H * α ^ 2 := by
      rw [show ∀ x : ℝ, 4 * x / (τ * α * ((K : ℝ) + 1)) = 4 * (x / τ) / (α * ((K : ℝ) + 1)) from
        fun x ↦ by field_simp [hτ0.ne', hα0.ne', hK1.ne']] at hth1
      have ht1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiff (by norm_num : (0 : ℝ) ≤ 4))
        (by positivity : 0 ≤ α * ((K : ℝ) + 1))
      have ht2 := mul_le_mul_of_nonneg_left hsig_le (by positivity : 0 ≤ 4 * α)
      have hhet_eq : (4 * ϑ / (m : ℝ)) * α ^ 2 * b2 = 4 * H * α ^ 2 := by dsimp only [H]; ring
      linarith
    refine (hbase.trans hbal).trans_eq ?_
    have hsqrt_term : 2 * Real.sqrt (4 * σhat ^ 2 * (4 * Δ) / ((K : ℝ) + 1)) =
        8 * σhat * Real.sqrt Δ / Real.sqrt ((K : ℝ) + 1) := by
      rw [show 4 * σhat ^ 2 * (4 * Δ) / ((K : ℝ) + 1) =
          (4 * σhat) ^ 2 * Δ / ((K : ℝ) + 1) by ring,
        Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity : 0 ≤ 4 * σhat)]
      ring
    rw [hsqrt_term, show 4 * Δ / ((K : ℝ) + 1) = 4 * (Δ / ((K : ℝ) + 1)) by ring,
      four_cubic_const_eq hH_nn (by positivity)]

/-- **Corollary 3** (`CO-3`, `EQ-COR-3`, explicit form): deterministic specialization
(`σgθ = σgθθ = σgxθ = σfθ = σfx = 0`) of `LoPA-LG`, valid for every iteration horizon `K : ℕ`
with zero stochastic `1 / √(K + 1)` variance term. -/
theorem co_3_explicit (hm : 0 < m)
    {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ bfSq bgSq τ cLam cBeta cGam u phiMin Δ : ℝ}
    (hNet : AssNetwork m W ρ) (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hHet : AssHeterogeneity f g bfSq bgSq)
    (hStoch : AssStochastic f g oracles μ sampleVar 0 0 0 0 0)
    (hlow : ∀ x, phiMin ≤ globalObjective f g x)
    (init : LoPAState m n p) (hyz : init.y = init.z)
    (hτ0 : 0 < τ) (hcLam : 0 < cLam) (hcBeta : 0 < cBeta) (hcGam : 0 < cGam) (hu : 0 < u)
    (hu_valid : ∀ α : ℝ, 0 < α → α ≤ u →
      ValidLGStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ 0 0
        α (cBeta * α) (cLam * α) (cGam * α) τ)
    (hΔ0 : 0 < Δ)
    (hΔ : lgVhat0 (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ τ cLam cBeta cGam u init -
      phiMin / τ ≤ Δ)
    (K : ℕ) :
    ∃ α β lam γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < lam ∧ 0 < γ ∧
      (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
          ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg
            (lopaSeq W oracles false α β lam γ τ sampleVar init k ω).x)‖ ^ 2 ∂μ ≤
        4 * Δ / (u * ((K : ℝ) + 1)) +
          8 * ((varthetaLG μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ *
              heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq / (m : ℝ)) ^
              ((1 : ℝ) / 3)) *
            (Δ / ((K : ℝ) + 1)) ^ ((2 : ℝ) / 3) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hNet.2.2.2.1.2
  rcases hHet.1 with ⟨hbf0, hbg0⟩
  rcases lg_consts_pos hOut.1.1 hOut.1.2.1 hOut.1.2.2 hIn.1.1 hIn.1.2.1
    hIn.1.2.2.1 hIn.1.2.2.2.1 hIn.1.2.2.2.2 with ⟨_, _, _, _, _, _, _, _, hφ⟩
  set ϑ := varthetaLG μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ
  set b2 := heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq
  have hϑ_pos : 0 < ϑ := by dsimp only [ϑ]; rw [varthetaLG_def]; positivity
  have hb2_nn : 0 ≤ b2 := by
    dsimp only [b2]; rw [heterogeneityB2_def, heterogeneityC1_def, heterogeneityC2_def]; positivity
  set H := ϑ * b2 / (m : ℝ)
  have hH_nn : 0 ≤ H := by dsimp only [H]; positivity
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  obtain ⟨α, hα0, hαu, hbal⟩ :=
    lg_balance_cubic (by positivity : 0 < 4 * Δ) (by positivity : 0 ≤ 4 * H) hu hK1
  have hval := hu_valid α hα0 hαu
  refine ⟨α, cBeta * α, cLam * α, cGam * α, hα0, by positivity, by positivity, by positivity, ?_⟩
  have hth1 := th_1_of_stepsizes (W := W) hm hNet hOut hIn hHet hStoch init hyz hval K
  have hdiff := (lg_lyapunov_diff_div_tau_le (W := W) hm hNet hOut hIn hStoch hlow init hαu
    hval K).trans hΔ
  have hsig0 : sigmaLGSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ 0 0 0 0 0
      α (cBeta * α) (cLam * α) (cGam * α) τ = 0 := by rw [sigmaLGSq_def]; ring
  dsimp only at hth1
  rw [hsig0, mul_zero, add_zero] at hth1
  have hbase : (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
        ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg
          (lopaSeq W oracles false α (cBeta * α) (cLam * α) (cGam * α) τ sampleVar init k ω).x)‖
            ^ 2 ∂μ ≤
      4 * Δ / (α * ((K : ℝ) + 1)) + 4 * H * α ^ 2 := by
    rw [show ∀ x : ℝ, 4 * x / (τ * α * ((K : ℝ) + 1)) = 4 * (x / τ) / (α * ((K : ℝ) + 1)) from
      fun x ↦ by field_simp [hτ0.ne', hα0.ne', hK1.ne']] at hth1
    have ht1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiff (by norm_num : (0 : ℝ) ≤ 4))
      (by positivity : 0 ≤ α * ((K : ℝ) + 1))
    have hhet_eq : (4 * ϑ / (m : ℝ)) * α ^ 2 * b2 = 4 * H * α ^ 2 := by dsimp only [H]; ring
    linarith
  refine (hbase.trans hbal).trans_eq ?_
  rw [show 4 * Δ / ((K : ℝ) + 1) = 4 * (Δ / ((K : ℝ) + 1)) by ring,
    four_cubic_const_eq hH_nn (by positivity)]

end ExplicitCorollaries

/-! ### Uniform `(κ, 1 - ρ)` scaling helpers and rates for Corollaries 1 and 3 -/

section KappaRates

private lemma lg_kappa_scale_setup {C₀ S₀ κ ρ : ℝ}
    (hC₀ : 0 < C₀) (hS₀ : 0 ≤ S₀) (hκ : 1 ≤ κ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {σgθθ σgxθ : ℝ} (hσgθθ0 : 0 ≤ σgθθ) (hσgxθ0 : 0 ≤ σgxθ)
    (hσgθθ : σgθθ ≤ S₀) (hσgxθ : σgxθ ≤ S₀) :
    let μg := C₀ / κ
    let τ := 1 / (2 * κ ^ 4)
    let cLam := 48 * C₀ * LvStar C₀ C₀ C₀ C₀ μg / μg * τ
    let cBeta := 6 * Real.sqrt (Lfgx C₀ C₀ μg C₀ + 32 * C₀ ^ 2 * Lfgθ C₀ C₀ μg C₀ / μg ^ 2) *
      LThetaStar C₀ μg / omegaTheta μg C₀ * τ
    let cGam := 4 * LPhi C₀ C₀ C₀ C₀ C₀ C₀ μg * τ
    let cu := min 1 (min (1 / (1600 * C₀)) (C₀ / (3072 * (S₀ + 1) ^ 2)))
    let u := cu * (1 - ρ) / κ ^ 3
    (0 < τ ∧ τ < 1) ∧ (24 ≤ cLam ∧ cLam ≤ 96) ∧ (66 ≤ cBeta ∧ cBeta ≤ 180) ∧
    (2 * C₀ / κ ≤ cGam ∧ cGam ≤ 16 * C₀ / κ) ∧
    (lyapunovPhi μg C₀ C₀ C₀ C₀ C₀ C₀ C₀ ≤ 12870 * C₀ ^ 2 * κ ^ 6) ∧
    (Lfgx C₀ C₀ μg C₀ + 32 * C₀ ^ 2 * Lfgθ C₀ C₀ μg C₀ / μg ^ 2 ≤ 198 * C₀ ^ 2 * κ ^ 4) ∧
    (C₀ / (4 * κ) ≤ omegaTheta μg C₀) ∧ (0 < cu ∧ cu ≤ 1) ∧
    (0 < u ∧ ∀ α : ℝ, 0 < α → α ≤ u →
      ValidLGStepsizes μg C₀ C₀ C₀ C₀ C₀ C₀ C₀ ρ σgθθ σgxθ
        α (cBeta * α) (cLam * α) (cGam * α) τ) := by
  intro μg τ cLam cBeta cGam cu u
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos hκ
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  have hμg0 : 0 < μg := by dsimp only [μg]; positivity
  have hτ0 : 0 < τ := by dsimp only [τ]; positivity
  have hτ1 : τ < 1 := by
    dsimp only [τ]; rw [div_lt_one (by positivity)]; linarith [one_le_pow₀ (n := 4) hκ]
  have hM : boundM C₀ μg = κ := by rw [boundM_def]; dsimp only [μg]; field_simp [hC₀.ne', hκ0.ne']
  have hLθ : LThetaStar C₀ μg = κ := by
    rw [lThetaStar_def]; dsimp only [μg]; field_simp [hC₀.ne', hκ0.ne']
  have hLv : Lv C₀ C₀ C₀ μg = κ + κ ^ 2 := by
    rw [lv_def]; dsimp only [μg]; field_simp [hC₀.ne', hκ0.ne']
  have hLvs : LvStar C₀ C₀ C₀ C₀ μg = κ * (1 + κ) ^ 2 := by rw [lvStar_def, hLv, hLθ]; ring
  have hL : LPhi C₀ C₀ C₀ C₀ C₀ C₀ μg = C₀ * (1 + κ) ^ 3 := by
    rw [lPhi_def, lf_def, hLv, hLθ]; dsimp only [μg]; field_simp [hC₀.ne', hκ0.ne']; ring
  have hA_eq : Lfgx C₀ C₀ μg C₀ + 32 * C₀ ^ 2 * Lfgθ C₀ C₀ μg C₀ / μg ^ 2 =
      C₀ ^ 2 * ((2 + 4 * κ ^ 2) * (1 + 32 * κ ^ 2)) := by
    rw [lfgx_def, lfgθ_def, hM]; dsimp only [μg]; field_simp [hC₀.ne', hκ0.ne']
  have hκ2 : 1 ≤ κ ^ 2 := one_le_pow₀ hκ
  have hκ4 : κ ^ 2 ≤ κ ^ 4 := by nlinarith only [mul_le_mul_of_nonneg_left hκ2 (sq_nonneg κ)]
  have hA_lo : (11 * C₀ * κ ^ 2) ^ 2 ≤
      Lfgx C₀ C₀ μg C₀ + 32 * C₀ ^ 2 * Lfgθ C₀ C₀ μg C₀ / μg ^ 2 := by
    rw [hA_eq]; nlinarith [sq_nonneg C₀, sq_nonneg (κ ^ 2)]
  have hA_hi : Lfgx C₀ C₀ μg C₀ + 32 * C₀ ^ 2 * Lfgθ C₀ C₀ μg C₀ / μg ^ 2 ≤
      198 * C₀ ^ 2 * κ ^ 4 := by
    rw [hA_eq]
    have hfac : (2 + 4 * κ ^ 2) * (1 + 32 * κ ^ 2) ≤ 198 * κ ^ 4 := by
      nlinarith only [hκ2, hκ4]
    exact (mul_le_mul_of_nonneg_left hfac (sq_nonneg C₀)).trans_eq (by ring)
  have hsqrtA_lo : 11 * C₀ * κ ^ 2 ≤
      Real.sqrt (Lfgx C₀ C₀ μg C₀ + 32 * C₀ ^ 2 * Lfgθ C₀ C₀ μg C₀ / μg ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 11 * C₀ * κ ^ 2)]; exact Real.sqrt_le_sqrt hA_lo
  have hsqrtA_hi :
      Real.sqrt (Lfgx C₀ C₀ μg C₀ + 32 * C₀ ^ 2 * Lfgθ C₀ C₀ μg C₀ / μg ^ 2) ≤
        15 * C₀ * κ ^ 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 15 * C₀ * κ ^ 2)]
    exact Real.sqrt_le_sqrt (hA_hi.trans (by nlinarith [sq_nonneg C₀, sq_nonneg (κ ^ 2)]))
  have hω_eq : omegaTheta μg C₀ = C₀ / (2 * (1 + κ)) := by
    rw [omegaTheta_def]; dsimp only [μg]
    field_simp [hC₀.ne', hκ0.ne', (by positivity : 0 < 1 + κ).ne']
  have hω_lo : C₀ / (4 * κ) ≤ omegaTheta μg C₀ := by
    rw [hω_eq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hφ_hi : lyapunovPhi μg C₀ C₀ C₀ C₀ C₀ C₀ C₀ ≤ 12870 * C₀ ^ 2 * κ ^ 6 := by
    rw [lyapunovPhi_def, hω_eq, show 1 + 4 * C₀ ^ 2 / (C₀ / (2 * (1 + κ))) ^ 2 =
      1 + 16 * (1 + κ) ^ 2 by field_simp [hC₀.ne', (by positivity : 0 < 1 + κ).ne']; ring]
    exact (mul_le_mul hA_hi (show 1 + 16 * (1 + κ) ^ 2 ≤ 65 * κ ^ 2 by nlinarith only [hκ, hκ2])
      (by positivity) (by positivity)).trans_eq (by ring)
  have hcLam_bd : 24 ≤ cLam ∧ cLam ≤ 96 := by
    rw [show cLam = 24 * (1 + κ) ^ 2 / κ ^ 2 by
      dsimp only [cLam, μg, τ]; rw [hLvs]; field_simp [hC₀.ne', hκ0.ne']; ring]
    exact ⟨(le_div_iff₀ (sq_pos_of_pos hκ0)).2 (by nlinarith),
      (div_le_iff₀ (sq_pos_of_pos hκ0)).2 (by nlinarith)⟩
  have hcBeta_bd : 66 ≤ cBeta ∧ cBeta ≤ 180 := by
    rw [show cBeta = 6 * Real.sqrt (Lfgx C₀ C₀ μg C₀ +
        32 * C₀ ^ 2 * Lfgθ C₀ C₀ μg C₀ / μg ^ 2) * (1 + κ) / (C₀ * κ ^ 3) by
      dsimp only [cBeta, τ]; rw [hLθ, hω_eq]
      field_simp [hC₀.ne', hκ0.ne', (by positivity : 0 < 1 + κ).ne']]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hsqrtA_lo (by positivity : 0 ≤ 1 + κ)
      nlinarith only [hmul, mul_nonneg hC₀.le (sq_nonneg κ)]
    · rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hsqrtA_hi (by positivity : 0 ≤ 1 + κ)
      have hstep : C₀ * κ ^ 2 ≤ C₀ * κ ^ 3 := by
        nlinarith only [mul_nonneg hC₀.le (sq_nonneg κ), hκ]
      nlinarith only [hmul, hstep]
  have hcGam_bd : 2 * C₀ / κ ≤ cGam ∧ cGam ≤ 16 * C₀ / κ := by
    rw [show cGam = 2 * C₀ * (1 + κ) ^ 3 / κ ^ 4 by
      dsimp only [cGam, τ]; rw [hL]; field_simp [hκ0.ne']; ring]
    have hlo : κ ^ 3 ≤ (1 + κ) ^ 3 := pow_le_pow_left₀ hκ0.le (by linarith) 3
    have hhi : (1 + κ) ^ 3 ≤ (2 * κ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hlo' : 2 * C₀ * κ ^ 4 ≤ 2 * C₀ * (1 + κ) ^ 3 * κ := by
      have hm := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2 * C₀ * κ)
      linarith only [hm, show 2 * C₀ * κ * κ ^ 3 = 2 * C₀ * κ ^ 4 by ring,
        show 2 * C₀ * κ * (1 + κ) ^ 3 = 2 * C₀ * (1 + κ) ^ 3 * κ by ring]
    have hhi' : 2 * C₀ * (1 + κ) ^ 3 * κ ≤ 16 * C₀ * κ ^ 4 := by
      have hm := mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ 2 * C₀ * κ)
      linarith only [hm, show 2 * C₀ * κ * (2 * κ) ^ 3 = 16 * C₀ * κ ^ 4 by ring,
        show 2 * C₀ * κ * (1 + κ) ^ 3 = 2 * C₀ * (1 + κ) ^ 3 * κ by ring]
    exact ⟨(div_le_div_iff₀ hκ0 (pow_pos hκ0 4)).2 hlo',
      (div_le_div_iff₀ (pow_pos hκ0 4) hκ0).2 hhi'⟩
  have hcu_pos : 0 < cu := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hcu_le1 : cu ≤ 1 := min_le_left _ _
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  refine ⟨⟨hτ0, hτ1⟩, hcLam_bd, hcBeta_bd, hcGam_bd, hφ_hi, hA_hi, hω_lo, ⟨hcu_pos, hcu_le1⟩,
    hu_pos, fun α hα0 hαu ↦ ?_⟩
  have hcu_a : cu ≤ 1 / (1600 * C₀) := (min_le_right _ _).trans (min_le_left _ _)
  have hcu_c : cu ≤ C₀ / (3072 * (S₀ + 1) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  have hα_cuκ : α ≤ cu / κ := hαu.trans ((div_le_div_iff₀ (pow_pos hκ0 3) hκ0).2 (by
    have h1 : cu * (1 - ρ) ≤ cu := by nlinarith only [hcu_pos, hρ0]
    have h2 : κ ≤ κ ^ 3 := by nlinarith only [hκ, hκ2]
    exact mul_le_mul h1 h2 hκ0.le hcu_pos.le))
  have hα_cu : α ≤ cu := hα_cuκ.trans ((div_le_iff₀ hκ0).2 (by nlinarith only [hcu_pos, hκ]))
  have hsum_le : μg + C₀ ≤ 2 * C₀ := by
    dsimp only [μg]; linarith only [(div_le_iff₀ hκ0).2 (by nlinarith only [hC₀, hκ] : C₀ ≤ C₀ * κ)]
  have hinv_le : 1 / C₀ ≤ 2 / (μg + C₀) :=
    (div_le_div_iff₀ hC₀ (by positivity)).2 (by linarith only [hsum_le])
  have hS_fr : S₀ ^ 2 / (S₀ + 1) ^ 2 ≤ 1 :=
    (div_le_one (by positivity)).2 (by nlinarith only [hS₀])
  have h16C : 16 * C₀ / κ ≤ 16 * C₀ := (div_le_iff₀ hκ0).2 (by nlinarith only [hC₀, hκ])
  rw [validLGStepsizes_iff]
  refine ⟨⟨hτ0, hτ1, hα0⟩, ?_, ?_, ⟨le_rfl, ?_, ?_⟩, ⟨le_rfl, ?_, ?_⟩, ⟨le_rfl, ?_, ?_⟩⟩
  · have h1 : cGam * α ≤ 16 * C₀ * (1 / (1600 * C₀)) :=
      mul_le_mul (hcGam_bd.2.trans h16C) (hα_cu.trans hcu_a) hα0.le (by positivity)
    rw [show 16 * C₀ * (1 / (1600 * C₀)) = 16 / 1600 by field_simp [hC₀.ne']] at h1
    rw [show τ * α * LPhi C₀ C₀ C₀ C₀ C₀ C₀ μg = cGam * α / 4 by dsimp only [cGam]; ring]
    linarith only [h1]
  · have hα2 : α ^ 2 ≤ cu ^ 2 * (1 - ρ) ^ 2 / κ ^ 6 :=
      (pow_le_pow_left₀ hα0.le hαu 2).trans_eq (by dsimp only [u]; ring)
    have hcu2 : cu ^ 2 ≤ 1 / (2560000 * C₀ ^ 2) :=
      (pow_le_pow_left₀ hcu_pos.le hcu_a 2).trans_eq (by ring)
    calc 192 * lyapunovPhi μg C₀ C₀ C₀ C₀ C₀ C₀ C₀ * α ^ 2
        ≤ (192 * (12870 * C₀ ^ 2 * κ ^ 6)) *
            ((1 / (2560000 * C₀ ^ 2)) * (1 - ρ) ^ 2 / κ ^ 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hφ_hi (by norm_num))
            (hα2.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcu2 (sq_nonneg _)) (by positivity)))
            (sq_nonneg α) (by positivity)
      _ = (2471040 / 2560000) * (1 - ρ) ^ 2 := by field_simp [hC₀.ne', hκ0.ne']; ring
      _ ≤ (1 - ρ) ^ 2 := by nlinarith only [sq_nonneg (1 - ρ)]
  · have h1 := mul_le_mul hcLam_bd.2 (hα_cu.trans hcu_a) hα0.le (by norm_num)
    rw [show 96 * (1 / (1600 * C₀)) = (96 / 1600) * (1 / C₀) by ring] at h1
    linarith only [h1, hinv_le, one_div_pos.2 hC₀]
  · have h1 : 32 * (cLam * α) * σgθθ ^ 2 ≤
        32 * (96 * (C₀ / (3072 * (S₀ + 1) ^ 2) / κ)) * S₀ ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hcLam_bd.2
          (hα_cuκ.trans (div_le_div_of_nonneg_right hcu_c hκ0.le)) hα0.le (by norm_num))
        (by norm_num)) (pow_le_pow_left₀ hσgθθ0 hσgθθ 2) (sq_nonneg _) (by positivity)
    rw [show 32 * (96 * (C₀ / (3072 * (S₀ + 1) ^ 2) / κ)) * S₀ ^ 2 =
        (S₀ ^ 2 / (S₀ + 1) ^ 2) * μg by
      dsimp only [μg]; field_simp [hκ0.ne', (by positivity : 0 < S₀ + 1).ne']; ring] at h1
    nlinarith only [h1, hS_fr, hμg0]
  · have h1 := mul_le_mul hcBeta_bd.2 (hα_cu.trans hcu_a) hα0.le (by norm_num)
    rw [show 180 * (1 / (1600 * C₀)) = (180 / 1600) * (1 / C₀) by ring] at h1
    linarith only [h1, hinv_le, one_div_pos.2 hC₀]
  · have h1 := mul_le_mul hcBeta_bd.2 (hα_cu.trans hcu_a) hα0.le (by norm_num)
    have h2 : 180 * (1 / (1600 * C₀)) ≤ 1 / (2 * C₀) := by
      rw [show 180 * (1 / (1600 * C₀)) = (180 / 800) * (1 / (2 * C₀)) by ring]
      linarith only [show 0 < 1 / (2 * C₀) by positivity]
    exact (h1.trans h2).trans ((div_le_div_iff₀ (by positivity) (by positivity)).2
      (by nlinarith only [hC₀, hμg0]))
  · have h1 := mul_le_mul hcGam_bd.2 (hα_cu.trans hcu_a) hα0.le (by positivity)
    have h16 : 16 * C₀ / κ * (1 / (1600 * C₀)) = 16 / (1600 * κ) := by
      field_simp [hC₀.ne', hκ0.ne']
    rw [h16] at h1
    exact h1.trans_lt ((div_lt_one (by positivity)).2 (by linarith only [hκ]))
  · have h1 : cGam * α * σgxθ ^ 2 ≤ (16 * C₀) * (C₀ / (3072 * (S₀ + 1) ^ 2)) * S₀ ^ 2 :=
      mul_le_mul (mul_le_mul (hcGam_bd.2.trans h16C) (hα_cu.trans hcu_c) hα0.le (by positivity))
        (pow_le_pow_left₀ hσgxθ0 hσgxθ 2) (sq_nonneg _) (by positivity)
    rw [show (16 * C₀) * (C₀ / (3072 * (S₀ + 1) ^ 2)) * S₀ ^ 2 =
        (16 / 3072) * (S₀ ^ 2 / (S₀ + 1) ^ 2) * C₀ ^ 2 by
      field_simp [(by positivity : 0 < S₀ + 1).ne']] at h1
    nlinarith only [h1, hS_fr, sq_nonneg C₀]

private lemma lgVhat0_kappa_bound {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {C₀ B₀ κ ρ phiMin cLam cBeta cGam u : ℝ}
    (hm : 0 < m) (hC₀ : 0 < C₀) (hB₀ : 0 ≤ B₀) (hκ : 1 ≤ κ) (hρ1 : ρ < 1)
    (hIn' : AssInnerlevel g (C₀ / κ) C₀ C₀ C₀ C₀)
    (hcLam : 24 ≤ cLam) (hcBeta : 66 ≤ cBeta) (hcGam : 2 * C₀ / κ ≤ cGam)
    (hφ : lyapunovPhi (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ C₀ ≤ 12870 * C₀ ^ 2 * κ ^ 6)
    (hA : Lfgx C₀ C₀ (C₀ / κ) C₀ + 32 * C₀ ^ 2 * Lfgθ C₀ C₀ (C₀ / κ) C₀ / (C₀ / κ) ^ 2 ≤
      198 * C₀ ^ 2 * κ ^ 4)
    (hω : C₀ / (4 * κ) ≤ omegaTheta (C₀ / κ) C₀)
    (hu_le : u ≤ (1 - ρ) / κ ^ 3) (hu_nn : 0 ≤ u)
    (init : LoPAState m n p)
    (hxinit : ∀ i j : Fin m, init.x i = init.x j)
    (hΦ0 : globalObjective f g (nodeAvg init.x) - phiMin ≤ B₀)
    (hv0 : (1 / (m : ℝ)) *
      ∑ i : Fin m, ‖init.v i - vStar (f := f) hIn' i (nodeAvg init.x)‖ ^ 2 ≤ B₀)
    (hθ0 : (1 / (m : ℝ)) *
      ∑ i : Fin m, ‖init.θ i - thetaStar g i (nodeAvg init.x)‖ ^ 2 ≤ B₀)
    (hzbar0 : ‖globalHypergrad (f := f) hIn' (nodeAvg init.x) - nodeAvg init.z‖ ^ 2 ≤ B₀)
    (hz0 : (1 / (m : ℝ)) *
      ∑ i : Fin m, ‖localHypergrad (f := f) hIn' i (nodeAvg init.x) - init.z i‖ ^ 2 ≤ B₀) :
    lgVhat0 (f := f) (Lfx := C₀) (Lfθ := C₀) (Cfθ := C₀) hIn' ρ (1 / (2 * κ ^ 4))
        cLam cBeta cGam u init - phiMin / (1 / (2 * κ ^ 4)) ≤
      ((B₀ + 1) * (2 + 13 * C₀ + 1 / (4 * C₀) + 12 * 12870 * C₀)) * κ ^ 5 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos hκ
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  have hκ1_5 : κ ≤ κ ^ 5 := by nlinarith [one_le_pow₀ (n := 4) hκ]
  have hκ4_5 : κ ^ 4 ≤ κ ^ 5 := by nlinarith [pow_nonneg hκ0.le 4]
  have hx0 : ∑ i : Fin m, ‖init.x i - nodeAvg init.x‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [show init.x = fun _ ↦ init.x i from funext fun j ↦ hxinit j i,
        nodeAvg_const hm, sub_self, norm_zero, zero_pow two_ne_zero]
  rw [lgVhat0_def, lopaLyapunov_def, hx0, mul_zero, zero_div, zero_mul, add_zero, add_zero]
  have h0 : 1 / (1 / (2 * κ ^ 4)) * globalObjective f g (nodeAvg init.x) -
      phiMin / (1 / (2 * κ ^ 4)) ≤ 2 * (B₀ + 1) * κ ^ 5 := by
    rw [show 1 / (1 / (2 * κ ^ 4)) * globalObjective f g (nodeAvg init.x) -
        phiMin / (1 / (2 * κ ^ 4)) =
      2 * κ ^ 4 * (globalObjective f g (nodeAvg init.x) - phiMin) by field_simp [hκ0.ne']]
    have h1 := mul_le_mul_of_nonneg_left (hΦ0.trans (le_add_of_nonneg_right zero_le_one))
      (by positivity : 0 ≤ 2 * κ ^ 4)
    nlinarith only [h1, hκ4_5, hB₀]
  have h1 : 8 * C₀ ^ 2 / (C₀ / κ * cLam) ≤ C₀ * κ ^ 5 := by
    have ha := div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * C₀ ^ 2) (by positivity)
      (mul_le_mul_of_nonneg_left hcLam (by positivity : 0 ≤ C₀ / κ))
    rw [show 8 * C₀ ^ 2 / (C₀ / κ * 24) = (1 / 3) * C₀ * κ by field_simp [hC₀.ne', hκ0.ne']; ring]
      at ha
    nlinarith only [ha, hC₀, hκ0, hκ1_5]
  have hω_nn : 0 ≤ omegaTheta (C₀ / κ) C₀ := (by positivity : 0 ≤ C₀ / (4 * κ)).trans hω
  have h2 : (Lfgx C₀ C₀ (C₀ / κ) C₀ + 32 * C₀ ^ 2 * Lfgθ C₀ C₀ (C₀ / κ) C₀ / (C₀ / κ) ^ 2) /
      (omegaTheta (C₀ / κ) C₀ * cBeta) ≤ 12 * C₀ * κ ^ 5 :=
    (div_le_div₀ (by positivity : 0 ≤ 198 * C₀ ^ 2 * κ ^ 4) hA
      (by positivity : 0 < C₀ / (4 * κ) * 66)
      (mul_le_mul hω hcBeta (by norm_num) hω_nn)).trans_eq
      (by field_simp [hC₀.ne', hκ0.ne']; ring)
  have h3 : 1 / (2 * cGam) ≤ (1 / (4 * C₀)) * κ ^ 5 := by
    have ha := div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 2 * (2 * C₀ / κ))
      (by linarith only [hcGam] : 2 * (2 * C₀ / κ) ≤ 2 * cGam)
    rw [show 1 / (2 * (2 * C₀ / κ)) = (1 / (4 * C₀)) * κ by field_simp [hC₀.ne', hκ0.ne']; ring]
      at ha
    nlinarith only [ha, hκ1_5, show 0 ≤ 1 / (4 * C₀) by positivity]
  have hu2 : u ^ 2 ≤ (1 - ρ) ^ 2 / κ ^ 6 :=
    (pow_le_pow_left₀ hu_nn hu_le 2).trans_eq (by ring)
  have h4 : 24 * lyapunovPhi (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ C₀ * u ^ 2 / ((1 - ρ) ^ 2 * cGam) ≤
      12 * 12870 * C₀ * κ ^ 5 := by
    have hnum : 24 * lyapunovPhi (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ C₀ * u ^ 2 ≤
        24 * (12870 * C₀ ^ 2 * κ ^ 6) * ((1 - ρ) ^ 2 / κ ^ 6) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hφ (by norm_num)) hu2 (sq_nonneg u) (by positivity)
    have hden : (1 - ρ) ^ 2 * (2 * C₀ / κ) ≤ (1 - ρ) ^ 2 * cGam :=
      mul_le_mul_of_nonneg_left hcGam (sq_nonneg _)
    have ha : 24 * lyapunovPhi (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ C₀ * u ^ 2 / ((1 - ρ) ^ 2 * cGam) ≤
        12 * 12870 * C₀ * κ :=
      (div_le_div₀ (by positivity : 0 ≤ 24 * (12870 * C₀ ^ 2 * κ ^ 6) * ((1 - ρ) ^ 2 / κ ^ 6))
        hnum (by positivity : 0 < (1 - ρ) ^ 2 * (2 * C₀ / κ)) hden).trans_eq
        (by field_simp [hC₀.ne', hκ0.ne', h1ρ.ne']; ring)
    nlinarith only [ha, hC₀, hκ1_5]
  have hrew : ∀ (c s : ℝ), c / (m : ℝ) * s = c * ((1 / (m : ℝ)) * s) := fun c s ↦ by ring
  have ht1 : 8 * C₀ ^ 2 / (C₀ / κ * cLam) / (m : ℝ) *
      ∑ i : Fin m, ‖init.v i - vStar (f := f) hIn' i (nodeAvg init.x)‖ ^ 2 ≤
      C₀ * κ ^ 5 * (B₀ + 1) := by
    rw [hrew]; exact mul_le_mul h1 (hv0.trans (le_add_of_nonneg_right zero_le_one))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity)
  have ht2 : (Lfgx C₀ C₀ (C₀ / κ) C₀ + 32 * C₀ ^ 2 * Lfgθ C₀ C₀ (C₀ / κ) C₀ / (C₀ / κ) ^ 2) /
      (omegaTheta (C₀ / κ) C₀ * cBeta) / (m : ℝ) *
      ∑ i : Fin m, ‖init.θ i - thetaStar g i (nodeAvg init.x)‖ ^ 2 ≤
      12 * C₀ * κ ^ 5 * (B₀ + 1) := by
    rw [hrew]; exact mul_le_mul h2 (hθ0.trans (le_add_of_nonneg_right zero_le_one))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity)
  have ht3 : 1 / (2 * cGam) *
      ‖globalHypergrad (f := f) hIn' (nodeAvg init.x) - nodeAvg init.z‖ ^ 2 ≤
      (1 / (4 * C₀)) * κ ^ 5 * (B₀ + 1) :=
    mul_le_mul h3 (hzbar0.trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _) (by positivity)
  have ht4 : 24 * lyapunovPhi (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ C₀ * u ^ 2 /
      ((1 - ρ) ^ 2 * cGam) / (m : ℝ) *
      ∑ i : Fin m, ‖localHypergrad (f := f) hIn' i (nodeAvg init.x) - init.z i‖ ^ 2 ≤
      12 * 12870 * C₀ * κ ^ 5 * (B₀ + 1) := by
    rw [hrew]; exact mul_le_mul h4 (hz0.trans (le_add_of_nonneg_right zero_le_one))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity)
  linarith only [h0, ht1, ht2, ht3, ht4]

private lemma lgSigmaHat_kappa_bound {m : ℕ}
    {C₀ κ σgθ σgθθ σgxθ σfθ σfx cLam cBeta cGam : ℝ}
    (hC₀ : 0 < C₀) (hκ : 1 ≤ κ)
    (hσgθ : 0 ≤ σgθ) (hσgθθ : 0 ≤ σgθθ) (hσgxθ : 0 ≤ σgxθ) (hσfθ : 0 ≤ σfθ) (hσfx : 0 ≤ σfx)
    (hcLam_lo : 24 ≤ cLam) (hcLam_hi : cLam ≤ 96) (hcBeta_lo : 66 ≤ cBeta)
    (hcBeta_hi : cBeta ≤ 180) (hcGam_pos : 0 < cGam) (hcGam_hi : cGam ≤ 16 * C₀ / κ)
    (hA : Lfgx C₀ C₀ (C₀ / κ) C₀ + 32 * C₀ ^ 2 * Lfgθ C₀ C₀ (C₀ / κ) C₀ / (C₀ / κ) ^ 2 ≤
      198 * C₀ ^ 2 * κ ^ 4)
    (hω : C₀ / (4 * κ) ≤ omegaTheta (C₀ / κ) C₀) :
    lgSigmaHat m (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ C₀ σgθ σgθθ σgxθ σfθ σfx cLam cBeta cGam ≤
      (Real.sqrt 2 * (192 * Real.sqrt C₀ + 180 * Real.sqrt (12 * C₀)) +
          2 * Real.sqrt 2 * Real.sqrt (8 * C₀)) *
        ((κ ^ ((1 : ℝ) / 2) * σfθ + κ ^ ((3 : ℝ) / 2) * σgθθ + κ ^ ((5 : ℝ) / 2) * σgθ) +
          (σfx + κ * σgxθ) / Real.sqrt m) := by
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos hκ
  rw [lgSigmaHat_def, lgSigmaP_def, lgSigmaC_def,
    show boundM C₀ (C₀ / κ) = κ by rw [boundM_def]; field_simp [hC₀.ne', hκ0.ne']]
  have hκ32 : κ ^ ((1 : ℝ) / 2) * κ = κ ^ ((3 : ℝ) / 2) := by
    calc κ ^ ((1 : ℝ) / 2) * κ = κ ^ ((1 : ℝ) / 2) * κ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = κ ^ (((1 : ℝ) / 2) + 1) := (Real.rpow_add hκ0 _ _).symm
      _ = κ ^ ((3 : ℝ) / 2) := by norm_num
  have hκ52 : Real.sqrt (κ ^ 5) = κ ^ ((5 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow (κ ^ 5), ← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]; norm_num
  have hd1 : Real.sqrt (8 * C₀ ^ 2 / (C₀ / κ * cLam)) ≤ Real.sqrt C₀ * κ ^ ((1 : ℝ) / 2) := by
    have h1 : 8 * C₀ ^ 2 / (C₀ / κ * cLam) ≤ C₀ * κ := by
      have ha := div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * C₀ ^ 2) (by positivity)
        (mul_le_mul_of_nonneg_left hcLam_lo (by positivity : 0 ≤ C₀ / κ))
      rw [show 8 * C₀ ^ 2 / (C₀ / κ * 24) = (1 / 3) * C₀ * κ by field_simp [hC₀.ne', hκ0.ne']; ring]
        at ha
      nlinarith [mul_nonneg hC₀.le hκ0.le]
    exact (Real.sqrt_le_sqrt h1).trans_eq (by rw [Real.sqrt_mul hC₀.le, Real.sqrt_eq_rpow κ])
  have hω_nn : 0 ≤ omegaTheta (C₀ / κ) C₀ := (by positivity : 0 ≤ C₀ / (4 * κ)).trans hω
  have hd2 : Real.sqrt ((Lfgx C₀ C₀ (C₀ / κ) C₀ +
        32 * C₀ ^ 2 * Lfgθ C₀ C₀ (C₀ / κ) C₀ / (C₀ / κ) ^ 2) /
      (omegaTheta (C₀ / κ) C₀ * cBeta)) ≤ Real.sqrt (12 * C₀) * κ ^ ((5 : ℝ) / 2) := by
    have h1 : (Lfgx C₀ C₀ (C₀ / κ) C₀ +
        32 * C₀ ^ 2 * Lfgθ C₀ C₀ (C₀ / κ) C₀ / (C₀ / κ) ^ 2) /
      (omegaTheta (C₀ / κ) C₀ * cBeta) ≤ (12 * C₀) * κ ^ 5 :=
      (div_le_div₀ (by positivity : 0 ≤ 198 * C₀ ^ 2 * κ ^ 4) hA
        (by positivity : 0 < C₀ / (4 * κ) * 66)
        (mul_le_mul hω hcBeta_lo (by norm_num) hω_nn)).trans_eq
        (by field_simp [hC₀.ne', hκ0.ne']; ring)
    exact (Real.sqrt_le_sqrt h1).trans_eq (by rw [Real.sqrt_mul (by positivity), hκ52])
  have hp1 : Real.sqrt (8 * C₀ ^ 2 / (C₀ / κ * cLam)) * (σfθ + 2 * κ * σgθθ) * cLam ≤
      192 * Real.sqrt C₀ * (κ ^ ((1 : ℝ) / 2) * σfθ + κ ^ ((3 : ℝ) / 2) * σgθθ) := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hd1 (by positivity : 0 ≤ σfθ + 2 * κ * σgθθ))
      hcLam_hi (by positivity) (by positivity)
    rw [show (Real.sqrt C₀ * κ ^ ((1 : ℝ) / 2)) * (σfθ + 2 * κ * σgθθ) * 96 =
      96 * Real.sqrt C₀ * (κ ^ ((1 : ℝ) / 2) * σfθ) +
        192 * Real.sqrt C₀ * ((κ ^ ((1 : ℝ) / 2) * κ) * σgθθ) by ring, hκ32] at h1
    nlinarith only [h1, mul_nonneg (Real.sqrt_nonneg C₀)
      (mul_nonneg (Real.rpow_nonneg hκ0.le ((1 : ℝ) / 2)) hσfθ)]
  have hp2 : Real.sqrt ((Lfgx C₀ C₀ (C₀ / κ) C₀ +
        32 * C₀ ^ 2 * Lfgθ C₀ C₀ (C₀ / κ) C₀ / (C₀ / κ) ^ 2) /
      (omegaTheta (C₀ / κ) C₀ * cBeta)) * σgθ * cBeta ≤
      180 * Real.sqrt (12 * C₀) * (κ ^ ((5 : ℝ) / 2) * σgθ) :=
    (mul_le_mul (mul_le_mul_of_nonneg_right hd2 hσgθ) hcBeta_hi
      (by positivity) (by positivity)).trans_eq (by ring)
  have hc : Real.sqrt (1 / (2 * cGam)) * (σfx + 2 * κ * σgxθ) * cGam ≤
      2 * Real.sqrt (8 * C₀) * (σfx + κ * σgxθ) := by
    have hsq : (Real.sqrt (1 / (2 * cGam)) * cGam) ^ 2 = cGam / 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hcGam_pos.ne']
    have hcg : Real.sqrt (1 / (2 * cGam)) * cGam = Real.sqrt (cGam / 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (1 / (2 * cGam)) * cGam), hsq]
    rw [show Real.sqrt (1 / (2 * cGam)) * (σfx + 2 * κ * σgxθ) * cGam =
        (Real.sqrt (1 / (2 * cGam)) * cGam) * (σfx + 2 * κ * σgxθ) by ring, hcg]
    have hle : Real.sqrt (cGam / 2) ≤ Real.sqrt (8 * C₀) :=
      Real.sqrt_le_sqrt (by
        linarith [hcGam_hi.trans ((div_le_iff₀ hκ0).2 (by nlinarith : 16 * C₀ ≤ 16 * C₀ * κ))])
    linarith [mul_le_mul hle (by linarith : σfx + 2 * κ * σgxθ ≤ 2 * (σfx + κ * σgxθ))
      (by positivity) (Real.sqrt_nonneg _)]
  set σpκ := κ ^ ((1 : ℝ) / 2) * σfθ + κ ^ ((3 : ℝ) / 2) * σgθθ + κ ^ ((5 : ℝ) / 2) * σgθ
  set σcκ := σfx + κ * σgxθ
  have hp_tot : Real.sqrt (8 * C₀ ^ 2 / (C₀ / κ * cLam)) * (σfθ + 2 * κ * σgθθ) * cLam +
      Real.sqrt ((Lfgx C₀ C₀ (C₀ / κ) C₀ +
        32 * C₀ ^ 2 * Lfgθ C₀ C₀ (C₀ / κ) C₀ / (C₀ / κ) ^ 2) /
      (omegaTheta (C₀ / κ) C₀ * cBeta)) * σgθ * cBeta ≤
      (192 * Real.sqrt C₀ + 180 * Real.sqrt (12 * C₀)) * σpκ := by
    have h1 : 0 ≤ 192 * Real.sqrt C₀ * (κ ^ ((5 : ℝ) / 2) * σgθ) := by positivity
    have h2 : 0 ≤ 180 * Real.sqrt (12 * C₀) *
        (κ ^ ((1 : ℝ) / 2) * σfθ + κ ^ ((3 : ℝ) / 2) * σgθθ) := by positivity
    dsimp only [σpκ]; linarith
  have ht1 := mul_le_mul_of_nonneg_left hp_tot (Real.sqrt_nonneg 2)
  have ht2 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ Real.sqrt 2 / Real.sqrt m)
  rw [show Real.sqrt 2 / Real.sqrt m * (2 * Real.sqrt (8 * C₀) * σcκ) =
    (2 * Real.sqrt 2 * Real.sqrt (8 * C₀)) * (σcκ / Real.sqrt m) by ring] at ht2
  have hc1 : 0 ≤ Real.sqrt 2 * (192 * Real.sqrt C₀ + 180 * Real.sqrt (12 * C₀)) *
      (σcκ / Real.sqrt m) := by dsimp only [σcκ]; positivity
  have hc2 : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt (8 * C₀) * σpκ := by dsimp only [σpκ]; positivity
  linarith

private lemma lg_het_term_kappa_bound {m : ℕ} {C₀ D₀ κ ρ bfSq bgSq N : ℝ}
    (hm : 0 < m) (hC₀ : 0 < C₀) (hD₀ : 0 < D₀) (hκ : 1 ≤ κ) (hρ1 : ρ < 1)
    (hbf0 : 0 ≤ bfSq) (hbg0 : 0 ≤ bgSq) (hN : 0 < N)
    (hφ : lyapunovPhi (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ C₀ ≤ 12870 * C₀ ^ 2 * κ ^ 6) :
    8 * ((varthetaLG (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ C₀ ρ *
        heterogeneityB2 (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ bfSq bgSq / (m : ℝ)) ^ ((1 : ℝ) / 3)) *
      (D₀ * κ ^ 5 / N) ^ ((2 : ℝ) / 3) ≤
      (8 * (24 * 12870 * 72 * C₀ ^ 2) ^ ((1 : ℝ) / 3) * D₀ ^ ((2 : ℝ) / 3)) *
        (κ ^ ((16 : ℝ) / 3) * ((κ ^ 2 * bfSq + κ ^ 6 * bgSq) / (m : ℝ)) ^ ((1 : ℝ) / 3) /
          ((1 - ρ) ^ ((2 : ℝ) / 3) * N ^ ((2 : ℝ) / 3))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos hκ
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  have hκ2 : 1 ≤ κ ^ 2 := one_le_pow₀ hκ
  have hκ4 : 1 ≤ κ ^ 4 := one_le_pow₀ hκ
  have hb2_le : heterogeneityB2 (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ bfSq bgSq ≤
      72 * (κ ^ 2 * bfSq + κ ^ 6 * bgSq) := by
    rw [heterogeneityB2_def, heterogeneityC1_def, heterogeneityC2_def]
    have hC1 : 4 + 4 * (C₀ ^ 2 / (C₀ / κ) ^ 2) = 4 + 4 * κ ^ 2 := by
      field_simp [hC₀.ne', hκ0.ne']
    have hC2 : 4 * (4 * (C₀ ^ 2 * C₀ ^ 2 / (C₀ / κ) ^ 4) + 4 * (C₀ ^ 2 / (C₀ / κ) ^ 2) +
        (C₀ ^ 2 / (C₀ / κ) ^ 2 + C₀ ^ 2 * C₀ ^ 2 / (C₀ / κ) ^ 4 +
          (4 * (C₀ ^ 2 * C₀ ^ 2 * C₀ ^ 2 / (C₀ / κ) ^ 6) +
            4 * (C₀ ^ 2 * C₀ ^ 2 / (C₀ / κ) ^ 4)))) =
        16 * κ ^ 6 + 36 * κ ^ 4 + 20 * κ ^ 2 := by
      field_simp [hC₀.ne', hκ0.ne']; ring
    rw [hC1, hC2]
    have hc1_le : 4 + 4 * κ ^ 2 ≤ 72 * κ ^ 2 := by nlinarith
    have hc2_le : 16 * κ ^ 6 + 36 * κ ^ 4 + 20 * κ ^ 2 ≤ 72 * κ ^ 6 := by
      nlinarith [pow_nonneg hκ0.le 2, pow_nonneg hκ0.le 4]
    nlinarith
  have hϑ_le : varthetaLG (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ C₀ ρ ≤
      24 * 12870 * C₀ ^ 2 * κ ^ 6 / (1 - ρ) ^ 2 := by
    rw [varthetaLG_def]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hb2_nn : 0 ≤ heterogeneityB2 (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ bfSq bgSq := by
    rw [heterogeneityB2_def, heterogeneityC1_def, heterogeneityC2_def]; positivity
  have hϑ_nn : 0 ≤ varthetaLG (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ C₀ ρ := by
    rw [varthetaLG_def]; rw [lyapunovPhi_def, lfgx_def, lfgθ_def, omegaTheta_def]; positivity
  have hprod : varthetaLG (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ C₀ ρ *
      heterogeneityB2 (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ bfSq bgSq / (m : ℝ) ≤
      (24 * 12870 * 72 * C₀ ^ 2) * (κ ^ 6 / (1 - ρ) ^ 2) *
        ((κ ^ 2 * bfSq + κ ^ 6 * bgSq) / (m : ℝ)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul hϑ_le hb2_le hb2_nn (by positivity))
      hm_pos.le).trans_eq ?_
    ring
  have hκ6 : (κ ^ 6) ^ ((1 : ℝ) / 3) = κ ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast κ 6, ← Real.rpow_mul hκ0.le]; norm_num
  have h1ρ2 : ((1 - ρ) ^ 2) ^ ((1 : ℝ) / 3) = (1 - ρ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (1 - ρ) 2, ← Real.rpow_mul h1ρ.le]; norm_num
  have hr1 := Real.rpow_le_rpow (by positivity) hprod (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.div_rpow (by positivity) (sq_nonneg _), hκ6, h1ρ2] at hr1
  have hr2 : (D₀ * κ ^ 5 / N) ^ ((2 : ℝ) / 3) =
      D₀ ^ ((2 : ℝ) / 3) * κ ^ ((10 : ℝ) / 3) / N ^ ((2 : ℝ) / 3) := by
    rw [Real.div_rpow (by positivity) hN.le, Real.mul_rpow hD₀.le (by positivity),
      ← Real.rpow_natCast κ 5, ← Real.rpow_mul hκ0.le,
      show (5 : ℕ) * ((2 : ℝ) / 3) = (10 : ℝ) / 3 by norm_num]
  have hκ16 : κ ^ (2 : ℝ) * κ ^ ((10 : ℝ) / 3) = κ ^ ((16 : ℝ) / 3) := by
    rw [← Real.rpow_add hκ0]; norm_num
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr1 (by norm_num : (0 : ℝ) ≤ 8))
    (Real.rpow_nonneg (by positivity : 0 ≤ D₀ * κ ^ 5 / N) ((2 : ℝ) / 3))
  refine hstep.trans_eq ?_
  rw [hr2]
  have h1ρp : (0 : ℝ) < (1 - ρ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos h1ρ _
  have hNp : (0 : ℝ) < N ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hN _
  calc 8 * ((24 * 12870 * 72 * C₀ ^ 2) ^ ((1 : ℝ) / 3) *
        (κ ^ (2 : ℝ) / (1 - ρ) ^ ((2 : ℝ) / 3)) *
        ((κ ^ 2 * bfSq + κ ^ 6 * bgSq) / (m : ℝ)) ^ ((1 : ℝ) / 3)) *
        (D₀ ^ ((2 : ℝ) / 3) * κ ^ ((10 : ℝ) / 3) / N ^ ((2 : ℝ) / 3))
      = (8 * (24 * 12870 * 72 * C₀ ^ 2) ^ ((1 : ℝ) / 3) * D₀ ^ ((2 : ℝ) / 3)) *
          ((κ ^ (2 : ℝ) * κ ^ ((10 : ℝ) / 3)) *
            ((κ ^ 2 * bfSq + κ ^ 6 * bgSq) / (m : ℝ)) ^ ((1 : ℝ) / 3) /
            ((1 - ρ) ^ ((2 : ℝ) / 3) * N ^ ((2 : ℝ) / 3))) := by
        field_simp [h1ρp.ne', hNp.ne']
    _ = _ := by rw [hκ16]

/-- **Corollary 1** (`CO-1`, `EQ-rate-1`, `EQ-a0-a2-noV`): uniform complexity rate of `LoPA-LG`
exhibiting exact dependence
`O(κ^8 / ((1 - ρ) K) + κ^(16/3) ((κ^2 b_f^2 + κ^6 b_g^2) / m)^(1/3) / ((1 - ρ)^(2/3) K^(2/3))`
`+ κ^(5/2) (σ_p + σ_c / √m) / √K)` with a constant `C > 0` independent of
`K, m, ρ, κ, bfSq, bgSq, σgθ, σfθ, σfx`. Here `b^2 = O(κ^2 b_f^2 + κ^6 b_g^2)` per
`le_hyper_heterogeneity`, and `co_1_explicit` gives the exact `heterogeneityB2` bound. -/
theorem co_1_kappa_rate {C₀ B₀ S₀ : ℝ} (hC₀ : 0 < C₀) (hB₀ : 0 ≤ B₀) (hS₀ : 0 ≤ S₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m n p : ℕ}
        {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
        {W : Matrix (Fin m) (Fin m) ℝ}
        {Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ : Type u}
        [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂] [MeasurableSpace Ξ₃]
        [MeasurableSpace Sig₁] [MeasurableSpace Sig₂]
        {oracles : LoPAOracles m n p Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂}
        {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {sampleVar : ∀ idx : ℕ × Fin m × StochSlot,
          Ω → SampleSpace Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ idx.2.2}
        {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ bfSq bgSq σgθ σgθθ σgxθ σfθ σfx κ phiMin : ℝ}
        (_hm : 0 < m) (_hNet : AssNetwork m W ρ)
        (_hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
        (_hHet : AssHeterogeneity f g bfSq bgSq)
        (_hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
        (_hκ : 1 ≤ κ)
        (_hLfx : Lfx ≤ C₀) (_hLfθ : Lfθ ≤ C₀) (_hCfθ : Cfθ ≤ C₀)
        (_hLgθ : Lgθ ≤ C₀) (_hLgxθ : Lgxθ ≤ C₀) (_hLgθθ : Lgθθ ≤ C₀) (_hCgxθ : Cgxθ ≤ C₀)
        (_hμg : C₀ / κ ≤ μg) (_hσgθθ : σgθθ ≤ S₀) (_hσgxθ : σgxθ ≤ S₀)
        (_hlow : ∀ x, phiMin ≤ globalObjective f g x)
        (init : LoPAState m n p) (_hyz : init.y = init.z)
        (_hxinit : ∀ i j : Fin m, init.x i = init.x j)
        (_hΦ0 : globalObjective f g (nodeAvg init.x) - phiMin ≤ B₀)
        (_hv0 : (1 / (m : ℝ)) *
          ∑ i : Fin m, ‖init.v i - vStar (f := f) hIn i (nodeAvg init.x)‖ ^ 2 ≤ B₀)
        (_hθ0 : (1 / (m : ℝ)) *
          ∑ i : Fin m, ‖init.θ i - thetaStar g i (nodeAvg init.x)‖ ^ 2 ≤ B₀)
        (_hzbar0 : ‖globalHypergrad (f := f) hIn (nodeAvg init.x) - nodeAvg init.z‖ ^ 2 ≤ B₀)
        (_hz0 : (1 / (m : ℝ)) *
          ∑ i : Fin m, ‖localHypergrad (f := f) hIn i (nodeAvg init.x) - init.z i‖ ^ 2 ≤ B₀),
        ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
          ∃ α β lam γ τ : ℝ, 0 < α ∧ 0 < β ∧ 0 < lam ∧ 0 < γ ∧ 0 < τ ∧ τ < 1 ∧
            (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
              ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg
                (lopaSeq W oracles false α β lam γ τ sampleVar init k ω).x)‖ ^ 2 ∂μ ≤
            C * (κ ^ 8 / ((1 - ρ) * ((K : ℝ) + 1)) +
              κ ^ ((16 : ℝ) / 3) *
                ((κ ^ 2 * bfSq + κ ^ 6 * bgSq) / (m : ℝ)) ^ ((1 : ℝ) / 3) /
                ((1 - ρ) ^ ((2 : ℝ) / 3) * ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)) +
              κ ^ ((5 : ℝ) / 2) *
                ((κ ^ ((1 : ℝ) / 2) * σfθ + κ ^ ((3 : ℝ) / 2) * σgθθ +
                    κ ^ ((5 : ℝ) / 2) * σgθ) +
                  (σfx + κ * σgxθ) / Real.sqrt m) /
                Real.sqrt ((K : ℝ) + 1)) := by
  let cu : ℝ := min 1 (min (1 / (1600 * C₀)) (C₀ / (3072 * (S₀ + 1) ^ 2)))
  let D₀ : ℝ := (B₀ + 1) * (2 + 13 * C₀ + 1 / (4 * C₀) + 12 * 12870 * C₀)
  let Cσ : ℝ := Real.sqrt 2 * (192 * Real.sqrt C₀ + 180 * Real.sqrt (12 * C₀)) +
    2 * Real.sqrt 2 * Real.sqrt (8 * C₀)
  let Ch : ℝ := 8 * (24 * 12870 * 72 * C₀ ^ 2) ^ ((1 : ℝ) / 3) * D₀ ^ ((2 : ℝ) / 3)
  let C : ℝ := max (4 * D₀ / cu) (max Ch (8 * Cσ * Real.sqrt D₀))
  have hcu_pos : 0 < cu := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hcu1 : cu ≤ 1 := min_le_left _ _
  have hD₀_pos : 0 < D₀ := by dsimp only [D₀]; positivity
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < 4 * D₀ / cu) (le_max_left _ _), ?_⟩
  intro m n p f g W Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ _ _ _ _ _ oracles Ω _ μ _ sampleVar
    ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ bfSq bgSq σgθ σgθθ σgxθ σfθ σfx κ phiMin
    hm hNet hOut hIn hHet hStoch hκ hLfx hLfθ hCfθ hLgθ hLgxθ hLgθθ hCgxθ hμg hσgθθ hσgxθ
    hlow init hyz hxinit hΦ0 hv0 hθ0 hzbar0 hz0
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos hκ
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hNet.2.2.2.1.2
  have hOut' : AssOutlevel f g C₀ C₀ C₀ := lg_assOutlevel_mono hOut hLfx hLfθ hCfθ
  have hIn' : AssInnerlevel g (C₀ / κ) C₀ C₀ C₀ C₀ :=
    lg_assInnerlevel_mono hIn (by positivity) hμg hLgθ hLgxθ hLgθθ hCgxθ
  rcases hStoch.1 with ⟨hσgθ0, hσgθθ0, hσgxθ0, hσfθ0, hσfx0⟩
  rcases hHet.1 with ⟨hbf0, hbg0⟩
  rcases lg_kappa_scale_setup hC₀ hS₀ hκ hNet.2.2.2.1.1 hNet.2.2.2.1.2
    hσgθθ0 hσgxθ0 hσgθθ hσgxθ with
    ⟨⟨hτ0, hτ1⟩, ⟨hcLam_lo, hcLam_hi⟩, ⟨hcBeta_lo, hcBeta_hi⟩, ⟨hcGam_lo, hcGam_hi⟩, hφ, hA, hω,
      _, ⟨hu_pos, hu_valid⟩⟩
  set τ := 1 / (2 * κ ^ 4)
  set cLam := 48 * C₀ * LvStar C₀ C₀ C₀ C₀ (C₀ / κ) / (C₀ / κ) * τ
  set cBeta := 6 * Real.sqrt (Lfgx C₀ C₀ (C₀ / κ) C₀ +
      32 * C₀ ^ 2 * Lfgθ C₀ C₀ (C₀ / κ) C₀ / (C₀ / κ) ^ 2) *
    LThetaStar C₀ (C₀ / κ) / omegaTheta (C₀ / κ) C₀ * τ
  set cGam := 4 * LPhi C₀ C₀ C₀ C₀ C₀ C₀ (C₀ / κ) * τ
  set u := cu * (1 - ρ) / κ ^ 3
  have hΔ_le := lgVhat0_kappa_bound (f := f) hm hC₀ hB₀ hκ hNet.2.2.2.1.2 hIn'
    hcLam_lo hcBeta_lo hcGam_lo hφ hA hω
    (div_le_div_of_nonneg_right (by nlinarith only [h1ρ, hcu1]) (by positivity)) hu_pos.le
    init hxinit hΦ0
    (by simpa only [lg_vStar_congr_proof hIn hIn'] using hv0) hθ0
    (by simpa only [lg_globalHypergrad_congr_proof hIn hIn'] using hzbar0)
    (by simpa only [lg_localHypergrad_congr_proof hIn hIn'] using hz0)
  obtain ⟨K₀, hK₀⟩ := co_1_explicit (W := W) hm hNet hOut' hIn' hHet hStoch hlow init hyz
    hτ0 (by linarith) (by linarith) (lt_of_lt_of_le (by positivity) hcGam_lo)
    hu_pos hu_valid (by positivity : 0 < D₀ * κ ^ 5) hΔ_le
  refine ⟨K₀, fun K hKK₀ ↦ ?_⟩
  obtain ⟨α, β, lam, γ, hα0, hβ0, hlam0, hγ0, hrate⟩ := hK₀ K hKK₀
  refine ⟨α, β, lam, γ, τ, hα0, hβ0, hlam0, hγ0, hτ0, hτ1, ?_⟩
  rw [Finset.sum_congr rfl fun k _ ↦ integral_congr_ae (ae_of_all _ fun ω ↦ by
    rw [lg_globalHypergrad_congr_proof hIn hIn'])]
  refine hrate.trans ?_
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have ht1 : 4 * (D₀ * κ ^ 5) / (u * ((K : ℝ) + 1)) =
      (4 * D₀ / cu) * (κ ^ 8 / ((1 - ρ) * ((K : ℝ) + 1))) := by
    dsimp only [u]; field_simp [hcu_pos.ne', h1ρ.ne', hκ0.ne', hK1.ne']
  have hsqrtΔ : Real.sqrt (D₀ * κ ^ 5) = Real.sqrt D₀ * κ ^ ((5 : ℝ) / 2) := by
    rw [Real.sqrt_mul hD₀_pos.le, Real.sqrt_eq_rpow (κ ^ 5), ← Real.rpow_natCast,
      ← Real.rpow_mul hκ0.le]; norm_num
  have hsig_bd := lgSigmaHat_kappa_bound (m := m) hC₀ hκ hσgθ0 hσgθθ0 hσgxθ0 hσfθ0 hσfx0
    hcLam_lo hcLam_hi hcBeta_lo hcBeta_hi (lt_of_lt_of_le (by positivity) hcGam_lo) hcGam_hi hA hω
  set σtot := (κ ^ ((1 : ℝ) / 2) * σfθ + κ ^ ((3 : ℝ) / 2) * σgθθ + κ ^ ((5 : ℝ) / 2) * σgθ) +
      (σfx + κ * σgxθ) / Real.sqrt m
  have ht2 : 8 * lgSigmaHat m (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ C₀ σgθ σgθθ σgxθ σfθ σfx
      cLam cBeta cGam * Real.sqrt (D₀ * κ ^ 5) / Real.sqrt ((K : ℝ) + 1) ≤
      (8 * Cσ * Real.sqrt D₀) * (κ ^ ((5 : ℝ) / 2) * σtot / Real.sqrt ((K : ℝ) + 1)) := by
    rw [hsqrtΔ]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsig_bd (by norm_num : (0 : ℝ) ≤ 8))
      (by positivity : 0 ≤ Real.sqrt D₀ * κ ^ ((5 : ℝ) / 2))) (Real.sqrt_nonneg _)).trans_eq
      (by dsimp only [Cσ, σtot]; ring)
  have ht3 := lg_het_term_kappa_bound hm hC₀ hD₀_pos hκ hNet.2.2.2.1.2 hbf0 hbg0 hK1 hφ
  rw [ht1]
  have ha := mul_le_mul_of_nonneg_right
    (le_max_left (4 * D₀ / cu) (max Ch (8 * Cσ * Real.sqrt D₀)))
    (by positivity : 0 ≤ κ ^ 8 / ((1 - ρ) * ((K : ℝ) + 1)))
  have hb := mul_le_mul_of_nonneg_right
    ((le_max_left Ch (8 * Cσ * Real.sqrt D₀)).trans
      (le_max_right (4 * D₀ / cu) (max Ch (8 * Cσ * Real.sqrt D₀))))
    (by positivity : 0 ≤ κ ^ ((16 : ℝ) / 3) *
      ((κ ^ 2 * bfSq + κ ^ 6 * bgSq) / (m : ℝ)) ^ ((1 : ℝ) / 3) /
      ((1 - ρ) ^ ((2 : ℝ) / 3) * ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)))
  have hc := mul_le_mul_of_nonneg_right
    ((le_max_right Ch (8 * Cσ * Real.sqrt D₀)).trans
      (le_max_right (4 * D₀ / cu) (max Ch (8 * Cσ * Real.sqrt D₀))))
    (by positivity : 0 ≤ κ ^ ((5 : ℝ) / 2) * σtot / Real.sqrt ((K : ℝ) + 1))
  dsimp only [σtot, Ch, C] at ht2 ht3 ha hb hc ⊢
  linarith only [ht2, ht3, ha, hb, hc]

/-- **Corollary 3** (`CO-3`, `EQ-COR-3`, uniform `κ` rate): deterministic specialization
(`σgθ = σgθθ = σgxθ = σfθ = σfx = 0`) of `LoPA-LG`, valid for every iteration horizon `K : ℕ`
with a constant `C > 0` independent of `K, m, ρ, κ, bfSq, bgSq`. -/
theorem co_3_kappa_rate {C₀ B₀ : ℝ} (hC₀ : 0 < C₀) (hB₀ : 0 ≤ B₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m n p : ℕ}
        {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
        {W : Matrix (Fin m) (Fin m) ℝ}
        {Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ : Type u}
        [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂] [MeasurableSpace Ξ₃]
        [MeasurableSpace Sig₁] [MeasurableSpace Sig₂]
        {oracles : LoPAOracles m n p Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂}
        {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {sampleVar : ∀ idx : ℕ × Fin m × StochSlot,
          Ω → SampleSpace Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ idx.2.2}
        {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ bfSq bgSq κ phiMin : ℝ}
        (_hm : 0 < m) (_hNet : AssNetwork m W ρ)
        (_hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
        (_hHet : AssHeterogeneity f g bfSq bgSq)
        (_hStoch : AssStochastic f g oracles μ sampleVar 0 0 0 0 0)
        (_hκ : 1 ≤ κ)
        (_hLfx : Lfx ≤ C₀) (_hLfθ : Lfθ ≤ C₀) (_hCfθ : Cfθ ≤ C₀)
        (_hLgθ : Lgθ ≤ C₀) (_hLgxθ : Lgxθ ≤ C₀) (_hLgθθ : Lgθθ ≤ C₀) (_hCgxθ : Cgxθ ≤ C₀)
        (_hμg : C₀ / κ ≤ μg)
        (_hlow : ∀ x, phiMin ≤ globalObjective f g x)
        (init : LoPAState m n p) (_hyz : init.y = init.z)
        (_hxinit : ∀ i j : Fin m, init.x i = init.x j)
        (_hΦ0 : globalObjective f g (nodeAvg init.x) - phiMin ≤ B₀)
        (_hv0 : (1 / (m : ℝ)) *
          ∑ i : Fin m, ‖init.v i - vStar (f := f) hIn i (nodeAvg init.x)‖ ^ 2 ≤ B₀)
        (_hθ0 : (1 / (m : ℝ)) *
          ∑ i : Fin m, ‖init.θ i - thetaStar g i (nodeAvg init.x)‖ ^ 2 ≤ B₀)
        (_hzbar0 : ‖globalHypergrad (f := f) hIn (nodeAvg init.x) - nodeAvg init.z‖ ^ 2 ≤ B₀)
        (_hz0 : (1 / (m : ℝ)) *
          ∑ i : Fin m, ‖localHypergrad (f := f) hIn i (nodeAvg init.x) - init.z i‖ ^ 2 ≤ B₀)
        (K : ℕ),
        ∃ α β lam γ τ : ℝ, 0 < α ∧ 0 < β ∧ 0 < lam ∧ 0 < γ ∧ 0 < τ ∧ τ < 1 ∧
          (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
            ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg
              (lopaSeq W oracles false α β lam γ τ sampleVar init k ω).x)‖ ^ 2 ∂μ ≤
          C * (κ ^ 8 / ((1 - ρ) * ((K : ℝ) + 1)) +
            κ ^ ((16 : ℝ) / 3) *
              ((κ ^ 2 * bfSq + κ ^ 6 * bgSq) / (m : ℝ)) ^ ((1 : ℝ) / 3) /
              ((1 - ρ) ^ ((2 : ℝ) / 3) * ((K : ℝ) + 1) ^ ((2 : ℝ) / 3))) := by
  let cu : ℝ := min 1 (min (1 / (1600 * C₀)) (C₀ / (3072 * ((0 : ℝ) + 1) ^ 2)))
  let D₀ : ℝ := (B₀ + 1) * (2 + 13 * C₀ + 1 / (4 * C₀) + 12 * 12870 * C₀)
  let Ch : ℝ := 8 * (24 * 12870 * 72 * C₀ ^ 2) ^ ((1 : ℝ) / 3) * D₀ ^ ((2 : ℝ) / 3)
  let C : ℝ := max (4 * D₀ / cu) Ch
  have hcu_pos : 0 < cu := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hcu1 : cu ≤ 1 := min_le_left _ _
  have hD₀_pos : 0 < D₀ := by dsimp only [D₀]; positivity
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < 4 * D₀ / cu) (le_max_left _ _), ?_⟩
  intro m n p f g W Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ _ _ _ _ _ oracles Ω _ μ _ sampleVar
    ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ bfSq bgSq κ phiMin
    hm hNet hOut hIn hHet hStoch hκ hLfx hLfθ hCfθ hLgθ hLgxθ hLgθθ hCgxθ hμg
    hlow init hyz hxinit hΦ0 hv0 hθ0 hzbar0 hz0 K
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos hκ
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hNet.2.2.2.1.2
  have hOut' : AssOutlevel f g C₀ C₀ C₀ := lg_assOutlevel_mono hOut hLfx hLfθ hCfθ
  have hIn' : AssInnerlevel g (C₀ / κ) C₀ C₀ C₀ C₀ :=
    lg_assInnerlevel_mono hIn (by positivity) hμg hLgθ hLgxθ hLgθθ hCgxθ
  rcases hHet.1 with ⟨hbf0, hbg0⟩
  rcases lg_kappa_scale_setup hC₀ le_rfl hκ hNet.2.2.2.1.1 hNet.2.2.2.1.2
    le_rfl le_rfl le_rfl le_rfl with
    ⟨⟨hτ0, hτ1⟩, ⟨hcLam_lo, _⟩, ⟨hcBeta_lo, _⟩, ⟨hcGam_lo, _⟩, hφ, hA, hω,
      _, ⟨hu_pos, hu_valid⟩⟩
  set τ := 1 / (2 * κ ^ 4)
  set cLam := 48 * C₀ * LvStar C₀ C₀ C₀ C₀ (C₀ / κ) / (C₀ / κ) * τ
  set cBeta := 6 * Real.sqrt (Lfgx C₀ C₀ (C₀ / κ) C₀ +
      32 * C₀ ^ 2 * Lfgθ C₀ C₀ (C₀ / κ) C₀ / (C₀ / κ) ^ 2) *
    LThetaStar C₀ (C₀ / κ) / omegaTheta (C₀ / κ) C₀ * τ
  set cGam := 4 * LPhi C₀ C₀ C₀ C₀ C₀ C₀ (C₀ / κ) * τ
  set u := cu * (1 - ρ) / κ ^ 3
  have hΔ_le := lgVhat0_kappa_bound (f := f) hm hC₀ hB₀ hκ hNet.2.2.2.1.2 hIn'
    hcLam_lo hcBeta_lo hcGam_lo hφ hA hω
    (div_le_div_of_nonneg_right (by nlinarith only [h1ρ, hcu1]) (by positivity)) hu_pos.le
    init hxinit hΦ0
    (by simpa only [lg_vStar_congr_proof hIn hIn'] using hv0) hθ0
    (by simpa only [lg_globalHypergrad_congr_proof hIn hIn'] using hzbar0)
    (by simpa only [lg_localHypergrad_congr_proof hIn hIn'] using hz0)
  obtain ⟨α, β, lam, γ, hα0, hβ0, hlam0, hγ0, hrate⟩ :=
    co_3_explicit (W := W) hm hNet hOut' hIn' hHet hStoch hlow init hyz
      hτ0 (by linarith) (by linarith) (lt_of_lt_of_le (by positivity) hcGam_lo)
      hu_pos hu_valid (by positivity : 0 < D₀ * κ ^ 5) hΔ_le K
  refine ⟨α, β, lam, γ, τ, hα0, hβ0, hlam0, hγ0, hτ0, hτ1, ?_⟩
  rw [Finset.sum_congr rfl fun k _ ↦ integral_congr_ae (ae_of_all _ fun ω ↦ by
    rw [lg_globalHypergrad_congr_proof hIn hIn'])]
  refine hrate.trans ?_
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have ht1 : 4 * (D₀ * κ ^ 5) / (u * ((K : ℝ) + 1)) =
      (4 * D₀ / cu) * (κ ^ 8 / ((1 - ρ) * ((K : ℝ) + 1))) := by
    dsimp only [u]; field_simp [hcu_pos.ne', h1ρ.ne', hκ0.ne', hK1.ne']
  have ht3 := lg_het_term_kappa_bound hm hC₀ hD₀_pos hκ hNet.2.2.2.1.2 hbf0 hbg0 hK1 hφ
  rw [ht1]
  have ha := mul_le_mul_of_nonneg_right (le_max_left (4 * D₀ / cu) Ch)
    (by positivity : 0 ≤ κ ^ 8 / ((1 - ρ) * ((K : ℝ) + 1)))
  have hb := mul_le_mul_of_nonneg_right (le_max_right (4 * D₀ / cu) Ch)
    (by positivity : 0 ≤ κ ^ ((16 : ℝ) / 3) *
      ((κ ^ 2 * bfSq + κ ^ 6 * bgSq) / (m : ℝ)) ^ ((1 : ℝ) / 3) /
      ((1 - ρ) ^ ((2 : ℝ) / 3) * ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)))
  dsimp only [Ch, C] at ht3 ha hb ⊢
  linarith

end KappaRates

end Papers.arxiv_2312_14690
