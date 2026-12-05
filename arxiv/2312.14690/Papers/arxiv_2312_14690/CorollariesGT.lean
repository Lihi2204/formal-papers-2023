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

public import Papers.arxiv_2312_14690.ConvergenceGT

/-!
# Complexity Corollaries for `LoPA-GT` (Corollary 2 and Corollary 4)

This module proves the stochastic and deterministic convergence rates of `LoPA-GT` (`useGT = true`)
from Theorem 2 (`Papers.arxiv_2312_14690.ConvergenceGT`):

* `co_2_explicit`, `co_2_kappa_rate`: Corollary 2 (`CO-2`, `EQ-a0-a1-dot`, `EQ-rate-2`) stochastic
  convergence rate with explicit `(κ, 1 - ρ, m, σ)` dependence.
* `co_4_explicit`, `co_4_kappa_rate`: Corollary 4 (`CO-4`, `EQ-COR-4`) deterministic `O(1 / K)`
  convergence rate with constant step sizes independent of the horizon `K`.

All results are proved under standard Lean axioms.
-/

public section

open Filter InnerProductSpace Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_14690

universe u v

/-! ### Corollaries 2 and 4 (`CO-2` and `CO-4`) -/

section Corollaries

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

private lemma gt_lyapunov_diff_div_tau_le (hm : 0 < m)
    {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ σgθ σgθθ σgxθ σfθ σfx τ cLam cBeta cGam u' α phiMin : ℝ}
    (hNet : AssNetwork m W ρ) (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (hlow : ∀ x, phiMin ≤ globalObjective f g x)
    (init : LoPAState m n p) (hαu : α ≤ u')
    (hval : ValidGTStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ
      α (cBeta * α) (cLam * α) (cGam * α) τ) (K : ℕ) :
    (gtLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α
        (cBeta * α) (cLam * α) (cGam * α) τ init -
        ∫ ω, gtLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α
          (cBeta * α) (cLam * α) (cGam * α) τ
          (lopaSeq W oracles true α (cBeta * α) (cLam * α) (cGam * α) τ sampleVar init
            (K + 1) ω) ∂μ) / τ ≤
      gtVhat0 (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ τ cLam cBeta cGam u' init -
        phiMin / τ := by
  simp only [gtLyapunov_def]
  set φ := lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ
  set d₁ := gtD1 μg Cgxθ α (cLam * α) τ
  set d₂ := gtD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α (cBeta * α) τ
  set d₃ := gtD3 α (cGam * α) τ
  set d₄ := gtD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α (cGam * α) τ
  set d₅ := gtD5 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α
  set d₆ := gtD6 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α τ
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hNet.2.2.2.1.2
  have hμg0 := hIn.1.1; have hCgxθ0 := hIn.1.2.2.2.2
  rcases problem_constants_pos hOut.1.1 hOut.1.2.1 hOut.1.2.2 hμg0 hIn.1.2.1
    hIn.1.2.2.1 hIn.1.2.2.2.1 hCgxθ0 with ⟨_, _, _, _, _, _, hω, hA, hφ⟩
  rcases validGTStepsizes_pos hOut.1.1 hOut.1.2.1 hOut.1.2.2 hμg0 hIn.1.2.1
    hIn.1.2.2.1 hIn.1.2.2.2.1 hCgxθ0 hval with ⟨hlam0, hβ0, hγ0⟩
  rw [validGTStepsizes_iff] at hval
  have hτ0 : 0 < τ := hval.1.1; have hα0 : 0 < α := hval.1.2.2.1
  have hγ1 : cGam * α < 1 := hval.2.2.2.2.2.2.1
  have hd₁ : 0 ≤ d₁ := by dsimp only [d₁]; rw [gtD1_def]; positivity
  have hd₂ : 0 ≤ d₂ := by dsimp only [d₂]; rw [gtD2_def]; positivity
  have hd₃ : 0 ≤ d₃ := by dsimp only [d₃]; rw [gtD3_def]; positivity
  have hd₄ : 0 ≤ d₄ := by dsimp only [d₄]; rw [gtD4_def]; positivity
  have hd₅ : 0 ≤ d₅ := by dsimp only [d₅]; rw [gtD5_def]; positivity
  have hd₆ : 0 ≤ d₆ := by dsimp only [d₆]; rw [gtD6_def]; positivity
  have hlb := integral_lopaLyapunov_ge_of_bddBelow (W := W) hm hOut hIn hStoch true
    α (cBeta * α) (cLam * α) (cGam * α) τ init zero_le_one hd₁ hd₂ hd₃ hd₄ hd₅ hd₆ hlow (K + 1)
  rw [one_mul] at hlb
  refine ((div_le_div_of_nonneg_right (sub_le_sub_left hlb _) hτ0.le).trans_eq
    (sub_div _ _ _)).trans (sub_le_sub_right ?_ _)
  rw [gtVhat0_def, lopaLyapunov_def, lopaLyapunov_def]
  have hd1_eq : d₁ / τ = 8 * Cgxθ ^ 2 / (μg * cLam) := by
    dsimp only [d₁]; rw [gtD1_def]
    field_simp [hτ0.ne', hα0.ne', hμg0.ne', (pos_of_mul_pos_left hlam0 hα0.le).ne']
  have hd2_eq : d₂ / τ = (Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) /
      (omegaTheta μg Lgθ * cBeta) := by
    dsimp only [d₂]; rw [gtD2_def]
    field_simp [hτ0.ne', hα0.ne', hω.ne', (pos_of_mul_pos_left hβ0 hα0.le).ne']
  have hd3_eq : d₃ / τ = 1 / (2 * cGam) := by
    dsimp only [d₃]; rw [gtD3_def]
    field_simp [hτ0.ne', hα0.ne', (pos_of_mul_pos_left hγ0 hα0.le).ne']
  have hα2 : α ^ 2 ≤ u' ^ 2 := pow_le_pow_left₀ hα0.le hαu 2
  have hd4_le : d₄ / τ ≤ 64 * φ * u' ^ 2 / (1 - ρ) ^ 4 := by
    dsimp only [d₄]; rw [gtD4_def]
    rw [show 64 * φ * τ * (cGam * α) * α ^ 2 / (1 - ρ) ^ 4 / τ =
      64 * φ * ((cGam * α) * α ^ 2) / (1 - ρ) ^ 4 by field_simp [hτ0.ne', h1ρ.ne']]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((mul_le_mul hγ1.le hα2 (sq_nonneg _) zero_le_one).trans_eq (one_mul _)) (by positivity))
      (by positivity)
  have hd5_le : d₅ / τ ≤ 4 * φ * u' / (τ * (1 - ρ)) := by
    dsimp only [d₅]; rw [gtD5_def, div_div, mul_comm (1 - ρ) τ]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hαu (by positivity)) (by positivity)
  have hd6_le : d₆ / τ ≤ 16 * φ * u' ^ 2 / (1 - ρ) ^ 3 := by
    dsimp only [d₆]; rw [gtD6_def]
    rw [show 16 * φ * τ * α ^ 2 / (1 - ρ) ^ 3 / τ = 16 * φ * α ^ 2 / (1 - ρ) ^ 3 by
      field_simp [hτ0.ne', h1ρ.ne']]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hα2 (by positivity)) (by positivity)
  set sv := ∑ i : Fin m, ‖init.v i - vStar (f := f) hIn i (nodeAvg init.x)‖ ^ 2
  set sθ := ∑ i : Fin m, ‖init.θ i - thetaStar g i (nodeAvg init.x)‖ ^ 2
  set szb := ‖globalHypergrad (f := f) hIn (nodeAvg init.x) - nodeAvg init.z‖ ^ 2
  set sz := ∑ i : Fin m, ‖localHypergrad (f := f) hIn i (nodeAvg init.x) - init.z i‖ ^ 2
  set sx := ∑ i : Fin m, ‖init.x i - nodeAvg init.x‖ ^ 2
  set sy := ∑ i : Fin m, ‖init.y i - nodeAvg init.y‖ ^ 2
  have hmul : ∀ {a b s : ℝ}, a ≤ b → 0 ≤ s → a / (m : ℝ) * s ≤ b / (m : ℝ) * s :=
    fun hab hs ↦ mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hab (Nat.cast_nonneg m)) hs
  have hm4 := hmul (s := sz) hd4_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hm5 := hmul (s := sx) hd5_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hm6 := hmul (s := sy) hd6_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [show (1 * globalObjective f g (nodeAvg init.x) + d₁ / m * sv + d₂ / m * sθ + d₃ * szb +
      d₄ / m * sz + d₅ / m * sx + d₆ / m * sy) / τ =
    1 / τ * globalObjective f g (nodeAvg init.x) + d₁ / τ / m * sv + d₂ / τ / m * sθ +
      d₃ / τ * szb + d₄ / τ / m * sz + d₅ / τ / m * sx + d₆ / τ / m * sy by ring,
    hd1_eq, hd2_eq, hd3_eq]
  linarith only [hm4, hm5, hm6]

private lemma sigmaGTSq_le_gtSigmaHat_sq {m : ℕ} (hm : 0 < m)
    {μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθ σgθθ σgxθ σfθ σfx α τ cLam cBeta cGam : ℝ}
    (hLfx : 0 < Lfx) (hLfθ : 0 < Lfθ) (hCfθ : 0 < Cfθ)
    (hμg : 0 < μg) (hLgθ : 0 < Lgθ) (hLgxθ : 0 < Lgxθ) (hLgθθ : 0 < Lgθθ) (hCgxθ : 0 < Cgxθ)
    (hρ1 : ρ < 1) (hτ0 : 0 < τ) (hα0 : 0 < α) (hcLam : 0 < cLam) (hcBeta : 0 < cBeta)
    (hcGam : 0 < cGam)
    (hσgθ : 0 ≤ σgθ) (hσgθθ : 0 ≤ σgθθ) (hσgxθ : 0 ≤ σgxθ) (hσfθ : 0 ≤ σfθ) (hσfx : 0 ≤ σfx)
    (hγ1 : cGam * α < 1)
    (hsmall : 96 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * α ^ 2 / (1 - ρ) ^ 4 ≤
      (3 / (m : ℝ)) * (1 / (2 * cGam))) :
    sigmaGTSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθ σgθθ σgxθ σfθ σfx
        α (cBeta * α) (cLam * α) (cGam * α) τ ≤
      (gtSigmaHat m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σgxθ σfθ σfx cLam cBeta cGam) ^ 2 :=
  by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm; have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  rcases problem_constants_pos hLfx hLfθ hCfθ hμg hLgθ hLgxθ hLgθθ hCgxθ with
    ⟨hM, _, _, _, _, _, hω, hA, hφ⟩
  set M := boundM Cfθ μg; set φ := lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ
  set d₁τ := 8 * Cgxθ ^ 2 / (μg * cLam); set d₃τ := 1 / (2 * cGam)
  set d₂τ := (Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) /
      (omegaTheta μg Lgθ * cBeta)
  have hd₁τ : 0 ≤ d₁τ := by dsimp only [d₁τ]; positivity
  have hd₂τ : 0 ≤ d₂τ := by dsimp only [d₂τ]; positivity
  have hd₃τ : 0 ≤ d₃τ := by dsimp only [d₃τ]; positivity
  set g46 := gtD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α (cGam * α) τ / τ +
      2 * gtD6 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α τ / (τ * (1 - ρ))
  rw [sigmaGTSq_def, gtSigmaHat_def, gtSigmaP_def, gtSigmaC_def,
      show gtD1 μg Cgxθ α (cLam * α) τ / τ = d₁τ by
        rw [gtD1_def]; dsimp only [d₁τ]; field_simp [hτ0.ne', hα0.ne', hμg.ne', hcLam.ne'],
      show gtD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α (cBeta * α) τ / τ = d₂τ by
        rw [gtD2_def]; dsimp only [d₂τ]; field_simp [hτ0.ne', hα0.ne', hω.ne', hcBeta.ne'],
      show gtD3 α (cGam * α) τ / τ = d₃τ by
        rw [gtD3_def]; dsimp only [d₃τ]; field_simp [hτ0.ne', hα0.ne', hcGam.ne'],
      show (cGam * α) ^ 2 / α ^ 2 = cGam ^ 2 by field_simp [hα0.ne'],
      show (cLam * α) ^ 2 / α ^ 2 = cLam ^ 2 by field_simp [hα0.ne'],
      show (cBeta * α) ^ 2 / α ^ 2 = cBeta ^ 2 by field_simp [hα0.ne']]
  have h46 : g46 ≤ (3 / (m : ℝ)) * d₃τ := by
    rw [show g46 = (64 * (cGam * α) + 32) * φ * α ^ 2 / (1 - ρ) ^ 4 by
      dsimp only [g46]; rw [gtD4_def, gtD6_def]; field_simp [hτ0.ne', h1ρ.ne']; ring]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hγ1]) hφ.le)
        (sq_nonneg α)) (by positivity)).trans hsmall
  let x : ℝ := Real.sqrt 2 * (Real.sqrt d₁τ * (σfθ + 2 * M * σgθθ) * cLam)
  let y : ℝ := Real.sqrt 2 * (Real.sqrt d₂τ * σgθ * cBeta)
  let z : ℝ := (2 / Real.sqrt m) * (Real.sqrt d₃τ * (σfx + 2 * M * σgxθ) * cGam)
  rw [show Real.sqrt 2 * (Real.sqrt d₁τ * (σfθ + 2 * M * σgθθ) * cLam +
      Real.sqrt d₂τ * σgθ * cBeta) +
      2 / Real.sqrt m * (Real.sqrt d₃τ * (σfx + 2 * M * σgxθ) * cGam) =
      x + y + z by dsimp only [x, y, z]; ring]
  have hsq2 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      a ^ 2 + 2 * b ^ 2 * c ^ 2 ≤ (a + 2 * b * c) ^ 2 := fun a b c ha hb hc ↦ by
    have h1 := mul_nonneg ha (mul_nonneg hb hc); have h2 := sq_nonneg (b * c)
    linarith only [h1, h2,
      show (a + 2 * b * c) ^ 2 = a ^ 2 + 2 * b ^ 2 * c ^ 2 + 4 * (a * (b * c)) + 2 * (b * c) ^ 2 by
        ring]
  have hx_sq : 2 * d₁τ * (σfθ ^ 2 + 2 * M ^ 2 * σgθθ ^ 2) * cLam ^ 2 ≤ x ^ 2 := by
    rw [show x ^ 2 = 2 * d₁τ * (σfθ + 2 * M * σgθθ) ^ 2 * cLam ^ 2 by
      dsimp only [x]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt hd₁τ]; ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hsq2 σfθ M σgθθ hσfθ hM.le hσgθθ) (by positivity))
      (sq_nonneg cLam)
  have hy_sq : 2 * d₂τ * σgθ ^ 2 * cBeta ^ 2 = y ^ 2 := by
    dsimp only [y]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hd₂τ]; ring
  have hz_sq :
      ((1 / (m : ℝ)) * d₃τ + g46) * (σfx ^ 2 + 2 * M ^ 2 * σgxθ ^ 2) * cGam ^ 2 ≤ z ^ 2 := by
    rw [show z ^ 2 = (4 / (m : ℝ)) * d₃τ * (σfx + 2 * M * σgxθ) ^ 2 * cGam ^ 2 by
      dsimp only [z]; rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le,
        Real.sq_sqrt hd₃τ]; ring]
    have hcoeff : (1 / (m : ℝ)) * d₃τ + g46 ≤ (4 / (m : ℝ)) * d₃τ := by
      linarith only [h46, show (1 / (m : ℝ)) * d₃τ + (3 / (m : ℝ)) * d₃τ = (4 / (m : ℝ)) * d₃τ by
        ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hcoeff (hsq2 σfx M σgxθ hσfx hM.le hσgxθ) (by positivity) (by positivity))
      (sq_nonneg cGam)
  have hxy : 0 ≤ x * y := by dsimp only [x, y]; positivity
  have hyz : 0 ≤ y * z := by dsimp only [y, z]; positivity
  have hzx : 0 ≤ z * x := by dsimp only [z, x]; positivity
  have hadd : (1 / (m : ℝ)) * d₃τ + gtD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α (cGam * α) τ / τ +
      2 * gtD6 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α τ / (τ * (1 - ρ)) =
      (1 / (m : ℝ)) * d₃τ + g46 := by dsimp only [g46]; ring
  rw [hadd]
  linarith only [hx_sq, hy_sq, hz_sq, hxy, hyz, hzx,
    show (x + y + z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 2 * (x * y) + 2 * (y * z) + 2 * (z * x) by ring]

/-- **Corollary 2** (`CO-2`, `EQ-a0-a1-dot`): explicit non-asymptotic convergence rate of `LoPA-GT`
for proportional step sizes `(β, λ, γ) = (cBeta α, cLam α, cGam α)` with `0 < α ≤ u'`. -/
theorem co_2_explicit (hm : 0 < m)
    {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ τ cLam cBeta cGam u' phiMin Δ : ℝ}
    (hNet : AssNetwork m W ρ) (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (hlow : ∀ x, phiMin ≤ globalObjective f g x)
    (init : LoPAState m n p) (hyz : nodeAvg init.y = nodeAvg init.z)
    (hτ0 : 0 < τ) (hcLam : 0 < cLam) (hcBeta : 0 < cBeta) (hcGam : 0 < cGam) (hu' : 0 < u')
    (hu'_valid : ∀ α : ℝ, 0 < α → α ≤ u' →
      ValidGTStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ
        α (cBeta * α) (cLam * α) (cGam * α) τ)
    (hΔ0 : 0 < Δ)
    (hΔ : gtVhat0 (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ τ cLam cBeta cGam u' init -
      phiMin / τ ≤ Δ) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      ∃ α β lam γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < lam ∧ 0 < γ ∧
        (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
            ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg
              (lopaSeq W oracles true α β lam γ τ sampleVar init k ω).x)‖ ^ 2 ∂μ ≤
          2 * Δ / (u' * ((K : ℝ) + 1)) +
            4 * gtSigmaHat m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ
                σgθ σgθθ σgxθ σfθ σfx cLam cBeta cGam *
              Real.sqrt Δ / Real.sqrt ((K : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hNet.2.2.2.1.2
  have hμg0 := hIn.1.1; have hCgxθ0 := hIn.1.2.2.2.2
  rcases hStoch.1 with ⟨hσgθ, hσgθθ, hσgxθ, hσfθ, hσfx⟩
  rcases problem_constants_pos hOut.1.1 hOut.1.2.1 hOut.1.2.2 hμg0 hIn.1.2.1
    hIn.1.2.2.1 hIn.1.2.2.2.1 hCgxθ0 with ⟨hM, _, _, _, _, _, hω, hA, hφ⟩
  set σhat :=
    gtSigmaHat m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σgxθ σfθ σfx cLam cBeta cGam
  have hσhat_nn : 0 ≤ σhat := by
    dsimp only [σhat]; rw [gtSigmaHat_def, gtSigmaP_def, gtSigmaC_def]; positivity
  rcases eq_or_lt_of_le hσhat_nn with hσ0 | hσ_pos
  · have hzero : σgθ = 0 ∧ σgθθ = 0 ∧ σgxθ = 0 ∧ σfθ = 0 ∧ σfx = 0 := by
      set M := boundM Cfθ μg
      set a := Real.sqrt 2 * (Real.sqrt (8 * Cgxθ ^ 2 / (μg * cLam)) * cLam)
      set b := Real.sqrt 2 * (Real.sqrt ((Lfgx Lfx Cfθ μg Lgxθ +
        32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) / (omegaTheta μg Lgθ * cBeta)) * cBeta)
      set c := (2 / Real.sqrt m) * (Real.sqrt (1 / (2 * cGam)) * cGam)
      have ha : 0 < a := by dsimp only [a]; positivity
      have hb : 0 < b := by dsimp only [b]; positivity
      have hc : 0 < c := by dsimp only [c]; positivity
      have hrew : a * (σfθ + 2 * M * σgθθ) + b * σgθ + c * (σfx + 2 * M * σgxθ) = 0 := by
        have hsum0 : a * (σfθ + 2 * M * σgθθ) + b * σgθ + c * (σfx + 2 * M * σgxθ) = σhat := by
          dsimp only [a, b, c, M, σhat]; rw [gtSigmaHat_def, gtSigmaP_def, gtSigmaC_def]; ring
        linarith only [hsum0, hσ0]
      have ht1 : 0 ≤ a * (σfθ + 2 * M * σgθθ) := mul_nonneg ha.le (by positivity)
      have ht2 : 0 ≤ b * σgθ := mul_nonneg hb.le hσgθ
      have ht3 : 0 ≤ c * (σfx + 2 * M * σgxθ) := mul_nonneg hc.le (by positivity)
      have h1 : σfθ + 2 * M * σgθθ = 0 :=
        (mul_eq_zero.1 (by linarith only [hrew, ht1, ht2, ht3])).resolve_left ha.ne'
      have h2 : σgθ = 0 :=
        (mul_eq_zero.1 (by linarith only [hrew, ht1, ht2, ht3])).resolve_left hb.ne'
      have h3 : σfx + 2 * M * σgxθ = 0 :=
        (mul_eq_zero.1 (by linarith only [hrew, ht1, ht2, ht3])).resolve_left hc.ne'
      have hm1 : 0 ≤ 2 * M * σgθθ := by positivity
      have hm2 : 0 ≤ 2 * M * σgxθ := by positivity
      exact ⟨h2, (mul_eq_zero.1 (show (2 * M) * σgθθ = 0 by
          linarith only [h1, hσfθ, hm1])).resolve_left (by positivity),
        (mul_eq_zero.1 (show (2 * M) * σgxθ = 0 by
          linarith only [h3, hσfx, hm2])).resolve_left (by positivity),
        by linarith only [h1, hσfθ, hm1], by linarith only [h3, hσfx, hm2]⟩
    refine ⟨0, fun K _ ↦ ⟨u', cBeta * u', cLam * u', cGam * u', hu', by positivity, by positivity,
      by positivity, ?_⟩⟩
    have hval := hu'_valid u' hu' le_rfl
    have hth2 := th_2_of_stepsizes (W := W) hm hNet hOut hIn hStoch init hyz hval K
    dsimp only at hth2
    have hdiff := (gt_lyapunov_diff_div_tau_le (W := W) hm hNet hOut hIn hStoch hlow init le_rfl
      hval K).trans hΔ
    have hsig0 : sigmaGTSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθ σgθθ σgxθ σfθ σfx
        u' (cBeta * u') (cLam * u') (cGam * u') τ = 0 := by
      rw [sigmaGTSq_def, hzero.1, hzero.2.1, hzero.2.2.1, hzero.2.2.2.1, hzero.2.2.2.2]; ring
    rw [hsig0, mul_zero, add_zero] at hth2
    rw [← hσ0, mul_zero, zero_mul, zero_div, add_zero]
    refine hth2.trans ?_
    rw [show ∀ x : ℝ, 2 * x / (τ * u' * ((K : ℝ) + 1)) = 2 * (x / τ) / (u' * ((K : ℝ) + 1)) from
      fun x ↦ by field_simp [hτ0.ne', hu'.ne', (by positivity : (0 : ℝ) < (K : ℝ) + 1).ne']]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (by norm_num)) (by positivity)
  · set φ := lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ
    let Bα : ℝ := (1 - ρ) ^ 4 / (64 * (m : ℝ) * cGam * φ)
    have hBα : 0 < Bα := by dsimp only [Bα]; positivity
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (Δ / (σhat ^ 2 * Bα))
    refine ⟨K₀, fun K hKK₀ ↦ ?_⟩
    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    let αK : ℝ := Real.sqrt (Δ / (σhat ^ 2 * ((K : ℝ) + 1))); let α : ℝ := min u' αK
    have hα0 : 0 < α := lt_min hu' (Real.sqrt_pos.2 (by positivity))
    have hval := hu'_valid α hα0 (min_le_left _ _)
    refine ⟨α, cBeta * α, cLam * α, cGam * α, hα0, by positivity, by positivity, by positivity, ?_⟩
    have hth2 := th_2_of_stepsizes (W := W) hm hNet hOut hIn hStoch init hyz hval K
    dsimp only at hth2
    have hdiff := (gt_lyapunov_diff_div_tau_le (W := W) hm hNet hOut hIn hStoch hlow init
      (min_le_left _ _) hval K).trans hΔ
    have hα_sq_le : α ^ 2 ≤ Bα := by
      have h1 : α ^ 2 ≤ Δ / (σhat ^ 2 * ((K : ℝ) + 1)) :=
        (pow_le_pow_left₀ hα0.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
      have hK_ge : Δ / (σhat ^ 2 * Bα) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_le (α := ℝ).2 hKK₀]
      rw [div_le_iff₀ (by positivity : 0 < σhat ^ 2 * Bα)] at hK_ge
      exact h1.trans ((div_le_iff₀ (by positivity : 0 < σhat ^ 2 * ((K : ℝ) + 1))).2 (by nlinarith))
    have hsmall : 96 * φ * α ^ 2 / (1 - ρ) ^ 4 ≤ (3 / (m : ℝ)) * (1 / (2 * cGam)) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hα_sq_le (by positivity))
        (by positivity)).trans_eq (by
          dsimp only [Bα]; field_simp [h1ρ.ne', hm_pos.ne', hcGam.ne', hφ.ne']; ring)
    have hval' := hval; rw [validGTStepsizes_iff] at hval'
    have hsig_le := sigmaGTSq_le_gtSigmaHat_sq hm hOut.1.1 hOut.1.2.1 hOut.1.2.2 hμg0 hIn.1.2.1
      hIn.1.2.2.1 hIn.1.2.2.2.1 hCgxθ0 hNet.2.2.2.1.2 hτ0 hα0 hcLam hcBeta hcGam
      hσgθ hσgθθ hσgxθ hσfθ hσfx hval'.2.2.2.2.2.2.1 hsmall
    have hbase : (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
          ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg
            (lopaSeq W oracles true α (cBeta * α) (cLam * α) (cGam * α) τ sampleVar init k ω).x)‖
              ^ 2 ∂μ ≤ 2 * Δ / (α * ((K : ℝ) + 1)) + 2 * α * σhat ^ 2 := by
      rw [show ∀ x : ℝ, 2 * x / (τ * α * ((K : ℝ) + 1)) = 2 * (x / τ) / (α * ((K : ℝ) + 1)) from
        fun x ↦ by field_simp [hτ0.ne', hα0.ne', hK1.ne']] at hth2
      have ht1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiff (by norm_num : (0 : ℝ) ≤ 2))
        (by positivity : 0 ≤ α * ((K : ℝ) + 1))
      have ht2 := mul_le_mul_of_nonneg_left hsig_le (by positivity : 0 ≤ 2 * α)
      dsimp only [α, σhat] at hth2 ht1 ht2 ⊢; linarith only [hth2, ht1, ht2]
    have hαK_eq : αK = Real.sqrt Δ / (σhat * Real.sqrt ((K : ℝ) + 1)) := by
      dsimp only [αK]
      rw [Real.sqrt_div hΔ0.le, Real.sqrt_mul (sq_nonneg σhat), Real.sqrt_sq hσ_pos.le]
    have hbal1 : 2 * αK * σhat ^ 2 = 2 * σhat * Real.sqrt Δ / Real.sqrt ((K : ℝ) + 1) := by
      rw [hαK_eq]; field_simp [hσ_pos.ne', (Real.sqrt_pos.2 hK1).ne']
    have hbal2 : 2 * Δ / (αK * ((K : ℝ) + 1)) =
        2 * σhat * Real.sqrt Δ / Real.sqrt ((K : ℝ) + 1) := by
      rw [hαK_eq, div_eq_div_iff (by positivity) (by positivity)]
      field_simp [hσ_pos.ne', (Real.sqrt_pos.2 hK1).ne']
      rw [Real.sq_sqrt hK1.le, Real.sq_sqrt hΔ0.le]; ring
    have h4eq : 4 * σhat * Real.sqrt Δ / Real.sqrt ((K : ℝ) + 1) =
        2 * (2 * σhat * Real.sqrt Δ / Real.sqrt ((K : ℝ) + 1)) := by ring
    refine hbase.trans ?_
    rcases le_total u' αK with hle | hle
    · rw [show α = u' from min_eq_left hle]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle zero_le_two)
        (sq_nonneg σhat)
      rw [hbal1] at h2
      have hnn : 0 ≤ 2 * σhat * Real.sqrt Δ / Real.sqrt ((K : ℝ) + 1) := by positivity
      linarith only [h2, hnn, h4eq]
    · rw [show α = αK from min_eq_right hle, hbal1, hbal2]
      have hnn : 0 ≤ 2 * Δ / (u' * ((K : ℝ) + 1)) := by positivity
      linarith only [hnn, h4eq]

/-- **Corollary 4** (`CO-4`, `EQ-COR-4`, explicit form): in the deterministic setting
(`σgθ = σgθθ = σgxθ = σfθ = σfx = 0`), constant step sizes `(α, β, λ, γ) = (u', cBeta u', cLam u',
cGam u')` independent of `K` yield `O(1 / (K + 1))` convergence for every horizon `K : ℕ`. -/
theorem co_4_explicit (hm : 0 < m)
    {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ τ cLam cBeta cGam u' phiMin Δ : ℝ}
    (hNet : AssNetwork m W ρ) (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar 0 0 0 0 0)
    (hlow : ∀ x, phiMin ≤ globalObjective f g x)
    (init : LoPAState m n p) (hyz : nodeAvg init.y = nodeAvg init.z)
    (hτ0 : 0 < τ) (hu' : 0 < u')
    (hval : ValidGTStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ 0 0
      u' (cBeta * u') (cLam * u') (cGam * u') τ)
    (hΔ : gtVhat0 (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ τ cLam cBeta cGam u' init -
      phiMin / τ ≤ Δ)
    (K : ℕ) :
    (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
        ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg
          (lopaSeq W oracles true u' (cBeta * u') (cLam * u') (cGam * u') τ
            sampleVar init k ω).x)‖ ^ 2 ∂μ ≤
      2 * Δ / (u' * ((K : ℝ) + 1)) := by
  have hth2 := th_2_of_stepsizes (W := W) hm hNet hOut hIn hStoch init hyz hval K
  dsimp only at hth2
  have hdiff := (gt_lyapunov_diff_div_tau_le (W := W) hm hNet hOut hIn hStoch hlow init le_rfl
    hval K).trans hΔ
  have hsig0 : sigmaGTSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ 0 0 0 0 0
      u' (cBeta * u') (cLam * u') (cGam * u') τ = 0 := by rw [sigmaGTSq_def]; ring
  rw [hsig0, mul_zero, add_zero] at hth2
  refine hth2.trans ?_
  rw [show ∀ x : ℝ, 2 * x / (τ * u' * ((K : ℝ) + 1)) = 2 * (x / τ) / (u' * ((K : ℝ) + 1)) from
    fun x ↦ by field_simp [hτ0.ne', hu'.ne', (by positivity : (0 : ℝ) < (K : ℝ) + 1).ne']]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (by norm_num)) (by positivity)

/-! ### Uniform `(κ, 1 - ρ)` scaling helpers for Corollaries 2 and 4 -/

private lemma gt_kappa_scale_setup {C₀ S₀ κ ρ : ℝ}
    (hC₀ : 0 < C₀) (_hS₀ : 0 ≤ S₀) (hκ : 1 ≤ κ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {σgθθ σgxθ : ℝ} (hσgθθ0 : 0 ≤ σgθθ) (hσgxθ0 : 0 ≤ σgxθ)
    (hσgθθ : σgθθ ≤ S₀) (hσgxθ : σgxθ ≤ S₀) :
    let μg := C₀ / κ
    let τ := 1 / (2 * κ ^ 4)
    let cLam := 48 * C₀ * LvStar C₀ C₀ C₀ C₀ μg / μg * τ
    let cBeta := 6 * Real.sqrt (Lfgx C₀ C₀ μg C₀ + 32 * C₀ ^ 2 * Lfgθ C₀ C₀ μg C₀ / μg ^ 2) *
      LThetaStar C₀ μg / omegaTheta μg C₀ * τ
    let cGam := 4 * LPhi C₀ C₀ C₀ C₀ C₀ C₀ μg * τ
    let cu := min 1 (min (1 / (360 * C₀))
      (min (1 / (13000 * (C₀ + 1) ^ 2)) (C₀ / (3072 * (S₀ ^ 2 + 1)))))
    let u' := cu * (1 - ρ) ^ 2 / κ ^ 3
    (0 < τ ∧ τ < 1) ∧ (24 ≤ cLam ∧ cLam ≤ 96) ∧ (66 ≤ cBeta ∧ cBeta ≤ 180) ∧
    (2 * C₀ / κ ≤ cGam ∧ cGam ≤ 16 * C₀ / κ) ∧
    (lyapunovPhi μg C₀ C₀ C₀ C₀ C₀ C₀ C₀ ≤ 12870 * C₀ ^ 2 * κ ^ 6) ∧
    (Lfgx C₀ C₀ μg C₀ + 32 * C₀ ^ 2 * Lfgθ C₀ C₀ μg C₀ / μg ^ 2 ≤ 198 * C₀ ^ 2 * κ ^ 4) ∧
    (C₀ / (4 * κ) ≤ omegaTheta μg C₀) ∧ (0 < cu ∧ cu ≤ 1) ∧
    (0 < u' ∧ ∀ α : ℝ, 0 < α → α ≤ u' →
      ValidGTStepsizes μg C₀ C₀ C₀ C₀ C₀ C₀ C₀ ρ σgθθ σgxθ
        α (cBeta * α) (cLam * α) (cGam * α) τ) := by
  intro μg τ cLam cBeta cGam cu u'
  set A := Lfgx C₀ C₀ μg C₀ + 32 * C₀ ^ 2 * Lfgθ C₀ C₀ μg C₀ / μg ^ 2
  set φ := lyapunovPhi μg C₀ C₀ C₀ C₀ C₀ C₀ C₀
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos hκ; have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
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
  have hA_eq : A = C₀ ^ 2 * ((2 + 4 * κ ^ 2) * (1 + 32 * κ ^ 2)) := by
    dsimp only [A]; rw [lfgx_def, lfgθ_def, hM]; dsimp only [μg]; field_simp [hC₀.ne', hκ0.ne']
  have hκ2 : 1 ≤ κ ^ 2 := one_le_pow₀ hκ; have hκ4 : 1 ≤ κ ^ 4 := one_le_pow₀ hκ
  have hκ24 : κ ^ 2 ≤ κ ^ 4 := by
    have := mul_le_mul_of_nonneg_left hκ2 (sq_nonneg κ)
    linarith only [this, show κ ^ 2 * κ ^ 2 = κ ^ 4 by ring]
  have hA_lo : (11 * C₀ * κ ^ 2) ^ 2 ≤ A := by
    rw [hA_eq, show (11 * C₀ * κ ^ 2) ^ 2 = C₀ ^ 2 * (121 * κ ^ 4) by ring]
    exact mul_le_mul_of_nonneg_left (by
      have hpos : 0 ≤ 2 + 68 * κ ^ 2 + 7 * κ ^ 4 := by positivity
      linarith only [hpos,
        show (2 + 4 * κ ^ 2) * (1 + 32 * κ ^ 2) = 121 * κ ^ 4 + (2 + 68 * κ ^ 2 + 7 * κ ^ 4) by
          ring]) (sq_nonneg C₀)
  have hA_hi : A ≤ 198 * C₀ ^ 2 * κ ^ 4 := by
    rw [hA_eq, show 198 * C₀ ^ 2 * κ ^ 4 = C₀ ^ 2 * (198 * κ ^ 4) by ring]
    exact mul_le_mul_of_nonneg_left (by
      linarith only [hκ4, hκ24,
        show (2 + 4 * κ ^ 2) * (1 + 32 * κ ^ 2) = 2 + 68 * κ ^ 2 + 128 * κ ^ 4 by ring])
      (sq_nonneg C₀)
  have hsqrtA_lo : 11 * C₀ * κ ^ 2 ≤ Real.sqrt A := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 11 * C₀ * κ ^ 2)]; exact Real.sqrt_le_sqrt hA_lo
  have hsqrtA_hi : Real.sqrt A ≤ 15 * C₀ * κ ^ 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 15 * C₀ * κ ^ 2)]
    exact Real.sqrt_le_sqrt (hA_hi.trans (by
      have hpos : 0 ≤ C₀ ^ 2 * κ ^ 4 := by positivity
      linarith only [hpos, show (15 * C₀ * κ ^ 2) ^ 2 = 225 * (C₀ ^ 2 * κ ^ 4) by ring,
        show 198 * C₀ ^ 2 * κ ^ 4 = 198 * (C₀ ^ 2 * κ ^ 4) by ring]))
  have hω_eq : omegaTheta μg C₀ = C₀ / (2 * (1 + κ)) := by
    rw [omegaTheta_def]; dsimp only [μg]
    field_simp [hC₀.ne', hκ0.ne', (by positivity : 0 < 1 + κ).ne']
  have hω_lo : C₀ / (4 * κ) ≤ omegaTheta μg C₀ := by
    rw [hω_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left (show 2 * (1 + κ) ≤ 4 * κ by linarith only [hκ]) hC₀.le
    linarith only [this]
  have hφ_hi : φ ≤ 12870 * C₀ ^ 2 * κ ^ 6 := by
    dsimp only [φ]
    rw [lyapunovPhi_def, hω_eq, show 1 + 4 * C₀ ^ 2 / (C₀ / (2 * (1 + κ))) ^ 2 =
      1 + 16 * (1 + κ) ^ 2 by field_simp [hC₀.ne', (by positivity : 0 < 1 + κ).ne']; ring]
    have h16 : 1 + 16 * (1 + κ) ^ 2 ≤ 65 * κ ^ 2 := by
      have hsq : (1 + κ) ^ 2 ≤ (2 * κ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith only [hκ2, hsq, show (2 * κ) ^ 2 = 4 * κ ^ 2 by ring]
    exact (mul_le_mul hA_hi h16 (by positivity) (by positivity)).trans_eq (by ring)
  have hcLam_bd : 24 ≤ cLam ∧ cLam ≤ 96 := by
    rw [show cLam = 24 * (1 + κ) ^ 2 / κ ^ 2 by
      dsimp only [cLam, μg, τ]; rw [hLvs]; field_simp [hC₀.ne', hκ0.ne']; ring]
    have hlo : κ ^ 2 ≤ (1 + κ) ^ 2 := pow_le_pow_left₀ hκ0.le (by linarith) 2
    have hhi : (1 + κ) ^ 2 ≤ (2 * κ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact ⟨(le_div_iff₀ (sq_pos_of_pos hκ0)).2 (by linarith only [hlo]),
      (div_le_iff₀ (sq_pos_of_pos hκ0)).2
        (by linarith only [hhi, show (2 * κ) ^ 2 = 4 * κ ^ 2 by ring])⟩
  have hcBeta_bd : 66 ≤ cBeta ∧ cBeta ≤ 180 := by
    rw [show cBeta = 6 * Real.sqrt A * (1 + κ) / (C₀ * κ ^ 3) by
      dsimp only [cBeta, A, τ]; rw [hLθ, hω_eq]
      field_simp [hC₀.ne', hκ0.ne', (by positivity : 0 < 1 + κ).ne']]
    exact ⟨(le_div_iff₀ (by positivity)).2
        ((mul_le_mul (mul_le_mul_of_nonneg_left hsqrtA_lo (by norm_num : (0 : ℝ) ≤ 6))
          (show κ ≤ 1 + κ by linarith only [hκ]) hκ0.le (by positivity)).trans_eq' (by ring)),
      (div_le_iff₀ (by positivity)).2
        ((mul_le_mul (mul_le_mul_of_nonneg_left hsqrtA_hi (by norm_num : (0 : ℝ) ≤ 6))
          (show 1 + κ ≤ 2 * κ by linarith only [hκ]) (by positivity) (by positivity)).trans_eq
          (by ring))⟩
  have hcGam_bd : 2 * C₀ / κ ≤ cGam ∧ cGam ≤ 16 * C₀ / κ := by
    rw [show cGam = 2 * C₀ * (1 + κ) ^ 3 / κ ^ 4 by
      dsimp only [cGam, τ]; rw [hL]; field_simp [hκ0.ne']; ring]
    have hlo : κ ^ 3 ≤ (1 + κ) ^ 3 := pow_le_pow_left₀ hκ0.le (by linarith) 3
    have hhi : (1 + κ) ^ 3 ≤ (2 * κ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    exact ⟨(div_le_div_iff₀ hκ0 (pow_pos hκ0 4)).2
        ((mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2 * C₀ * κ)).trans_eq' (by ring)
          |>.trans_eq (by ring)),
      (div_le_div_iff₀ (pow_pos hκ0 4) hκ0).2
        ((mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ 2 * C₀ * κ)).trans_eq' (by ring)
          |>.trans_eq (by ring))⟩
  have hcu_pos : 0 < cu :=
    lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hcu_le1 : cu ≤ 1 := min_le_left _ _
  have hu'_pos : 0 < u' := by dsimp only [u']; positivity
  refine ⟨⟨hτ0, hτ1⟩, hcLam_bd, hcBeta_bd, hcGam_bd, hφ_hi, hA_hi, hω_lo, ⟨hcu_pos, hcu_le1⟩,
    hu'_pos, fun α hα0 hαu ↦ ?_⟩
  have hcu_a : cu ≤ 1 / (360 * C₀) := (min_le_right _ _).trans (min_le_left _ _)
  have hcu_b : cu ≤ 1 / (13000 * (C₀ + 1) ^ 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcu_c : cu ≤ C₀ / (3072 * (S₀ ^ 2 + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1ρ2 : (1 - ρ) ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ h1ρ.le (show 1 - ρ ≤ 1 by linarith only [hρ0]) 2
  have hκ13 : κ ≤ κ ^ 3 := by simpa [pow_succ'] using mul_le_mul_of_nonneg_left hκ2 hκ0.le
  have hα_cuκ : α ≤ cu / κ :=
    hαu.trans ((div_le_div_of_nonneg_right (mul_le_of_le_one_right hcu_pos.le h1ρ2)
      (pow_nonneg hκ0.le 3)).trans (div_le_div_of_nonneg_left hcu_pos.le hκ0 hκ13))
  have hα_cu : α ≤ cu := hα_cuκ.trans (div_le_self hcu_pos.le hκ)
  have hsum_le : μg + C₀ ≤ 2 * C₀ := by
    have h1 : μg ≤ C₀ := div_le_self hC₀.le hκ; linarith only [h1]
  have hinv_le : 1 / C₀ ≤ 2 / (μg + C₀) :=
    (div_le_div_iff₀ hC₀ (by positivity)).2 (by linarith only [hsum_le])
  have hS_fr : S₀ ^ 2 / (S₀ ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [])
  rw [validGTStepsizes_iff]
  refine ⟨⟨hτ0, hτ1, hα0, hα_cu.trans hcu_le1⟩, ?_, ?_,
    ⟨le_rfl, ?_, ?_⟩, ⟨le_rfl, ?_, ?_⟩, ⟨le_rfl, ?_, ?_⟩⟩
  · have h1 : cGam * α ≤ 16 * C₀ * (1 / (360 * C₀)) :=
      mul_le_mul (hcGam_bd.2.trans (div_le_self (by positivity) hκ))
        (hα_cu.trans hcu_a) hα0.le (by positivity)
    rw [show 16 * C₀ * (1 / (360 * C₀)) = 16 / 360 by field_simp [hC₀.ne']] at h1
    rw [show τ * α * LPhi C₀ C₀ C₀ C₀ C₀ C₀ μg = cGam * α / 4 by dsimp only [cGam]; ring]
    linarith only [h1]
  · have hα2 : α ^ 2 ≤ cu ^ 2 * (1 - ρ) ^ 4 / κ ^ 6 :=
      (pow_le_pow_left₀ hα0.le hαu 2).trans_eq (by dsimp only [u']; ring)
    have hcu2 : cu ^ 2 ≤ 1 / (169000000 * (C₀ + 1) ^ 4) :=
      (pow_le_pow_left₀ hcu_pos.le hcu_b 2).trans_eq
        (by field_simp [(by positivity : 0 < C₀ + 1).ne']; ring)
    have hC3 : C₀ ^ 3 ≤ (C₀ + 1) ^ 4 := by
      have hnn : 0 ≤ C₀ ^ 4 + 3 * C₀ ^ 3 + 6 * C₀ ^ 2 + 4 * C₀ + 1 := by positivity
      linarith only [hnn,
        show (C₀ + 1) ^ 4 = C₀ ^ 3 + (C₀ ^ 4 + 3 * C₀ ^ 3 + 6 * C₀ ^ 2 + 4 * C₀ + 1) by ring]
    have hprod : 768 * φ * cGam ≤ 158146560 * C₀ ^ 3 * κ ^ 5 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hφ_hi (by norm_num : (0 : ℝ) ≤ 768)) hcGam_bd.2
        (le_trans (by positivity) hcGam_bd.1) (by positivity)).trans_eq
        (by field_simp [hκ0.ne']; ring)
    rw [show 768 * φ * (cGam * α) * α = (768 * φ * cGam) * α ^ 2 by ring]
    calc (768 * φ * cGam) * α ^ 2
        ≤ (158146560 * (C₀ + 1) ^ 4 * κ ^ 5) *
            ((1 / (169000000 * (C₀ + 1) ^ 4)) * (1 - ρ) ^ 4 / κ ^ 6) :=
          mul_le_mul (hprod.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hC3 (by norm_num : (0 : ℝ) ≤ 158146560))
              (by positivity)))
            (hα2.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcu2 (by positivity)) (by positivity)))
            (sq_nonneg α) (by positivity)
      _ = (158146560 / 169000000) * ((1 - ρ) ^ 4 / κ) := by
          field_simp [(by positivity : 0 < C₀ + 1).ne', hκ0.ne']
      _ ≤ (1 - ρ) ^ 4 := by
          have h1 : (1 - ρ) ^ 4 / κ ≤ (1 - ρ) ^ 4 := div_le_self (pow_nonneg h1ρ.le 4) hκ
          have h2 : 0 ≤ (1 - ρ) ^ 4 := pow_nonneg h1ρ.le 4; linarith only [h1, h2]
  · have h1 := mul_le_mul hcLam_bd.2 (hα_cu.trans hcu_a) hα0.le (by norm_num)
    rw [show 96 * (1 / (360 * C₀)) = (96 / 360) * (1 / C₀) by ring] at h1
    have hpos : 0 < 1 / C₀ := one_div_pos.2 hC₀; linarith only [h1, hinv_le, hpos]
  · have h1 : 32 * (cLam * α) * σgθθ ^ 2 ≤
        32 * (96 * (C₀ / (3072 * (S₀ ^ 2 + 1)) / κ)) * S₀ ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hcLam_bd.2
          (hα_cuκ.trans (div_le_div_of_nonneg_right hcu_c hκ0.le)) hα0.le (by norm_num))
        (by norm_num : (0 : ℝ) ≤ 32)) (pow_le_pow_left₀ hσgθθ0 hσgθθ 2) (sq_nonneg _)
        (by positivity)
    rw [show 32 * (96 * (C₀ / (3072 * (S₀ ^ 2 + 1)) / κ)) * S₀ ^ 2 =
        (S₀ ^ 2 / (S₀ ^ 2 + 1)) * μg by
      dsimp only [μg]; field_simp [hκ0.ne', (by positivity : 0 < S₀ ^ 2 + 1).ne']; ring] at h1
    exact h1.trans (mul_le_of_le_one_left (by positivity) hS_fr)
  · have h1 := mul_le_mul hcBeta_bd.2 (hα_cu.trans hcu_a) hα0.le (by norm_num)
    rw [show 180 * (1 / (360 * C₀)) = (1 / 2) * (1 / C₀) by field_simp [hC₀.ne']; ring] at h1
    have hpos : 0 < 1 / C₀ := one_div_pos.2 hC₀; linarith only [h1, hinv_le, hpos]
  · have h1 := mul_le_mul hcBeta_bd.2 (hα_cu.trans hcu_a) hα0.le (by norm_num)
    rw [show 180 * (1 / (360 * C₀)) = 1 / (2 * C₀) by field_simp [hC₀.ne']; ring] at h1
    exact h1.trans ((div_le_div_iff₀ (by positivity) (by positivity)).2 (by
      have hsq : 0 ≤ C₀ ^ 2 := sq_nonneg C₀
      linarith only [hsq, show (μg + C₀) * (2 * C₀) = 2 * μg * C₀ + 2 * C₀ ^ 2 by ring]))
  · have h1 := mul_le_mul hcGam_bd.2 (hα_cu.trans hcu_a) hα0.le (by positivity)
    rw [show 16 * C₀ / κ * (1 / (360 * C₀)) = 16 / (360 * κ) by field_simp [hC₀.ne', hκ0.ne']] at h1
    exact h1.trans_lt ((div_lt_one (by positivity)).2 (by linarith only [hκ]))
  · have h1 : cGam * α * σgxθ ^ 2 ≤ (16 * C₀) * (C₀ / (3072 * (S₀ ^ 2 + 1))) * S₀ ^ 2 :=
      mul_le_mul (mul_le_mul (hcGam_bd.2.trans (div_le_self (by positivity) hκ))
          (hα_cu.trans hcu_c) hα0.le (by positivity))
        (pow_le_pow_left₀ hσgxθ0 hσgxθ 2) (sq_nonneg _) (by positivity)
    rw [show (16 * C₀) * (C₀ / (3072 * (S₀ ^ 2 + 1))) * S₀ ^ 2 =
        (16 / 3072) * ((S₀ ^ 2 / (S₀ ^ 2 + 1)) * C₀ ^ 2) by
      field_simp [(by positivity : 0 < S₀ ^ 2 + 1).ne']] at h1
    have h2 := mul_le_of_le_one_left (sq_nonneg C₀) hS_fr
    have h3 : 0 ≤ C₀ ^ 2 := sq_nonneg C₀; linarith only [h1, h2, h3]

private lemma gtVhat0_kappa_bound {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {C₀ B₀ κ ρ phiMin cLam cBeta cGam u' : ℝ}
    (hm : 0 < m) (hC₀ : 0 < C₀) (hB₀ : 0 ≤ B₀) (hκ : 1 ≤ κ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hIn' : AssInnerlevel g (C₀ / κ) C₀ C₀ C₀ C₀)
    (hcLam : 24 ≤ cLam) (hcBeta : 66 ≤ cBeta) (hcGam : 2 * C₀ / κ ≤ cGam)
    (hφ : lyapunovPhi (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ C₀ ≤ 12870 * C₀ ^ 2 * κ ^ 6)
    (hA : Lfgx C₀ C₀ (C₀ / κ) C₀ + 32 * C₀ ^ 2 * Lfgθ C₀ C₀ (C₀ / κ) C₀ / (C₀ / κ) ^ 2 ≤
      198 * C₀ ^ 2 * κ ^ 4)
    (hω : C₀ / (4 * κ) ≤ omegaTheta (C₀ / κ) C₀)
    (hu'_le : u' ≤ (1 - ρ) ^ 2 / κ ^ 3) (hu'_nn : 0 ≤ u')
    (init : LoPAState m n p)
    (hxinit : ∀ i j : Fin m, init.x i = init.x j)
    (hΦ0 : globalObjective f g (nodeAvg init.x) - phiMin ≤ B₀)
    (hv0 : (1 / (m : ℝ)) *
      ∑ i : Fin m, ‖init.v i - vStar (f := f) hIn' i (nodeAvg init.x)‖ ^ 2 ≤ B₀)
    (hθ0 : (1 / (m : ℝ)) *
      ∑ i : Fin m, ‖init.θ i - thetaStar g i (nodeAvg init.x)‖ ^ 2 ≤ B₀)
    (hzbar0 : ‖globalHypergrad (f := f) hIn' (nodeAvg init.x) - nodeAvg init.z‖ ^ 2 ≤ B₀)
    (hz0 : (1 / (m : ℝ)) *
      ∑ i : Fin m, ‖localHypergrad (f := f) hIn' i (nodeAvg init.x) - init.z i‖ ^ 2 ≤ B₀)
    (hy0 : (1 / (m : ℝ)) * ∑ i : Fin m, ‖init.y i - nodeAvg init.y‖ ^ 2 ≤ B₀) :
    gtVhat0 (f := f) (Lfx := C₀) (Lfθ := C₀) (Cfθ := C₀) hIn' ρ (1 / (2 * κ ^ 4))
        cLam cBeta cGam u' init - phiMin / (1 / (2 * κ ^ 4)) ≤
      ((B₀ + 1) * (2 + 13 * C₀ + 1 / (4 * C₀) + 80 * 12870 * C₀ ^ 2)) * κ ^ 5 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos hκ
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  set A := Lfgx C₀ C₀ (C₀ / κ) C₀ + 32 * C₀ ^ 2 * Lfgθ C₀ C₀ (C₀ / κ) C₀ / (C₀ / κ) ^ 2
  set φ := lyapunovPhi (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ C₀
  have hκ1_5 : κ ≤ κ ^ 5 := by
    simpa [pow_succ'] using mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 4) hκ) hκ0.le
  have hκ4_5 : κ ^ 4 ≤ κ ^ 5 := by
    simpa [pow_succ] using mul_le_mul_of_nonneg_left hκ (pow_nonneg hκ0.le 4)
  have h1_5 : 1 ≤ κ ^ 5 := one_le_pow₀ hκ
  have hx0 : ∑ i : Fin m, ‖init.x i - nodeAvg init.x‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [show init.x = fun _ ↦ init.x i from funext fun j ↦ hxinit j i,
        nodeAvg_const hm, sub_self, norm_zero, zero_pow two_ne_zero]
  rw [gtVhat0_def, lopaLyapunov_def, hx0, mul_zero]
  have h0 : 1 / (1 / (2 * κ ^ 4)) * globalObjective f g (nodeAvg init.x) -
      phiMin / (1 / (2 * κ ^ 4)) ≤ 2 * (B₀ + 1) * κ ^ 5 := by
    rw [show 1 / (1 / (2 * κ ^ 4)) * globalObjective f g (nodeAvg init.x) -
        phiMin / (1 / (2 * κ ^ 4)) =
      2 * κ ^ 4 * (globalObjective f g (nodeAvg init.x) - phiMin) by field_simp [hκ0.ne']]
    have h1 := mul_le_mul_of_nonneg_left (hΦ0.trans (by linarith : B₀ ≤ B₀ + 1))
      (by positivity : 0 ≤ 2 * κ ^ 4)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ4_5 zero_le_two)
      (show 0 ≤ B₀ + 1 by linarith)
    linarith only [h1, h2]
  have h1 : 8 * C₀ ^ 2 / (C₀ / κ * cLam) ≤ C₀ * κ ^ 5 := by
    have ha := div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * C₀ ^ 2) (by positivity)
      (mul_le_mul_of_nonneg_left hcLam (by positivity : 0 ≤ C₀ / κ))
    rw [show 8 * C₀ ^ 2 / (C₀ / κ * 24) = (1 / 3) * C₀ * κ by field_simp [hC₀.ne', hκ0.ne']; ring]
      at ha
    have hb := mul_le_mul_of_nonneg_left hκ1_5 hC₀.le; have hc0 : 0 ≤ C₀ * κ := by positivity
    linarith only [ha, hb, hc0]
  have h2 : A / (omegaTheta (C₀ / κ) C₀ * cBeta) ≤ 12 * C₀ * κ ^ 5 :=
    (div_le_div₀ (by positivity) hA (by positivity : 0 < C₀ / (4 * κ) * 66)
      (mul_le_mul hω hcBeta (by norm_num) (le_trans (by positivity) hω))).trans_eq
      (by field_simp [hC₀.ne', hκ0.ne']; ring)
  have h3 : 1 / (2 * cGam) ≤ (1 / (4 * C₀)) * κ ^ 5 := by
    have ha := div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 2 * (2 * C₀ / κ))
      (mul_le_mul_of_nonneg_left hcGam zero_le_two)
    rw [show 1 / (2 * (2 * C₀ / κ)) = (1 / (4 * C₀)) * κ by field_simp [hC₀.ne', hκ0.ne']; ring]
      at ha
    exact ha.trans (mul_le_mul_of_nonneg_left hκ1_5 (by positivity))
  have hu2 : u' ^ 2 ≤ (1 - ρ) ^ 4 / κ ^ 6 := (pow_le_pow_left₀ hu'_nn hu'_le 2).trans_eq (by ring)
  have h4 : 64 * φ * u' ^ 2 / (1 - ρ) ^ 4 ≤ 64 * 12870 * C₀ ^ 2 * κ ^ 5 := by
    have ha : 64 * φ * u' ^ 2 / (1 - ρ) ^ 4 ≤ 64 * 12870 * C₀ ^ 2 :=
      (div_le_div_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left hφ (by norm_num : (0 : ℝ) ≤ 64))
          hu2 (sq_nonneg u') (by positivity)) (by positivity : 0 ≤ (1 - ρ) ^ 4)).trans_eq
        (by field_simp [hκ0.ne', h1ρ.ne'])
    exact ha.trans (le_mul_of_one_le_right (by positivity) h1_5)
  have h6 : 16 * φ * u' ^ 2 / (1 - ρ) ^ 3 ≤ 16 * 12870 * C₀ ^ 2 * κ ^ 5 := by
    have ha : 16 * φ * u' ^ 2 / (1 - ρ) ^ 3 ≤ 16 * 12870 * C₀ ^ 2 * (1 - ρ) :=
      (div_le_div_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left hφ (by norm_num : (0 : ℝ) ≤ 16))
          hu2 (sq_nonneg u') (by positivity)) (by positivity : 0 ≤ (1 - ρ) ^ 3)).trans_eq
        (by field_simp [hκ0.ne', h1ρ.ne'])
    exact ha.trans (mul_le_mul_of_nonneg_left (show 1 - ρ ≤ κ ^ 5 by linarith only [hρ0, h1_5])
      (by positivity))
  have hbd : ∀ {c b s : ℝ}, c ≤ b → 0 ≤ b → 0 ≤ s → (1 / (m : ℝ)) * s ≤ B₀ →
      c / (m : ℝ) * s ≤ b * (B₀ + 1) := fun {c b s} hcb hb hs hsb ↦ by
    rw [show c / (m : ℝ) * s = c * ((1 / (m : ℝ)) * s) by ring]
    exact mul_le_mul hcb (hsb.trans (by linarith)) (mul_nonneg (by positivity) hs) hb
  have ht1 := hbd h1 (by positivity) (Finset.sum_nonneg fun (_ : Fin m) _ ↦ sq_nonneg _) hv0
  have ht2 := hbd h2 (by positivity) (Finset.sum_nonneg fun (_ : Fin m) _ ↦ sq_nonneg _) hθ0
  have ht3 := mul_le_mul h3 (hzbar0.trans (show B₀ ≤ B₀ + 1 by linarith)) (sq_nonneg _)
    (by positivity)
  have ht4 := hbd h4 (by positivity) (Finset.sum_nonneg fun (_ : Fin m) _ ↦ sq_nonneg _) hz0
  have ht6 := hbd h6 (by positivity) (Finset.sum_nonneg fun (_ : Fin m) _ ↦ sq_nonneg _) hy0
  linarith only [h0, ht1, ht2, ht3, ht4, ht6,
    show 2 * (B₀ + 1) * κ ^ 5 + C₀ * κ ^ 5 * (B₀ + 1) + 12 * C₀ * κ ^ 5 * (B₀ + 1) +
        (1 / (4 * C₀)) * κ ^ 5 * (B₀ + 1) + 64 * 12870 * C₀ ^ 2 * κ ^ 5 * (B₀ + 1) +
        16 * 12870 * C₀ ^ 2 * κ ^ 5 * (B₀ + 1) =
      ((B₀ + 1) * (2 + 13 * C₀ + 1 / (4 * C₀) + 80 * 12870 * C₀ ^ 2)) * κ ^ 5 by ring]

private lemma gtSigmaHat_kappa_bound {m : ℕ}
    {C₀ κ σgθ σgθθ σgxθ σfθ σfx cLam cBeta cGam : ℝ}
    (hC₀ : 0 < C₀) (hκ : 1 ≤ κ)
    (hσgθ : 0 ≤ σgθ) (hσgθθ : 0 ≤ σgθθ) (hσgxθ : 0 ≤ σgxθ) (hσfθ : 0 ≤ σfθ) (hσfx : 0 ≤ σfx)
    (hcLam_lo : 24 ≤ cLam) (hcLam_hi : cLam ≤ 96) (hcBeta_lo : 66 ≤ cBeta)
    (hcBeta_hi : cBeta ≤ 180) (hcGam_pos : 0 < cGam) (hcGam_hi : cGam ≤ 16 * C₀ / κ)
    (hA : Lfgx C₀ C₀ (C₀ / κ) C₀ + 32 * C₀ ^ 2 * Lfgθ C₀ C₀ (C₀ / κ) C₀ / (C₀ / κ) ^ 2 ≤
      198 * C₀ ^ 2 * κ ^ 4)
    (hω : C₀ / (4 * κ) ≤ omegaTheta (C₀ / κ) C₀) :
    gtSigmaHat m (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ C₀ σgθ σgθθ σgxθ σfθ σfx cLam cBeta cGam ≤
      (Real.sqrt 2 * (192 * Real.sqrt C₀ + 180 * Real.sqrt (12 * C₀)) +
          4 * Real.sqrt (8 * C₀)) *
        ((κ ^ ((1 : ℝ) / 2) * σfθ + κ ^ ((3 : ℝ) / 2) * σgθθ + κ ^ ((5 : ℝ) / 2) * σgθ) +
          (σfx + κ * σgxθ) / Real.sqrt m) := by
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos hκ
  set A := Lfgx C₀ C₀ (C₀ / κ) C₀ + 32 * C₀ ^ 2 * Lfgθ C₀ C₀ (C₀ / κ) C₀ / (C₀ / κ) ^ 2
  rw [gtSigmaHat_def, gtSigmaP_def, gtSigmaC_def,
    show boundM C₀ (C₀ / κ) = κ by rw [boundM_def]; field_simp [hC₀.ne', hκ0.ne']]
  have hκ32 : κ ^ ((1 : ℝ) / 2) * κ = κ ^ ((3 : ℝ) / 2) := by
    conv_lhs => arg 2; rw [← Real.rpow_one κ]
    rw [← Real.rpow_add hκ0]; norm_num
  have hκ52 : Real.sqrt (κ ^ 5) = κ ^ ((5 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]; norm_num
  have hd1 : Real.sqrt (8 * C₀ ^ 2 / (C₀ / κ * cLam)) ≤ Real.sqrt C₀ * κ ^ ((1 : ℝ) / 2) := by
    have h1 : 8 * C₀ ^ 2 / (C₀ / κ * cLam) ≤ C₀ * κ := by
      have ha := div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * C₀ ^ 2) (by positivity)
        (mul_le_mul_of_nonneg_left hcLam_lo (by positivity : 0 ≤ C₀ / κ))
      rw [show 8 * C₀ ^ 2 / (C₀ / κ * 24) = (1 / 3) * C₀ * κ by field_simp [hC₀.ne', hκ0.ne']; ring]
        at ha
      have hnn : 0 ≤ C₀ * κ := by positivity
      linarith only [ha, hnn]
    exact (Real.sqrt_le_sqrt h1).trans_eq (by rw [Real.sqrt_mul hC₀.le, Real.sqrt_eq_rpow κ])
  have hd2 : Real.sqrt (A / (omegaTheta (C₀ / κ) C₀ * cBeta)) ≤
      Real.sqrt (12 * C₀) * κ ^ ((5 : ℝ) / 2) := by
    have h1 : A / (omegaTheta (C₀ / κ) C₀ * cBeta) ≤ (12 * C₀) * κ ^ 5 :=
      (div_le_div₀ (by positivity) hA (by positivity : 0 < C₀ / (4 * κ) * 66)
        (mul_le_mul hω hcBeta_lo (by norm_num) (le_trans (by positivity) hω))).trans_eq
        (by field_simp [hC₀.ne', hκ0.ne']; ring)
    exact (Real.sqrt_le_sqrt h1).trans_eq (by rw [Real.sqrt_mul (by positivity), hκ52])
  have hp1 : Real.sqrt (8 * C₀ ^ 2 / (C₀ / κ * cLam)) * (σfθ + 2 * κ * σgθθ) * cLam ≤
      192 * Real.sqrt C₀ * (κ ^ ((1 : ℝ) / 2) * σfθ + κ ^ ((3 : ℝ) / 2) * σgθθ) := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hd1 (by positivity : 0 ≤ σfθ + 2 * κ * σgθθ))
      hcLam_hi (by positivity) (by positivity)
    rw [show (Real.sqrt C₀ * κ ^ ((1 : ℝ) / 2)) * (σfθ + 2 * κ * σgθθ) * 96 =
      96 * Real.sqrt C₀ * (κ ^ ((1 : ℝ) / 2) * σfθ) +
        192 * Real.sqrt C₀ * ((κ ^ ((1 : ℝ) / 2) * κ) * σgθθ) by ring, hκ32] at h1
    have hnn : 0 ≤ Real.sqrt C₀ * (κ ^ ((1 : ℝ) / 2) * σfθ) := by positivity
    linarith only [h1, hnn]
  have hp2 : Real.sqrt (A / (omegaTheta (C₀ / κ) C₀ * cBeta)) * σgθ * cBeta ≤
      180 * Real.sqrt (12 * C₀) * (κ ^ ((5 : ℝ) / 2) * σgθ) :=
    (mul_le_mul (mul_le_mul_of_nonneg_right hd2 hσgθ) hcBeta_hi
      (by positivity) (by positivity)).trans_eq (by ring)
  have hc : Real.sqrt (1 / (2 * cGam)) * (σfx + 2 * κ * σgxθ) * cGam ≤
      2 * Real.sqrt (8 * C₀) * (σfx + κ * σgxθ) := by
    rw [show Real.sqrt (1 / (2 * cGam)) * (σfx + 2 * κ * σgxθ) * cGam =
        (Real.sqrt (1 / (2 * cGam)) * cGam) * (σfx + 2 * κ * σgxθ) by ring,
      show Real.sqrt (1 / (2 * cGam)) * cGam = Real.sqrt (cGam / 2) by
        conv_lhs => arg 2; rw [← Real.sqrt_sq hcGam_pos.le]
        rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hcGam_pos.ne']]
    have hle : Real.sqrt (cGam / 2) ≤ Real.sqrt (8 * C₀) := Real.sqrt_le_sqrt (by
      have h1 : cGam ≤ 16 * C₀ :=
        hcGam_hi.trans ((div_le_iff₀ hκ0).2 (le_mul_of_one_le_right (by positivity) hκ))
      linarith only [h1])
    have hm := mul_le_mul hle (by linarith only [hσfx] : σfx + 2 * κ * σgxθ ≤ 2 * (σfx + κ * σgxθ))
      (by positivity) (Real.sqrt_nonneg _)
    linarith only [hm]
  set σpκ := κ ^ ((1 : ℝ) / 2) * σfθ + κ ^ ((3 : ℝ) / 2) * σgθθ + κ ^ ((5 : ℝ) / 2) * σgθ
  set σcκ := σfx + κ * σgxθ
  have hσpκ_nn : 0 ≤ σpκ := by dsimp only [σpκ]; positivity
  have hσcκ_nn : 0 ≤ σcκ := by dsimp only [σcκ]; positivity
  have hp_tot : Real.sqrt (8 * C₀ ^ 2 / (C₀ / κ * cLam)) * (σfθ + 2 * κ * σgθθ) * cLam +
      Real.sqrt (A / (omegaTheta (C₀ / κ) C₀ * cBeta)) * σgθ * cBeta ≤
      (192 * Real.sqrt C₀ + 180 * Real.sqrt (12 * C₀)) * σpκ := by
    have h1 : 0 ≤ 192 * Real.sqrt C₀ * (κ ^ ((5 : ℝ) / 2) * σgθ) := by positivity
    have h2 : 0 ≤ 180 * Real.sqrt (12 * C₀) *
        (κ ^ ((1 : ℝ) / 2) * σfθ + κ ^ ((3 : ℝ) / 2) * σgθθ) := by positivity
    dsimp only [σpκ]; linarith
  have ht1 := mul_le_mul_of_nonneg_left hp_tot (Real.sqrt_nonneg 2)
  have ht2 := (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 / Real.sqrt m)).trans_eq
    (by ring : 2 / Real.sqrt m * (2 * Real.sqrt (8 * C₀) * σcκ) =
      (4 * Real.sqrt (8 * C₀)) * (σcκ / Real.sqrt m))
  have hc1 : 0 ≤ Real.sqrt 2 * (192 * Real.sqrt C₀ + 180 * Real.sqrt (12 * C₀)) *
      (σcκ / Real.sqrt m) := by positivity
  have hc2 : 0 ≤ 4 * Real.sqrt (8 * C₀) * σpκ := by positivity
  linarith

/-- **Corollary 2** (`CO-2`, `EQ-rate-2`): uniform complexity rate of `LoPA-GT` exhibiting exact
dependence `O(κ^8 / ((1 - ρ)^2 K) + κ^(5/2) (σ_p + σ_c / √m) / √K)` with a constant `C > 0`
independent of `K, m, ρ, κ, σgθ, σfθ, σfx`. -/
theorem co_2_kappa_rate {C₀ B₀ S₀ : ℝ} (hC₀ : 0 < C₀) (hB₀ : 0 ≤ B₀) (hS₀ : 0 ≤ S₀) :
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
        {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ σgθ σgθθ σgxθ σfθ σfx κ phiMin : ℝ}
        (_hm : 0 < m) (_hNet : AssNetwork m W ρ)
        (_hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
        (_hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
        (_hκ : 1 ≤ κ)
        (_hLfx : Lfx ≤ C₀) (_hLfθ : Lfθ ≤ C₀) (_hCfθ : Cfθ ≤ C₀)
        (_hLgθ : Lgθ ≤ C₀) (_hLgxθ : Lgxθ ≤ C₀) (_hLgθθ : Lgθθ ≤ C₀) (_hCgxθ : Cgxθ ≤ C₀)
        (_hμg : C₀ / κ ≤ μg) (_hσgθθ : σgθθ ≤ S₀) (_hσgxθ : σgxθ ≤ S₀)
        (_hlow : ∀ x, phiMin ≤ globalObjective f g x)
        (init : LoPAState m n p) (_hyz : nodeAvg init.y = nodeAvg init.z)
        (_hxinit : ∀ i j : Fin m, init.x i = init.x j)
        (_hΦ0 : globalObjective f g (nodeAvg init.x) - phiMin ≤ B₀)
        (_hv0 : (1 / (m : ℝ)) *
          ∑ i : Fin m, ‖init.v i - vStar (f := f) hIn i (nodeAvg init.x)‖ ^ 2 ≤ B₀)
        (_hθ0 : (1 / (m : ℝ)) *
          ∑ i : Fin m, ‖init.θ i - thetaStar g i (nodeAvg init.x)‖ ^ 2 ≤ B₀)
        (_hzbar0 : ‖globalHypergrad (f := f) hIn (nodeAvg init.x) - nodeAvg init.z‖ ^ 2 ≤ B₀)
        (_hz0 : (1 / (m : ℝ)) *
          ∑ i : Fin m, ‖localHypergrad (f := f) hIn i (nodeAvg init.x) - init.z i‖ ^ 2 ≤ B₀)
        (_hy0 : (1 / (m : ℝ)) * ∑ i : Fin m, ‖init.y i - nodeAvg init.y‖ ^ 2 ≤ B₀),
        ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
          ∃ α β lam γ τ : ℝ, 0 < α ∧ 0 < β ∧ 0 < lam ∧ 0 < γ ∧ 0 < τ ∧ τ < 1 ∧
            (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
              ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg
                (lopaSeq W oracles true α β lam γ τ sampleVar init k ω).x)‖ ^ 2 ∂μ ≤
            C * (κ ^ 8 / ((1 - ρ) ^ 2 * ((K : ℝ) + 1)) +
              κ ^ ((5 : ℝ) / 2) *
                ((κ ^ ((1 : ℝ) / 2) * σfθ + κ ^ ((3 : ℝ) / 2) * σgθθ +
                    κ ^ ((5 : ℝ) / 2) * σgθ) +
                  (σfx + κ * σgxθ) / Real.sqrt m) /
                Real.sqrt ((K : ℝ) + 1)) := by
  let cu : ℝ := min 1 (min (1 / (360 * C₀))
    (min (1 / (13000 * (C₀ + 1) ^ 2)) (C₀ / (3072 * (S₀ ^ 2 + 1)))))
  let D₀ : ℝ := (B₀ + 1) * (2 + 13 * C₀ + 1 / (4 * C₀) + 80 * 12870 * C₀ ^ 2)
  let Cσ : ℝ := Real.sqrt 2 * (192 * Real.sqrt C₀ + 180 * Real.sqrt (12 * C₀)) +
    4 * Real.sqrt (8 * C₀)
  let C : ℝ := max (2 * D₀ / cu) (4 * Cσ * Real.sqrt D₀)
  have hcu_pos : 0 < cu :=
    lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hD₀_pos : 0 < D₀ := by dsimp only [D₀]; positivity
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < 2 * D₀ / cu) (le_max_left _ _), ?_⟩
  intro m n p f g W Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ _ _ _ _ _ oracles Ω _ μ _ sampleVar
    ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ σgθ σgθθ σgxθ σfθ σfx κ phiMin
    hm hNet hOut hIn hStoch hκ hLfx hLfθ hCfθ hLgθ hLgxθ hLgθθ hCgxθ hμg hσgθθ hσgxθ
    hlow init hyz hxinit hΦ0 hv0 hθ0 hzbar0 hz0 hy0
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos hκ; have h1ρ : 0 < 1 - ρ := sub_pos.2 hNet.2.2.2.1.2
  have hOut' : AssOutlevel f g C₀ C₀ C₀ := assOutlevel_mono hOut hLfx hLfθ hCfθ
  have hIn' : AssInnerlevel g (C₀ / κ) C₀ C₀ C₀ C₀ :=
    assInnerlevel_mono hIn (by positivity) hμg hLgθ hLgxθ hLgθθ hCgxθ
  rcases hStoch.1 with ⟨hσgθ0, hσgθθ0, hσgxθ0, hσfθ0, hσfx0⟩
  rcases gt_kappa_scale_setup hC₀ hS₀ hκ hNet.2.2.2.1.1 hNet.2.2.2.1.2
    hσgθθ0 hσgxθ0 hσgθθ hσgxθ with
    ⟨⟨hτ0, hτ1⟩, ⟨hcLam_lo, hcLam_hi⟩, ⟨hcBeta_lo, hcBeta_hi⟩, ⟨hcGam_lo, hcGam_hi⟩, hφ, hA, hω,
      ⟨_, hcu_le1⟩, ⟨hu'_pos, hu'_valid⟩⟩
  set τ := 1 / (2 * κ ^ 4); set u' := cu * (1 - ρ) ^ 2 / κ ^ 3
  set cLam := 48 * C₀ * LvStar C₀ C₀ C₀ C₀ (C₀ / κ) / (C₀ / κ) * τ
  set cBeta := 6 * Real.sqrt (Lfgx C₀ C₀ (C₀ / κ) C₀ +
      32 * C₀ ^ 2 * Lfgθ C₀ C₀ (C₀ / κ) C₀ / (C₀ / κ) ^ 2) *
    LThetaStar C₀ (C₀ / κ) / omegaTheta (C₀ / κ) C₀ * τ
  set cGam := 4 * LPhi C₀ C₀ C₀ C₀ C₀ C₀ (C₀ / κ) * τ
  have hΔ_le := gtVhat0_kappa_bound (f := f) hm hC₀ hB₀ hκ hNet.2.2.2.1.1 hNet.2.2.2.1.2 hIn'
    hcLam_lo hcBeta_lo hcGam_lo hφ hA hω
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hcu_le1) (by positivity))
    hu'_pos.le init hxinit hΦ0
    (by simpa only [vStar_congr_proof hIn hIn'] using hv0) hθ0
    (by simpa only [globalHypergrad_congr_proof hIn hIn'] using hzbar0)
    (by simpa only [localHypergrad_congr_proof hIn hIn'] using hz0) hy0
  obtain ⟨K₀, hK₀⟩ := co_2_explicit (W := W) hm hNet hOut' hIn' hStoch hlow init hyz
    hτ0 (by linarith) (by linarith) (lt_of_lt_of_le (by positivity) hcGam_lo)
    hu'_pos hu'_valid (by positivity : 0 < D₀ * κ ^ 5) hΔ_le
  refine ⟨K₀, fun K hKK₀ ↦ ?_⟩
  obtain ⟨α, β, lam, γ, hα0, hβ0, hlam0, hγ0, hrate⟩ := hK₀ K hKK₀
  refine ⟨α, β, lam, γ, τ, hα0, hβ0, hlam0, hγ0, hτ0, hτ1, ?_⟩
  rw [Finset.sum_congr rfl fun _ _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦
    by rw [globalHypergrad_congr_proof hIn hIn'])]
  refine hrate.trans ?_
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have ht1 : 2 * (D₀ * κ ^ 5) / (u' * ((K : ℝ) + 1)) =
      (2 * D₀ / cu) * (κ ^ 8 / ((1 - ρ) ^ 2 * ((K : ℝ) + 1))) := by
    dsimp only [u']; field_simp [hcu_pos.ne', h1ρ.ne', hκ0.ne', hK1.ne']
  have hsqrtΔ : Real.sqrt (D₀ * κ ^ 5) = Real.sqrt D₀ * κ ^ ((5 : ℝ) / 2) := by
    rw [Real.sqrt_mul hD₀_pos.le, Real.sqrt_eq_rpow (κ ^ 5), ← Real.rpow_natCast,
      ← Real.rpow_mul hκ0.le]; norm_num
  have hsig_bd := gtSigmaHat_kappa_bound (m := m) hC₀ hκ hσgθ0 hσgθθ0 hσgxθ0 hσfθ0 hσfx0
    hcLam_lo hcLam_hi hcBeta_lo hcBeta_hi (lt_of_lt_of_le (by positivity) hcGam_lo) hcGam_hi hA hω
  set σtot := (κ ^ ((1 : ℝ) / 2) * σfθ + κ ^ ((3 : ℝ) / 2) * σgθθ + κ ^ ((5 : ℝ) / 2) * σgθ) +
      (σfx + κ * σgxθ) / Real.sqrt m
  have ht2 : 4 * gtSigmaHat m (C₀ / κ) C₀ C₀ C₀ C₀ C₀ C₀ C₀ σgθ σgθθ σgxθ σfθ σfx
      cLam cBeta cGam * Real.sqrt (D₀ * κ ^ 5) / Real.sqrt ((K : ℝ) + 1) ≤
      (4 * Cσ * Real.sqrt D₀) * (κ ^ ((5 : ℝ) / 2) * σtot / Real.sqrt ((K : ℝ) + 1)) := by
    rw [hsqrtΔ]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsig_bd (by norm_num : (0 : ℝ) ≤ 4))
      (by positivity : 0 ≤ Real.sqrt D₀ * κ ^ ((5 : ℝ) / 2))) (Real.sqrt_nonneg _)).trans_eq
      (by dsimp only [Cσ, σtot]; ring)
  rw [ht1, mul_add C]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (show 2 * D₀ / cu ≤ C from le_max_left _ _) (by positivity))
    (ht2.trans (mul_le_mul_of_nonneg_right (show 4 * Cσ * Real.sqrt D₀ ≤ C from le_max_right _ _)
      (by positivity)))

/-- **Corollary 4** (`CO-4`, `EQ-COR-4`, uniform `κ` rate): in the deterministic setting
(`σgθ = σgθθ = σgxθ = σfθ = σfx = 0`), there exist constant step sizes independent of the horizon
`K` giving `O(κ^8 / ((1 - ρ)^2 (K + 1)))` for every `K : ℕ`, with a constant `C > 0` independent
of `K, m, ρ, κ`. -/
theorem co_4_kappa_rate {C₀ B₀ : ℝ} (hC₀ : 0 < C₀) (hB₀ : 0 ≤ B₀) :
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
        {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ κ phiMin : ℝ}
        (_hm : 0 < m) (_hNet : AssNetwork m W ρ)
        (_hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
        (_hStoch : AssStochastic f g oracles μ sampleVar 0 0 0 0 0)
        (_hκ : 1 ≤ κ)
        (_hLfx : Lfx ≤ C₀) (_hLfθ : Lfθ ≤ C₀) (_hCfθ : Cfθ ≤ C₀)
        (_hLgθ : Lgθ ≤ C₀) (_hLgxθ : Lgxθ ≤ C₀) (_hLgθθ : Lgθθ ≤ C₀) (_hCgxθ : Cgxθ ≤ C₀)
        (_hμg : C₀ / κ ≤ μg)
        (_hlow : ∀ x, phiMin ≤ globalObjective f g x)
        (init : LoPAState m n p) (_hyz : nodeAvg init.y = nodeAvg init.z)
        (_hxinit : ∀ i j : Fin m, init.x i = init.x j)
        (_hΦ0 : globalObjective f g (nodeAvg init.x) - phiMin ≤ B₀)
        (_hv0 : (1 / (m : ℝ)) *
          ∑ i : Fin m, ‖init.v i - vStar (f := f) hIn i (nodeAvg init.x)‖ ^ 2 ≤ B₀)
        (_hθ0 : (1 / (m : ℝ)) *
          ∑ i : Fin m, ‖init.θ i - thetaStar g i (nodeAvg init.x)‖ ^ 2 ≤ B₀)
        (_hzbar0 : ‖globalHypergrad (f := f) hIn (nodeAvg init.x) - nodeAvg init.z‖ ^ 2 ≤ B₀)
        (_hz0 : (1 / (m : ℝ)) *
          ∑ i : Fin m, ‖localHypergrad (f := f) hIn i (nodeAvg init.x) - init.z i‖ ^ 2 ≤ B₀)
        (_hy0 : (1 / (m : ℝ)) * ∑ i : Fin m, ‖init.y i - nodeAvg init.y‖ ^ 2 ≤ B₀),
        ∃ α β lam γ τ : ℝ, 0 < α ∧ 0 < β ∧ 0 < lam ∧ 0 < γ ∧ 0 < τ ∧ τ < 1 ∧
          ∀ K : ℕ,
            (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
              ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg
                (lopaSeq W oracles true α β lam γ τ sampleVar init k ω).x)‖ ^ 2 ∂μ ≤
            C * (κ ^ 8 / ((1 - ρ) ^ 2 * ((K : ℝ) + 1))) := by
  let cu : ℝ := min 1 (min (1 / (360 * C₀))
    (min (1 / (13000 * (C₀ + 1) ^ 2)) (C₀ / (3072 * ((0 : ℝ) ^ 2 + 1)))))
  let D₀ : ℝ := (B₀ + 1) * (2 + 13 * C₀ + 1 / (4 * C₀) + 80 * 12870 * C₀ ^ 2)
  have hcu_pos : 0 < cu :=
    lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hD₀_pos : 0 < D₀ := by dsimp only [D₀]; positivity
  refine ⟨2 * D₀ / cu, by positivity, ?_⟩
  intro m n p f g W Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ _ _ _ _ _ oracles Ω _ μ _ sampleVar
    ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ κ phiMin
    hm hNet hOut hIn hStoch hκ hLfx hLfθ hCfθ hLgθ hLgxθ hLgθθ hCgxθ hμg
    hlow init hyz hxinit hΦ0 hv0 hθ0 hzbar0 hz0 hy0
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos hκ; have h1ρ : 0 < 1 - ρ := sub_pos.2 hNet.2.2.2.1.2
  have hOut' : AssOutlevel f g C₀ C₀ C₀ := assOutlevel_mono hOut hLfx hLfθ hCfθ
  have hIn' : AssInnerlevel g (C₀ / κ) C₀ C₀ C₀ C₀ :=
    assInnerlevel_mono hIn (by positivity) hμg hLgθ hLgxθ hLgθθ hCgxθ
  rcases gt_kappa_scale_setup (S₀ := 0) hC₀ le_rfl hκ hNet.2.2.2.1.1 hNet.2.2.2.1.2
    le_rfl le_rfl le_rfl le_rfl with
    ⟨⟨hτ0, hτ1⟩, ⟨hcLam_lo, _⟩, ⟨hcBeta_lo, _⟩, ⟨hcGam_lo, _⟩, hφ, hA, hω,
      ⟨_, hcu_le1⟩, ⟨hu'_pos, hu'_valid⟩⟩
  set τ := 1 / (2 * κ ^ 4); set u' := cu * (1 - ρ) ^ 2 / κ ^ 3
  set cLam := 48 * C₀ * LvStar C₀ C₀ C₀ C₀ (C₀ / κ) / (C₀ / κ) * τ
  set cBeta := 6 * Real.sqrt (Lfgx C₀ C₀ (C₀ / κ) C₀ +
      32 * C₀ ^ 2 * Lfgθ C₀ C₀ (C₀ / κ) C₀ / (C₀ / κ) ^ 2) *
    LThetaStar C₀ (C₀ / κ) / omegaTheta (C₀ / κ) C₀ * τ
  set cGam := 4 * LPhi C₀ C₀ C₀ C₀ C₀ C₀ (C₀ / κ) * τ
  have hΔ_le := gtVhat0_kappa_bound (f := f) hm hC₀ hB₀ hκ hNet.2.2.2.1.1 hNet.2.2.2.1.2 hIn'
    hcLam_lo hcBeta_lo hcGam_lo hφ hA hω
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hcu_le1) (by positivity))
    hu'_pos.le init hxinit hΦ0
    (by simpa only [vStar_congr_proof hIn hIn'] using hv0) hθ0
    (by simpa only [globalHypergrad_congr_proof hIn hIn'] using hzbar0)
    (by simpa only [localHypergrad_congr_proof hIn hIn'] using hz0) hy0
  refine ⟨u', cBeta * u', cLam * u', cGam * u', τ, hu'_pos,
    mul_pos (by linarith) hu'_pos, mul_pos (by linarith) hu'_pos,
    mul_pos (lt_of_lt_of_le (by positivity) hcGam_lo) hu'_pos, hτ0, hτ1, fun K ↦ ?_⟩
  rw [Finset.sum_congr rfl fun _ _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦
    by rw [globalHypergrad_congr_proof hIn hIn'])]
  refine (co_4_explicit (W := W) hm hNet hOut' hIn' hStoch hlow init hyz
    hτ0 hu'_pos (hu'_valid u' hu'_pos le_rfl) hΔ_le K).trans_eq ?_
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  dsimp only [u', D₀]; field_simp [hcu_pos.ne', h1ρ.ne', hκ0.ne', hK1.ne']

end Corollaries

end Papers.arxiv_2312_14690
