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

public import Papers.arxiv_2312_14690.ConsensusLyapunov
public import Papers.arxiv_2312_14690.InnerTracking

/-!
# Non-Asymptotic Convergence of `LoPA-LG` (Theorem 1)

This module establishes the non-asymptotic convergence analysis for Algorithm 1 with the
local-gradient scheme (`LoPA-LG`, `useGT = false`), under the standard Lean axioms:

* `lgD0`–`lgD6`, `lgLyapunov`, `varthetaLG`, `sigmaLGSq`, `ValidLGStepsizes`: Lyapunov weights,
  specialized Lyapunov functional, heterogeneity/variance constants, and admissible step sizes.
* `exists_validLGStepsizes`: existence of proportional admissible step sizes `(β, λ, γ) =
  (cBeta α, cLam α, cGamma α)` for `0 < α ≤ u`.
* `lopaLG_lyapunov_one_step`: one-step descent of the unified Lyapunov functional `V^k`.
* `th_1_of_stepsizes`, `th_1`: finite-iteration average squared hypergradient bound (`Theorem 1`).

Corollaries 1 and 3 (`co_1_explicit`, `co_1_kappa_rate`, `co_3_explicit`, `co_3_kappa_rate`) are
established in `Papers.arxiv_2312_14690.CorollariesLG`.
-/

public section

open Filter InnerProductSpace Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_14690

universe u

/-! ### Lyapunov weights, variance constant, and admissible step sizes for `LoPA-LG` -/

section LGDefinitions

/-- Outer objective Lyapunov weight `d₀ = 1` for `LoPA-LG`. -/
def lgD0 : ℝ := 1

/-- Definitional expansion of `lgD0`. -/
theorem lgD0_def : lgD0 = 1 := by rfl

/-- Hessian-inverse-vector tracking Lyapunov weight `d₁` for `LoPA-LG`. -/
def lgD1 (μg Cgxθ α lam τ : ℝ) : ℝ :=
  8 * Cgxθ ^ 2 * τ * α / (μg * lam)

/-- Definitional expansion of `lgD1`. -/
theorem lgD1_def (μg Cgxθ α lam τ : ℝ) :
    lgD1 μg Cgxθ α lam τ = 8 * Cgxθ ^ 2 * τ * α / (μg * lam) := by rfl

/-- Inner-level optimality tracking Lyapunov weight `d₂` for `LoPA-LG`. -/
def lgD2 (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ : ℝ) : ℝ :=
  (Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) *
    τ * α / (omegaTheta μg Lgθ * β)

/-- Definitional expansion of `lgD2`. -/
theorem lgD2_def (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ : ℝ) :
    lgD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ =
      (Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) *
        τ * α / (omegaTheta μg Lgθ * β) := by rfl

/-- Averaged momentum variance Lyapunov weight `d₃` for `LoPA-LG`. -/
def lgD3 (α γ τ : ℝ) : ℝ :=
  τ * α / (2 * γ)

/-- Definitional expansion of `lgD3`. -/
theorem lgD3_def (α γ τ : ℝ) : lgD3 α γ τ = τ * α / (2 * γ) := by rfl

/-- Per-node momentum variance Lyapunov weight `d₄` for `LoPA-LG`. -/
def lgD4 (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ : ℝ) : ℝ :=
  24 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * τ * α ^ 3 / ((1 - ρ) ^ 2 * γ)

/-- Definitional expansion of `lgD4`. -/
theorem lgD4_def (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ : ℝ) :
    lgD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ =
      24 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * τ * α ^ 3 /
        ((1 - ρ) ^ 2 * γ) := by rfl

/-- Consensus error Lyapunov weight `d₅` for `LoPA-LG`. -/
def lgD5 (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α : ℝ) : ℝ :=
  4 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * α / (1 - ρ)

/-- Definitional expansion of `lgD5`. -/
theorem lgD5_def (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α : ℝ) :
    lgD5 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α =
      4 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * α / (1 - ρ) := by rfl

/-- Gradient tracking Lyapunov weight `d₆ = 0` for `LoPA-LG`. -/
def lgD6 : ℝ := 0

/-- Definitional expansion of `lgD6`. -/
theorem lgD6_def : lgD6 = 0 := by rfl

/-- Unified Lyapunov functional `V^k` specialized to the `LoPA-LG` weights `d₀, ..., d₆`. -/
def lgLyapunov {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (ρ α β lam γ τ : ℝ) (st : LoPAState m n p) : ℝ :=
  lopaLyapunov (f := f) hIn lgD0 (lgD1 μg Cgxθ α lam τ)
    (lgD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ) (lgD3 α γ τ)
    (lgD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ)
    (lgD5 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α) lgD6 st

/-- Definitional expansion of `lgLyapunov`. -/
theorem lgLyapunov_def {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (ρ α β lam γ τ : ℝ) (st : LoPAState m n p) :
    lgLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ st =
      lopaLyapunov (f := f) hIn lgD0 (lgD1 μg Cgxθ α lam τ)
        (lgD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ) (lgD3 α γ τ)
        (lgD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ)
        (lgD5 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α) lgD6 st := by rfl

/-- Heterogeneity multiplier `ϑ` for `LoPA-LG`. -/
def varthetaLG (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ : ℝ) : ℝ :=
  24 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ / (1 - ρ) ^ 2

/-- Definitional expansion of `varthetaLG`. -/
theorem varthetaLG_def (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ : ℝ) :
    varthetaLG μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ =
      24 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ / (1 - ρ) ^ 2 := by rfl

/-- Effective stochastic variance constant `σ_LG^2` for `LoPA-LG`. -/
def sigmaLGSq (m : ℕ)
    (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθ σgθθ σgxθ σfθ σfx α β lam γ τ : ℝ) : ℝ :=
  ((1 / (m : ℝ)) * (lgD3 α γ τ / τ) +
      lgD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ / τ) *
    (σfx ^ 2 + 2 * (boundM Cfθ μg) ^ 2 * σgxθ ^ 2) * (γ ^ 2 / α ^ 2) +
  2 * (lgD1 μg Cgxθ α lam τ / τ) *
    (σfθ ^ 2 + 2 * (boundM Cfθ μg) ^ 2 * σgθθ ^ 2) * (lam ^ 2 / α ^ 2) +
  2 * (lgD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ / τ) * σgθ ^ 2 * (β ^ 2 / α ^ 2)

/-- Definitional expansion of `sigmaLGSq`. -/
theorem sigmaLGSq_def (m : ℕ)
    (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθ σgθθ σgxθ σfθ σfx α β lam γ τ : ℝ) :
    sigmaLGSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθ σgθθ σgxθ σfθ σfx α β lam γ τ =
      ((1 / (m : ℝ)) * (lgD3 α γ τ / τ) +
          lgD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ / τ) *
        (σfx ^ 2 + 2 * (boundM Cfθ μg) ^ 2 * σgxθ ^ 2) * (γ ^ 2 / α ^ 2) +
      2 * (lgD1 μg Cgxθ α lam τ / τ) *
        (σfθ ^ 2 + 2 * (boundM Cfθ μg) ^ 2 * σgθθ ^ 2) * (lam ^ 2 / α ^ 2) +
      2 * (lgD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ / τ) *
        σgθ ^ 2 * (β ^ 2 / α ^ 2) := by rfl

/-- Admissible step-size predicate for `LoPA-LG`. -/
def ValidLGStepsizes
    (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ : ℝ) : Prop :=
  let A := Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2
  let φ := lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ
  let L := LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg
  let Lvs := LvStar Lfθ Cfθ Lgθθ Cgxθ μg
  let Lθs := LThetaStar Cgxθ μg
  let ωθ := omegaTheta μg Lgθ
  (0 < τ ∧ τ < 1 ∧ 0 < α) ∧
  (τ * α * L ≤ 1 / 2) ∧
  (192 * φ * α ^ 2 ≤ (1 - ρ) ^ 2) ∧
  (48 * Cgxθ * Lvs / μg * τ * α ≤ lam ∧ lam ≤ 2 / (μg + Lgθ) ∧
    32 * lam * σgθθ ^ 2 ≤ μg) ∧
  (6 * Real.sqrt A * Lθs / ωθ * τ * α ≤ β ∧ β ≤ 2 / (μg + Lgθ) ∧
    β ≤ (μg + Lgθ) / (2 * μg * Lgθ)) ∧
  (4 * L * τ * α ≤ γ ∧ γ < 1 ∧ γ * σgxθ ^ 2 ≤ Cgxθ ^ 2)

/-- Definitional expansion of `ValidLGStepsizes`. -/
theorem validLGStepsizes_def
    (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ : ℝ) :
    ValidLGStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ =
      ((0 < τ ∧ τ < 1 ∧ 0 < α) ∧
      (τ * α * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg ≤ 1 / 2) ∧
      (192 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * α ^ 2 ≤ (1 - ρ) ^ 2) ∧
      (48 * Cgxθ * LvStar Lfθ Cfθ Lgθθ Cgxθ μg / μg * τ * α ≤ lam ∧
        lam ≤ 2 / (μg + Lgθ) ∧ 32 * lam * σgθθ ^ 2 ≤ μg) ∧
      (6 * Real.sqrt (Lfgx Lfx Cfθ μg Lgxθ +
          32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) *
          LThetaStar Cgxθ μg / omegaTheta μg Lgθ * τ * α ≤ β ∧
        β ≤ 2 / (μg + Lgθ) ∧ β ≤ (μg + Lgθ) / (2 * μg * Lgθ)) ∧
      (4 * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg * τ * α ≤ γ ∧
        γ < 1 ∧ γ * σgxθ ^ 2 ≤ Cgxθ ^ 2)) := by rfl

/-- Characterization of `ValidLGStepsizes`. -/
@[simp]
theorem validLGStepsizes_iff
    {μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ : ℝ} :
    ValidLGStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ ↔
      (0 < τ ∧ τ < 1 ∧ 0 < α) ∧
      (τ * α * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg ≤ 1 / 2) ∧
      (192 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * α ^ 2 ≤ (1 - ρ) ^ 2) ∧
      (48 * Cgxθ * LvStar Lfθ Cfθ Lgθθ Cgxθ μg / μg * τ * α ≤ lam ∧
        lam ≤ 2 / (μg + Lgθ) ∧ 32 * lam * σgθθ ^ 2 ≤ μg) ∧
      (6 * Real.sqrt (Lfgx Lfx Cfθ μg Lgxθ +
          32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) *
          LThetaStar Cgxθ μg / omegaTheta μg Lgθ * τ * α ≤ β ∧
        β ≤ 2 / (μg + Lgθ) ∧ β ≤ (μg + Lgθ) / (2 * μg * Lgθ)) ∧
      (4 * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg * τ * α ≤ γ ∧
        γ < 1 ∧ γ * σgxθ ^ 2 ≤ Cgxθ ^ 2) := by rfl

end LGDefinitions

/-! ### Positivity helpers and existence of admissible proportional step sizes -/

section PositivityAndStepsizes

private lemma consts_pos {μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ : ℝ}
    (hLfx : 0 < Lfx) (hLfθ : 0 < Lfθ) (hCfθ : 0 < Cfθ)
    (hμg : 0 < μg) (hLgθ : 0 < Lgθ) (hLgxθ : 0 < Lgxθ) (hLgθθ : 0 < Lgθθ) (hCgxθ : 0 < Cgxθ) :
    0 < boundM Cfθ μg ∧ 0 < LThetaStar Cgxθ μg ∧ 0 < Lv Lfθ Cfθ Lgθθ μg ∧
    0 < LvStar Lfθ Cfθ Lgθθ Cgxθ μg ∧ 0 < LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg ∧
    0 < Lfgx Lfx Cfθ μg Lgxθ ∧ 0 < Lfgθ Lfθ Cfθ μg Lgθθ ∧
    0 < omegaTheta μg Lgθ ∧
    0 < Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2 ∧
    0 < lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ := by
  have hM : 0 < boundM Cfθ μg := by rw [boundM_def]; positivity
  have hLθs : 0 < LThetaStar Cgxθ μg := by rw [lThetaStar_def]; positivity
  have hLv : 0 < Lv Lfθ Cfθ Lgθθ μg := by rw [lv_def]; positivity
  have hLvs : 0 < LvStar Lfθ Cfθ Lgθθ Cgxθ μg := by rw [lvStar_def]; positivity
  have hLf : 0 < Lf Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg := by rw [lf_def]; positivity
  have hL : 0 < LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg := by rw [lPhi_def]; positivity
  have hLfgx : 0 < Lfgx Lfx Cfθ μg Lgxθ := by rw [lfgx_def]; positivity
  have hLfgθ : 0 < Lfgθ Lfθ Cfθ μg Lgθθ := by rw [lfgθ_def]; positivity
  have hω : 0 < omegaTheta μg Lgθ := by rw [omegaTheta_def]; positivity
  have hA : 0 < Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2 := by
    positivity
  have hφ : 0 < lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ := by
    rw [lyapunovPhi_def]
    positivity
  exact ⟨hM, hLθs, hLv, hLvs, hL, hLfgx, hLfgθ, hω, hA, hφ⟩

/-- Positivity of the inner step sizes `lam`, `β`, `γ` implied by `ValidLGStepsizes`. -/
theorem validLGStepsizes_pos {μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ : ℝ}
    (hLfx : 0 < Lfx) (hLfθ : 0 < Lfθ) (hCfθ : 0 < Cfθ)
    (hμg : 0 < μg) (hLgθ : 0 < Lgθ) (hLgxθ : 0 < Lgxθ) (hLgθθ : 0 < Lgθθ) (hCgxθ : 0 < Cgxθ)
    (hval : ValidLGStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ) :
    0 < lam ∧ 0 < β ∧ 0 < γ := by
  rcases consts_pos hLfx hLfθ hCfθ hμg hLgθ hLgxθ hLgθθ hCgxθ with
    ⟨_, hLθs, _, hLvs, hL, _, _, hω, hA, _⟩
  rw [validLGStepsizes_def] at hval
  rcases hval with ⟨⟨hτ0, _, hα0⟩, _, _, ⟨hlam_lo, _, _⟩, ⟨hβ_lo, _, _⟩, ⟨hγ_lo, _, _⟩⟩
  have hsqrtA : 0 < Real.sqrt (Lfgx Lfx Cfθ μg Lgxθ +
      32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) := Real.sqrt_pos.2 hA
  exact ⟨lt_of_lt_of_le (by positivity) hlam_lo,
    lt_of_lt_of_le (by positivity) hβ_lo,
    lt_of_lt_of_le (by positivity) hγ_lo⟩

/-- For any damping parameter `0 < τ < 1` and proportional ratios `cLam, cBeta, cGamma` meeting the
lower-bound thresholds, there exists an upper bound `u > 0` such that every `0 < α ≤ u` with
`lam = cLam * α`, `β = cBeta * α`, and `γ = cGamma * α` satisfies `ValidLGStepsizes`. -/
theorem exists_validLGStepsizes
    {μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ τ cLam cBeta cGamma : ℝ}
    (hLfx : 0 < Lfx) (hLfθ : 0 < Lfθ) (hCfθ : 0 < Cfθ)
    (hμg : 0 < μg) (hLgθ : 0 < Lgθ) (hLgxθ : 0 < Lgxθ) (hLgθθ : 0 < Lgθθ) (hCgxθ : 0 < Cgxθ)
    (hρ1 : ρ < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hcLam : 48 * Cgxθ * LvStar Lfθ Cfθ Lgθθ Cgxθ μg / μg * τ ≤ cLam)
    (hcBeta : 6 * Real.sqrt (Lfgx Lfx Cfθ μg Lgxθ +
        32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) *
        LThetaStar Cgxθ μg / omegaTheta μg Lgθ * τ ≤ cBeta)
    (hcGamma : 4 * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg * τ ≤ cGamma) :
    ∃ u > 0, ∀ α, 0 < α → α ≤ u →
      ValidLGStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ
        α (cBeta * α) (cLam * α) (cGamma * α) τ := by
  rcases consts_pos hLfx hLfθ hCfθ hμg hLgθ hLgxθ hLgθθ hCgxθ with
    ⟨_, hLθs, _, hLvs, hL, _, _, hω, hA, hφ⟩
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  have hsqrtA : 0 < Real.sqrt (Lfgx Lfx Cfθ μg Lgxθ +
      32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) := Real.sqrt_pos.2 hA
  have hcLam_pos : 0 < cLam := lt_of_lt_of_le (by positivity) hcLam
  have hcBeta_pos : 0 < cBeta := lt_of_lt_of_le (by positivity) hcBeta
  have hcGamma_pos : 0 < cGamma := lt_of_lt_of_le (by positivity) hcGamma
  let u1 : ℝ := 1 / (2 * τ * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg)
  let u2 : ℝ := (1 - ρ) / (14 * Real.sqrt (lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ))
  let u3 : ℝ := 2 / (cLam * (μg + Lgθ))
  let u4 : ℝ := μg / (32 * cLam * (σgθθ ^ 2 + 1))
  let u5 : ℝ := 2 / (cBeta * (μg + Lgθ))
  let u6 : ℝ := (μg + Lgθ) / (2 * cBeta * μg * Lgθ)
  let u7 : ℝ := 1 / (2 * cGamma)
  let u8 : ℝ := Cgxθ ^ 2 / (cGamma * (σgxθ ^ 2 + 1))
  let u : ℝ := min (min (min u1 u2) (min u3 u4)) (min (min u5 u6) (min u7 u8))
  have hu_pos : 0 < u := by
    have hsqrtφ : 0 < Real.sqrt (lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ) :=
      Real.sqrt_pos.2 hφ
    refine lt_min (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_))
      <;> dsimp only [u1, u2, u3, u4, u5, u6, u7, u8] <;> positivity
  refine ⟨u, hu_pos, fun α hα0 hαu ↦ ?_⟩
  have hα1 : α ≤ u1 :=
    hαu.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hα2 : α ≤ u2 :=
    hαu.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hα3 : α ≤ u3 :=
    hαu.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα4 : α ≤ u4 :=
    hαu.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hα5 : α ≤ u5 :=
    hαu.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hα6 : α ≤ u6 :=
    hαu.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hα7 : α ≤ u7 :=
    hαu.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα8 : α ≤ u8 :=
    hαu.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [validLGStepsizes_def]
  refine ⟨⟨hτ0, hτ1, hα0⟩, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · have h1 := (le_div_iff₀ (by positivity : 0 < 2 * τ * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg)).1 hα1
    linarith only [h1]
  · have hsqφ : (Real.sqrt (lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ)) ^ 2 =
        lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ := Real.sq_sqrt hφ.le
    have hmul : α * (14 * Real.sqrt (lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ)) ≤ 1 - ρ :=
      (le_div_iff₀ (by positivity)).1 hα2
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, mul_pow, hsqφ] at hsq
    have h192 : 192 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * α ^ 2 ≤
        α ^ 2 * (14 ^ 2 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ) := by
      have hnn : 0 ≤ lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * α ^ 2 := by positivity
      linarith only [hnn]
    exact h192.trans hsq
  · exact mul_le_mul_of_nonneg_right hcLam hα0.le
  · have h3 := (le_div_iff₀ (by positivity : 0 < cLam * (μg + Lgθ))).1 hα3
    rw [le_div_iff₀ (by positivity : 0 < μg + Lgθ)]
    linarith only [h3]
  · have h4 := (le_div_iff₀ (by positivity : 0 < 32 * cLam * (σgθθ ^ 2 + 1))).1 hα4
    have hnn : 0 ≤ 32 * cLam * α := by positivity
    linarith only [h4, hnn]
  · exact mul_le_mul_of_nonneg_right hcBeta hα0.le
  · have h5 := (le_div_iff₀ (by positivity : 0 < cBeta * (μg + Lgθ))).1 hα5
    rw [le_div_iff₀ (by positivity : 0 < μg + Lgθ)]
    linarith only [h5]
  · have h6 := (le_div_iff₀ (by positivity : 0 < 2 * cBeta * μg * Lgθ)).1 hα6
    rw [le_div_iff₀ (by positivity : 0 < 2 * μg * Lgθ)]
    linarith only [h6]
  · exact mul_le_mul_of_nonneg_right hcGamma hα0.le
  · have h7 := (le_div_iff₀ (by positivity : 0 < 2 * cGamma)).1 hα7
    have hnn : 0 < cGamma * α := by positivity
    linarith only [h7, hnn]
  · have h8 := (le_div_iff₀ (by positivity : 0 < cGamma * (σgxθ ^ 2 + 1))).1 hα8
    have hnn : 0 ≤ cGamma * α := by positivity
    linarith only [h8, hnn]

end PositivityAndStepsizes

/-! ### One-step Lyapunov descent and Theorem 1 (`TH-1`) -/

section Theorem1

variable {m n p : ℕ}
  {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
  {W : Matrix (Fin m) (Fin m) ℝ}
  {Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ : Type u}
  [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂] [MeasurableSpace Ξ₃]
  [MeasurableSpace Sig₁] [MeasurableSpace Sig₂]
  {oracles : LoPAOracles m n p Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂}
  {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {sampleVar : ∀ idx : ℕ × Fin m × StochSlot, Ω → SampleSpace Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ idx.2.2}
  {σgθ σgθθ σgxθ σfθ σfx : ℝ}

private lemma lg_lyapunov_scalar_step {m : ℕ} (hm : 0 < m)
    {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ σgθ σgθθ σgxθ σfθ σfx bfSq bgSq α β lam γ τ : ℝ}
    (hLfx : 0 < Lfx) (hLfθ : 0 < Lfθ) (hCfθ : 0 < Cfθ)
    (hμg : 0 < μg) (hLgθ : 0 < Lgθ) (hLgxθ : 0 < Lgxθ) (hLgθθ : 0 < Lgθθ) (hCgxθ : 0 < Cgxθ)
    (hρ1 : ρ < 1)
    (hval : ValidLGStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ)
    {EΦ EΦ' G Y Sv Sv' Sθ Sθ' Ezb Ezb' Sz Sz' Sx Sx' : ℝ}
    (hG_nn : 0 ≤ G) (hY_nn : 0 ≤ Y) (hSv_nn : 0 ≤ Sv) (hSθ_nn : 0 ≤ Sθ) (hSx_nn : 0 ≤ Sx)
    (hdesc : EΦ' ≤ EΦ - (τ * α / 2) * G -
      (τ * α / 2) * (1 - τ * α * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) * Y + (τ * α / 2) * Ezb)
    (hv : Sv' ≤ (1 - μg * lam) * Sv +
      (4 * Lfgθ Lfθ Cfθ μg Lgθθ * lam / μg) * Sx +
      (4 * Lfgθ Lfθ Cfθ μg Lgθθ * lam / μg) * Sθ +
      (m : ℝ) * (6 * (LvStar Lfθ Cfθ Lgθθ Cgxθ μg) ^ 2 / (μg * lam)) * τ ^ 2 * α ^ 2 * Y +
      2 * (m : ℝ) * lam ^ 2 *
        (σfθ ^ 2 + (2 * (boundM Cfθ μg) ^ 2 + (2 / (m : ℝ)) * Sv) * σgθθ ^ 2))
    (hθ : Sθ' ≤ (1 - (μg * Lgθ / (μg + Lgθ)) * β) * Sθ +
      (4 * Lgθ ^ 2 * β / omegaTheta μg Lgθ) * Sx +
      (m : ℝ) * (2 * (LThetaStar Cgxθ μg) ^ 2 / (omegaTheta μg Lgθ * β)) * τ ^ 2 * α ^ 2 * Y +
      2 * (m : ℝ) * β ^ 2 * σgθ ^ 2)
    (hzb_comb : Ezb' ≤ (1 - γ) * Ezb +
      2 * γ * ((Lfgx Lfx Cfθ μg Lgxθ / (m : ℝ)) * Sx +
        (Lfgx Lfx Cfθ μg Lgxθ / (m : ℝ)) * Sθ + (4 * Cgxθ ^ 2 / (m : ℝ)) * Sv) +
      (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 * Y +
      (γ ^ 2 / (m : ℝ)) * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
        (2 / (m : ℝ)) * Sv) * σgxθ ^ 2))
    (hz_comb : Sz' ≤ (1 - γ) * Sz +
      2 * γ * (Lfgx Lfx Cfθ μg Lgxθ * Sx + Lfgx Lfx Cfθ μg Lgxθ * Sθ + 4 * Cgxθ ^ 2 * Sv) +
      (m : ℝ) * (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 * Y +
      (m : ℝ) * γ ^ 2 * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
        (2 / (m : ℝ)) * Sv) * σgxθ ^ 2))
    (hcons_comb : Sx' ≤ (1 - τ * (1 - ρ) / 2) * Sx +
      (2 * τ * α ^ 2 / (1 - ρ)) *
        (3 * heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq +
          3 * (m : ℝ) * G + 3 * Sz)) :
    let d₁ := lgD1 μg Cgxθ α lam τ
    let d₂ := lgD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ
    let d₃ := lgD3 α γ τ
    let d₄ := lgD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ
    let d₅ := lgD5 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α
    EΦ' + d₁ / (m : ℝ) * Sv' + d₂ / (m : ℝ) * Sθ' + d₃ * Ezb' + d₄ / (m : ℝ) * Sz' +
        d₅ / (m : ℝ) * Sx' ≤
      (EΦ + d₁ / (m : ℝ) * Sv + d₂ / (m : ℝ) * Sθ + d₃ * Ezb + d₄ / (m : ℝ) * Sz +
        d₅ / (m : ℝ) * Sx) -
      (τ * α / 4) * G +
      τ * α ^ 2 * sigmaLGSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ
        σgθ σgθθ σgxθ σfθ σfx α β lam γ τ +
      (varthetaLG μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ / (m : ℝ)) * τ * α ^ 3 *
        heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq := by
  intro d₁ d₂ d₃ d₄ d₅
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  rcases consts_pos hLfx hLfθ hCfθ hμg hLgθ hLgxθ hLgθθ hCgxθ with
    ⟨hM, hLθs, _, hLvs, hL, hLfgx, hLfgθ, hω, hA, hφ⟩
  rcases validLGStepsizes_pos hLfx hLfθ hCfθ hμg hLgθ hLgxθ hLgθθ hCgxθ hval with
    ⟨hlam0, hβ0, hγ0⟩
  rw [validLGStepsizes_def] at hval
  rcases hval with ⟨⟨hτ0, _, hα0⟩, hLα, hφα, ⟨hlam_lo, _, hlam_v⟩,
    ⟨hβ_lo, _, _⟩, ⟨hγ_lo, _, hγ_v⟩⟩
  set A : ℝ := Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2
  set φ : ℝ := lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ
  set L : ℝ := LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg
  set Lvs : ℝ := LvStar Lfθ Cfθ Lgθθ Cgxθ μg
  set Lθs : ℝ := LThetaStar Cgxθ μg
  set ωθ : ℝ := omegaTheta μg Lgθ
  set b2 : ℝ := heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq
  have hd1_pos : 0 < d₁ := by dsimp only [d₁]; rw [lgD1_def]; positivity
  have hd2_pos : 0 < d₂ := by dsimp only [d₂]; rw [lgD2_def]; positivity
  have hd3_pos : 0 < d₃ := by dsimp only [d₃]; rw [lgD3_def]; positivity
  have hd4_pos : 0 < d₄ := by dsimp only [d₄]; rw [lgD4_def]; positivity
  have hd5_pos : 0 < d₅ := by dsimp only [d₅]; rw [lgD5_def]; positivity
  have hv_w := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ d₁ / (m : ℝ))
  have hθ_w := mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ d₂ / (m : ℝ))
  have hzb_w := mul_le_mul_of_nonneg_left hzb_comb hd3_pos.le
  have hz_w := mul_le_mul_of_nonneg_left hz_comb (by positivity : 0 ≤ d₄ / (m : ℝ))
  have hx_w := mul_le_mul_of_nonneg_left hcons_comb (by positivity : 0 ≤ d₅ / (m : ℝ))
  have h2ω : μg * Lgθ / (μg + Lgθ) = 2 * ωθ := by
    dsimp only [ωθ]; rw [omegaTheta_def]; field_simp [(add_pos hμg hLgθ).ne']
  have hτα_pos : 0 < τ * α := mul_pos hτ0 hα0
  have hd4γ_le : d₄ * γ ≤ τ * α / 8 := by
    dsimp only [d₄]; rw [lgD4_def]
    have heq : 24 * φ * τ * α ^ 3 / ((1 - ρ) ^ 2 * γ) * γ =
        (24 * φ * α ^ 2 / (1 - ρ) ^ 2) * (τ * α) := by
      field_simp [h1ρ.ne', hγ0.ne']
    rw [heq]
    have hfrac : 24 * φ * α ^ 2 / (1 - ρ) ^ 2 ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]; linarith only [hφα]
    exact (mul_le_mul_of_nonneg_right hfrac hτα_pos.le).trans_eq (by ring)
  have hd13_A : (d₁ / (m : ℝ)) * (4 * Lfgθ Lfθ Cfθ μg Lgθθ * lam / μg) +
      d₃ * (2 * γ * (Lfgx Lfx Cfθ μg Lgxθ / (m : ℝ))) = A * τ * α / (m : ℝ) := by
    dsimp only [d₁, d₃, A]; rw [lgD1_def, lgD3_def]
    field_simp [hm_pos.ne', hμg.ne', hlam0.ne', hγ0.ne']; ring
  have hd4_A : (d₄ / (m : ℝ)) * (2 * γ * Lfgx Lfx Cfθ μg Lgxθ) ≤ A * τ * α / (m : ℝ) := by
    have hLfgx_le : Lfgx Lfx Cfθ μg Lgxθ ≤ A := by
      dsimp only [A]
      linarith only [show 0 ≤ 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2 by positivity]
    have hid : (d₄ / (m : ℝ)) * (2 * γ * Lfgx Lfx Cfθ μg Lgxθ) =
        (d₄ * γ) * (2 * Lfgx Lfx Cfθ μg Lgxθ / (m : ℝ)) := by ring
    rw [hid]
    calc (d₄ * γ) * (2 * Lfgx Lfx Cfθ μg Lgxθ / (m : ℝ))
        ≤ (τ * α / 8) * (2 * Lfgx Lfx Cfθ μg Lgxθ / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hd4γ_le (by positivity)
      _ ≤ (τ * α / 8) * (2 * A / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith only [hLfgx_le]) hm_pos.le) (by positivity)
      _ = (1 / 4) * (A * τ * α / (m : ℝ)) := by ring
      _ ≤ A * τ * α / (m : ℝ) := by
          have hnn : 0 ≤ A * τ * α / (m : ℝ) := by positivity
          linarith only [hnn]
  have hcG : -(τ * α / 2) + (d₅ / (m : ℝ)) * (2 * τ * α ^ 2 / (1 - ρ)) * (3 * (m : ℝ)) ≤
      -(τ * α / 4) := by
    have heq : (d₅ / (m : ℝ)) * (2 * τ * α ^ 2 / (1 - ρ)) * (3 * (m : ℝ)) = d₄ * γ := by
      dsimp only [d₄, d₅]; rw [lgD4_def, lgD5_def]
      field_simp [hm_pos.ne', h1ρ.ne', hγ0.ne']; ring
    linarith only [heq, hd4γ_le, hτα_pos]
  have hcEzb : τ * α / 2 - d₃ * γ = 0 := by
    dsimp only [d₃]; rw [lgD3_def]; field_simp [hγ0.ne']; ring
  have hcSz : -(d₄ / (m : ℝ)) * γ + (d₅ / (m : ℝ)) * (2 * τ * α ^ 2 / (1 - ρ)) * 3 = 0 := by
    dsimp only [d₄, d₅]; rw [lgD4_def, lgD5_def]
    field_simp [hm_pos.ne', h1ρ.ne', hγ0.ne']; ring
  have hcSv :
      -(d₁ / (m : ℝ)) * (μg * lam) +
      (d₁ / (m : ℝ)) * (2 * (m : ℝ) * lam ^ 2 * (2 / (m : ℝ) * σgθθ ^ 2)) +
      d₃ * (2 * γ * (4 * Cgxθ ^ 2 / (m : ℝ))) +
      d₃ * (γ ^ 2 / (m : ℝ) * (2 / (m : ℝ) * σgxθ ^ 2)) +
      (d₄ / (m : ℝ)) * (2 * γ * (4 * Cgxθ ^ 2)) +
      (d₄ / (m : ℝ)) * ((m : ℝ) * γ ^ 2 * (2 / (m : ℝ) * σgxθ ^ 2)) ≤ 0 := by
    have hbase_nn : 0 ≤ Cgxθ ^ 2 * τ * α / (m : ℝ) := by positivity
    have ht1 : -(d₁ / (m : ℝ)) * (μg * lam) = -(8 * (Cgxθ ^ 2 * τ * α / (m : ℝ))) := by
      dsimp only [d₁]; rw [lgD1_def]; field_simp [hm_pos.ne', hμg.ne', hlam0.ne']
    have ht2 : (d₁ / (m : ℝ)) * (2 * (m : ℝ) * lam ^ 2 * (2 / (m : ℝ) * σgθθ ^ 2)) ≤
        Cgxθ ^ 2 * τ * α / (m : ℝ) := by
      have hid : (d₁ / (m : ℝ)) * (2 * (m : ℝ) * lam ^ 2 * (2 / (m : ℝ) * σgθθ ^ 2)) =
          (32 * lam * σgθθ ^ 2 / μg) * (Cgxθ ^ 2 * τ * α / (m : ℝ)) := by
        dsimp only [d₁]; rw [lgD1_def]; field_simp [hm_pos.ne', hμg.ne', hlam0.ne']; ring
      rw [hid]
      exact (mul_le_mul_of_nonneg_right ((div_le_one hμg).2 hlam_v) hbase_nn).trans_eq (one_mul _)
    have ht3 : d₃ * (2 * γ * (4 * Cgxθ ^ 2 / (m : ℝ))) = 4 * (Cgxθ ^ 2 * τ * α / (m : ℝ)) := by
      dsimp only [d₃]; rw [lgD3_def]; field_simp [hm_pos.ne', hγ0.ne']
    have ht4 : d₃ * (γ ^ 2 / (m : ℝ) * (2 / (m : ℝ) * σgxθ ^ 2)) ≤
        Cgxθ ^ 2 * τ * α / (m : ℝ) := by
      have hid : d₃ * (γ ^ 2 / (m : ℝ) * (2 / (m : ℝ) * σgxθ ^ 2)) =
          (γ * σgxθ ^ 2) * (τ * α / ((m : ℝ) * (m : ℝ))) := by
        dsimp only [d₃]; rw [lgD3_def]; field_simp [hm_pos.ne', hγ0.ne']
      rw [hid]
      have hinv : τ * α / ((m : ℝ) * (m : ℝ)) ≤ τ * α / (m : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hm_pos]
        calc τ * α * (m : ℝ) = (τ * α * (m : ℝ)) * 1 := by ring
          _ ≤ (τ * α * (m : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_left hm1 (by positivity)
          _ = τ * α * ((m : ℝ) * (m : ℝ)) := by ring
      calc (γ * σgxθ ^ 2) * (τ * α / ((m : ℝ) * (m : ℝ)))
          ≤ Cgxθ ^ 2 * (τ * α / ((m : ℝ) * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hγ_v (by positivity)
        _ ≤ Cgxθ ^ 2 * (τ * α / (m : ℝ)) := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
        _ = Cgxθ ^ 2 * τ * α / (m : ℝ) := by ring
    have ht5 : (d₄ / (m : ℝ)) * (2 * γ * (4 * Cgxθ ^ 2)) ≤ Cgxθ ^ 2 * τ * α / (m : ℝ) := by
      have hid : (d₄ / (m : ℝ)) * (2 * γ * (4 * Cgxθ ^ 2)) =
          (d₄ * γ) * (8 * Cgxθ ^ 2 / (m : ℝ)) := by ring
      rw [hid]
      exact (mul_le_mul_of_nonneg_right hd4γ_le (by positivity)).trans_eq (by ring)
    have ht6 : (d₄ / (m : ℝ)) * ((m : ℝ) * γ ^ 2 * (2 / (m : ℝ) * σgxθ ^ 2)) ≤
        Cgxθ ^ 2 * τ * α / (m : ℝ) := by
      have hid : (d₄ / (m : ℝ)) * ((m : ℝ) * γ ^ 2 * (2 / (m : ℝ) * σgxθ ^ 2)) =
          (d₄ * γ) * (2 * (γ * σgxθ ^ 2) / (m : ℝ)) := by
        field_simp [hm_pos.ne']
      rw [hid]
      have h1 : 2 * (γ * σgxθ ^ 2) / (m : ℝ) ≤ 2 * Cgxθ ^ 2 / (m : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hγ_v]) hm_pos.le
      calc (d₄ * γ) * (2 * (γ * σgxθ ^ 2) / (m : ℝ))
          ≤ (d₄ * γ) * (2 * Cgxθ ^ 2 / (m : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (τ * α / 8) * (2 * Cgxθ ^ 2 / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hd4γ_le (by positivity)
        _ = (1 / 4) * (Cgxθ ^ 2 * τ * α / (m : ℝ)) := by ring
        _ ≤ Cgxθ ^ 2 * τ * α / (m : ℝ) := by linarith only [hbase_nn]
    linarith only [ht1, ht2, ht3, ht4, ht5, ht6]
  have hcSθ :
      -(d₂ / (m : ℝ)) * ((μg * Lgθ / (μg + Lgθ)) * β) +
      (d₁ / (m : ℝ)) * (4 * Lfgθ Lfθ Cfθ μg Lgθθ * lam / μg) +
      d₃ * (2 * γ * (Lfgx Lfx Cfθ μg Lgxθ / (m : ℝ))) +
      (d₄ / (m : ℝ)) * (2 * γ * Lfgx Lfx Cfθ μg Lgxθ) ≤ 0 := by
    have ht0 : -(d₂ / (m : ℝ)) * ((μg * Lgθ / (μg + Lgθ)) * β) =
        -(2 * (A * τ * α / (m : ℝ))) := by
      have hω' : omegaTheta μg Lgθ ≠ 0 := hω.ne'
      rw [h2ω]; dsimp only [d₂]; rw [lgD2_def]; dsimp only [A, ωθ]
      field_simp [hm_pos.ne', hω', hβ0.ne']
    linarith only [ht0, hd13_A, hd4_A]
  have hcSx :
      -(d₅ / (m : ℝ)) * (τ * (1 - ρ) / 2) +
      (d₁ / (m : ℝ)) * (4 * Lfgθ Lfθ Cfθ μg Lgθθ * lam / μg) +
      (d₂ / (m : ℝ)) * (4 * Lgθ ^ 2 * β / ωθ) +
      d₃ * (2 * γ * (Lfgx Lfx Cfθ μg Lgxθ / (m : ℝ))) +
      (d₄ / (m : ℝ)) * (2 * γ * Lfgx Lfx Cfθ μg Lgxθ) ≤ 0 := by
    have ht0 : -(d₅ / (m : ℝ)) * (τ * (1 - ρ) / 2) =
        -(2 * (A * τ * α / (m : ℝ)) + 2 * (A * (4 * Lgθ ^ 2 / ωθ ^ 2) * τ * α / (m : ℝ))) := by
      dsimp only [d₅]; rw [lgD5_def, lyapunovPhi_def]; dsimp only [A, ωθ]
      field_simp [hm_pos.ne', h1ρ.ne']; ring
    have ht2 : (d₂ / (m : ℝ)) * (4 * Lgθ ^ 2 * β / ωθ) =
        A * (4 * Lgθ ^ 2 / ωθ ^ 2) * τ * α / (m : ℝ) := by
      have hω' : omegaTheta μg Lgθ ≠ 0 := hω.ne'
      dsimp only [d₂]; rw [lgD2_def]; dsimp only [A, ωθ]
      field_simp [hm_pos.ne', hω', hβ0.ne']
    have hnn2 : 0 ≤ A * (4 * Lgθ ^ 2 / ωθ ^ 2) * τ * α / (m : ℝ) := by positivity
    linarith only [ht0, hd13_A, ht2, hd4_A, hnn2]
  have hcY :
      -(τ * α / 2) * (1 - τ * α * L) +
      (d₁ / (m : ℝ)) * ((m : ℝ) * (6 * Lvs ^ 2 / (μg * lam)) * τ ^ 2 * α ^ 2) +
      (d₂ / (m : ℝ)) * ((m : ℝ) * (2 * Lθs ^ 2 / (ωθ * β)) * τ ^ 2 * α ^ 2) +
      d₃ * ((2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2) +
      (d₄ / (m : ℝ)) * ((m : ℝ) * (2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2) ≤ 0 := by
    have h0 : -(τ * α / 2) * (1 - τ * α * L) ≤ -(τ * α / 4) := by nlinarith only [hτα_pos, hLα]
    have h1 : (d₁ / (m : ℝ)) * ((m : ℝ) * (6 * Lvs ^ 2 / (μg * lam)) * τ ^ 2 * α ^ 2) ≤
        τ * α / 48 := by
      have hid : (d₁ / (m : ℝ)) * ((m : ℝ) * (6 * Lvs ^ 2 / (μg * lam)) * τ ^ 2 * α ^ 2) =
          (48 * (Cgxθ * Lvs / μg * τ * α) ^ 2 / lam ^ 2) * (τ * α) := by
        dsimp only [d₁]; rw [lgD1_def]; field_simp [hm_pos.ne', hμg.ne', hlam0.ne']; ring
      rw [hid]
      have hsq := pow_le_pow_left₀ (by positivity) hlam_lo 2
      have hsq_id : (48 * Cgxθ * Lvs / μg * τ * α) ^ 2 =
          2304 * (Cgxθ * Lvs / μg * τ * α) ^ 2 := by ring
      have hfr : 48 * (Cgxθ * Lvs / μg * τ * α) ^ 2 / lam ^ 2 ≤ 1 / 48 := by
        rw [div_le_iff₀ (by positivity)]; linarith only [hsq, hsq_id]
      exact (mul_le_mul_of_nonneg_right hfr hτα_pos.le).trans_eq (by ring)
    have h2 : (d₂ / (m : ℝ)) * ((m : ℝ) * (2 * Lθs ^ 2 / (ωθ * β)) * τ ^ 2 * α ^ 2) ≤
        τ * α / 18 := by
      have hid : (d₂ / (m : ℝ)) * ((m : ℝ) * (2 * Lθs ^ 2 / (ωθ * β)) * τ ^ 2 * α ^ 2) =
          (2 * A * (Lθs / ωθ * τ * α) ^ 2 / β ^ 2) * (τ * α) := by
        have hω' : omegaTheta μg Lgθ ≠ 0 := hω.ne'
        dsimp only [d₂]; rw [lgD2_def]; dsimp only [A, ωθ]
        field_simp [hm_pos.ne', hω', hβ0.ne']
      rw [hid]
      have hsq := pow_le_pow_left₀ (by positivity) hβ_lo 2
      have hsq_id : (6 * Real.sqrt A * Lθs / ωθ * τ * α) ^ 2 =
          36 * A * (Lθs / ωθ * τ * α) ^ 2 := by
        rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hA.le]; ring
      have hfr : 2 * A * (Lθs / ωθ * τ * α) ^ 2 / β ^ 2 ≤ 1 / 18 := by
        rw [div_le_iff₀ (by positivity)]; linarith only [hsq, hsq_id]
      exact (mul_le_mul_of_nonneg_right hfr hτα_pos.le).trans_eq (by ring)
    have hγsq : 16 * (L * τ * α) ^ 2 ≤ γ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hγ_lo 2
      have hid : (4 * L * τ * α) ^ 2 = 16 * (L * τ * α) ^ 2 := by ring
      linarith only [hsq, hid]
    have hLγ : (L * τ * α) ^ 2 / γ ^ 2 ≤ 1 / 16 := by
      rw [div_le_iff₀ (by positivity)]; linarith only [hγsq]
    have h3 : d₃ * ((2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2) ≤ τ * α / 16 := by
      have hid : d₃ * ((2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2) =
          ((L * τ * α) ^ 2 / γ ^ 2) * (τ * α) := by
        dsimp only [d₃]; rw [lgD3_def]; field_simp [hγ0.ne']
      rw [hid]
      exact (mul_le_mul_of_nonneg_right hLγ hτα_pos.le).trans_eq (by ring)
    have h4 : (d₄ / (m : ℝ)) * ((m : ℝ) * (2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2) ≤ τ * α / 64 := by
      have hid : (d₄ / (m : ℝ)) * ((m : ℝ) * (2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2) =
          (d₄ * γ) * (2 * ((L * τ * α) ^ 2 / γ ^ 2)) := by
        field_simp [hm_pos.ne', hγ0.ne']
      rw [hid]
      calc (d₄ * γ) * (2 * ((L * τ * α) ^ 2 / γ ^ 2))
          ≤ (τ * α / 8) * (2 * ((L * τ * α) ^ 2 / γ ^ 2)) :=
            mul_le_mul_of_nonneg_right hd4γ_le (by positivity)
        _ ≤ (τ * α / 8) * (2 * (1 / 16)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hLγ]) (by positivity)
        _ = τ * α / 64 := by ring
    linarith only [h0, h1, h2, h3, h4, hτα_pos]
  have hNoise_eq :
      (d₁ / (m : ℝ)) * (2 * (m : ℝ) * lam ^ 2 * (σfθ ^ 2 + 2 * (boundM Cfθ μg) ^ 2 * σgθθ ^ 2)) +
      (d₂ / (m : ℝ)) * (2 * (m : ℝ) * β ^ 2 * σgθ ^ 2) +
      d₃ * ((γ ^ 2 / (m : ℝ)) * (σfx ^ 2 + 2 * (boundM Cfθ μg) ^ 2 * σgxθ ^ 2)) +
      (d₄ / (m : ℝ)) * ((m : ℝ) * γ ^ 2 * (σfx ^ 2 + 2 * (boundM Cfθ μg) ^ 2 * σgxθ ^ 2)) =
      τ * α ^ 2 * sigmaLGSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ
        σgθ σgθθ σgxθ σfθ σfx α β lam γ τ := by
    rw [sigmaLGSq_def]; dsimp only [d₁, d₂, d₃, d₄]
    field_simp [hm_pos.ne', hτ0.ne', hα0.ne']; ring
  have hHet_eq :
      (d₅ / (m : ℝ)) * (2 * τ * α ^ 2 / (1 - ρ)) * (3 * b2) =
      (varthetaLG μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ / (m : ℝ)) * τ * α ^ 3 * b2 := by
    dsimp only [d₅]; rw [lgD5_def, varthetaLG_def]; field_simp [hm_pos.ne', h1ρ.ne']; ring
  have hG_term := mul_le_mul_of_nonneg_right hcG hG_nn
  have hEzb_term : (τ * α / 2 - d₃ * γ) * Ezb = 0 := by rw [hcEzb, zero_mul]
  have hSz_term :
      (-(d₄ / (m : ℝ)) * γ + (d₅ / (m : ℝ)) * (2 * τ * α ^ 2 / (1 - ρ)) * 3) * Sz = 0 := by
    rw [hcSz, zero_mul]
  have hSv_term := mul_le_mul_of_nonneg_right hcSv hSv_nn
  have hSθ_term := mul_le_mul_of_nonneg_right hcSθ hSθ_nn
  have hSx_term := mul_le_mul_of_nonneg_right hcSx hSx_nn
  have hY_term := mul_le_mul_of_nonneg_right hcY hY_nn
  have hcomb_id :
      (EΦ - τ * α / 2 * G - τ * α / 2 * (1 - τ * α * L) * Y + τ * α / 2 * Ezb) +
      d₁ / (m : ℝ) * ((1 - μg * lam) * Sv +
        4 * Lfgθ Lfθ Cfθ μg Lgθθ * lam / μg * Sx +
        4 * Lfgθ Lfθ Cfθ μg Lgθθ * lam / μg * Sθ +
        (m : ℝ) * (6 * Lvs ^ 2 / (μg * lam)) * τ ^ 2 * α ^ 2 * Y +
        2 * (m : ℝ) * lam ^ 2 *
          (σfθ ^ 2 + (2 * (boundM Cfθ μg) ^ 2 + 2 / (m : ℝ) * Sv) * σgθθ ^ 2)) +
      d₂ / (m : ℝ) * ((1 - μg * Lgθ / (μg + Lgθ) * β) * Sθ +
        4 * Lgθ ^ 2 * β / ωθ * Sx +
        (m : ℝ) * (2 * Lθs ^ 2 / (ωθ * β)) * τ ^ 2 * α ^ 2 * Y +
        2 * (m : ℝ) * β ^ 2 * σgθ ^ 2) +
      d₃ * ((1 - γ) * Ezb +
        2 * γ * (Lfgx Lfx Cfθ μg Lgxθ / (m : ℝ) * Sx +
          Lfgx Lfx Cfθ μg Lgxθ / (m : ℝ) * Sθ + 4 * Cgxθ ^ 2 / (m : ℝ) * Sv) +
        2 * L ^ 2 / γ * τ ^ 2 * α ^ 2 * Y +
        γ ^ 2 / (m : ℝ) * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 + 2 / (m : ℝ) * Sv) * σgxθ ^ 2)) +
      d₄ / (m : ℝ) * ((1 - γ) * Sz +
        2 * γ * (Lfgx Lfx Cfθ μg Lgxθ * Sx + Lfgx Lfx Cfθ μg Lgxθ * Sθ + 4 * Cgxθ ^ 2 * Sv) +
        (m : ℝ) * (2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2 * Y +
        (m : ℝ) * γ ^ 2 * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 + 2 / (m : ℝ) * Sv) * σgxθ ^ 2)) +
      d₅ / (m : ℝ) * ((1 - τ * (1 - ρ) / 2) * Sx +
        2 * τ * α ^ 2 / (1 - ρ) * (3 * b2 + 3 * (m : ℝ) * G + 3 * Sz)) =
      (EΦ + d₁ / (m : ℝ) * Sv + d₂ / (m : ℝ) * Sθ + d₃ * Ezb + d₄ / (m : ℝ) * Sz +
        d₅ / (m : ℝ) * Sx) +
      (-(τ * α / 2) + (d₅ / (m : ℝ)) * (2 * τ * α ^ 2 / (1 - ρ)) * (3 * (m : ℝ))) * G +
      (τ * α / 2 - d₃ * γ) * Ezb +
      (-(d₄ / (m : ℝ)) * γ + (d₅ / (m : ℝ)) * (2 * τ * α ^ 2 / (1 - ρ)) * 3) * Sz +
      (-(d₁ / (m : ℝ)) * (μg * lam) +
        (d₁ / (m : ℝ)) * (2 * (m : ℝ) * lam ^ 2 * (2 / (m : ℝ) * σgθθ ^ 2)) +
        d₃ * (2 * γ * (4 * Cgxθ ^ 2 / (m : ℝ))) +
        d₃ * (γ ^ 2 / (m : ℝ) * (2 / (m : ℝ) * σgxθ ^ 2)) +
        (d₄ / (m : ℝ)) * (2 * γ * (4 * Cgxθ ^ 2)) +
        (d₄ / (m : ℝ)) * ((m : ℝ) * γ ^ 2 * (2 / (m : ℝ) * σgxθ ^ 2))) * Sv +
      (-(d₂ / (m : ℝ)) * ((μg * Lgθ / (μg + Lgθ)) * β) +
        (d₁ / (m : ℝ)) * (4 * Lfgθ Lfθ Cfθ μg Lgθθ * lam / μg) +
        d₃ * (2 * γ * (Lfgx Lfx Cfθ μg Lgxθ / (m : ℝ))) +
        (d₄ / (m : ℝ)) * (2 * γ * Lfgx Lfx Cfθ μg Lgxθ)) * Sθ +
      (-(d₅ / (m : ℝ)) * (τ * (1 - ρ) / 2) +
        (d₁ / (m : ℝ)) * (4 * Lfgθ Lfθ Cfθ μg Lgθθ * lam / μg) +
        (d₂ / (m : ℝ)) * (4 * Lgθ ^ 2 * β / ωθ) +
        d₃ * (2 * γ * (Lfgx Lfx Cfθ μg Lgxθ / (m : ℝ))) +
        (d₄ / (m : ℝ)) * (2 * γ * Lfgx Lfx Cfθ μg Lgxθ)) * Sx +
      (-(τ * α / 2) * (1 - τ * α * L) +
        (d₁ / (m : ℝ)) * ((m : ℝ) * (6 * Lvs ^ 2 / (μg * lam)) * τ ^ 2 * α ^ 2) +
        (d₂ / (m : ℝ)) * ((m : ℝ) * (2 * Lθs ^ 2 / (ωθ * β)) * τ ^ 2 * α ^ 2) +
        d₃ * ((2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2) +
        (d₄ / (m : ℝ)) * ((m : ℝ) * (2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2)) * Y +
      ((d₁ / (m : ℝ)) * (2 * (m : ℝ) * lam ^ 2 * (σfθ ^ 2 + 2 * (boundM Cfθ μg) ^ 2 * σgθθ ^ 2)) +
        (d₂ / (m : ℝ)) * (2 * (m : ℝ) * β ^ 2 * σgθ ^ 2) +
        d₃ * ((γ ^ 2 / (m : ℝ)) * (σfx ^ 2 + 2 * (boundM Cfθ μg) ^ 2 * σgxθ ^ 2)) +
        (d₄ / (m : ℝ)) * ((m : ℝ) * γ ^ 2 * (σfx ^ 2 + 2 * (boundM Cfθ μg) ^ 2 * σgxθ ^ 2))) +
      (d₅ / (m : ℝ)) * (2 * τ * α ^ 2 / (1 - ρ)) * (3 * b2) := by ring
  linarith only [hdesc, hv_w, hθ_w, hzb_w, hz_w, hx_w, hcomb_id,
    hG_term, hEzb_term, hSz_term, hSv_term, hSθ_term, hSx_term, hY_term, hNoise_eq, hHet_eq]

/-- One-step descent inequality for the unified Lyapunov functional along `LoPA-LG`. -/
theorem lopaLG_lyapunov_one_step (hm : 0 < m)
    {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ bfSq bgSq α β lam γ τ : ℝ}
    (hNet : AssNetwork m W ρ) (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hHet : AssHeterogeneity f g bfSq bgSq)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (init : LoPAState m n p) (hyz : init.y = init.z)
    (hval : ValidLGStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ)
    (k : ℕ) :
    let st := lopaSeq W oracles false α β lam γ τ sampleVar init k
    let stNext := lopaSeq W oracles false α β lam γ τ sampleVar init (k + 1)
    ∫ ω, lgLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ
        (stNext ω) ∂μ ≤
      ∫ ω, lgLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ
        (st ω) ∂μ -
      (τ * α / 4) * ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
      τ * α ^ 2 * sigmaLGSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ
        σgθ σgθθ σgxθ σfθ σfx α β lam γ τ +
      (varthetaLG μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ / (m : ℝ)) * τ * α ^ 3 *
        heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq := by
  intro st stNext
  rcases validLGStepsizes_pos hOut.1.1 hOut.1.2.1 hOut.1.2.2 hIn.1.1 hIn.1.2.1 hIn.1.2.2.1
    hIn.1.2.2.2.1 hIn.1.2.2.2.2 hval with ⟨hlam0, hβ0, hγ0⟩
  have hval' := hval
  rw [validLGStepsizes_def] at hval'
  rcases hval' with ⟨⟨hτ0, hτ1, _⟩, _, _, ⟨_, hlam_hi, _⟩, ⟨_, hβ_hi1, hβ_hi2⟩, ⟨_, hγ1, _⟩⟩
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hNet.2.2.2.1.2
  have hdesc := le_descent (W := W) hm hNet hOut hIn hStoch false α β lam γ τ init
    (congrArg nodeAvg hyz) k
  have hv := le_vstar_error (W := W) hm hNet hOut hIn hStoch false α β lam γ τ init k hlam0 hlam_hi
  have hθ := le_theta_star_error (W := W) hm hNet hOut hIn hStoch false α β lam γ τ init k
    hβ0 hβ_hi1 hβ_hi2
  have hzb := le_avg_variance_error (W := W) hm hNet hOut hIn hStoch false α β lam γ τ
    hγ0 hγ1 init k
  have hhg := le_hypergradient_error (W := W) hm hOut hIn hStoch false α β lam γ τ init k
  have hz := le_variance_error (W := W) hm hNet hOut hIn hStoch false α β lam γ τ hγ0 hγ1 init k
  have hlhg := le_local_hypergradient_error (W := W) hOut hIn hStoch false α β lam γ τ init k
  have hcons := le_consensus_error (W := W) hNet hOut hIn hStoch false α β lam γ τ
    hτ0 hτ1 init k
  have hgrad := le_gradient_error_lg (W := W) hm hOut hIn hHet hStoch α β lam γ τ init hyz k
  have hV_curr := integral_lopaLyapunov_eq (W := W) hm hOut hIn hStoch false α β lam γ τ init
    lgD0 (lgD1 μg Cgxθ α lam τ) (lgD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ) (lgD3 α γ τ)
    (lgD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ)
    (lgD5 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α) lgD6 k
  have hV_next := integral_lopaLyapunov_eq (W := W) hm hOut hIn hStoch false α β lam γ τ init
    lgD0 (lgD1 μg Cgxθ α lam τ) (lgD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ) (lgD3 α γ τ)
    (lgD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ)
    (lgD5 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α) lgD6 (k + 1)
  dsimp only [st, stNext] at hdesc hv hθ hzb hhg hz hlhg hcons hgrad hV_curr hV_next ⊢
  rw [lgD0_def, lgD6_def, one_mul, zero_div, zero_mul, add_zero] at hV_curr hV_next
  have hzb_comb := hzb.trans (add_le_add (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hhg (by positivity : 0 ≤ 2 * γ))) le_rfl) le_rfl)
  have hz_comb := hz.trans (add_le_add (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlhg (by positivity : 0 ≤ 2 * γ))) le_rfl) le_rfl)
  have hcons_comb := hcons.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hgrad (by positivity : 0 ≤ 2 * τ * α ^ 2 / (1 - ρ))))
  simp only [lgLyapunov_def, lgD0_def, lgD6_def]
  rw [hV_next, hV_curr]
  exact lg_lyapunov_scalar_step hm hOut.1.1 hOut.1.2.1 hOut.1.2.2 hIn.1.1 hIn.1.2.1 hIn.1.2.2.1
    hIn.1.2.2.2.1 hIn.1.2.2.2.2 hNet.2.2.2.1.2 hval
    (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    hdesc hv hθ hzb_comb hz_comb hcons_comb

/-- Telescoped convergence bound for `LoPA-LG` given explicit admissible step sizes. -/
theorem th_1_of_stepsizes (hm : 0 < m)
    {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ bfSq bgSq α β lam γ τ : ℝ}
    (hNet : AssNetwork m W ρ) (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hHet : AssHeterogeneity f g bfSq bgSq)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (init : LoPAState m n p) (hyz : init.y = init.z)
    (hval : ValidLGStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ)
    (K : ℕ) :
    let st := lopaSeq W oracles false α β lam γ τ sampleVar init
    (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
        ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st k ω).x)‖ ^ 2 ∂μ ≤
      4 * (lgLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ init -
        ∫ ω, lgLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ
          (st (K + 1) ω) ∂μ) /
        (τ * α * ((K : ℝ) + 1)) +
      4 * α * sigmaLGSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ
        σgθ σgθθ σgxθ σfθ σfx α β lam γ τ +
      (4 * varthetaLG μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ / (m : ℝ)) * α ^ 2 *
        heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq := by
  intro st
  have hval' := hval
  rw [validLGStepsizes_def] at hval'
  rcases hval' with ⟨⟨hτ0, _, hα0⟩, _⟩
  let V : ℕ → ℝ := fun k ↦
    ∫ ω, lgLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ
      (st k ω) ∂μ
  let G : ℕ → ℝ := fun k ↦
    ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st k ω).x)‖ ^ 2 ∂μ
  let Cstep : ℝ :=
    τ * α ^ 2 * sigmaLGSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ
      σgθ σgθθ σgxθ σfθ σfx α β lam γ τ +
    (varthetaLG μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ / (m : ℝ)) * τ * α ^ 3 *
      heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq
  have hstep : ∀ k : ℕ, (τ * α / 4) * G k ≤ V k - V (k + 1) + Cstep := fun k ↦ by
    have h1 := lopaLG_lyapunov_one_step (W := W) hm hNet hOut hIn hHet hStoch init hyz hval k
    dsimp only [V, G, Cstep]
    linarith only [h1]
  have hsum : (τ * α / 4) * ∑ k ∈ Finset.range (K + 1), G k ≤
      V 0 - V (K + 1) + ((K : ℝ) + 1) * Cstep := by
    calc (τ * α / 4) * ∑ k ∈ Finset.range (K + 1), G k
        = ∑ k ∈ Finset.range (K + 1), (τ * α / 4) * G k := by rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range (K + 1), (V k - V (k + 1) + Cstep) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = (∑ k ∈ Finset.range (K + 1), (V k - V (k + 1))) +
            ∑ _k ∈ Finset.range (K + 1), Cstep := Finset.sum_add_distrib
      _ = (V 0 - V (K + 1)) + ((K : ℝ) + 1) * Cstep := by
          rw [Finset.sum_range_sub' V (K + 1), Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
  have hV0 : V 0 =
      lgLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ init := by
    simp only [V, st, lopaSeq_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hV0] at hsum
  have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hden : 0 < τ * α * ((K : ℝ) + 1) := by positivity
  have hdiv : (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1), G k ≤
      4 * (lgLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ init -
        V (K + 1) + ((K : ℝ) + 1) * Cstep) / (τ * α * ((K : ℝ) + 1)) := by
    rw [le_div_iff₀ hden]
    have hmul : (1 / ((K : ℝ) + 1)) * (∑ k ∈ Finset.range (K + 1), G k) *
          (τ * α * ((K : ℝ) + 1)) =
        4 * ((τ * α / 4) * ∑ k ∈ Finset.range (K + 1), G k) := by
      field_simp [hKpos.ne']
    rw [hmul]
    linarith only [hsum]
  have hrhs :
      4 * (lgLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ init -
        V (K + 1) + ((K : ℝ) + 1) * Cstep) / (τ * α * ((K : ℝ) + 1)) =
      4 * (lgLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ init -
        V (K + 1)) / (τ * α * ((K : ℝ) + 1)) +
      4 * α * sigmaLGSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ
        σgθ σgθθ σgxθ σfθ σfx α β lam γ τ +
      (4 * varthetaLG μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ / (m : ℝ)) * α ^ 2 *
        heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq := by
    dsimp only [Cstep]
    field_simp [hτ0.ne', hα0.ne', hKpos.ne']
    ring
  exact hdiv.trans_eq hrhs

/-- Finite-iteration convergence bound for `LoPA-LG`: there exist positive step sizes
`α, β, λ, γ, τ` (`τ < 1`) such that for every iteration horizon `K`, the average squared
hypergradient norm satisfies the Lyapunov descent bound. -/
theorem th_1 (hm : 0 < m)
    {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ bfSq bgSq : ℝ}
    (hNet : AssNetwork m W ρ) (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hHet : AssHeterogeneity f g bfSq bgSq)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (init : LoPAState m n p) (hyz : init.y = init.z) :
    ∃ α β lam γ τ, 0 < α ∧ 0 < β ∧ 0 < lam ∧ 0 < γ ∧ 0 < τ ∧ τ < 1 ∧
      ∀ K : ℕ,
        let st := lopaSeq W oracles false α β lam γ τ sampleVar init
        (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
            ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st k ω).x)‖ ^ 2 ∂μ ≤
          4 * (lgLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ init -
            ∫ ω, lgLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ
              (st (K + 1) ω) ∂μ) /
            (τ * α * ((K : ℝ) + 1)) +
          4 * α * sigmaLGSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ
            σgθ σgθθ σgxθ σfθ σfx α β lam γ τ +
          (4 * varthetaLG μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ / (m : ℝ)) * α ^ 2 *
            heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq := by
  let τ : ℝ := 1 / 2
  let cLam : ℝ := 48 * Cgxθ * LvStar Lfθ Cfθ Lgθθ Cgxθ μg / μg * τ
  let cBeta : ℝ := 6 * Real.sqrt (Lfgx Lfx Cfθ μg Lgxθ +
      32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) *
      LThetaStar Cgxθ μg / omegaTheta μg Lgθ * τ
  let cGamma : ℝ := 4 * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg * τ
  obtain ⟨u, hu0, hu⟩ := exists_validLGStepsizes (σgθθ := σgθθ) (σgxθ := σgxθ)
    hOut.1.1 hOut.1.2.1 hOut.1.2.2 hIn.1.1 hIn.1.2.1 hIn.1.2.2.1 hIn.1.2.2.2.1 hIn.1.2.2.2.2
    hNet.2.2.2.1.2 (by norm_num : (0 : ℝ) < τ) (by norm_num : τ < 1) le_rfl le_rfl le_rfl
  have hval := hu u hu0 le_rfl
  rcases validLGStepsizes_pos hOut.1.1 hOut.1.2.1 hOut.1.2.2 hIn.1.1 hIn.1.2.1 hIn.1.2.2.1
    hIn.1.2.2.2.1 hIn.1.2.2.2.2 hval with ⟨hlam0, hβ0, hγ0⟩
  refine ⟨u, cBeta * u, cLam * u, cGamma * u, τ, hu0, hβ0, hlam0, hγ0,
    by norm_num, by norm_num, fun K ↦ ?_⟩
  exact th_1_of_stepsizes (W := W) hm hNet hOut hIn hHet hStoch init hyz hval K

end Theorem1

end Papers.arxiv_2312_14690
