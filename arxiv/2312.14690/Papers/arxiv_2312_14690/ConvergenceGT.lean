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
# Convergence Analysis of `LoPA-GT` (Theorem 2)

This module proves the non-asymptotic convergence bound of Algorithm 1 with gradient tracking
(`LoPA-GT`, `useGT = true`) under Assumptions 1, 2, 3, and 5 of `arXiv:2312.14690` (without any
data-heterogeneity assumption `AssHeterogeneity`):

* `gtD1`–`gtD6`, `gtLyapunov`, `sigmaGTSq`, `ValidGTStepsizes`: Lyapunov weights, specialized
  Lyapunov function, variance coefficient, and explicit step-size feasibility predicate.
* `gtSigmaP`, `gtSigmaC`, `gtSigmaHat`, `gtVhat0`: variance and initial-Lyapunov constants for
  Corollaries 2 and 4 (`Papers.arxiv_2312_14690.CorollariesGT`).
* `lopaGT_lyapunov_one_step`: one-step expected decrease of `gtLyapunov`.
* `th_2_of_stepsizes`, `th_2`: Theorem 2 (`TH-2`, `EQ-TH-2-INQ`) telescoping convergence bound.

All results are proved under standard Lean axioms.
-/

public section

open Filter InnerProductSpace Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_14690

universe u v

/-! ### Lyapunov weights, variance constants, and step-size conditions for `LoPA-GT` -/

section GTDefinitions

/-- First Lyapunov weight `d₁ = 8 C_{g,xθ}^2 τ α / (μ_g λ)` for `LoPA-GT`. -/
def gtD1 (μg Cgxθ α lam τ : ℝ) : ℝ := 8 * Cgxθ ^ 2 * τ * α / (μg * lam)

/-- Definitional expansion of `gtD1`. -/
theorem gtD1_def (μg Cgxθ α lam τ : ℝ) :
    gtD1 μg Cgxθ α lam τ = 8 * Cgxθ ^ 2 * τ * α / (μg * lam) := by rfl

/-- Second Lyapunov weight `d₂ = (L_{fg,x} + 32 C_{g,xθ}^2 L_{fg,θ} / μ_g^2) τ α / (ω_θ β)` for
`LoPA-GT`. -/
def gtD2 (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ : ℝ) : ℝ :=
  (Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) * τ * α /
    (omegaTheta μg Lgθ * β)

/-- Definitional expansion of `gtD2`. -/
theorem gtD2_def (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ : ℝ) :
    gtD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ =
      (Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) * τ * α /
        (omegaTheta μg Lgθ * β) := by rfl

/-- Third Lyapunov weight `d₃ = τ α / (2 γ)` for `LoPA-GT`. -/
def gtD3 (α γ τ : ℝ) : ℝ := τ * α / (2 * γ)

/-- Definitional expansion of `gtD3`. -/
theorem gtD3_def (α γ τ : ℝ) : gtD3 α γ τ = τ * α / (2 * γ) := by rfl

/-- Fourth Lyapunov weight `d₄ = 64 φ τ γ α^2 / (1 - ρ)^4` for `LoPA-GT`. -/
def gtD4 (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ : ℝ) : ℝ :=
  64 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * τ * γ * α ^ 2 / (1 - ρ) ^ 4

/-- Definitional expansion of `gtD4`. -/
theorem gtD4_def (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ : ℝ) :
    gtD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ =
      64 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * τ * γ * α ^ 2 / (1 - ρ) ^ 4 := by rfl

/-- Fifth Lyapunov weight `d₅ = 4 φ α / (1 - ρ)` for `LoPA-GT`. -/
def gtD5 (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α : ℝ) : ℝ :=
  4 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * α / (1 - ρ)

/-- Definitional expansion of `gtD5`. -/
theorem gtD5_def (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α : ℝ) :
    gtD5 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α =
      4 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * α / (1 - ρ) := by rfl

/-- Sixth Lyapunov weight `d₆ = 16 φ τ α^2 / (1 - ρ)^3` for `LoPA-GT`. -/
def gtD6 (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α τ : ℝ) : ℝ :=
  16 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * τ * α ^ 2 / (1 - ρ) ^ 3

/-- Definitional expansion of `gtD6`. -/
theorem gtD6_def (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α τ : ℝ) :
    gtD6 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α τ =
      16 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * τ * α ^ 2 / (1 - ρ) ^ 3 := by rfl

/-- Lyapunov function `V^k` specialized to the `LoPA-GT` weights `d₁`–`d₆`. -/
def gtLyapunov {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ) (ρ α β lam γ τ : ℝ) (st : LoPAState m n p) :
    ℝ :=
  lopaLyapunov (f := f) hIn 1 (gtD1 μg Cgxθ α lam τ)
    (gtD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ) (gtD3 α γ τ)
    (gtD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ)
    (gtD5 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α)
    (gtD6 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α τ) st

/-- Definitional expansion of `gtLyapunov`. -/
theorem gtLyapunov_def {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ) (ρ α β lam γ τ : ℝ) (st : LoPAState m n p) :
    gtLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ st =
      lopaLyapunov (f := f) hIn 1 (gtD1 μg Cgxθ α lam τ)
        (gtD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ) (gtD3 α γ τ)
        (gtD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ)
        (gtD5 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α)
        (gtD6 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α τ) st := by rfl

/-- Effective stochastic variance coefficient `σ_{GT}^2` in Theorem 2. -/
def sigmaGTSq (m : ℕ)
    (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθ σgθθ σgxθ σfθ σfx α β lam γ τ : ℝ) : ℝ :=
  ((1 / (m : ℝ)) * (gtD3 α γ τ / τ) +
      gtD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ / τ +
      2 * gtD6 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α τ / (τ * (1 - ρ))) *
    (σfx ^ 2 + 2 * (boundM Cfθ μg) ^ 2 * σgxθ ^ 2) * (γ ^ 2 / α ^ 2) +
  2 * (gtD1 μg Cgxθ α lam τ / τ) *
    (σfθ ^ 2 + 2 * (boundM Cfθ μg) ^ 2 * σgθθ ^ 2) * (lam ^ 2 / α ^ 2) +
  2 * (gtD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ / τ) * σgθ ^ 2 * (β ^ 2 / α ^ 2)

/-- Definitional expansion of `sigmaGTSq`. -/
theorem sigmaGTSq_def (m : ℕ)
    (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθ σgθθ σgxθ σfθ σfx α β lam γ τ : ℝ) :
    sigmaGTSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθ σgθθ σgxθ σfθ σfx α β lam γ τ =
      ((1 / (m : ℝ)) * (gtD3 α γ τ / τ) +
          gtD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ / τ +
          2 * gtD6 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α τ / (τ * (1 - ρ))) *
        (σfx ^ 2 + 2 * (boundM Cfθ μg) ^ 2 * σgxθ ^ 2) * (γ ^ 2 / α ^ 2) +
      2 * (gtD1 μg Cgxθ α lam τ / τ) *
        (σfθ ^ 2 + 2 * (boundM Cfθ μg) ^ 2 * σgθθ ^ 2) * (lam ^ 2 / α ^ 2) +
      2 * (gtD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ / τ) * σgθ ^ 2 * (β ^ 2 / α ^ 2) := by rfl

/-- Explicit step-size validity predicate for `LoPA-GT` guaranteeing one-step Lyapunov decrease. -/
def ValidGTStepsizes (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ : ℝ) : Prop :=
  (0 < τ ∧ τ < 1 ∧ 0 < α ∧ α ≤ 1) ∧
    τ * α * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg ≤ 1 / 2 ∧
    768 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * γ * α ≤ (1 - ρ) ^ 4 ∧
    (48 * Cgxθ * LvStar Lfθ Cfθ Lgθθ Cgxθ μg / μg * τ * α ≤ lam ∧
      lam ≤ 2 / (μg + Lgθ) ∧ 32 * lam * σgθθ ^ 2 ≤ μg) ∧
    (6 * Real.sqrt (Lfgx Lfx Cfθ μg Lgxθ +
        32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) *
      LThetaStar Cgxθ μg / omegaTheta μg Lgθ * τ * α ≤ β ∧
      β ≤ 2 / (μg + Lgθ) ∧ β ≤ (μg + Lgθ) / (2 * μg * Lgθ)) ∧
    (4 * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg * τ * α ≤ γ ∧ γ < 1 ∧ γ * σgxθ ^ 2 ≤ Cgxθ ^ 2)

/-- Definitional expansion of `ValidGTStepsizes`. -/
theorem validGTStepsizes_def (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ : ℝ) :
    ValidGTStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ =
      ((0 < τ ∧ τ < 1 ∧ 0 < α ∧ α ≤ 1) ∧
        τ * α * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg ≤ 1 / 2 ∧
        768 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * γ * α ≤ (1 - ρ) ^ 4 ∧
        (48 * Cgxθ * LvStar Lfθ Cfθ Lgθθ Cgxθ μg / μg * τ * α ≤ lam ∧
          lam ≤ 2 / (μg + Lgθ) ∧ 32 * lam * σgθθ ^ 2 ≤ μg) ∧
        (6 * Real.sqrt (Lfgx Lfx Cfθ μg Lgxθ +
            32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) *
          LThetaStar Cgxθ μg / omegaTheta μg Lgθ * τ * α ≤ β ∧
          β ≤ 2 / (μg + Lgθ) ∧ β ≤ (μg + Lgθ) / (2 * μg * Lgθ)) ∧
        (4 * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg * τ * α ≤ γ ∧
          γ < 1 ∧ γ * σgxθ ^ 2 ≤ Cgxθ ^ 2)) := by rfl

/-- Characterization of `ValidGTStepsizes`. -/
@[simp]
theorem validGTStepsizes_iff {μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ : ℝ} :
    ValidGTStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ ↔
      (0 < τ ∧ τ < 1 ∧ 0 < α ∧ α ≤ 1) ∧
        τ * α * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg ≤ 1 / 2 ∧
        768 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * γ * α ≤ (1 - ρ) ^ 4 ∧
        (48 * Cgxθ * LvStar Lfθ Cfθ Lgθθ Cgxθ μg / μg * τ * α ≤ lam ∧
          lam ≤ 2 / (μg + Lgθ) ∧ 32 * lam * σgθθ ^ 2 ≤ μg) ∧
        (6 * Real.sqrt (Lfgx Lfx Cfθ μg Lgxθ +
            32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) *
          LThetaStar Cgxθ μg / omegaTheta μg Lgθ * τ * α ≤ β ∧
          β ≤ 2 / (μg + Lgθ) ∧ β ≤ (μg + Lgθ) / (2 * μg * Lgθ)) ∧
        (4 * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg * τ * α ≤ γ ∧
          γ < 1 ∧ γ * σgxθ ^ 2 ≤ Cgxθ ^ 2) := by rfl

/-- Personalized inner-level variance factor `σ_p` for `LoPA-GT`. -/
def gtSigmaP (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σfθ cLam cBeta : ℝ) : ℝ :=
  Real.sqrt (8 * Cgxθ ^ 2 / (μg * cLam)) * (σfθ + 2 * boundM Cfθ μg * σgθθ) * cLam +
    Real.sqrt ((Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) /
      (omegaTheta μg Lgθ * cBeta)) * σgθ * cBeta

/-- Definitional expansion of `gtSigmaP`. -/
theorem gtSigmaP_def (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σfθ cLam cBeta : ℝ) :
    gtSigmaP μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σfθ cLam cBeta =
      Real.sqrt (8 * Cgxθ ^ 2 / (μg * cLam)) * (σfθ + 2 * boundM Cfθ μg * σgθθ) * cLam +
        Real.sqrt ((Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) /
          (omegaTheta μg Lgθ * cBeta)) * σgθ * cBeta := by rfl

/-- Outer-level consensus variance factor `σ_c` for `LoPA-GT`. -/
def gtSigmaC (μg Cfθ σgxθ σfx cGam : ℝ) : ℝ :=
  Real.sqrt (1 / (2 * cGam)) * (σfx + 2 * boundM Cfθ μg * σgxθ) * cGam

/-- Definitional expansion of `gtSigmaC`. -/
theorem gtSigmaC_def (μg Cfθ σgxθ σfx cGam : ℝ) :
    gtSigmaC μg Cfθ σgxθ σfx cGam =
      Real.sqrt (1 / (2 * cGam)) * (σfx + 2 * boundM Cfθ μg * σgxθ) * cGam := by rfl

/-- Combined variance factor `σ̂_{GT} = √2 σ_p + (2 / √m) σ_c` in Corollary 2. -/
def gtSigmaHat (m : ℕ)
    (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σgxθ σfθ σfx cLam cBeta cGam : ℝ) : ℝ :=
  Real.sqrt 2 * gtSigmaP μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σfθ cLam cBeta +
    (2 / Real.sqrt m) * gtSigmaC μg Cfθ σgxθ σfx cGam

/-- Definitional expansion of `gtSigmaHat`. -/
theorem gtSigmaHat_def (m : ℕ)
    (μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σgxθ σfθ σfx cLam cBeta cGam : ℝ) :
    gtSigmaHat m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σgxθ σfθ σfx cLam cBeta cGam =
      Real.sqrt 2 * gtSigmaP μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ σgθ σgθθ σfθ cLam cBeta +
        (2 / Real.sqrt m) * gtSigmaC μg Cfθ σgxθ σfx cGam := by rfl

/-- Uniform upper bound `V̂^0` on `V^0 / τ` over all `0 < α ≤ u'` in Corollary 2. -/
def gtVhat0 {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (ρ τ cLam cBeta cGam u' : ℝ) (init : LoPAState m n p) : ℝ :=
  lopaLyapunov (f := f) hIn
    (1 / τ) (8 * Cgxθ ^ 2 / (μg * cLam))
    ((Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) /
      (omegaTheta μg Lgθ * cBeta))
    (1 / (2 * cGam))
    (64 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * u' ^ 2 / (1 - ρ) ^ 4)
    (4 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * u' / (τ * (1 - ρ)))
    (16 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * u' ^ 2 / (1 - ρ) ^ 3)
    init

/-- Definitional expansion of `gtVhat0`. -/
theorem gtVhat0_def {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (ρ τ cLam cBeta cGam u' : ℝ) (init : LoPAState m n p) :
    gtVhat0 (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ τ cLam cBeta cGam u' init =
      lopaLyapunov (f := f) hIn
        (1 / τ) (8 * Cgxθ ^ 2 / (μg * cLam))
        ((Lfgx Lfx Cfθ μg Lgxθ + 32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) /
          (omegaTheta μg Lgθ * cBeta))
        (1 / (2 * cGam))
        (64 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * u' ^ 2 / (1 - ρ) ^ 4)
        (4 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * u' / (τ * (1 - ρ)))
        (16 * lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ * u' ^ 2 / (1 - ρ) ^ 3)
        init := by rfl

end GTDefinitions

/-! ### Positivity helpers, step-size feasibility, and assumption monotonicity -/

section Helpers

/-- Positivity of derived smoothness, curvature, and Lyapunov constants from positive problem
constants. -/
theorem problem_constants_pos {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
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

/-- Positivity of `lam`, `β`, and `γ` under `ValidGTStepsizes`. -/
theorem validGTStepsizes_pos {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ ρ σgθθ σgxθ α β lam γ τ : ℝ}
    (hLfx : 0 < Lfx) (hLfθ : 0 < Lfθ) (hCfθ : 0 < Cfθ)
    (hμg : 0 < μg) (hLgθ : 0 < Lgθ) (hLgxθ : 0 < Lgxθ) (hLgθθ : 0 < Lgθθ) (hCgxθ : 0 < Cgxθ)
    (hval : ValidGTStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ) :
    0 < lam ∧ 0 < β ∧ 0 < γ := by
  rcases problem_constants_pos hLfx hLfθ hCfθ hμg hLgθ hLgxθ hLgθθ hCgxθ with
    ⟨_, hLθ, hLvs, hL, _, _, hω, hA, _⟩
  rw [validGTStepsizes_iff] at hval
  rcases hval with ⟨⟨hτ0, _, hα0, _⟩, _, _, ⟨hlam_lo, _⟩, ⟨hβ_lo, _⟩, ⟨hγ_lo, _⟩⟩
  exact ⟨lt_of_lt_of_le (by positivity) hlam_lo, lt_of_lt_of_le (by positivity) hβ_lo,
    lt_of_lt_of_le (by positivity) hγ_lo⟩

/-- For any damping parameter `0 < τ < 1` and proportional step-size ratios `cLam, cBeta, cGam`
meeting the `LoPA-GT` lower bounds, there exists `u' > 0` such that every `0 < α ≤ u'` with
`(β, λ, γ) = (cBeta α, cLam α, cGam α)` satisfies `ValidGTStepsizes`. -/
theorem exists_gtUpperBound {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ ρ σgθθ σgxθ τ cLam cBeta cGam : ℝ}
    (hLfx : 0 < Lfx) (hLfθ : 0 < Lfθ) (hCfθ : 0 < Cfθ)
    (hμg : 0 < μg) (hLgθ : 0 < Lgθ) (hLgxθ : 0 < Lgxθ) (hLgθθ : 0 < Lgθθ) (hCgxθ : 0 < Cgxθ)
    (hρ1 : ρ < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hcLam : 48 * Cgxθ * LvStar Lfθ Cfθ Lgθθ Cgxθ μg / μg * τ ≤ cLam)
    (hcBeta : 6 * Real.sqrt (Lfgx Lfx Cfθ μg Lgxθ +
        32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) *
      LThetaStar Cgxθ μg / omegaTheta μg Lgθ * τ ≤ cBeta)
    (hcGam : 4 * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg * τ ≤ cGam) :
    ∃ u' : ℝ, 0 < u' ∧ ∀ α : ℝ, 0 < α → α ≤ u' →
      ValidGTStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ
        α (cBeta * α) (cLam * α) (cGam * α) τ := by
  rcases problem_constants_pos hLfx hLfθ hCfθ hμg hLgθ hLgxθ hLgθθ hCgxθ with
    ⟨_, hLθ, hLvs, hL, _, _, hω, hA, hφ⟩
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  have hcLam0 : 0 < cLam := lt_of_lt_of_le (by positivity) hcLam
  have hcBeta0 : 0 < cBeta := lt_of_lt_of_le (by positivity) hcBeta
  have hcGam0 : 0 < cGam := lt_of_lt_of_le (by positivity) hcGam
  set L := LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg
  set φ := lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ
  let u₁ : ℝ := min 1 (1 / (2 * τ * L))
  let u₂ : ℝ := (1 - ρ) ^ 2 / Real.sqrt (768 * φ * cGam)
  let u₃ : ℝ := min (2 / ((μg + Lgθ) * cLam)) (μg / (32 * cLam * (σgθθ ^ 2 + 1)))
  let u₄ : ℝ := min (2 / ((μg + Lgθ) * cBeta)) ((μg + Lgθ) / (2 * μg * Lgθ * cBeta))
  let u₅ : ℝ := min (1 / (2 * cGam)) (Cgxθ ^ 2 / (cGam * (σgxθ ^ 2 + 1)))
  let u' : ℝ := min u₁ (min u₂ (min u₃ (min u₄ u₅)))
  have hu'0 : 0 < u' := lt_min (lt_min one_pos (by positivity))
    (lt_min (by positivity) (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))))
  refine ⟨u', hu'0, fun α hα0 hαu ↦ ?_⟩
  have hα_u₁ : α ≤ u₁ := hαu.trans (min_le_left _ _)
  have hα_u₂ : α ≤ u₂ := hαu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_u₃ : α ≤ u₃ :=
    hαu.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα_u₄ : α ≤ u₄ := hαu.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hα_u₅ : α ≤ u₅ := hαu.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  rw [validGTStepsizes_iff]
  refine ⟨⟨hτ0, hτ1, hα0, hα_u₁.trans (min_le_left _ _)⟩, ?_, ?_,
    ⟨mul_le_mul_of_nonneg_right hcLam hα0.le, ?_, ?_⟩,
    ⟨mul_le_mul_of_nonneg_right hcBeta hα0.le, ?_, ?_⟩,
    ⟨mul_le_mul_of_nonneg_right hcGam hα0.le, ?_, ?_⟩⟩
  · have h := (le_div_iff₀ (by positivity : 0 < 2 * τ * L)).1 (hα_u₁.trans (min_le_right _ _))
    linarith
  · have hsq : α ^ 2 ≤ (1 - ρ) ^ 4 / (768 * φ * cGam) := by
      refine (pow_le_pow_left₀ hα0.le hα_u₂ 2).trans_eq ?_
      dsimp only [u₂]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    rw [le_div_iff₀ (by positivity : 0 < 768 * φ * cGam)] at hsq; nlinarith
  · have h := (le_div_iff₀ (by positivity : 0 < (μg + Lgθ) * cLam)).1
      (hα_u₃.trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity : 0 < μg + Lgθ)]; nlinarith
  · have h := (le_div_iff₀ (by positivity : 0 < 32 * cLam * (σgθθ ^ 2 + 1))).1
      (hα_u₃.trans (min_le_right _ _))
    nlinarith [mul_nonneg hcLam0.le hα0.le]
  · have h := (le_div_iff₀ (by positivity : 0 < (μg + Lgθ) * cBeta)).1
      (hα_u₄.trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity : 0 < μg + Lgθ)]; nlinarith
  · have h := (le_div_iff₀ (by positivity : 0 < 2 * μg * Lgθ * cBeta)).1
      (hα_u₄.trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity : 0 < 2 * μg * Lgθ)]; nlinarith
  · have h := (le_div_iff₀ (by positivity : 0 < 2 * cGam)).1 (hα_u₅.trans (min_le_left _ _))
    linarith
  · have h := (le_div_iff₀ (by positivity : 0 < cGam * (σgxθ ^ 2 + 1))).1
      (hα_u₅.trans (min_le_right _ _))
    nlinarith [mul_nonneg hcGam0.le hα0.le]

/-- Existence of valid `LoPA-GT` step sizes `(α, β, lam, γ, τ)` for any valid problem constants. -/
theorem exists_validGTStepsizes {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ ρ σgθθ σgxθ : ℝ}
    (hLfx : 0 < Lfx) (hLfθ : 0 < Lfθ) (hCfθ : 0 < Cfθ)
    (hμg : 0 < μg) (hLgθ : 0 < Lgθ) (hLgxθ : 0 < Lgxθ) (hLgθθ : 0 < Lgθθ) (hCgxθ : 0 < Cgxθ)
    (hρ1 : ρ < 1) :
    ∃ α β lam γ τ : ℝ,
      ValidGTStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ := by
  let τ : ℝ := 1 / 2
  let cLam : ℝ := 48 * Cgxθ * LvStar Lfθ Cfθ Lgθθ Cgxθ μg / μg * τ
  let cBeta : ℝ := 6 * Real.sqrt (Lfgx Lfx Cfθ μg Lgxθ +
      32 * Cgxθ ^ 2 * Lfgθ Lfθ Cfθ μg Lgθθ / μg ^ 2) *
    LThetaStar Cgxθ μg / omegaTheta μg Lgθ * τ
  let cGam : ℝ := 4 * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg * τ
  obtain ⟨u', hu', hvalid⟩ := exists_gtUpperBound hLfx hLfθ hCfθ hμg hLgθ hLgxθ hLgθθ hCgxθ hρ1
    (by norm_num : (0 : ℝ) < τ) (by norm_num : τ < 1) le_rfl le_rfl le_rfl
  exact ⟨u', cBeta * u', cLam * u', cGam * u', τ, hvalid u' hu' le_rfl⟩

private lemma integral_lopaLyapunov_zero {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : Matrix (Fin m) (Fin m) ℝ} {Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ : Type u}
    {oracles : LoPAOracles m n p Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂}
    {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {sampleVar : ∀ idx : ℕ × Fin m × StochSlot, Ω → SampleSpace Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ idx.2.2}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (d₀ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ) :
    ∫ ω, lopaLyapunov (f := f) hIn d₀ d₁ d₂ d₃ d₄ d₅ d₆
        (lopaSeq W oracles useGT α β lam γ τ sampleVar init 0 ω) ∂μ =
      lopaLyapunov (f := f) hIn d₀ d₁ d₂ d₃ d₄ d₅ d₆ init := by
  simp only [lopaSeq_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Monotonicity of `AssOutlevel` in its upper-bound constants `Lfx, Lfθ, Cfθ`. -/
theorem assOutlevel_mono {m n p : ℕ}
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

/-- Monotonicity of `AssInnerlevel` when weakening `μg` downward and smoothness constants upward. -/
theorem assInnerlevel_mono {m n p : ℕ}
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

/-- Proof-irrelevance congruence for `vStar` across two `AssInnerlevel` witnesses. -/
theorem vStar_congr_proof {m n p : ℕ}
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

/-- Proof-irrelevance congruence for `localHypergrad` across two `AssInnerlevel` witnesses. -/
theorem localHypergrad_congr_proof {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μ₁ L₁ L₂ L₃ C₁ μ₂ L₁' L₂' L₃' C₁' : ℝ}
    (h1 : AssInnerlevel g μ₁ L₁ L₂ L₃ C₁) (h2 : AssInnerlevel g μ₂ L₁' L₂' L₃' C₁')
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    localHypergrad (f := f) h1 i x = localHypergrad (f := f) h2 i x := by
  rw [localHypergrad_def, localHypergrad_def, surrogateHypergrad_def, surrogateHypergrad_def,
    ← vStar_def, ← vStar_def, vStar_congr_proof h1 h2 i x]

/-- Proof-irrelevance congruence for `globalHypergrad` across two `AssInnerlevel` witnesses. -/
theorem globalHypergrad_congr_proof {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μ₁ L₁ L₂ L₃ C₁ μ₂ L₁' L₂' L₃' C₁' : ℝ}
    (h1 : AssInnerlevel g μ₁ L₁ L₂ L₃ C₁) (h2 : AssInnerlevel g μ₂ L₁' L₂' L₃' C₁')
    (x : EuclideanSpace ℝ (Fin n)) :
    globalHypergrad (f := f) h1 x = globalHypergrad (f := f) h2 x := by
  rw [globalHypergrad_def, globalHypergrad_def]
  exact congrArg nodeAvg (funext fun i ↦ localHypergrad_congr_proof h1 h2 i x)

end Helpers

/-! ### Pure scalar Lyapunov combination and Theorem 2 (`TH-2`) -/

section Theorem2

private lemma gt_lyapunov_scalar_step {m : ℕ} (hm : 0 < m)
    {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ σgθ σgθθ σgxθ σfθ σfx α β lam γ τ : ℝ}
    (hLfx : 0 < Lfx) (hLfθ : 0 < Lfθ) (hCfθ : 0 < Cfθ)
    (hμg : 0 < μg) (hLgθ : 0 < Lgθ) (hLgxθ : 0 < Lgxθ) (hLgθθ : 0 < Lgθθ) (hCgxθ : 0 < Cgxθ)
    (hρ1 : ρ < 1)
    (hval : ValidGTStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ)
    {Φn Φc G Ybar Vn V Θn Θ Zbn Zb Zn Z Xn X Yn Y : ℝ}
    (hYbar : 0 ≤ Ybar) (hV : 0 ≤ V) (hΘ : 0 ≤ Θ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hdesc : Φn ≤ Φc - (τ * α / 2) * G -
      (τ * α / 2) * (1 - τ * α * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) * Ybar + (τ * α / 2) * Zb)
    (hv : Vn ≤ (1 - μg * lam) * V + (4 * Lfgθ Lfθ Cfθ μg Lgθθ * lam / μg) * X +
      (4 * Lfgθ Lfθ Cfθ μg Lgθθ * lam / μg) * Θ +
      (6 * (LvStar Lfθ Cfθ Lgθθ Cgxθ μg) ^ 2 / (μg * lam)) * τ ^ 2 * α ^ 2 * Ybar +
      2 * lam ^ 2 * (σfθ ^ 2 + (2 * (boundM Cfθ μg) ^ 2 + 2 * V) * σgθθ ^ 2))
    (hθ : Θn ≤ (1 - 2 * omegaTheta μg Lgθ * β) * Θ +
      (4 * Lgθ ^ 2 * β / omegaTheta μg Lgθ) * X +
      (2 * (LThetaStar Cgxθ μg) ^ 2 / (omegaTheta μg Lgθ * β)) * τ ^ 2 * α ^ 2 * Ybar +
      2 * β ^ 2 * σgθ ^ 2)
    (hzb : Zbn ≤ (1 - γ) * Zb +
      2 * γ * (Lfgx Lfx Cfθ μg Lgxθ * X + Lfgx Lfx Cfθ μg Lgxθ * Θ + 4 * Cgxθ ^ 2 * V) +
      (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 * Ybar +
      (γ ^ 2 / (m : ℝ)) * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 + 2 * V) * σgxθ ^ 2))
    (hz : Zn ≤ (1 - γ) * Z +
      2 * γ * (Lfgx Lfx Cfθ μg Lgxθ * X + Lfgx Lfx Cfθ μg Lgxθ * Θ + 4 * Cgxθ ^ 2 * V) +
      (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 * Ybar +
      γ ^ 2 * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 + 2 * V) * σgxθ ^ 2))
    (hx : Xn ≤ (1 - τ * (1 - ρ) / 2) * X + (2 * τ * α ^ 2 / (1 - ρ)) * Y)
    (hy : Yn ≤ (1 - (1 - ρ) / 2) * Y +
      (4 / (1 - ρ)) * γ ^ 2 *
        (Lfgx Lfx Cfθ μg Lgxθ * X + Lfgx Lfx Cfθ μg Lgxθ * Θ + 4 * Cgxθ ^ 2 * V) +
      (4 / (1 - ρ)) * γ ^ 2 * Z +
      (2 / (1 - ρ)) * γ ^ 2 * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 + 2 * V) * σgxθ ^ 2)) :
    let d₁ := gtD1 μg Cgxθ α lam τ
    let d₂ := gtD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ
    let d₃ := gtD3 α γ τ
    let d₄ := gtD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ
    let d₅ := gtD5 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α
    let d₆ := gtD6 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α τ
    Φn + d₁ * Vn + d₂ * Θn + d₃ * Zbn + d₄ * Zn + d₅ * Xn + d₆ * Yn ≤
      (Φc + d₁ * V + d₂ * Θ + d₃ * Zb + d₄ * Z + d₅ * X + d₆ * Y) -
      (τ * α / 2) * G +
      τ * α ^ 2 *
        sigmaGTSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθ σgθθ σgxθ σfθ σfx α β lam γ τ := by
  intro d₁ d₂ d₃ d₄ d₅ d₆
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  rcases problem_constants_pos hLfx hLfθ hCfθ hμg hLgθ hLgxθ hLgθθ hCgxθ with
    ⟨hM, hLθ, hLvs, hL, hLx, hLth, hω, hA, hφ⟩
  rcases validGTStepsizes_pos hLfx hLfθ hCfθ hμg hLgθ hLgxθ hLgθθ hCgxθ hval with ⟨hlam0, hβ0, hγ0⟩
  rw [validGTStepsizes_iff] at hval
  rcases hval with ⟨⟨hτ0, _, hα0, hα1⟩, hταL, h768, ⟨hlam_lo, _, hlam_var⟩,
    ⟨hβ_lo, _, _⟩, ⟨hγ_lo, hγ1, hγ_var⟩⟩
  set L := LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg
  set Lvs := LvStar Lfθ Cfθ Lgθθ Cgxθ μg
  set Lθs := LThetaStar Cgxθ μg
  set Lx := Lfgx Lfx Cfθ μg Lgxθ
  set Lth := Lfgθ Lfθ Cfθ μg Lgθθ
  set ωθ := omegaTheta μg Lgθ
  set A := Lx + 32 * Cgxθ ^ 2 * Lth / μg ^ 2
  set φ := lyapunovPhi μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ
  set M := boundM Cfθ μg
  have hd₁ : 0 < d₁ := by dsimp only [d₁]; rw [gtD1_def]; positivity
  have hd₂ : 0 < d₂ := by dsimp only [d₂]; rw [gtD2_def]; positivity
  have hd₃ : 0 < d₃ := by dsimp only [d₃]; rw [gtD3_def]; positivity
  have hd₄ : 0 < d₄ := by dsimp only [d₄]; rw [gtD4_def]; positivity
  have hd₅ : 0 < d₅ := by dsimp only [d₅]; rw [gtD5_def]; positivity
  have hd₆ : 0 < d₆ := by dsimp only [d₆]; rw [gtD6_def]; positivity
  set CS : ℝ := 2 * d₄ * γ + d₆ * (4 / (1 - ρ)) * γ ^ 2
  have hCS_eq : CS = 192 * φ * τ * γ ^ 2 * α ^ 2 / (1 - ρ) ^ 4 := by
    dsimp only [CS, d₄, d₆]; rw [gtD4_def, gtD6_def]; field_simp [h1ρ.ne']; ring
  have hCS_le : CS ≤ (1 / 4) * γ * τ * α := by
    rw [hCS_eq, div_le_iff₀ (pow_pos h1ρ 4),
      show 192 * φ * τ * γ ^ 2 * α ^ 2 = (768 * φ * γ * α) * ((1 / 4) * γ * τ * α) by ring]
    exact (mul_le_mul_of_nonneg_right h768 (by positivity)).trans_eq (by ring)
  have hCS_le' : CS ≤ (1 / 4) * τ * α := hCS_le.trans (by
    have := mul_le_mul_of_nonneg_right hγ1.le (by positivity : 0 ≤ (1 / 4) * τ * α)
    linarith only [this])
  have hLx_le_A : Lx ≤ A := by
    dsimp only [A]; linarith only [show 0 ≤ 32 * Cgxθ ^ 2 * Lth / μg ^ 2 by positivity]
  have hA_le_φ : A ≤ φ := by
    dsimp only [φ, A, Lx, Lth, ωθ]; rw [lyapunovPhi_def]
    exact le_mul_of_one_le_right hA.le (le_add_of_nonneg_right (by positivity))
  have hcZb : τ * α / 2 - d₃ * γ = 0 := by
    dsimp only [d₃]; rw [gtD3_def]; field_simp [hγ0.ne']; ring
  have hcZ : d₆ * (4 / (1 - ρ)) * γ ^ 2 - d₄ * γ = 0 := by
    dsimp only [d₄, d₆]; rw [gtD4_def, gtD6_def]; field_simp [h1ρ.ne']; ring
  have hcY : d₅ * (2 * τ * α ^ 2 / (1 - ρ)) - d₆ * ((1 - ρ) / 2) ≤ 0 := by
    have hid : d₅ * (2 * τ * α ^ 2 / (1 - ρ)) - d₆ * ((1 - ρ) / 2) =
        (8 * φ * τ * α ^ 2 / (1 - ρ) ^ 2) * (α - 1) := by
      dsimp only [d₅, d₆]; rw [gtD5_def, gtD6_def]; field_simp [h1ρ.ne']; ring
    rw [hid]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hα1)
  have hω_ne : omegaTheta μg Lgθ ≠ 0 := hω.ne'
  have hcX : d₁ * (4 * Lth * lam / μg) + d₂ * (4 * Lgθ ^ 2 * β / ωθ) +
      2 * d₃ * γ * Lx + CS * Lx - d₅ * (τ * (1 - ρ) / 2) ≤ 0 := by
    have hid : d₁ * (4 * Lth * lam / μg) + d₂ * (4 * Lgθ ^ 2 * β / ωθ) +
        2 * d₃ * γ * Lx - d₅ * (τ * (1 - ρ) / 2) = -φ * τ * α := by
      dsimp only [d₁, d₂, d₃, d₅, φ, A, Lx, Lth, ωθ]
      rw [gtD1_def, gtD2_def, gtD3_def, gtD5_def, lyapunovPhi_def]
      field_simp [hμg.ne', hlam0.ne', hω_ne, hβ0.ne', hγ0.ne', h1ρ.ne']; ring
    have hCSx : CS * Lx ≤ (1 / 4) * φ * τ * α :=
      (mul_le_mul hCS_le' (hLx_le_A.trans hA_le_φ) hLx.le (by positivity)).trans_eq (by ring)
    have hnn : 0 ≤ φ * τ * α := by positivity
    linarith only [hid, hCSx, hnn]
  have hcΘ : d₁ * (4 * Lth * lam / μg) + 2 * d₃ * γ * Lx + CS * Lx - d₂ * (2 * ωθ * β) ≤ 0 := by
    have hid : d₁ * (4 * Lth * lam / μg) + 2 * d₃ * γ * Lx - d₂ * (2 * ωθ * β) = -A * τ * α := by
      dsimp only [d₁, d₂, d₃, A, Lx, Lth, ωθ]; rw [gtD1_def, gtD2_def, gtD3_def]
      field_simp [hμg.ne', hlam0.ne', hω_ne, hβ0.ne', hγ0.ne']; ring
    have hCSθ : CS * Lx ≤ (1 / 4) * A * τ * α :=
      (mul_le_mul hCS_le' hLx_le_A hLx.le (by positivity)).trans_eq (by ring)
    have hnn : 0 ≤ A * τ * α := by positivity
    linarith only [hid, hCSθ, hnn]
  have hcV : 2 * d₃ * γ * (4 * Cgxθ ^ 2) + CS * (4 * Cgxθ ^ 2) +
      4 * d₁ * lam ^ 2 * σgθθ ^ 2 + (2 * d₃ * γ ^ 2 / m) * σgxθ ^ 2 +
      (2 * d₄ * γ ^ 2 + 4 * d₆ / (1 - ρ) * γ ^ 2) * σgxθ ^ 2 - d₁ * (μg * lam) ≤ 0 := by
    have hCτα : 0 ≤ Cgxθ ^ 2 * τ * α := by positivity
    have hid1 : 2 * d₃ * γ * (4 * Cgxθ ^ 2) - d₁ * (μg * lam) = -4 * Cgxθ ^ 2 * τ * α := by
      dsimp only [d₁, d₃]; rw [gtD1_def, gtD3_def]; field_simp [hμg.ne', hlam0.ne', hγ0.ne']; ring
    have hv1 : CS * (4 * Cgxθ ^ 2) ≤ Cgxθ ^ 2 * τ * α :=
      (mul_le_mul_of_nonneg_right hCS_le' (by positivity : 0 ≤ 4 * Cgxθ ^ 2)).trans_eq (by ring)
    have hv2 : 4 * d₁ * lam ^ 2 * σgθθ ^ 2 ≤ Cgxθ ^ 2 * τ * α := by
      rw [show 4 * d₁ * lam ^ 2 * σgθθ ^ 2 = (32 * lam * σgθθ ^ 2 / μg) * (Cgxθ ^ 2 * τ * α) by
        dsimp only [d₁]; rw [gtD1_def]; field_simp [hμg.ne', hlam0.ne']; ring]
      exact (mul_le_mul_of_nonneg_right ((div_le_one hμg).2 hlam_var) hCτα).trans_eq (one_mul _)
    have hv3 : (2 * d₃ * γ ^ 2 / m) * σgxθ ^ 2 ≤ Cgxθ ^ 2 * τ * α := by
      rw [show (2 * d₃ * γ ^ 2 / m) * σgxθ ^ 2 = (γ * σgxθ ^ 2) * (τ * α / m) by
        dsimp only [d₃]; rw [gtD3_def]; field_simp [hγ0.ne', hm_pos.ne']]
      have hdiv : τ * α / m ≤ τ * α := (div_le_iff₀ hm_pos).2 (by
        have := mul_le_mul_of_nonneg_left hm_ge1 (mul_nonneg hτ0.le hα0.le); linarith only [this])
      exact (mul_le_mul hγ_var hdiv (by positivity) (sq_nonneg _)).trans_eq (by ring)
    have hv4 : (2 * d₄ * γ ^ 2 + 4 * d₆ / (1 - ρ) * γ ^ 2) * σgxθ ^ 2 ≤
        (1 / 4) * Cgxθ ^ 2 * τ * α := by
      have hle_CS : 2 * d₄ * γ ^ 2 + 4 * d₆ / (1 - ρ) * γ ^ 2 ≤ CS := by
        dsimp only [CS]
        have h1 : 2 * d₄ * γ ^ 2 ≤ 2 * d₄ * γ := by
          have := mul_le_mul_of_nonneg_left hγ1.le (by positivity : 0 ≤ 2 * d₄ * γ)
          linarith only [this]
        have h2 : 4 * d₆ / (1 - ρ) * γ ^ 2 = d₆ * (4 / (1 - ρ)) * γ ^ 2 := by ring
        linarith only [h1, h2]
      calc (2 * d₄ * γ ^ 2 + 4 * d₆ / (1 - ρ) * γ ^ 2) * σgxθ ^ 2
          ≤ ((1 / 4) * γ * τ * α) * σgxθ ^ 2 :=
            mul_le_mul_of_nonneg_right (hle_CS.trans hCS_le) (sq_nonneg _)
        _ = (1 / 4) * (γ * σgxθ ^ 2) * (τ * α) := by ring
        _ ≤ (1 / 4) * Cgxθ ^ 2 * τ * α := by
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hγ_var (by norm_num : (0 : ℝ) ≤ 1 / 4))
              (mul_nonneg hτ0.le hα0.le)
            linarith only [this]
    linarith only [hid1, hv1, hv2, hv3, hv4, hCτα]
  have hcYbar : d₁ * (6 * Lvs ^ 2 / (μg * lam)) * τ ^ 2 * α ^ 2 +
      d₂ * (2 * Lθs ^ 2 / (ωθ * β)) * τ ^ 2 * α ^ 2 +
      d₃ * (2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2 + d₄ * (2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2 -
      (τ * α / 2) * (1 - τ * α * L) ≤ 0 := by
    have hτα_nn : 0 ≤ τ * α := mul_nonneg hτ0.le hα0.le
    have hy0 : τ * α / 4 ≤ (τ * α / 2) * (1 - τ * α * L) := by
      have := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - τ * α * L by linarith only [hταL])
        (by positivity : 0 ≤ τ * α / 2)
      linarith only [this]
    have hy1 : d₁ * (6 * Lvs ^ 2 / (μg * lam)) * τ ^ 2 * α ^ 2 ≤ (1 / 48) * τ * α := by
      rw [show d₁ * (6 * Lvs ^ 2 / (μg * lam)) * τ ^ 2 * α ^ 2 =
          ((48 * Cgxθ * Lvs / μg * τ * α) ^ 2 / lam ^ 2) * ((1 / 48) * τ * α) by
        dsimp only [d₁]; rw [gtD1_def]; field_simp [hμg.ne', hlam0.ne']; ring]
      exact (mul_le_mul_of_nonneg_right
        ((div_le_one (sq_pos_of_pos hlam0)).2 (pow_le_pow_left₀ (by positivity) hlam_lo 2))
        (by positivity)).trans_eq (one_mul _)
    have hy2 : d₂ * (2 * Lθs ^ 2 / (ωθ * β)) * τ ^ 2 * α ^ 2 ≤ (1 / 18) * τ * α := by
      rw [show d₂ * (2 * Lθs ^ 2 / (ωθ * β)) * τ ^ 2 * α ^ 2 =
          ((6 * Real.sqrt A * Lθs / ωθ * τ * α) ^ 2 / β ^ 2) * ((1 / 18) * τ * α) by
        rw [show (6 * Real.sqrt A * Lθs / ωθ * τ * α) ^ 2 =
            36 * A * Lθs ^ 2 / ωθ ^ 2 * τ ^ 2 * α ^ 2 by
          rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hA.le]; ring]
        dsimp only [d₂, A, Lx, Lth, ωθ]; rw [gtD2_def]; field_simp [hμg.ne', hω_ne, hβ0.ne']; ring]
      exact (mul_le_mul_of_nonneg_right
        ((div_le_one (sq_pos_of_pos hβ0)).2 (pow_le_pow_left₀ (by positivity) hβ_lo 2))
        (by positivity)).trans_eq (one_mul _)
    have hy3 : d₃ * (2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2 ≤ (1 / 16) * τ * α := by
      rw [show d₃ * (2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2 =
          ((4 * L * τ * α) ^ 2 / γ ^ 2) * ((1 / 16) * τ * α) by
        dsimp only [d₃]; rw [gtD3_def]; field_simp [hγ0.ne']; ring]
      exact (mul_le_mul_of_nonneg_right
        ((div_le_one (sq_pos_of_pos hγ0)).2 (pow_le_pow_left₀ (by positivity) hγ_lo 2))
        (by positivity)).trans_eq (one_mul _)
    have hy4 : d₄ * (2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2 ≤ (1 / 48) * τ * α := by
      rw [show d₄ * (2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2 =
          (32 * φ * (4 * L * τ * α) * (τ * α * L) * α / (1 - ρ) ^ 4) * (τ * α) by
        dsimp only [d₄]; rw [gtD4_def]; field_simp [h1ρ.ne', hγ0.ne']; ring]
      have hnum : 32 * φ * (4 * L * τ * α) * (τ * α * L) * α ≤ (1 / 48) * (1 - ρ) ^ 4 := by
        have h1 := mul_le_mul hγ_lo hταL (by positivity) hγ0.le
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 32 * φ)) hα0.le
        have h3 : 32 * φ * (γ * (1 / 2)) * α = (1 / 48) * (768 * φ * γ * α) := by ring
        linarith only [h2, h3, h768]
      exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos h1ρ 4)).2 hnum) hτα_nn).trans_eq
        (by ring)
    linarith only [hy0, hy1, hy2, hy3, hy4, hτα_nn]
  have hnoise : (d₃ * γ ^ 2 / m + d₄ * γ ^ 2 + 2 * d₆ / (1 - ρ) * γ ^ 2) *
        (σfx ^ 2 + 2 * M ^ 2 * σgxθ ^ 2) +
      2 * d₁ * lam ^ 2 * (σfθ ^ 2 + 2 * M ^ 2 * σgθθ ^ 2) + 2 * d₂ * β ^ 2 * σgθ ^ 2 =
      τ * α ^ 2 *
        sigmaGTSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθ σgθθ σgxθ σfθ σfx α β lam γ τ := by
    rw [sigmaGTSq_def]; dsimp only [d₁, d₂, d₃, d₄, d₆, M]
    field_simp [hτ0.ne', hα0.ne', hm_pos.ne', h1ρ.ne']
  have hm1 := mul_le_mul_of_nonneg_left hv hd₁.le
  have hm2 := mul_le_mul_of_nonneg_left hθ hd₂.le
  have hm3 := mul_le_mul_of_nonneg_left hzb hd₃.le
  have hm4 := mul_le_mul_of_nonneg_left hz hd₄.le
  have hm5 := mul_le_mul_of_nonneg_left hx hd₅.le
  have hm6 := mul_le_mul_of_nonneg_left hy hd₆.le
  have hcomb : Φn + d₁ * Vn + d₂ * Θn + d₃ * Zbn + d₄ * Zn + d₅ * Xn + d₆ * Yn ≤
      (Φc + d₁ * V + d₂ * Θ + d₃ * Zb + d₄ * Z + d₅ * X + d₆ * Y) - (τ * α / 2) * G +
      (τ * α / 2 - d₃ * γ) * Zb + (d₆ * (4 / (1 - ρ)) * γ ^ 2 - d₄ * γ) * Z +
      (d₅ * (2 * τ * α ^ 2 / (1 - ρ)) - d₆ * ((1 - ρ) / 2)) * Y +
      (d₁ * (4 * Lth * lam / μg) + d₂ * (4 * Lgθ ^ 2 * β / ωθ) +
        2 * d₃ * γ * Lx + CS * Lx - d₅ * (τ * (1 - ρ) / 2)) * X +
      (d₁ * (4 * Lth * lam / μg) + 2 * d₃ * γ * Lx + CS * Lx - d₂ * (2 * ωθ * β)) * Θ +
      (2 * d₃ * γ * (4 * Cgxθ ^ 2) + CS * (4 * Cgxθ ^ 2) +
        4 * d₁ * lam ^ 2 * σgθθ ^ 2 + (2 * d₃ * γ ^ 2 / m) * σgxθ ^ 2 +
        (2 * d₄ * γ ^ 2 + 4 * d₆ / (1 - ρ) * γ ^ 2) * σgxθ ^ 2 - d₁ * (μg * lam)) * V +
      (d₁ * (6 * Lvs ^ 2 / (μg * lam)) * τ ^ 2 * α ^ 2 +
        d₂ * (2 * Lθs ^ 2 / (ωθ * β)) * τ ^ 2 * α ^ 2 +
        d₃ * (2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2 + d₄ * (2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2 -
        (τ * α / 2) * (1 - τ * α * L)) * Ybar +
      ((d₃ * γ ^ 2 / m + d₄ * γ ^ 2 + 2 * d₆ / (1 - ρ) * γ ^ 2) *
          (σfx ^ 2 + 2 * M ^ 2 * σgxθ ^ 2) +
        2 * d₁ * lam ^ 2 * (σfθ ^ 2 + 2 * M ^ 2 * σgθθ ^ 2) + 2 * d₂ * β ^ 2 * σgθ ^ 2) := by
    refine (show Φn + d₁ * Vn + d₂ * Θn + d₃ * Zbn + d₄ * Zn + d₅ * Xn + d₆ * Yn ≤
        (Φc - (τ * α / 2) * G - (τ * α / 2) * (1 - τ * α * L) * Ybar + (τ * α / 2) * Zb) +
        d₁ * ((1 - μg * lam) * V + (4 * Lth * lam / μg) * X + (4 * Lth * lam / μg) * Θ +
          (6 * Lvs ^ 2 / (μg * lam)) * τ ^ 2 * α ^ 2 * Ybar +
          2 * lam ^ 2 * (σfθ ^ 2 + (2 * M ^ 2 + 2 * V) * σgθθ ^ 2)) +
        d₂ * ((1 - 2 * ωθ * β) * Θ + (4 * Lgθ ^ 2 * β / ωθ) * X +
          (2 * Lθs ^ 2 / (ωθ * β)) * τ ^ 2 * α ^ 2 * Ybar + 2 * β ^ 2 * σgθ ^ 2) +
        d₃ * ((1 - γ) * Zb + 2 * γ * (Lx * X + Lx * Θ + 4 * Cgxθ ^ 2 * V) +
          (2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2 * Ybar +
          (γ ^ 2 / m) * (σfx ^ 2 + (2 * M ^ 2 + 2 * V) * σgxθ ^ 2)) +
        d₄ * ((1 - γ) * Z + 2 * γ * (Lx * X + Lx * Θ + 4 * Cgxθ ^ 2 * V) +
          (2 * L ^ 2 / γ) * τ ^ 2 * α ^ 2 * Ybar +
          γ ^ 2 * (σfx ^ 2 + (2 * M ^ 2 + 2 * V) * σgxθ ^ 2)) +
        d₅ * ((1 - τ * (1 - ρ) / 2) * X + (2 * τ * α ^ 2 / (1 - ρ)) * Y) +
        d₆ * ((1 - (1 - ρ) / 2) * Y +
          (4 / (1 - ρ)) * γ ^ 2 * (Lx * X + Lx * Θ + 4 * Cgxθ ^ 2 * V) +
          (4 / (1 - ρ)) * γ ^ 2 * Z +
          (2 / (1 - ρ)) * γ ^ 2 * (σfx ^ 2 + (2 * M ^ 2 + 2 * V) * σgxθ ^ 2)) by
      linarith only [hdesc, hm1, hm2, hm3, hm4, hm5, hm6]).trans_eq (by dsimp only [CS]; ring)
  rw [hcZb, hcZ, zero_mul, zero_mul, hnoise] at hcomb
  linarith only [hcomb, mul_nonpos_of_nonpos_of_nonneg hcY hY,
    mul_nonpos_of_nonpos_of_nonneg hcX hX, mul_nonpos_of_nonpos_of_nonneg hcΘ hΘ,
    mul_nonpos_of_nonpos_of_nonneg hcV hV, mul_nonpos_of_nonpos_of_nonneg hcYbar hYbar]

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

/-- One-step expected Lyapunov decrease for `LoPA-GT` (`useGT = true`) under `ValidGTStepsizes`. -/
theorem lopaGT_lyapunov_one_step (hm : 0 < m)
    {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ α β lam γ τ : ℝ}
    (hNet : AssNetwork m W ρ) (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (init : LoPAState m n p) (hyz : nodeAvg init.y = nodeAvg init.z)
    (hval : ValidGTStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ)
    (k : ℕ) :
    let st := lopaSeq W oracles true α β lam γ τ sampleVar init k
    let stNext := lopaSeq W oracles true α β lam γ τ sampleVar init (k + 1)
    ∫ ω, gtLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ
        (stNext ω) ∂μ ≤
      ∫ ω, gtLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ
        (st ω) ∂μ -
      (τ * α / 2) * ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
      τ * α ^ 2 *
        sigmaGTSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθ σgθθ σgxθ σfθ σfx α β lam γ τ := by
  intro st stNext
  simp only [gtLyapunov_def]
  set d₁ := gtD1 μg Cgxθ α lam τ
  set d₂ := gtD2 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ α β τ
  set d₃ := gtD3 α γ τ
  set d₄ := gtD4 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α γ τ
  set d₅ := gtD5 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α
  set d₆ := gtD6 μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ α τ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hNet.2.2.2.1.2
  rcases validGTStepsizes_pos hOut.1.1 hOut.1.2.1 hOut.1.2.2 hIn.1.1 hIn.1.2.1
    hIn.1.2.2.1 hIn.1.2.2.2.1 hIn.1.2.2.2.2 hval with ⟨hlam0, hβ0, hγ0⟩
  have hval' := hval
  rw [validGTStepsizes_iff] at hval'
  rcases hval' with ⟨⟨hτ0, hτ1, _, _⟩, _, _, ⟨_, hlam_hi, _⟩, ⟨_, hβ_hi1, hβ_hi2⟩, ⟨_, hγ1, _⟩⟩
  rw [integral_lopaLyapunov_eq hm hOut hIn hStoch true α β lam γ τ init 1 d₁ d₂ d₃ d₄ d₅ d₆
        (k + 1),
      integral_lopaLyapunov_eq hm hOut hIn hStoch true α β lam γ τ init 1 d₁ d₂ d₃ d₄ d₅ d₆ k]
  set Φn := ∫ ω, globalObjective f g (nodeAvg (stNext ω).x) ∂μ
  set Φc := ∫ ω, globalObjective f g (nodeAvg (st ω).x) ∂μ
  set G := ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2 ∂μ
  set Ybar := ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂μ
  set Vn := (1 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
      ‖(stNext ω).v i - vStar (f := f) hIn i (nodeAvg (stNext ω).x)‖ ^ 2 ∂μ
  set V := (1 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
      ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ
  set Θn := (1 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
      ‖(stNext ω).θ i - thetaStar g i (nodeAvg (stNext ω).x)‖ ^ 2 ∂μ
  set Θ := (1 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
      ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 ∂μ
  set Zbn := ∫ ω,
      ‖globalHypergrad (f := f) hIn (nodeAvg (stNext ω).x) - nodeAvg (stNext ω).z‖ ^ 2 ∂μ
  set Zb := ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) - nodeAvg (st ω).z‖ ^ 2 ∂μ
  set Zn := (1 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
      ‖localHypergrad (f := f) hIn i (nodeAvg (stNext ω).x) - (stNext ω).z i‖ ^ 2 ∂μ
  set Z := (1 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
      ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ
  set Xn := (1 / (m : ℝ)) * ∫ ω, ∑ i : Fin m, ‖(stNext ω).x i - nodeAvg (stNext ω).x‖ ^ 2 ∂μ
  set X := (1 / (m : ℝ)) * ∫ ω, ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂μ
  set Yn := (1 / (m : ℝ)) * ∫ ω, ∑ i : Fin m, ‖(stNext ω).y i - nodeAvg (stNext ω).y‖ ^ 2 ∂μ
  set Y := (1 / (m : ℝ)) * ∫ ω, ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2 ∂μ
  have hdesc := le_descent (W := W) hm hNet hOut hIn hStoch true α β lam γ τ init hyz k
  have hv0 := le_vstar_error (W := W) hm hNet hOut hIn hStoch true α β lam γ τ init k hlam0 hlam_hi
  have hθ0 := le_theta_star_error (W := W) hm hNet hOut hIn hStoch true α β lam γ τ init k
    hβ0 hβ_hi1 hβ_hi2
  have hzb0 := le_avg_variance_error (W := W) hm hNet hOut hIn hStoch true α β lam γ τ
    hγ0 hγ1 init k
  have hhg := le_hypergradient_error (W := W) hm hOut hIn hStoch true α β lam γ τ init k
  have hz0 := le_variance_error (W := W) hm hNet hOut hIn hStoch true α β lam γ τ hγ0 hγ1 init k
  have hhgl := le_local_hypergradient_error (W := W) hOut hIn hStoch true α β lam γ τ init k
  have hx0 := le_consensus_error (W := W) hNet hOut hIn hStoch true α β lam γ τ hτ0 hτ1 init k
  have hy0 := le_gradient_error_gt (W := W) hm hNet hOut hIn hStoch α β lam γ τ init k
  dsimp only at hdesc hv0 hθ0 hzb0 hhg hz0 hhgl hx0 hy0
  have hV2 : (2 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
      ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ = 2 * V := by
    dsimp only [V]; ring
  rw [hV2] at hzb0 hz0 hy0
  have hv : Vn ≤ (1 - μg * lam) * V + (4 * Lfgθ Lfθ Cfθ μg Lgθθ * lam / μg) * X +
      (4 * Lfgθ Lfθ Cfθ μg Lgθθ * lam / μg) * Θ +
      (6 * (LvStar Lfθ Cfθ Lgθθ Cgxθ μg) ^ 2 / (μg * lam)) * τ ^ 2 * α ^ 2 * Ybar +
      2 * lam ^ 2 * (σfθ ^ 2 + (2 * (boundM Cfθ μg) ^ 2 + 2 * V) * σgθθ ^ 2) :=
    (mul_le_mul_of_nonneg_left hv0 (by positivity : 0 ≤ 1 / (m : ℝ))).trans_eq
      (by dsimp only [V, X, Θ, Ybar]; field_simp [hm_pos.ne', hIn.1.1.ne', hlam0.ne']; ring)
  have hθ : Θn ≤ (1 - 2 * omegaTheta μg Lgθ * β) * Θ +
      (4 * Lgθ ^ 2 * β / omegaTheta μg Lgθ) * X +
      (2 * (LThetaStar Cgxθ μg) ^ 2 / (omegaTheta μg Lgθ * β)) * τ ^ 2 * α ^ 2 * Ybar +
      2 * β ^ 2 * σgθ ^ 2 :=
    (mul_le_mul_of_nonneg_left hθ0 (by positivity : 0 ≤ 1 / (m : ℝ))).trans_eq (by
      dsimp only [Θ, X, Ybar]; rw [omegaTheta_def]
      field_simp [hm_pos.ne', hIn.1.1.ne', hIn.1.2.1.ne', (add_pos hIn.1.1 hIn.1.2.1).ne', hβ0.ne']
      ring)
  have hzb : Zbn ≤ (1 - γ) * Zb +
      2 * γ * (Lfgx Lfx Cfθ μg Lgxθ * X + Lfgx Lfx Cfθ μg Lgxθ * Θ + 4 * Cgxθ ^ 2 * V) +
      (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 * Ybar +
      (γ ^ 2 / (m : ℝ)) * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 + 2 * V) * σgxθ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hhg (by positivity : 0 ≤ 2 * γ)
    have h2 : (Lfgx Lfx Cfθ μg Lgxθ / m) *
          ∫ ω, ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂μ +
        (Lfgx Lfx Cfθ μg Lgxθ / m) * ∫ ω, ∑ i : Fin m,
          ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
        (4 * Cgxθ ^ 2 / m) * ∫ ω, ∑ i : Fin m,
          ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ =
        Lfgx Lfx Cfθ μg Lgxθ * X + Lfgx Lfx Cfθ μg Lgxθ * Θ + 4 * Cgxθ ^ 2 * V := by
      dsimp only [X, Θ, V]; ring
    rw [h2] at h1; linarith only [hzb0, h1]
  have hz : Zn ≤ (1 - γ) * Z +
      2 * γ * (Lfgx Lfx Cfθ μg Lgxθ * X + Lfgx Lfx Cfθ μg Lgxθ * Θ + 4 * Cgxθ ^ 2 * V) +
      (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 * Ybar +
      γ ^ 2 * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 + 2 * V) * σgxθ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hhgl (by positivity : 0 ≤ 2 * γ)
    have h2 : ∫ ω, ∑ i : Fin m,
          ‖localHypergrad (f := f) hIn i (nodeAvg (stNext ω).x) - (stNext ω).z i‖ ^ 2 ∂μ ≤
        (1 - γ) * ∫ ω, ∑ i : Fin m,
          ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ +
        2 * γ * (Lfgx Lfx Cfθ μg Lgxθ * ∫ ω, ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂μ +
          Lfgx Lfx Cfθ μg Lgxθ * ∫ ω, ∑ i : Fin m,
            ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
          4 * Cgxθ ^ 2 * ∫ ω, ∑ i : Fin m,
            ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) +
        (m : ℝ) * (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 * Ybar +
        (m : ℝ) * γ ^ 2 * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 + 2 * V) * σgxθ ^ 2) := by
      linarith only [hz0, h1]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (m : ℝ))).trans_eq
      (by dsimp only [Z, X, Θ, V, Ybar]; field_simp [hm_pos.ne', hγ0.ne'])
  have hx : Xn ≤ (1 - τ * (1 - ρ) / 2) * X + (2 * τ * α ^ 2 / (1 - ρ)) * Y :=
    (mul_le_mul_of_nonneg_left hx0 (by positivity : 0 ≤ 1 / (m : ℝ))).trans_eq
      (by dsimp only [X, Y]; ring)
  have hy : Yn ≤ (1 - (1 - ρ) / 2) * Y +
      (4 / (1 - ρ)) * γ ^ 2 *
        (Lfgx Lfx Cfθ μg Lgxθ * X + Lfgx Lfx Cfθ μg Lgxθ * Θ + 4 * Cgxθ ^ 2 * V) +
      (4 / (1 - ρ)) * γ ^ 2 * Z +
      (2 / (1 - ρ)) * γ ^ 2 * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 + 2 * V) * σgxθ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hhgl (by positivity : 0 ≤ (4 / (1 - ρ)) * γ ^ 2)
    have h2 : ∫ ω, ∑ i : Fin m, ‖(stNext ω).y i - nodeAvg (stNext ω).y‖ ^ 2 ∂μ ≤
        ((1 + ρ) / 2) * ∫ ω, ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2 ∂μ +
        (4 / (1 - ρ)) * γ ^ 2 *
          (Lfgx Lfx Cfθ μg Lgxθ * ∫ ω, ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂μ +
          Lfgx Lfx Cfθ μg Lgxθ * ∫ ω, ∑ i : Fin m,
            ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
          4 * Cgxθ ^ 2 * ∫ ω, ∑ i : Fin m,
            ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) +
        (4 / (1 - ρ)) * γ ^ 2 * ∫ ω, ∑ i : Fin m,
          ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ +
        (2 / (1 - ρ)) * (m : ℝ) * γ ^ 2 *
          (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 + 2 * V) * σgxθ ^ 2) := by
      linarith only [hy0, h1]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (m : ℝ))).trans_eq
      (by dsimp only [Y, X, Θ, V, Z]; field_simp [hm_pos.ne', h1ρ.ne']; ring)
  have hstep := gt_lyapunov_scalar_step hm hOut.1.1 hOut.1.2.1 hOut.1.2.2 hIn.1.1 hIn.1.2.1
    hIn.1.2.2.1 hIn.1.2.2.2.1 hIn.1.2.2.2.2 hNet.2.2.2.1.2 hval
    (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    hdesc hv hθ hzb hz hx hy
  have hmul_div : ∀ a b : ℝ, a * (1 / (m : ℝ) * b) = a / (m : ℝ) * b := fun _ _ ↦ by ring
  dsimp only [Φn, Φc, G, Vn, V, Θn, Θ, Zbn, Zb, Zn, Z, Xn, X, Yn, Y, d₁, d₂, d₃, d₄, d₅, d₆,
    st, stNext] at hstep ⊢
  simp only [hmul_div] at hstep; simp only [one_mul]; exact hstep

/-- Telescoped convergence bound for `LoPA-GT` (`Theorem 2`, `EQ-TH-2-INQ`, repaired
`V^0 - E[V^{K+1}]`) for any step sizes satisfying `ValidGTStepsizes`. -/
theorem th_2_of_stepsizes (hm : 0 < m)
    {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ α β lam γ τ : ℝ}
    (hNet : AssNetwork m W ρ) (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (init : LoPAState m n p) (hyz : nodeAvg init.y = nodeAvg init.z)
    (hval : ValidGTStepsizes μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθθ σgxθ α β lam γ τ)
    (K : ℕ) :
    let st := lopaSeq W oracles true α β lam γ τ sampleVar init
    (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
        ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st k ω).x)‖ ^ 2 ∂μ ≤
      2 * (gtLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ init -
          ∫ ω, gtLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ
            (st (K + 1) ω) ∂μ) /
        (τ * α * ((K : ℝ) + 1)) +
      2 * α *
        sigmaGTSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθ σgθθ σgxθ σfθ σfx α β lam γ τ := by
  intro st
  have hval' := hval; rw [validGTStepsizes_iff] at hval'
  have hτ0 : 0 < τ := hval'.1.1
  have hα0 : 0 < α := hval'.1.2.2.1
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  let EV : ℕ → ℝ := fun k ↦
    ∫ ω, gtLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ (st k ω) ∂μ
  let σSq : ℝ :=
    sigmaGTSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθ σgθθ σgxθ σfθ σfx α β lam γ τ
  have hsum : (τ * α / 2) * ∑ k ∈ Finset.range (K + 1),
        ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st k ω).x)‖ ^ 2 ∂μ ≤
      (EV 0 - EV (K + 1)) + ((K : ℝ) + 1) * (τ * α ^ 2 * σSq) := by
    calc (τ * α / 2) * ∑ k ∈ Finset.range (K + 1),
            ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st k ω).x)‖ ^ 2 ∂μ
        = ∑ k ∈ Finset.range (K + 1),
            (τ * α / 2) * ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st k ω).x)‖ ^ 2 ∂μ :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range (K + 1), ((EV k - EV (k + 1)) + τ * α ^ 2 * σSq) :=
            Finset.sum_le_sum fun k _ ↦ by
              have h1 := lopaGT_lyapunov_one_step (W := W) hm hNet hOut hIn hStoch init hyz hval k
              dsimp only [EV, σSq, st] at h1 ⊢; linarith only [h1]
      _ = (EV 0 - EV (K + 1)) + ((K : ℝ) + 1) * (τ * α ^ 2 * σSq) := by
            rw [Finset.sum_add_distrib, Finset.sum_range_sub' EV (K + 1), Finset.sum_const,
              Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hEV0 : EV 0 =
      gtLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ init := by
    dsimp only [EV, st]; rw [gtLyapunov_def]
    exact integral_lopaLyapunov_zero (W := W) hIn true α β lam γ τ init 1 _ _ _ _ _ _
  rw [hEV0] at hsum
  have hscale := mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ 2 / (τ * α * ((K : ℝ) + 1)))
  calc (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
          ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st k ω).x)‖ ^ 2 ∂μ
      = 2 / (τ * α * ((K : ℝ) + 1)) * ((τ * α / 2) * ∑ k ∈ Finset.range (K + 1),
          ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st k ω).x)‖ ^ 2 ∂μ) := by
        field_simp [hτ0.ne', hα0.ne', hK1.ne']
    _ ≤ 2 / (τ * α * ((K : ℝ) + 1)) *
          ((gtLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ init -
              EV (K + 1)) +
            ((K : ℝ) + 1) * (τ * α ^ 2 * σSq)) := hscale
    _ = 2 * (gtLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ init -
              EV (K + 1)) /
          (τ * α * ((K : ℝ) + 1)) + 2 * α * σSq := by
        field_simp [hτ0.ne', hα0.ne', hK1.ne']

/-- **Theorem 2** (`TH-2`, `EQ-TH-2-INQ`): under Assumptions 1, 2, 3, and 5 (with no data
heterogeneity assumption), there exist step sizes `α, β, λ, γ, τ` for `LoPA-GT` such that the
telescoped stationarity bound holds for every horizon `K : ℕ`. -/
theorem th_2 (hm : 0 < m) {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hNet : AssNetwork m W ρ) (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (init : LoPAState m n p) (hyz : nodeAvg init.y = nodeAvg init.z) :
    ∃ α β lam γ τ : ℝ, 0 < α ∧ 0 < β ∧ 0 < lam ∧ 0 < γ ∧ 0 < τ ∧ τ < 1 ∧
      ∀ K : ℕ,
        let st := lopaSeq W oracles true α β lam γ τ sampleVar init
        (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
            ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st k ω).x)‖ ^ 2 ∂μ ≤
          2 * (gtLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ init -
              ∫ ω, gtLyapunov (f := f) (Lfx := Lfx) (Lfθ := Lfθ) (Cfθ := Cfθ) hIn ρ α β lam γ τ
                (st (K + 1) ω) ∂μ) /
            (τ * α * ((K : ℝ) + 1)) +
          2 * α *
            sigmaGTSq m μg Lfx Lfθ Lgθ Lgxθ Lgθθ Cfθ Cgxθ ρ σgθ σgθθ σgxθ σfθ σfx α β lam γ τ := by
  obtain ⟨α, β, lam, γ, τ, hval⟩ := exists_validGTStepsizes
    hOut.1.1 hOut.1.2.1 hOut.1.2.2 hIn.1.1 hIn.1.2.1 hIn.1.2.2.1 hIn.1.2.2.2.1 hIn.1.2.2.2.2
    hNet.2.2.2.1.2 (σgθθ := σgθθ) (σgxθ := σgxθ)
  rcases validGTStepsizes_pos hOut.1.1 hOut.1.2.1 hOut.1.2.2 hIn.1.1 hIn.1.2.1
    hIn.1.2.2.1 hIn.1.2.2.2.1 hIn.1.2.2.2.2 hval with ⟨hlam0, hβ0, hγ0⟩
  have hval' := hval; rw [validGTStepsizes_iff] at hval'
  exact ⟨α, β, lam, γ, τ, hval'.1.2.2.1, hβ0, hlam0, hγ0, hval'.1.1, hval'.1.2.1,
    fun K ↦ th_2_of_stepsizes (W := W) hm hNet hOut hIn hStoch init hyz hval K⟩

end Theorem2

end Papers.arxiv_2312_14690
