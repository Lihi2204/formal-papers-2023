module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismaila Baldé, "The oracle property of the
   generalized outcome adaptive lasso", arXiv:2310.00250, https://arxiv.org/abs/2310.00250v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.ConvexArgmin
public import PaperLib.Statistics.LinearModel.AsymptoticOLS
public import Papers.arxiv_2310_00250.Objective

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Generalized Outcome-Adaptive Lasso: Active-Subspace Local Expansion and Asymptotic Normality

Formalizes the active-subspace local perturbation analysis and asymptotic normality step of
Theorem 1 in Ismaila Baldé, *"The oracle property of the
generalized outcome adaptive lasso"*, `arXiv:2310.00250v1` (Section 2, lines 171–247):

1. **Active-subspace rescaled objective and five-term decomposition**: for $b \in \mathbb{R}^{p_0}$,
   $\mathcal{G}_n(b) = \tilde{\ell}_n(\alpha^*_{\mathcal{A}} + n^{-1/2} b, 0)$ and
   $\widehat{\mathcal{W}}_n(b) = \mathcal{G}_n(b) - \mathcal{G}_n(0)
   = R_1^{(n)}(b) + R_2^{(n)}(b) + R_3^{(n)}(b) + R_4^{(n)}(b) + R_5^{(n)}(b)$, matching
   the linear score term, quadratic empirical Fisher term, cubic Taylor remainder, adaptive
   $\ell_1$ perturbation, and $\ell_2$ ridge perturbation.
2. **Uniform quadratic approximation envelope on bounded closed balls**: quantitative bound
   $|\widehat{\mathcal{W}}_n(b) - Q_{\mathbf{F}_{11}, U_n}(b)| \le B_n(R)$ for $\|b\| \le R$, and
   almost-sure / in-probability convergence $B_n(R) \to 0$ under regularity conditions (C.1)–(C.4).
3. **Active-subspace asymptotic normality**: via Hjort–Pollard convex argmin perturbation
   (`ProbabilityTheory.tendstoInDistribution_huber_sandwich_of_convexOn_envelope` and
   `ProbabilityTheory.tendstoInDistribution_information_equality_of_convexOn_envelope`), any
   active-subspace minimizer $\tilde{\alpha}_{n,\mathcal{A}}$ satisfies
   $\sqrt{n}(\tilde{\alpha}_{n,\mathcal{A}} - \alpha^*_{\mathcal{A}}) \xrightarrow{d}
   \mathcal{N}(0, \mathbf{F}_{11}^{-1} \Sigma_{\mathcal{A}} \mathbf{F}_{11}^{-1})$, specializing
   via the binary Bartlett identity to $\mathcal{N}(0, \mathbf{F}_{11}^{-1})$.

## Main declarations

- `Papers.arxiv_2310_00250.goalOutcomeDesignRow`,
  `Papers.arxiv_2310_00250.goalActiveScoreVec`,
  `Papers.arxiv_2310_00250.goalEmpiricalFisher11`,
  `Papers.arxiv_2310_00250.goalLocalObjective`, `Papers.arxiv_2310_00250.goalLocalExcess`,
  `Papers.arxiv_2310_00250.goalLocalTermR1`, `Papers.arxiv_2310_00250.goalLocalTermR2`,
  `Papers.arxiv_2310_00250.goalLocalTermR3`, `Papers.arxiv_2310_00250.goalLocalTermR4`,
  `Papers.arxiv_2310_00250.goalLocalTermR5`,
  `Papers.arxiv_2310_00250.goalLocalExcess_eq_add_five_terms`,
  `Papers.arxiv_2310_00250.goalLocalRemainderEnvelope`,
  `Papers.arxiv_2310_00250.abs_goalLocalExcess_sub_halfQuad_le`.
- `Papers.arxiv_2310_00250.tendstoInDistribution_goalActiveScoreVec`,
  `Papers.arxiv_2310_00250.tendstoInDistribution_oracleActiveGoal_sandwich`,
  `Papers.arxiv_2310_00250.tendstoInDistribution_oracleActiveGoal`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2310.00250v1`):
- Section 2 (, Theorem 1 , lines 171–247, Eq.
  ): definitions of $\mathcal{G}_n(b)$, $\widehat{\mathcal{W}}(b)$, the five-term
  decomposition $R_1^{(n)} + \dots + R_5^{(n)}$, convergence in probability of $R_2^{(n)},
  R_3^{(n)}, R_4^{(n)}, R_5^{(n)}$, CLT for $R_1^{(n)}$, and convex argmin convergence to
  $\mathcal{N}(0, \mathbf{F}_{11}^{-1})$.

## Formalization Notes

- In line 229 of `main.tex`, the proof writes that $j \in \mathcal{A} = \mathcal{C} \cup
  \mathcal{P}$ implies $\alpha_j^* \neq 0$, overlooking pure outcome predictors $j \in \mathcal{P}$
  where $\alpha_j^* = 0$ and $\beta_j^* \neq 0$. Here $R_4^{(n)}(b)$ is bounded via the reverse
  triangle inequality $||\alpha_j^* + b_j / \sqrt{n}| - |\alpha_j^*|| \le |b_j| / \sqrt{n}$, which
  holds identically whether $\alpha_j^* \neq 0$ or $\alpha_j^* = 0$.
- In Condition (C.2) (line 154), the envelope functions $M_1, M_2$ are instantiated directly by
  the uniform logistic bounds $|\phi''(t)| \le 1/4$ and $|\phi'''(t)| \le 1/4$ together with
  finite third covariate moments $X_{0,j} \in L^3(P)$ for $j < p_0$.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2310_00250

/-! ### 1. Active-Subspace Score, Empirical Fisher Block, and Five-Term Local Decomposition -/

section DeterministicLocalExpansion

variable {p₀ p : ℕ}

/-- Single-observation augmented outcome regressor row
$(a, x) \in \mathbb{R}^{\mathrm{Option}(\mathrm{Fin}\,p)}$. -/
def goalOutcomeDesignRow (a : ℝ) (x : Fin p → ℝ) : Option (Fin p) → ℝ :=
  fun o ↦ Option.casesOn o a x

theorem goalOutcomeDesignRow_def (a : ℝ) (x : Fin p → ℝ) :
    goalOutcomeDesignRow a x = fun o ↦ Option.casesOn o a x := rfl

@[simp, grind =]
theorem goalOutcomeDesignRow_none (a : ℝ) (x : Fin p → ℝ) :
    goalOutcomeDesignRow a x none = a := rfl

@[simp, grind =]
theorem goalOutcomeDesignRow_some (a : ℝ) (x : Fin p → ℝ) (j : Fin p) :
    goalOutcomeDesignRow a x (some j) = x j := rfl

/-- Rescaled active-subspace logistic score vector
$U_n^{\mathrm{score}} = n^{-1/2} \sum_{i=0}^{n-1} (a_i - \sigma(x_{i,\mathcal{A}}^{\mathsf{T}}
\alpha^*_{\mathcal{A}})) x_{i,\mathcal{A}} \in \mathbb{R}^{p_0}$. -/
noncomputable def goalActiveScoreVec (hp₀ : p₀ ≤ p) (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (α_star_A : EuclideanSpace ℝ (Fin p₀)) :
    EuclideanSpace ℝ (Fin p₀) :=
  WithLp.toLp 2 fun j : Fin p₀ ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n,
    (a i - Real.sigmoid (∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) *
      X i ⟨j.1, j.2.trans_le hp₀⟩

theorem goalActiveScoreVec_def (hp₀ : p₀ ≤ p) (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (α_star_A : EuclideanSpace ℝ (Fin p₀)) :
    goalActiveScoreVec hp₀ n a X α_star_A = WithLp.toLp 2 fun j : Fin p₀ ↦
      (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n,
        (a i - Real.sigmoid (∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) *
          X i ⟨j.1, j.2.trans_le hp₀⟩ := rfl

@[simp, grind =]
theorem goalActiveScoreVec_apply (hp₀ : p₀ ≤ p) (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (α_star_A : EuclideanSpace ℝ (Fin p₀)) (j : Fin p₀) :
    (goalActiveScoreVec hp₀ n a X α_star_A).ofLp j = (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n,
      (a i - Real.sigmoid (∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) *
        X i ⟨j.1, j.2.trans_le hp₀⟩ := rfl

/-- Empirical active-active Fisher information matrix
$\widehat{\mathbf{F}}_{11, n} = n^{-1} \sum_{i=0}^{n-1} \sigma(\eta_i)(1 - \sigma(\eta_i))
x_{i,\mathcal{A}} x_{i,\mathcal{A}}^{\mathsf{T}}$. -/
noncomputable def goalEmpiricalFisher11 (hp₀ : p₀ ≤ p) (n : ℕ) (X : Matrix (Fin n) (Fin p) ℝ)
    (α_star_A : EuclideanSpace ℝ (Fin p₀)) : Matrix (Fin p₀) (Fin p₀) ℝ :=
  fun j k ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
    Real.sigmoid (∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l) *
      (1 - Real.sigmoid (∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) *
      X i ⟨j.1, j.2.trans_le hp₀⟩ * X i ⟨k.1, k.2.trans_le hp₀⟩

theorem goalEmpiricalFisher11_def (hp₀ : p₀ ≤ p) (n : ℕ) (X : Matrix (Fin n) (Fin p) ℝ)
    (α_star_A : EuclideanSpace ℝ (Fin p₀)) :
    goalEmpiricalFisher11 hp₀ n X α_star_A = fun j k ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      Real.sigmoid (∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l) *
        (1 - Real.sigmoid (∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) *
        X i ⟨j.1, j.2.trans_le hp₀⟩ * X i ⟨k.1, k.2.trans_le hp₀⟩ := rfl

@[simp, grind =]
theorem goalEmpiricalFisher11_apply (hp₀ : p₀ ≤ p) (n : ℕ) (X : Matrix (Fin n) (Fin p) ℝ)
    (α_star_A : EuclideanSpace ℝ (Fin p₀)) (j k : Fin p₀) :
    goalEmpiricalFisher11 hp₀ n X α_star_A j k = (n : ℝ)⁻¹ * ∑ i : Fin n,
      Real.sigmoid (∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l) *
        (1 - Real.sigmoid (∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) *
        X i ⟨j.1, j.2.trans_le hp₀⟩ * X i ⟨k.1, k.2.trans_le hp₀⟩ := rfl

/-- Rescaled active-subspace GOAL objective
$\mathcal{G}_n(b) = \tilde{\ell}_n(\alpha^*_{\mathcal{A}} + n^{-1/2} b, 0)$. -/
noncomputable def goalLocalObjective (hp₀ : p₀ ≤ p) (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (lam₁ lam₂ : ℝ) (w : Fin p → ℝ)
    (α_star_A b : EuclideanSpace ℝ (Fin p₀)) : ℝ :=
  goalObjective n a X lam₁ lam₂ w (goalActiveEmbed hp₀ (α_star_A + (Real.sqrt (n : ℝ))⁻¹ • b))

theorem goalLocalObjective_def (hp₀ : p₀ ≤ p) (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (lam₁ lam₂ : ℝ) (w : Fin p → ℝ)
    (α_star_A b : EuclideanSpace ℝ (Fin p₀)) :
    goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A b =
      goalObjective n a X lam₁ lam₂ w
        (goalActiveEmbed hp₀ (α_star_A + (Real.sqrt (n : ℝ))⁻¹ • b)) := rfl

/-- Centered active-subspace local excess objective
$\widehat{\mathcal{W}}_n(b) = \mathcal{G}_n(b) - \mathcal{G}_n(0)$. -/
noncomputable def goalLocalExcess (hp₀ : p₀ ≤ p) (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (lam₁ lam₂ : ℝ) (w : Fin p → ℝ)
    (α_star_A b : EuclideanSpace ℝ (Fin p₀)) : ℝ :=
  goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A b -
    goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A 0

theorem goalLocalExcess_def (hp₀ : p₀ ≤ p) (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (lam₁ lam₂ : ℝ) (w : Fin p → ℝ)
    (α_star_A b : EuclideanSpace ℝ (Fin p₀)) :
    goalLocalExcess hp₀ n a X lam₁ lam₂ w α_star_A b =
      goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A b -
        goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A 0 := rfl

/-- Global convexity of `goalLocalExcess` on `EuclideanSpace ℝ (Fin p₀)`. -/
theorem convexOn_univ_goalLocalExcess (hp₀ : p₀ ≤ p) (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    {w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j) (α_star_A : EuclideanSpace ℝ (Fin p₀)) :
    ConvexOn ℝ Set.univ (goalLocalExcess hp₀ n a X lam₁ lam₂ w α_star_A) := by
  let L_lin : EuclideanSpace ℝ (Fin p₀) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    (goalActiveEmbedCLM hp₀).toLinearMap.comp ((Real.sqrt (n : ℝ))⁻¹ • LinearMap.id)
  let L_aff : EuclideanSpace ℝ (Fin p₀) →ᵃ[ℝ] EuclideanSpace ℝ (Fin p) :=
    ⟨fun b ↦ goalActiveEmbed hp₀ α_star_A + L_lin b, L_lin, fun b₁ b₂ ↦ by
      simp only [vadd_eq_add, map_add]; abel⟩
  have hconv0 : ConvexOn ℝ Set.univ
      (fun b ↦ goalObjective n a X lam₁ lam₂ w (L_aff b)) :=
    (convexOn_univ_goalObjective n a X hlam₁ hlam₂ hw).comp_affineMap L_aff
  have heq : (fun b ↦ goalObjective n a X lam₁ lam₂ w (L_aff b)) =
      goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A := by
    ext b
    dsimp only [L_aff, L_lin, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
      goalActiveEmbedCLM_apply, goalLocalObjective_def]
    congr 1; ext j
    change (goalActiveEmbed hp₀ α_star_A + goalActiveEmbed hp₀ ((Real.sqrt (n : ℝ))⁻¹ • b)).ofLp j =
      (goalActiveEmbed hp₀ (α_star_A + (Real.sqrt (n : ℝ))⁻¹ • b)).ofLp j
    by_cases hj : j.1 < p₀ <;> simp [hj]
  rw [heq] at hconv0
  refine ⟨hconv0.1, fun x hx y hy c₁ c₂ hc₁ hc₂ h12 ↦ ?_⟩
  have h := hconv0.2 hx hy hc₁ hc₂ h12
  simp only [goalLocalExcess_def, smul_eq_mul] at h ⊢
  calc goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A (c₁ • x + c₂ • y) -
        goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A 0
    _ ≤ (c₁ * goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A x +
          c₂ * goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A y) -
        (c₁ + c₂) * goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A 0 := by
        rw [h12, one_mul]; exact sub_le_sub_right h _
    _ = c₁ * (goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A x -
          goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A 0) +
        c₂ * (goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A y -
          goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A 0) := by ring

/-- Transfer of global minimization on the active subspace to `goalLocalExcess` at
`b_hat = √n • (α_tilde_A - α_star_A)` for `n ≥ 1`. -/
theorem isMinOn_univ_goalLocalExcess_of_isMinOn_active {n : ℕ} (hn : 1 ≤ n) (hp₀ : p₀ ≤ p)
    (a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (lam₁ lam₂ : ℝ) (w : Fin p → ℝ)
    (α_star_A α_tilde_A : EuclideanSpace ℝ (Fin p₀))
    (hmin : IsMinOn (fun α_A : EuclideanSpace ℝ (Fin p₀) ↦
      goalObjective n a X lam₁ lam₂ w (goalActiveEmbed hp₀ α_A)) Set.univ α_tilde_A) :
    IsMinOn (goalLocalExcess hp₀ n a X lam₁ lam₂ w α_star_A) Set.univ
      (Real.sqrt (n : ℝ) • (α_tilde_A - α_star_A)) := by
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hrec : α_star_A + (Real.sqrt (n : ℝ))⁻¹ • (Real.sqrt (n : ℝ) • (α_tilde_A - α_star_A)) =
      α_tilde_A := by
    rw [smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul, add_sub_cancel]
  intro b _
  change goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A
      (Real.sqrt (n : ℝ) • (α_tilde_A - α_star_A)) -
    goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A 0 ≤
    goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A b -
    goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A 0
  refine sub_le_sub_right ?_ _
  rw [goalLocalObjective_def, hrec]
  exact hmin (Set.mem_univ _)

/-- First term $R_1^{(n)}(b) = -\langle U_n^{\mathrm{score}}, b \rangle$ of
$\widehat{\mathcal{W}}_n(b)$. -/
noncomputable def goalLocalTermR1 (hp₀ : p₀ ≤ p) (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (α_star_A b : EuclideanSpace ℝ (Fin p₀)) : ℝ :=
  -inner ℝ (goalActiveScoreVec hp₀ n a X α_star_A) b

/-- Second term $R_2^{(n)}(b) = \frac{1}{2} \langle b, \widehat{\mathbf{F}}_{11,n} b \rangle$
of $\widehat{\mathcal{W}}_n(b)$. -/
noncomputable def goalLocalTermR2 (hp₀ : p₀ ≤ p) (n : ℕ) (X : Matrix (Fin n) (Fin p) ℝ)
    (α_star_A b : EuclideanSpace ℝ (Fin p₀)) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ b ((goalEmpiricalFisher11 hp₀ n X α_star_A).toEuclideanLin b)

/-- Third term $R_3^{(n)}(b)$ (cubic Taylor remainder of the log-likelihood) of
$\widehat{\mathcal{W}}_n(b)$. -/
noncomputable def goalLocalTermR3 (hp₀ : p₀ ≤ p) (n : ℕ) (X : Matrix (Fin n) (Fin p) ℝ)
    (α_star_A b : EuclideanSpace ℝ (Fin p₀)) : ℝ :=
  ∑ i : Fin n,
    let η := ∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l
    let δ := (Real.sqrt (n : ℝ))⁻¹ * ∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * b.ofLp l
    logisticCumulant (η + δ) - logisticCumulant η - Real.sigmoid η * δ -
      (1 / 2 : ℝ) * (Real.sigmoid η * (1 - Real.sigmoid η)) * δ ^ 2

/-- Fourth term $R_4^{(n)}(b)$ (adaptive $\ell_1$ penalty increment) of
$\widehat{\mathcal{W}}_n(b)$. -/
noncomputable def goalLocalTermR4 (hp₀ : p₀ ≤ p) (n : ℕ) (lam₁ : ℝ) (w : Fin p → ℝ)
    (α_star_A b : EuclideanSpace ℝ (Fin p₀)) : ℝ :=
  lam₁ * ∑ j : Fin p₀, w ⟨j.1, j.2.trans_le hp₀⟩ *
    (|α_star_A.ofLp j + (Real.sqrt (n : ℝ))⁻¹ * b.ofLp j| - |α_star_A.ofLp j|)

/-- Fifth term $R_5^{(n)}(b)$ (quadratic $\ell_2$ penalty increment) of
$\widehat{\mathcal{W}}_n(b)$. -/
noncomputable def goalLocalTermR5 (n : ℕ) (lam₂ : ℝ)
    (α_star_A b : EuclideanSpace ℝ (Fin p₀)) : ℝ :=
  lam₂ * ∑ j : Fin p₀,
    (α_star_A.ofLp j * (2 * ((Real.sqrt (n : ℝ))⁻¹ * b.ofLp j)) +
      ((Real.sqrt (n : ℝ))⁻¹ * b.ofLp j) ^ 2)

private lemma dotProduct_goalActiveEmbed (hp₀ : p₀ ≤ p) (x : Fin p → ℝ)
    (u : EuclideanSpace ℝ (Fin p₀)) :
    x ⬝ᵥ (goalActiveEmbed hp₀ u).ofLp =
      ∑ l : Fin p₀, x ⟨l.1, l.2.trans_le hp₀⟩ * u.ofLp l := by
  rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p))
    (fun j : Fin p ↦ j.1 < p₀)]
  have htail : (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ ¬ j.1 < p₀),
      x j * (goalActiveEmbed hp₀ u).ofLp j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  rw [htail, add_zero, ← map_prefixFinEmb_eq_filter hp₀, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_eq : prefixFinEmb hp₀ j = ⟨j.1, j.2.trans_le hp₀⟩ := rfl
  rw [hj_eq, goalActiveEmbed_apply, dite_eq_left j.2]

private lemma sum_goalActiveEmbed_fun (hp₀ : p₀ ≤ p) (g : Fin p → ℝ → ℝ) (hg0 : ∀ j, g j 0 = 0)
    (u : EuclideanSpace ℝ (Fin p₀)) :
    (∑ j : Fin p, g j ((goalActiveEmbed hp₀ u).ofLp j)) =
      ∑ j : Fin p₀, g ⟨j.1, j.2.trans_le hp₀⟩ (u.ofLp j) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p))
    (fun j : Fin p ↦ j.1 < p₀)]
  have htail : (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ ¬ j.1 < p₀),
      g j ((goalActiveEmbed hp₀ u).ofLp j)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2, hg0 j]
  rw [htail, add_zero, ← map_prefixFinEmb_eq_filter hp₀, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_eq : prefixFinEmb hp₀ j = ⟨j.1, j.2.trans_le hp₀⟩ := rfl
  rw [hj_eq, goalActiveEmbed_apply, dite_eq_left j.2]

/-- **Exact five-term decomposition of $\widehat{\mathcal{W}}_n(b)$** (Section 2, Eq. 2):
$\widehat{\mathcal{W}}_n(b) = R_1^{(n)}(b) + R_2^{(n)}(b) + R_3^{(n)}(b) + R_4^{(n)}(b) +
R_5^{(n)}(b)$ for all $n \ge 0$ and $b \in \mathbb{R}^{p_0}$. -/
theorem goalLocalExcess_eq_add_five_terms (hp₀ : p₀ ≤ p) (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (lam₁ lam₂ : ℝ) (w : Fin p → ℝ)
    (α_star_A b : EuclideanSpace ℝ (Fin p₀)) :
    goalLocalExcess hp₀ n a X lam₁ lam₂ w α_star_A b =
      goalLocalTermR1 hp₀ n a X α_star_A b + goalLocalTermR2 hp₀ n X α_star_A b +
        goalLocalTermR3 hp₀ n X α_star_A b + goalLocalTermR4 hp₀ n lam₁ w α_star_A b +
        goalLocalTermR5 n lam₂ α_star_A b := by
  have hsqrt_sq : (Real.sqrt (n : ℝ))⁻¹ ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  let c : ℝ := (Real.sqrt (n : ℝ))⁻¹
  let η : Fin n → ℝ := fun i ↦ ∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l
  let s : Fin n → ℝ := fun i ↦ ∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * b.ofLp l
  have hR1 : goalLocalTermR1 hp₀ n a X α_star_A b =
      ∑ i : Fin n, -a i * (c * s i) -
      ∑ i : Fin n, (-Real.sigmoid (η i)) * (c * s i) := by
    rw [goalLocalTermR1, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm (b.ofLp _)]
    have hterm :
        (∑ j : Fin p₀,
            (goalActiveScoreVec hp₀ n a X α_star_A).ofLp j * b.ofLp j) =
          ∑ j : Fin p₀, ∑ i : Fin n,
            c * ((a i - Real.sigmoid (η i)) * X i ⟨j.1, j.2.trans_le hp₀⟩ * b.ofLp j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [goalActiveScoreVec_apply, c, η]
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hterm, Finset.sum_comm, ← Finset.sum_sub_distrib]
    have hneg : -(∑ i : Fin n, ∑ j : Fin p₀,
        c * ((a i - Real.sigmoid (η i)) * X i ⟨j.1, j.2.trans_le hp₀⟩ * b.ofLp j)) =
        ∑ i : Fin n, -(∑ j : Fin p₀,
          c * ((a i - Real.sigmoid (η i)) * X i ⟨j.1, j.2.trans_le hp₀⟩ * b.ofLp j)) := by
      rw [Finset.sum_neg_distrib]
    rw [hneg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : (∑ j : Fin p₀,
        c * ((a i - Real.sigmoid (η i)) * X i ⟨j.1, j.2.trans_le hp₀⟩ * b.ofLp j)) =
        (a i - Real.sigmoid (η i)) * (c * s i) := by
      dsimp only [s]
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hinner]; ring
  have hR2 : goalLocalTermR2 hp₀ n X α_star_A b =
      ∑ i : Fin n, (1 / 2 : ℝ) *
        (Real.sigmoid (η i) * (1 - Real.sigmoid (η i))) * (c * s i) ^ 2 := by
    rw [goalLocalTermR2, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hterm :
        (∑ j : Fin p₀,
            ((goalEmpiricalFisher11 hp₀ n X α_star_A).toEuclideanLin b).ofLp j * b.ofLp j) =
          ∑ j : Fin p₀, ∑ k : Fin p₀, ∑ i : Fin n,
            (n : ℝ)⁻¹ * (Real.sigmoid (η i) * (1 - Real.sigmoid (η i)) *
              X i ⟨j.1, j.2.trans_le hp₀⟩ * X i ⟨k.1, k.2.trans_le hp₀⟩ * b.ofLp k * b.ofLp j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, goalEmpiricalFisher11_apply, η]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hterm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin p₀)))
      (t := (Finset.univ : Finset (Fin n)))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : (c * s i) ^ 2 = (n : ℝ)⁻¹ * (s i * s i) := by
      dsimp only [c]; rw [mul_pow, hsqrt_sq, sq]
    rw [hsq]
    have hdbl : (∑ j : Fin p₀, ∑ k : Fin p₀,
        (n : ℝ)⁻¹ * (Real.sigmoid (η i) * (1 - Real.sigmoid (η i)) *
          X i ⟨j.1, j.2.trans_le hp₀⟩ * X i ⟨k.1, k.2.trans_le hp₀⟩ * b.ofLp k * b.ofLp j)) =
        (Real.sigmoid (η i) * (1 - Real.sigmoid (η i))) * ((n : ℝ)⁻¹ * (s i * s i)) := by
      dsimp only [s]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc (∑ k : Fin p₀, (n : ℝ)⁻¹ * (Real.sigmoid (η i) * (1 - Real.sigmoid (η i)) *
              X i ⟨j.1, j.2.trans_le hp₀⟩ * X i ⟨k.1, k.2.trans_le hp₀⟩ * b.ofLp k * b.ofLp j))
        _ = (∑ k : Fin p₀, (X i ⟨k.1, k.2.trans_le hp₀⟩ * b.ofLp k) *
              ((Real.sigmoid (η i) * (1 - Real.sigmoid (η i))) *
                ((n : ℝ)⁻¹ * (X i ⟨j.1, j.2.trans_le hp₀⟩ * b.ofLp j)))) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * b.ofLp l) *
              ((Real.sigmoid (η i) * (1 - Real.sigmoid (η i))) *
                ((n : ℝ)⁻¹ * (X i ⟨j.1, j.2.trans_le hp₀⟩ * b.ofLp j))) :=
            (Finset.sum_mul _ _ _).symm
        _ = (Real.sigmoid (η i) * (1 - Real.sigmoid (η i))) *
              ((n : ℝ)⁻¹ * ((∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * b.ofLp l) *
                (X i ⟨j.1, j.2.trans_le hp₀⟩ * b.ofLp j))) := by ring
    rw [hdbl]; ring
  have hobj0 : goalLocalObjective hp₀ n a X lam₁ lam₂ w α_star_A 0 =
      goalObjective n a X lam₁ lam₂ w (goalActiveEmbed hp₀ α_star_A) := by
    rw [goalLocalObjective_def, smul_zero, add_zero]
  rw [goalLocalExcess_def, goalLocalObjective_def, hobj0,
    goalObjective_def, goalObjective_def, propensityNegLogLik_def, propensityNegLogLik_def,
    sum_goalActiveEmbed_fun hp₀ (fun j t ↦ w j * |t|) (by simp),
    sum_goalActiveEmbed_fun hp₀ (fun j t ↦ w j * |t|) (by simp),
    sum_goalActiveEmbed_fun hp₀ (fun _ t ↦ t ^ 2) (by simp),
    sum_goalActiveEmbed_fun hp₀ (fun _ t ↦ t ^ 2) (by simp),
    hR1, hR2, goalLocalTermR3, goalLocalTermR4, goalLocalTermR5]
  set A1 := ∑ i : Fin n, (-a i * (X i ⬝ᵥ (goalActiveEmbed hp₀
    (α_star_A + (Real.sqrt (n : ℝ))⁻¹ • b)).ofLp) +
    logisticCumulant (X i ⬝ᵥ (goalActiveEmbed hp₀
      (α_star_A + (Real.sqrt (n : ℝ))⁻¹ • b)).ofLp))
  set A0 := ∑ i : Fin n, (-a i * (X i ⬝ᵥ (goalActiveEmbed hp₀ α_star_A).ofLp) +
    logisticCumulant (X i ⬝ᵥ (goalActiveEmbed hp₀ α_star_A).ofLp))
  set B1 := lam₁ * ∑ j : Fin p₀, w ⟨j.1, j.2.trans_le hp₀⟩ *
    |(α_star_A + (Real.sqrt (n : ℝ))⁻¹ • b).ofLp j|
  set B0 := lam₁ * ∑ j : Fin p₀, w ⟨j.1, j.2.trans_le hp₀⟩ * |α_star_A.ofLp j|
  set C1 := lam₂ * ∑ j : Fin p₀, ((α_star_A + (Real.sqrt (n : ℝ))⁻¹ • b).ofLp j) ^ 2
  set C0 := lam₂ * ∑ j : Fin p₀, (α_star_A.ofLp j) ^ 2
  have hlog_sum : A1 - A0 =
      (∑ i : Fin n, -a i * (c * s i) -
        ∑ i : Fin n, (-Real.sigmoid (η i)) * (c * s i)) +
      (∑ i : Fin n, (1 / 2 : ℝ) *
        (Real.sigmoid (η i) * (1 - Real.sigmoid (η i))) * (c * s i) ^ 2) +
      ∑ i : Fin n,
        (let η₁ := ∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l
        let δ₁ := (Real.sqrt (n : ℝ))⁻¹ * ∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * b.ofLp l
        logisticCumulant (η₁ + δ₁) - logisticCumulant η₁ - Real.sigmoid η₁ * δ₁ -
          (1 / 2 : ℝ) * (Real.sigmoid η₁ * (1 - Real.sigmoid η₁)) * δ₁ ^ 2) := by
    dsimp only [A1, A0]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [η, s, c]
    rw [dotProduct_goalActiveEmbed, dotProduct_goalActiveEmbed]
    have hlin : (∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ *
        (α_star_A + (Real.sqrt (n : ℝ))⁻¹ • b).ofLp l) =
        (∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l) +
          (Real.sqrt (n : ℝ))⁻¹ * ∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * b.ofLp l := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin]; ring
  have hl1_eq : B1 - B0 =
      lam₁ * ∑ j : Fin p₀, w ⟨j.1, j.2.trans_le hp₀⟩ *
        (|α_star_A.ofLp j + (Real.sqrt (n : ℝ))⁻¹ * b.ofLp j| - |α_star_A.ofLp j|) := by
    dsimp only [B1, B0]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hl2_eq : C1 - C0 =
      lam₂ * ∑ j : Fin p₀, (α_star_A.ofLp j * (2 * ((Real.sqrt (n : ℝ))⁻¹ * b.ofLp j)) +
        ((Real.sqrt (n : ℝ))⁻¹ * b.ofLp j) ^ 2) := by
    dsimp only [C1, C0]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hrearr : A1 + B1 + C1 - (A0 + B0 + C0) = (A1 - A0) + (B1 - B0) + (C1 - C0) := by ring
  rw [hrearr, hlog_sum, hl1_eq, hl2_eq]

private lemma abs_sum_fin_pow_three_le {m : ℕ} (f : Fin m → ℝ) :
    |∑ j : Fin m, f j| ^ 3 ≤ (m : ℝ) ^ 3 * ∑ j : Fin m, |f j| ^ 3 := by
  by_cases hm : IsEmpty (Fin m)
  · simp [Finset.univ_eq_empty]
  · obtain ⟨j₀⟩ := not_isEmpty_iff.mp hm
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
    let M : ℝ := Finset.univ.sup' hne fun j ↦ |f j|
    have hM_nn : 0 ≤ M :=
      (abs_nonneg (f j₀)).trans (Finset.le_sup' (fun j ↦ |f j|) (Finset.mem_univ j₀))
    have hsum_le : |∑ j : Fin m, f j| ≤ (m : ℝ) * M := by
      calc |∑ j : Fin m, f j|
        _ ≤ ∑ j : Fin m, |f j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin m, M :=
          Finset.sum_le_sum fun j _ ↦ Finset.le_sup' (fun k ↦ |f k|) (Finset.mem_univ j)
        _ = (m : ℝ) * M := by simp
    obtain ⟨j_max, _, hj_max⟩ := Finset.exists_mem_eq_sup' hne fun j ↦ |f j|
    have hM_cube : M ^ 3 ≤ ∑ j : Fin m, |f j| ^ 3 := by
      dsimp only [M]; rw [hj_max]
      exact Finset.single_le_sum (fun j _ ↦ pow_nonneg (abs_nonneg (f j)) 3) (Finset.mem_univ j_max)
    calc |∑ j : Fin m, f j| ^ 3
      _ ≤ ((m : ℝ) * M) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hsum_le 3
      _ = (m : ℝ) ^ 3 * M ^ 3 := mul_pow _ _ 3
      _ ≤ (m : ℝ) ^ 3 * ∑ j : Fin m, |f j| ^ 3 := mul_le_mul_of_nonneg_left hM_cube (by positivity)

/-- Uniform closed-ball remainder envelope $B_n(R)$ bounding
$|\widehat{\mathcal{W}}_n(b) - Q_{\mathbf{F}_{11}, U_n}(b)|$ on $\overline{B}(0, R)$. -/
noncomputable def goalLocalRemainderEnvelope (hp₀ : p₀ ≤ p) (n : ℕ) (X : Matrix (Fin n) (Fin p) ℝ)
    (lam₁ lam₂ : ℝ) (w : Fin p → ℝ) (F11 : Matrix (Fin p₀) (Fin p₀) ℝ)
    (α_star_A : EuclideanSpace ℝ (Fin p₀)) (R : ℝ) : ℝ :=
  (1 / 2 : ℝ) * R ^ 2 * ∑ j : Fin p₀, ∑ k : Fin p₀,
      |goalEmpiricalFisher11 hp₀ n X α_star_A j k - F11 j k| +
    ((p₀ : ℝ) ^ 3 * R ^ 3 / 24) * (Real.sqrt (n : ℝ))⁻¹ *
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin p₀, |X i ⟨j.1, j.2.trans_le hp₀⟩| ^ 3) +
    (lam₁ / Real.sqrt (n : ℝ)) * R * ∑ j : Fin p₀, |w ⟨j.1, j.2.trans_le hp₀⟩| +
    (|lam₂| / Real.sqrt (n : ℝ)) * ∑ j : Fin p₀, (2 * |α_star_A.ofLp j| * R + R ^ 2)

/-- **Uniform quadratic approximation bound on `Metric.closedBall 0 R`**:
for all $n \ge 1$, $0 \le \lambda_1$, $0 \le R$, and $\|b\| \le R$,
$|\widehat{\mathcal{W}}_n(b) - Q_{\mathbf{F}_{11}, U_n}(b)| \le B_n(R)$. -/
theorem abs_goalLocalExcess_sub_halfQuad_le {n : ℕ} (hn : 1 ≤ n) (hp₀ : p₀ ≤ p) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁) (lam₂ : ℝ) (w : Fin p → ℝ)
    (F11 : Matrix (Fin p₀) (Fin p₀) ℝ) (α_star_A : EuclideanSpace ℝ (Fin p₀))
    {R : ℝ} (hR : 0 ≤ R) {b : EuclideanSpace ℝ (Fin p₀)}
    (hb : b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p₀)) R) :
    |goalLocalExcess hp₀ n a X lam₁ lam₂ w α_star_A b -
        halfQuadLinearObj F11 (goalActiveScoreVec hp₀ n a X α_star_A) b| ≤
      goalLocalRemainderEnvelope hp₀ n X lam₁ lam₂ w F11 α_star_A R := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hb_norm : ‖b‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
  have hb_coord : ∀ j : Fin p₀, |b.ofLp j| ≤ R := fun j ↦
    (Real.norm_eq_abs (b.ofLp j)).symm.trans_le ((PiLp.norm_apply_le b j).trans hb_norm)
  have hdiff_eq :
      goalLocalExcess hp₀ n a X lam₁ lam₂ w α_star_A b -
        halfQuadLinearObj F11 (goalActiveScoreVec hp₀ n a X α_star_A) b =
      (1 / 2 : ℝ) * inner ℝ b ((goalEmpiricalFisher11 hp₀ n X α_star_A - F11).toEuclideanLin b) +
        goalLocalTermR3 hp₀ n X α_star_A b + goalLocalTermR4 hp₀ n lam₁ w α_star_A b +
        goalLocalTermR5 n lam₂ α_star_A b := by
    rw [goalLocalExcess_eq_add_five_terms hp₀ n, goalLocalTermR1, goalLocalTermR2,
      halfQuadLinearObj_apply, map_sub, LinearMap.sub_apply, inner_sub_right]
    ring
  have hterm2 : |(1 / 2 : ℝ) * inner ℝ b
      ((goalEmpiricalFisher11 hp₀ n X α_star_A - F11).toEuclideanLin b)| ≤
      (1 / 2 : ℝ) * R ^ 2 * ∑ j : Fin p₀, ∑ k : Fin p₀,
        |goalEmpiricalFisher11 hp₀ n X α_star_A j k - F11 j k| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), PiLp.inner_apply, mul_assoc]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.sub_apply]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hinner : ∀ j : Fin p₀,
        |(∑ k : Fin p₀,
            (goalEmpiricalFisher11 hp₀ n X α_star_A j k - F11 j k) * b.ofLp k) * b.ofLp j| ≤
          ∑ k : Fin p₀, |goalEmpiricalFisher11 hp₀ n X α_star_A j k - F11 j k| * R ^ 2 := by
      intro j
      rw [abs_mul, ← Finset.sum_mul]
      have h1 : |∑ k : Fin p₀, (goalEmpiricalFisher11 hp₀ n X α_star_A j k - F11 j k) * b.ofLp k| ≤
          ∑ k : Fin p₀, |goalEmpiricalFisher11 hp₀ n X α_star_A j k - F11 j k| * R :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb_coord k) (abs_nonneg _))
      have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (b.ofLp j))
      have h3 : (∑ k : Fin p₀,
            |goalEmpiricalFisher11 hp₀ n X α_star_A j k - F11 j k| * R) * |b.ofLp j| ≤
          (∑ k : Fin p₀, |goalEmpiricalFisher11 hp₀ n X α_star_A j k - F11 j k|) * R ^ 2 := by
        calc (∑ k : Fin p₀,
              |goalEmpiricalFisher11 hp₀ n X α_star_A j k - F11 j k| * R) * |b.ofLp j|
          _ ≤ (∑ k : Fin p₀, |goalEmpiricalFisher11 hp₀ n X α_star_A j k - F11 j k| * R) * R :=
              mul_le_mul_of_nonneg_left (hb_coord j)
                (Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) hR)
          _ = (∑ k : Fin p₀, |goalEmpiricalFisher11 hp₀ n X α_star_A j k - F11 j k|) * R ^ 2 := by
              rw [← Finset.sum_mul]; ring
      exact h2.trans h3
    calc |∑ j : Fin p₀, (∑ k : Fin p₀,
          (goalEmpiricalFisher11 hp₀ n X α_star_A j k - F11 j k) * b.ofLp k) * b.ofLp j|
      _ ≤ ∑ j : Fin p₀, |(∑ k : Fin p₀,
          (goalEmpiricalFisher11 hp₀ n X α_star_A j k - F11 j k) * b.ofLp k) * b.ofLp j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin p₀, ∑ k : Fin p₀,
          |goalEmpiricalFisher11 hp₀ n X α_star_A j k - F11 j k| * R ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hinner j
      _ = R ^ 2 * ∑ j : Fin p₀, ∑ k : Fin p₀,
          |goalEmpiricalFisher11 hp₀ n X α_star_A j k - F11 j k| := by
        simp_rw [← Finset.sum_mul]; ring
  have hterm3 : |goalLocalTermR3 hp₀ n X α_star_A b| ≤
      ((p₀ : ℝ) ^ 3 * R ^ 3 / 24) * (Real.sqrt (n : ℝ))⁻¹ *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin p₀, |X i ⟨j.1, j.2.trans_le hp₀⟩| ^ 3) := by
    rw [goalLocalTermR3]
    have hsqrt_cube : (Real.sqrt (n : ℝ))⁻¹ ^ 3 = (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ)⁻¹ := by
      have hsq : (Real.sqrt (n : ℝ))⁻¹ ^ 2 = (n : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hn_pos.le]
      calc (Real.sqrt (n : ℝ))⁻¹ ^ 3
        _ = (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ ^ 2 := by ring
        _ = (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ)⁻¹ := by rw [hsq]
    calc |∑ i : Fin n, _|
      _ ≤ ∑ i : Fin n, (1 / 24 : ℝ) *
          |(Real.sqrt (n : ℝ))⁻¹ * ∑ l : Fin p₀, X i ⟨l.1, l.2.trans_le hp₀⟩ * b.ofLp l| ^ 3 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          (abs_logisticCumulant_taylor_quad_le _ _).trans (min_le_right _ _))
      _ ≤ ∑ i : Fin n, (1 / 24 : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ ^ 3 *
          ((p₀ : ℝ) ^ 3 * R ^ 3 * ∑ l : Fin p₀, |X i ⟨l.1, l.2.trans_le hp₀⟩| ^ 3)) := by
        refine Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 24)
        rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos), mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ (Real.sqrt (n : ℝ))⁻¹ ^ 3)
        rw [mul_assoc]
        refine (abs_sum_fin_pow_three_le _).trans
          (mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ (p₀ : ℝ) ^ 3))
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [abs_mul, mul_pow, mul_comm (R ^ 3)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (hb_coord l) 3)
          (by positivity : (0 : ℝ) ≤ |X i ⟨l.1, l.2.trans_le hp₀⟩| ^ 3)
      _ = ((p₀ : ℝ) ^ 3 * R ^ 3 / 24) * (Real.sqrt (n : ℝ))⁻¹ *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ l : Fin p₀, |X i ⟨l.1, l.2.trans_le hp₀⟩| ^ 3) := by
        simp_rw [hsqrt_cube, ← Finset.mul_sum]; ring
  have hterm4 : |goalLocalTermR4 hp₀ n lam₁ w α_star_A b| ≤
      (lam₁ / Real.sqrt (n : ℝ)) * R * ∑ j : Fin p₀, |w ⟨j.1, j.2.trans_le hp₀⟩| := by
    rw [goalLocalTermR4, abs_mul, abs_of_nonneg hlam₁]
    calc lam₁ * |∑ j : Fin p₀, _|
      _ ≤ lam₁ * ∑ j : Fin p₀, |w ⟨j.1, j.2.trans_le hp₀⟩| * ((Real.sqrt (n : ℝ))⁻¹ * R) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ ?_)) hlam₁
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |(|α_star_A.ofLp j + (Real.sqrt (n : ℝ))⁻¹ * b.ofLp j| - |α_star_A.ofLp j|)|
          _ ≤ |(Real.sqrt (n : ℝ))⁻¹ * b.ofLp j| := by
            refine abs_le.mpr ⟨?_, ?_⟩
            · have hrev := abs_sub_abs_le_abs_sub (α_star_A.ofLp j)
                (α_star_A.ofLp j + (Real.sqrt (n : ℝ))⁻¹ * b.ofLp j)
              have hsub : α_star_A.ofLp j -
                  (α_star_A.ofLp j + (Real.sqrt (n : ℝ))⁻¹ * b.ofLp j) =
                  -((Real.sqrt (n : ℝ))⁻¹ * b.ofLp j) := by ring
              rw [hsub, abs_neg] at hrev; linarith
            · simpa only [add_sub_cancel_left] using
                abs_sub_abs_le_abs_sub (α_star_A.ofLp j + (Real.sqrt (n : ℝ))⁻¹ * b.ofLp j)
                  (α_star_A.ofLp j)
          _ = (Real.sqrt (n : ℝ))⁻¹ * |b.ofLp j| := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos)]
          _ ≤ (Real.sqrt (n : ℝ))⁻¹ * R :=
            mul_le_mul_of_nonneg_left (hb_coord j) (inv_nonneg.mpr hsqrt_pos.le)
      _ = (lam₁ / Real.sqrt (n : ℝ)) * R * ∑ j : Fin p₀, |w ⟨j.1, j.2.trans_le hp₀⟩| := by
        rw [← Finset.sum_mul, div_eq_mul_inv]; ring
  have hterm5 : |goalLocalTermR5 n lam₂ α_star_A b| ≤
      (|lam₂| / Real.sqrt (n : ℝ)) * ∑ j : Fin p₀, (2 * |α_star_A.ofLp j| * R + R ^ 2) := by
    rw [goalLocalTermR5, abs_mul]
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
    have hinv_le : (n : ℝ)⁻¹ ≤ (Real.sqrt (n : ℝ))⁻¹ := by
      have hsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        (Real.mul_self_sqrt hn_pos.le).symm
      have hle : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by nlinarith
      exact inv_anti₀ hsqrt_pos hle
    calc |lam₂| * |∑ j : Fin p₀, _|
      _ ≤ |lam₂| * ∑ j : Fin p₀, (Real.sqrt (n : ℝ))⁻¹ * (2 * |α_star_A.ofLp j| * R + R ^ 2) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ ?_)) (abs_nonneg _)
        calc |α_star_A.ofLp j * (2 * ((Real.sqrt (n : ℝ))⁻¹ * b.ofLp j)) +
              ((Real.sqrt (n : ℝ))⁻¹ * b.ofLp j) ^ 2|
          _ ≤ |α_star_A.ofLp j * (2 * ((Real.sqrt (n : ℝ))⁻¹ * b.ofLp j))| +
              |((Real.sqrt (n : ℝ))⁻¹ * b.ofLp j) ^ 2| := abs_add_le _ _
          _ ≤ 2 * |α_star_A.ofLp j| * ((Real.sqrt (n : ℝ))⁻¹ * R) + (n : ℝ)⁻¹ * R ^ 2 := by
            have h1 : |α_star_A.ofLp j * (2 * ((Real.sqrt (n : ℝ))⁻¹ * b.ofLp j))| ≤
                2 * |α_star_A.ofLp j| * ((Real.sqrt (n : ℝ))⁻¹ * R) := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
                abs_of_pos (inv_pos.mpr hsqrt_pos)]
              have := mul_le_mul_of_nonneg_left (hb_coord j)
                (by positivity : (0 : ℝ) ≤ 2 * |α_star_A.ofLp j| * (Real.sqrt (n : ℝ))⁻¹)
              linarith
            have h2 : |((Real.sqrt (n : ℝ))⁻¹ * b.ofLp j) ^ 2| ≤ (n : ℝ)⁻¹ * R ^ 2 := by
              rw [abs_pow, abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos), mul_pow, inv_pow,
                Real.sq_sqrt hn_pos.le]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hb_coord j) 2)
                (inv_nonneg.mpr hn_pos.le)
            linarith
          _ ≤ 2 * |α_star_A.ofLp j| * ((Real.sqrt (n : ℝ))⁻¹ * R) +
              (Real.sqrt (n : ℝ))⁻¹ * R ^ 2 := by nlinarith [sq_nonneg R]
          _ = (Real.sqrt (n : ℝ))⁻¹ * (2 * |α_star_A.ofLp j| * R + R ^ 2) := by ring
      _ = (|lam₂| / Real.sqrt (n : ℝ)) * ∑ j : Fin p₀, (2 * |α_star_A.ofLp j| * R + R ^ 2) := by
        rw [← Finset.mul_sum, div_eq_mul_inv]; ring
  rw [hdiff_eq, goalLocalRemainderEnvelope]
  linarith [
    abs_add_le
      ((1 / 2 : ℝ) * inner ℝ b ((goalEmpiricalFisher11 hp₀ n X α_star_A - F11).toEuclideanLin b) +
        goalLocalTermR3 hp₀ n X α_star_A b + goalLocalTermR4 hp₀ n lam₁ w α_star_A b)
      (goalLocalTermR5 n lam₂ α_star_A b),
    abs_add_le
      ((1 / 2 : ℝ) * inner ℝ b ((goalEmpiricalFisher11 hp₀ n X α_star_A - F11).toEuclideanLin b) +
        goalLocalTermR3 hp₀ n X α_star_A b)
      (goalLocalTermR4 hp₀ n lam₁ w α_star_A b),
    abs_add_le
      ((1 / 2 : ℝ) * inner ℝ b ((goalEmpiricalFisher11 hp₀ n X α_star_A - F11).toEuclideanLin b))
      (goalLocalTermR3 hp₀ n X α_star_A b)]

end DeterministicLocalExpansion

/-! ### 2. Stochastic Convergence and Active-Subspace Asymptotic Normality -/

section StochasticActiveAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p₀ p : ℕ}

private lemma measurable_parsimoniousScoreCoord (hp₀ : p₀ ≤ p)
    (α_star_A : EuclideanSpace ℝ (Fin p₀)) (j : Fin p₀) :
    Measurable (fun q : (Fin p → ℝ) × ℝ ↦
      (q.2 - Real.sigmoid (∑ l : Fin p₀, q.1 ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) *
        q.1 ⟨j.1, j.2.trans_le hp₀⟩) :=
  (measurable_snd.sub (continuous_sigmoid.measurable.comp
    (Finset.measurable_fun_sum Finset.univ fun l _ ↦
      ((measurable_pi_apply (⟨l.1, l.2.trans_le hp₀⟩ : Fin p)).comp measurable_fst).mul
        measurable_const))).mul
    ((measurable_pi_apply (⟨j.1, j.2.trans_le hp₀⟩ : Fin p)).comp measurable_fst)

/-- **Multivariate central limit theorem for `goalActiveScoreVec`**:
under i.i.d. observations $(X_i, A_i)$ with $A_0 \in \{0, 1\}$ $P$-a.s., $X_{0,j} \in L^2(P)$ for
$j < p_0$, and zero mean parsimonious score,
$U_n^{\mathrm{score}} \xrightarrow{d} \mathcal{N}(0, \Sigma_{\mathcal{A}})$. -/
theorem tendstoInDistribution_goalActiveScoreVec {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (hp₀ : p₀ ≤ p)
    {X : ℕ → Ω → Fin p → ℝ} {A : ℕ → Ω → ℝ} {α_star_A : EuclideanSpace ℝ (Fin p₀)}
    {Z : Ω' → EuclideanSpace ℝ (Fin p₀)}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, A i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, A i ω)) (fun ω ↦ (X 0 ω, A 0 ω)) P P)
    (hA_bin : ∀ᵐ ω ∂P, A 0 ω = 0 ∨ A 0 ω = 1)
    (hX_L2 : ∀ j : Fin p₀, MemLp (fun ω ↦ X 0 ω ⟨j.1, j.2.trans_le hp₀⟩) 2 P)
    (hscore_mean : ∀ j : Fin p₀,
      ∫ ω, (A 0 ω - Real.sigmoid (∑ l : Fin p₀,
        X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) *
        X 0 ω ⟨j.1, j.2.trans_le hp₀⟩ ∂P = 0)
    (hZ : HasLaw Z (multivariateGaussian 0
      (parsimoniousScoreCovMatrix hp₀ P (A 0) (X 0) α_star_A.ofLp)) P') :
    TendstoInDistribution
      (fun n ω ↦ goalActiveScoreVec hp₀ n (fun i ↦ A i ω) (streamDesignMatrix X n ω) α_star_A)
      atTop Z (fun _ ↦ P) P' := by
  let Ψ : (Fin p → ℝ) × ℝ → EuclideanSpace ℝ (Fin p₀) := fun q ↦ WithLp.toLp 2 fun j : Fin p₀ ↦
    (q.2 - Real.sigmoid (∑ l : Fin p₀, q.1 ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) *
      q.1 ⟨j.1, j.2.trans_le hp₀⟩
  have hΨ_meas : Measurable Ψ :=
    (WithLp.measurable_toLp 2 _).comp
      (Measurable.of_eval fun j ↦ measurable_parsimoniousScoreCoord hp₀ α_star_A j)
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin p₀) := fun i ω ↦ Ψ (X i ω, A i ω)
  have hscore_Lp : ∀ j : Fin p₀, MemLp (fun ω ↦
      (A 0 ω - Real.sigmoid (∑ l : Fin p₀, X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) *
        X 0 ω ⟨j.1, j.2.trans_le hp₀⟩) 2 P := fun j ↦ by
    have hmeas : AEStronglyMeasurable (fun ω ↦
        (A 0 ω - Real.sigmoid (∑ l : Fin p₀, X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) *
          X 0 ω ⟨j.1, j.2.trans_le hp₀⟩) P :=
      ((measurable_parsimoniousScoreCoord hp₀ α_star_A j).comp_aemeasurable
        (hident 0).aemeasurable_fst).aestronglyMeasurable
    refine (hX_L2 j).norm.mono' hmeas ?_
    filter_upwards [hA_bin] with ω hAω
    have hsig_le := Real.sigmoid_le_one (x := ∑ l : Fin p₀,
      X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)
    have hsig_nonneg := Real.sigmoid_nonneg (x := ∑ l : Fin p₀,
      X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)
    have hs_bd : |A 0 ω - Real.sigmoid (∑ l : Fin p₀,
        X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)| ≤ 1 := by
      obtain h0 | h1 := hAω
      · rw [h0, abs_le]; constructor <;> linarith
      · rw [h1, abs_le]; constructor <;> linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs_bd
  have hU_Lp : MemLp (U 0) 2 P := by
    let e (j : Fin p₀) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin p₀) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 (Pi.single j (1 : ℝ)))
    have hmem : MemLp (fun ω ↦ ∑ j : Fin p₀, e j ((A 0 ω - Real.sigmoid (∑ l : Fin p₀,
        X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) *
        X 0 ω ⟨j.1, j.2.trans_le hp₀⟩)) 2 P :=
      memLp_finsetSum Finset.univ fun j _ ↦ (e j).comp_memLp' (hscore_Lp j)
    have hU_eq : U 0 = fun ω ↦ ∑ j : Fin p₀, e j ((A 0 ω - Real.sigmoid (∑ l : Fin p₀,
        X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) *
        X 0 ω ⟨j.1, j.2.trans_le hp₀⟩) := by
      ext ω k
      change _ = (∑ j : Fin p₀, e j _).ofLp k
      rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [e, U, Ψ]
    exact hU_eq ▸ hmem
  have hU_mean : ∫ ω, U 0 ω ∂P = 0 := by
    ext j
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm
      (hU_Lp.integrable one_le_two)
    change EuclideanSpace.proj (𝕜 := ℝ) j (∫ ω, U 0 ω ∂P) = 0
    rw [← hproj]; exact hscore_mean j
  have hcov_eq : TauCeti.covMatrix (P.map (U 0)) =
      parsimoniousScoreCovMatrix hp₀ P (A 0) (X 0) α_star_A.ofLp := by
    ext j k; rw [covMatrix_map_apply hU_Lp j k, covariance]
    change ∫ ω, (U 0 ω j - ∫ ω', U 0 ω' j ∂P) * (U 0 ω k - ∫ ω', U 0 ω' k ∂P) ∂P = _
    rw [hscore_mean j, hscore_mean k]
    simp only [U, Ψ, parsimoniousScoreCovMatrix_apply, sub_zero]
    congr 1; ext ω; ring
  have hraw := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (X := U) (hindep.comp (fun _ ↦ Ψ) (fun _ ↦ hΨ_meas))
    (fun i ↦ (hident i).comp hΨ_meas) hU_Lp (hcov_eq ▸ hZ)
  have hseq_eq : (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, U i ω) =
      fun n ω ↦ goalActiveScoreVec hp₀ n (fun i ↦ A i ω) (streamDesignMatrix X n ω) α_star_A := by
    ext n ω j
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      goalActiveScoreVec_apply, streamDesignMatrix_apply, U, Ψ]
    congr 1; exact (Fin.sum_univ_eq_sum_range _ n).symm
  simpa only [hU_mean, smul_zero, sub_zero, hseq_eq] using hraw

omit [IsProbabilityMeasure P] in
private lemma ae_tendsto_goalLocalRemainderEnvelope (hp₀ : p₀ ≤ p)
    {X : ℕ → Ω → Fin p → ℝ} {A Y : ℕ → Ω → ℝ}
    {β_A_star : ℝ} {β_star : Fin p → ℝ} {γ : ℝ} {lam₁ lam₂ : ℕ → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, A i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, A i ω, Y i ω))
      (fun ω ↦ (X 0 ω, A 0 ω, Y 0 ω)) P P)
    (hΓ_out : (designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω))).PosDef)
    (hLp_out : ∀ k : Option (Fin p),
      MemLp (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) 2 P)
    (hint_out : ∀ k : Option (Fin p),
      Integrable (fun ω ↦ (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) P)
    (horth_out : ∀ k : Option (Fin p),
      ∫ ω, (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k ∂P = 0)
    (hX_L3 : ∀ j : Fin p₀, MemLp (fun ω ↦ X 0 ω ⟨j.1, j.2.trans_le hp₀⟩) 3 P)
    (hβ_act : ∀ j : Fin p₀, β_star ⟨j.1, j.2.trans_le hp₀⟩ ≠ 0)
    (hlam₁_rate : Tendsto (fun n : ℕ ↦ lam₁ n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    (hlam₂_rate : Tendsto (fun n : ℕ ↦ lam₂ n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    (α_star_A : EuclideanSpace ℝ (Fin p₀)) (R : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ goalLocalRemainderEnvelope hp₀ n (streamDesignMatrix X n ω)
      (lam₁ n) (lam₂ n)
      (goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω) (streamDesignMatrix X n ω))
      (parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp) α_star_A R) atTop (𝓝 0) := by
  have hindep_X : Pairwise fun i j ↦ IndepFun (X i) (X j) P :=
    fun i j hne ↦ (hindep.indepFun hne).comp measurable_fst measurable_fst
  have hident_X : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦ (hident i).comp measurable_fst
  have hfish_slln : ∀ᵐ ω ∂P, ∀ j k : Fin p₀,
      Tendsto (fun n : ℕ ↦ goalEmpiricalFisher11 hp₀ n (streamDesignMatrix X n ω) α_star_A j k)
        atTop (𝓝 (parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp j k)) := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro k
    let φ : (Fin p → ℝ) → ℝ := fun x ↦
      Real.sigmoid (∑ l : Fin p₀, x ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l) *
        (1 - Real.sigmoid (∑ l : Fin p₀, x ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) *
        x ⟨j.1, j.2.trans_le hp₀⟩ * x ⟨k.1, k.2.trans_le hp₀⟩
    have hφ_meas : Measurable φ := by
      have hsig : Measurable (fun x : Fin p → ℝ ↦
          Real.sigmoid (∑ l : Fin p₀, x ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) :=
        continuous_sigmoid.measurable.comp (Finset.measurable_fun_sum Finset.univ fun l _ ↦
          (measurable_pi_apply (⟨l.1, l.2.trans_le hp₀⟩ : Fin p)).mul_const _)
      exact ((hsig.mul (measurable_const.sub hsig)).mul
        (measurable_pi_apply (⟨j.1, j.2.trans_le hp₀⟩ : Fin p))).mul
        (measurable_pi_apply (⟨k.1, k.2.trans_le hp₀⟩ : Fin p))
    have hφ_int : Integrable (fun ω ↦ φ (X 0 ω)) P := by
      have hX2_j := (hLp_out (some ⟨j.1, j.2.trans_le hp₀⟩))
      have hX2_k := (hLp_out (some ⟨k.1, k.2.trans_le hp₀⟩))
      refine (hX2_j.integrable_mul hX2_k).norm.mono'
        ((hφ_meas.comp_aemeasurable (hident_X 0).aemeasurable_fst).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      simp only [φ, goalOutcomeDesignRow, Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      have hs := sigmoid_mul_one_sub_mem_Ioc
        (∑ l : Fin p₀, X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)
      rw [← abs_mul, abs_of_pos hs.1, mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (hs.2.trans (by norm_num))
    filter_upwards [strong_law_ae_real (fun i ω ↦ φ (X i ω)) hφ_int
      (fun i₁ i₂ hne ↦ (hindep_X hne).comp hφ_meas hφ_meas)
      (fun i ↦ (hident_X i).comp hφ_meas)] with ω hω
    rw [← parsimoniousFisherMatrix_apply (hp₀ := hp₀)] at hω
    refine hω.congr fun n ↦ ?_
    simp only [goalEmpiricalFisher11_apply, streamDesignMatrix_apply, div_eq_inv_mul]
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ φ (X i ω)) n]
  have hcube_slln : ∀ᵐ ω ∂P, ∀ j : Fin p₀,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        |X i ω ⟨j.1, j.2.trans_le hp₀⟩| ^ 3) atTop
        (𝓝 (∫ ω', |X 0 ω' ⟨j.1, j.2.trans_le hp₀⟩| ^ 3 ∂P)) := by
    rw [ae_all_iff]; intro j
    let ψ : (Fin p → ℝ) → ℝ := fun x ↦ |x ⟨j.1, j.2.trans_le hp₀⟩| ^ 3
    have hψ_meas : Measurable ψ :=
      (continuous_abs.measurable.comp
        (measurable_pi_apply (⟨j.1, j.2.trans_le hp₀⟩ : Fin p) :
          Measurable fun x : Fin p → ℝ ↦ x ⟨j.1, j.2.trans_le hp₀⟩)).pow_const 3
    have hψ_int : Integrable (fun ω ↦ ψ (X 0 ω)) P :=
      (hX_L3 j).integrable_norm_rpow (by norm_num) (by norm_num) |>.congr
        (Eventually.of_forall fun ω ↦ by simp [ψ, Real.norm_eq_abs])
    filter_upwards [strong_law_ae_real (fun i ω ↦ ψ (X i ω)) hψ_int
      (fun i₁ i₂ hne ↦ (hindep_X hne).comp hψ_meas hψ_meas)
      (fun i ↦ (hident_X i).comp hψ_meas)] with ω hω
    refine hω.congr fun n ↦ ?_
    simp only [div_eq_inv_mul]
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ ψ (X i ω)) n]
  let Z_out : ℕ → Ω → Option (Fin p) → ℝ := fun i ω ↦ goalOutcomeDesignRow (A i ω) (X i ω)
  let θ_out : Option (Fin p) → ℝ := fun o ↦ Option.casesOn o β_A_star β_star
  let Φ_ZY : (Fin p → ℝ) × ℝ × ℝ → (Option (Fin p) → ℝ) × ℝ :=
    fun t ↦ (goalOutcomeDesignRow t.2.1 t.1, t.2.2)
  have hΦ_ZY : Measurable Φ_ZY := by
    refine (Measurable.of_eval fun o ↦ ?_).prodMk measurable_snd.snd
    cases o with
    | none => exact measurable_snd.fst
    | some j => exact (measurable_pi_apply j).comp measurable_fst
  have hindep_ZY : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Z_out i ω, Y i ω)) (fun ω ↦ (Z_out j ω, Y j ω)) P :=
    fun i j hne ↦ (hindep.indepFun hne).comp hΦ_ZY hΦ_ZY
  have hident_ZY : ∀ i,
      IdentDistrib (fun ω ↦ (Z_out i ω, Y i ω)) (fun ω ↦ (Z_out 0 ω, Y 0 ω)) P P :=
    fun i ↦ (hident i).comp hΦ_ZY
  have hw_slln : ∀ᵐ ω ∂P, ∀ j : Fin p₀,
      Tendsto (fun n : ℕ ↦ goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
        (streamDesignMatrix X n ω) ⟨j.1, j.2.trans_le hp₀⟩) atTop
        (𝓝 (|β_star ⟨j.1, j.2.trans_le hp₀⟩| ^ (-γ))) := by
    rw [ae_all_iff]; intro j
    filter_upwards [ae_tendsto_abs_streamOlsEstimate_rpow_neg hindep_ZY hident_ZY hΓ_out hLp_out
      hint_out horth_out (j := some ⟨j.1, j.2.trans_le hp₀⟩) (hβ_act j) γ] with ω hω
    refine hω.congr fun n ↦ ?_
    simp only [goalAdaptiveWeights_def, goalOlsCovariate_def, streamOlsEstimate_def]
    have hdes : streamDesignMatrix Z_out n ω =
        goalOutcomeDesign n (fun i ↦ A i ω) (streamDesignMatrix X n ω) := by
      ext i o; cases o <;> simp [streamDesignMatrix_apply, Z_out, goalOutcomeDesignRow]
    rw [hdes, streamResponseVec_def]
  have hsqrt_tendsto : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop |>.congr fun n ↦ by
        simp only [Function.comp_apply, Real.sqrt_eq_rpow])
  filter_upwards [hfish_slln, hcube_slln, hw_slln] with ω hfish hcube hw
  have h1 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * R ^ 2 * ∑ j : Fin p₀, ∑ k : Fin p₀,
      |goalEmpiricalFisher11 hp₀ n (streamDesignMatrix X n ω) α_star_A j k -
        parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp j k|) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = (1 / 2 : ℝ) * R ^ 2 * ∑ _ : Fin p₀, ∑ _ : Fin p₀, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_finsetSum Finset.univ fun k _ ↦ ?_)
    simpa only [sub_self, abs_zero] using
      ((hfish j k).sub_const (parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp j k)).abs
  have h2 : Tendsto (fun n : ℕ ↦ ((p₀ : ℝ) ^ 3 * R ^ 3 / 24) * (Real.sqrt (n : ℝ))⁻¹ *
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin p₀,
        |streamDesignMatrix X n ω i ⟨j.1, j.2.trans_le hp₀⟩| ^ 3)) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin p₀,
        |streamDesignMatrix X n ω i ⟨j.1, j.2.trans_le hp₀⟩| ^ 3) atTop
        (𝓝 (∑ j : Fin p₀, ∫ ω', |X 0 ω' ⟨j.1, j.2.trans_le hp₀⟩| ^ 3 ∂P)) := by
      refine (tendsto_finsetSum Finset.univ fun j _ ↦ hcube j).congr fun n ↦ ?_
      simp only [streamDesignMatrix_apply]
      rw [Finset.sum_comm, Finset.mul_sum]
    simpa only [mul_zero, zero_mul] using
      (tendsto_const_nhds.mul hsqrt_tendsto).mul hsum_lim
  have h3 : Tendsto (fun n : ℕ ↦ (lam₁ n / Real.sqrt (n : ℝ)) * R * ∑ j : Fin p₀,
      |goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
        (streamDesignMatrix X n ω) ⟨j.1, j.2.trans_le hp₀⟩|) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ j : Fin p₀,
        |goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
          (streamDesignMatrix X n ω) ⟨j.1, j.2.trans_le hp₀⟩|) atTop
        (𝓝 (∑ j : Fin p₀, |(|β_star ⟨j.1, j.2.trans_le hp₀⟩| ^ (-γ))|)) :=
      tendsto_finsetSum Finset.univ fun j _ ↦ (hw j).abs
    simpa only [zero_mul] using (hlam₁_rate.mul tendsto_const_nhds).mul hsum_lim
  have h4 : Tendsto (fun n : ℕ ↦ (|lam₂ n| / Real.sqrt (n : ℝ)) *
      ∑ j : Fin p₀, (2 * |α_star_A.ofLp j| * R + R ^ 2)) atTop (𝓝 0) := by
    have habs_rate : Tendsto (fun n : ℕ ↦ |lam₂ n| / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      simpa only [abs_zero, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)] using hlam₂_rate.abs
    simpa only [zero_mul] using habs_rate.mul tendsto_const_nhds
  simpa only [add_zero, goalLocalRemainderEnvelope] using ((h1.add h2).add h3).add h4

private lemma abs_goalLocalExcess_sub_halfQuad_zero_le (hp₀ : p₀ ≤ p) (a : Fin 0 → ℝ)
    (X : Matrix (Fin 0) (Fin p) ℝ) (lam₁ lam₂ : ℝ) (w : Fin p → ℝ)
    (F11 : Matrix (Fin p₀) (Fin p₀) ℝ) (α_star_A : EuclideanSpace ℝ (Fin p₀))
    {R : ℝ} (hR : 0 < R) {b : EuclideanSpace ℝ (Fin p₀)}
    (hb : b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p₀)) R) :
    |goalLocalExcess hp₀ 0 a X lam₁ lam₂ w α_star_A b -
        halfQuadLinearObj F11 (goalActiveScoreVec hp₀ 0 a X α_star_A) b| ≤
      goalLocalRemainderEnvelope hp₀ 0 X lam₁ lam₂ w F11 α_star_A R := by
  have hW0 : goalLocalExcess hp₀ 0 a X lam₁ lam₂ w α_star_A b = 0 := by
    simp [goalLocalExcess_def, goalLocalObjective_def]
  have hU0 : goalActiveScoreVec hp₀ 0 a X α_star_A = 0 := by
    ext j; simp [goalActiveScoreVec_apply]
  have hb_norm : ‖b‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
  have hb_coord : ∀ j : Fin p₀, |b.ofLp j| ≤ R := fun j ↦
    (Real.norm_eq_abs (b.ofLp j)).symm.trans_le ((PiLp.norm_apply_le b j).trans hb_norm)
  have hq_le : |halfQuadLinearObj F11 0 b| ≤
      (1 / 2 : ℝ) * R ^ 2 * ∑ j : Fin p₀, ∑ k : Fin p₀, |0 - F11 j k| := by
    rw [halfQuadLinearObj_apply, inner_zero_left, sub_zero, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), PiLp.inner_apply, mul_assoc]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, zero_sub, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hinner : ∀ j : Fin p₀,
        |(∑ k : Fin p₀, F11 j k * b.ofLp k) * b.ofLp j| ≤ ∑ k : Fin p₀, |F11 j k| * R ^ 2 := by
      intro j
      rw [abs_mul, ← Finset.sum_mul]
      have h1 : |∑ k : Fin p₀, F11 j k * b.ofLp k| ≤ ∑ k : Fin p₀, |F11 j k| * R :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb_coord k) (abs_nonneg _))
      have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (b.ofLp j))
      have h3 : (∑ k : Fin p₀, |F11 j k| * R) * |b.ofLp j| ≤
          (∑ k : Fin p₀, |F11 j k|) * R ^ 2 := by
        calc (∑ k : Fin p₀, |F11 j k| * R) * |b.ofLp j|
          _ ≤ (∑ k : Fin p₀, |F11 j k| * R) * R :=
              mul_le_mul_of_nonneg_left (hb_coord j)
                (Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg (F11 j k)) hR.le)
          _ = (∑ k : Fin p₀, |F11 j k|) * R ^ 2 := by
              rw [← Finset.sum_mul]; ring
      exact h2.trans h3
    calc |∑ j : Fin p₀, (∑ k : Fin p₀, F11 j k * b.ofLp k) * b.ofLp j|
      _ ≤ ∑ j : Fin p₀, |(∑ k : Fin p₀, F11 j k * b.ofLp k) * b.ofLp j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin p₀, ∑ k : Fin p₀, |F11 j k| * R ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hinner j
      _ = R ^ 2 * ∑ j : Fin p₀, ∑ k : Fin p₀, |F11 j k| := by
        simp_rw [← Finset.sum_mul]; ring
  have hfish0 : ∀ j k : Fin p₀, goalEmpiricalFisher11 hp₀ 0 X α_star_A j k = 0 := fun j k ↦ by
    simp [goalEmpiricalFisher11_apply]
  rw [hW0, hU0, zero_sub, abs_neg]
  refine hq_le.trans ?_
  simp only [goalLocalRemainderEnvelope, hfish0, Nat.cast_zero, inv_zero,
    Real.sqrt_zero, mul_zero, zero_mul, div_zero, add_zero, le_rfl]

private lemma measurable_goalEmpiricalFisher11_entry (hp₀ : p₀ ≤ p) (n : ℕ)
    (α_star_A : EuclideanSpace ℝ (Fin p₀)) (j k : Fin p₀) :
    Measurable (fun s : Fin n → (Fin p → ℝ) × ℝ × ℝ ↦
      goalEmpiricalFisher11 hp₀ n (Matrix.of fun i j ↦ (s i).1 j) α_star_A j k) := by
  have hX_m (i : Fin n) (col : Fin p) :
      Measurable (fun s : Fin n → (Fin p → ℝ) × ℝ × ℝ ↦ (s i).1 col) :=
    (measurable_pi_apply col).comp (measurable_fst.comp (measurable_pi_apply i))
  simp only [goalEmpiricalFisher11_apply]
  refine (Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_).const_mul _
  have hsig : Measurable (fun s : Fin n → (Fin p → ℝ) × ℝ × ℝ ↦
      Real.sigmoid (∑ l : Fin p₀,
        (s i).1 ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) :=
    continuous_sigmoid.measurable.comp (Finset.measurable_fun_sum Finset.univ fun l _ ↦
      (hX_m i _).mul measurable_const)
  exact ((hsig.mul (measurable_const.sub hsig)).mul (hX_m i _)).mul (hX_m i _)

private lemma measurable_goalAdaptiveWeight_entry (γ : ℝ) (n : ℕ) (col : Fin p) :
    Measurable (fun s : Fin n → (Fin p → ℝ) × ℝ × ℝ ↦
      goalAdaptiveWeights γ n (fun i ↦ (s i).2.2) (fun i ↦ (s i).2.1)
        (Matrix.of fun i j ↦ (s i).1 j) col) := by
  have hX_m (i : Fin n) (c : Fin p) :
      Measurable (fun s : Fin n → (Fin p → ℝ) × ℝ × ℝ ↦ (s i).1 c) :=
    (measurable_pi_apply c).comp (measurable_fst.comp (measurable_pi_apply i))
  have hA_m (i : Fin n) :
      Measurable (fun s : Fin n → (Fin p → ℝ) × ℝ × ℝ ↦ (s i).2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i))
  have hY_m (i : Fin n) :
      Measurable (fun s : Fin n → (Fin p → ℝ) × ℝ × ℝ ↦ (s i).2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i))
  have hG : Measurable (fun s : Fin n → (Fin p → ℝ) × ℝ × ℝ ↦
      gramMatrix (goalOutcomeDesign n (fun i ↦ (s i).2.1)
        (Matrix.of fun i j ↦ (s i).1 j))) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ by
      simp only [gramMatrix_apply]
      refine Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_
      have hent (o : Option (Fin p)) : Measurable (fun s : Fin n → (Fin p → ℝ) × ℝ × ℝ ↦
          goalOutcomeDesign n (fun i ↦ (s i).2.1) (Matrix.of fun i j ↦ (s i).1 j) i o) := by
        cases o with
        | none => exact hA_m i
        | some c' => exact hX_m i c'
      exact (hent r).mul (hent c)
  have hGinv := (TauCeti.measurable_matrix_inv).comp hG
  have hXty (c : Option (Fin p)) : Measurable (fun s : Fin n → (Fin p → ℝ) × ℝ × ℝ ↦
      ((goalOutcomeDesign n (fun i ↦ (s i).2.1) (Matrix.of fun i j ↦ (s i).1 j))ᵀ *ᵥ
        fun i ↦ (s i).2.2) c) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_
    cases c with
    | none => exact (hA_m i).mul (hY_m i)
    | some c' => exact (hX_m i c').mul (hY_m i)
  have hcov : Measurable (fun s : Fin n → (Fin p → ℝ) × ℝ × ℝ ↦
      goalOlsCovariate n (fun i ↦ (s i).2.2) (fun i ↦ (s i).2.1)
        (Matrix.of fun i j ↦ (s i).1 j) col) := by
    have heq : (fun s : Fin n → (Fin p → ℝ) × ℝ × ℝ ↦
        goalOlsCovariate n (fun i ↦ (s i).2.2) (fun i ↦ (s i).2.1)
          (Matrix.of fun i j ↦ (s i).1 j) col) =
        fun s ↦ ∑ c : Option (Fin p),
          (gramMatrix (goalOutcomeDesign n (fun i ↦ (s i).2.1)
            (Matrix.of fun i j ↦ (s i).1 j)))⁻¹ (some col) c *
          ((goalOutcomeDesign n (fun i ↦ (s i).2.1)
            (Matrix.of fun i j ↦ (s i).1 j))ᵀ *ᵥ fun i ↦ (s i).2.2) c := by
      ext s
      simp only [goalOlsCovariate_def, multipleOlsEstimate_def, Matrix.mulVec, dotProduct]
    rw [heq]
    exact Finset.measurable_fun_sum Finset.univ fun c _ ↦
      (Matrix.measurable_apply.comp hGinv).mul (hXty c)
  simp only [goalAdaptiveWeights_def]
  exact (continuous_abs.measurable.pow_const (-γ)).comp hcov

private lemma measurable_goalLocalRemainderEnvelope (hp₀ : p₀ ≤ p) (n : ℕ)
    (γ lam₁ lam₂ : ℝ) (F11 : Matrix (Fin p₀) (Fin p₀) ℝ)
    (α_star_A : EuclideanSpace ℝ (Fin p₀)) (R : ℝ) :
    Measurable (fun s : Fin n → (Fin p → ℝ) × ℝ × ℝ ↦
      goalLocalRemainderEnvelope hp₀ n (Matrix.of fun i j ↦ (s i).1 j) lam₁ lam₂
        (goalAdaptiveWeights γ n (fun i ↦ (s i).2.2) (fun i ↦ (s i).2.1)
          (Matrix.of fun i j ↦ (s i).1 j)) F11 α_star_A R) := by
  have hX_m (i : Fin n) (j : Fin p) :
      Measurable (fun s : Fin n → (Fin p → ℝ) × ℝ × ℝ ↦ (s i).1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp (measurable_pi_apply i))
  have h1 : Measurable (fun s : Fin n → (Fin p → ℝ) × ℝ × ℝ ↦
      (1 / 2 : ℝ) * R ^ 2 * ∑ j : Fin p₀, ∑ k : Fin p₀,
        |goalEmpiricalFisher11 hp₀ n (Matrix.of fun i j ↦ (s i).1 j) α_star_A j k - F11 j k|) :=
    (Finset.measurable_fun_sum Finset.univ fun j _ ↦
      Finset.measurable_fun_sum Finset.univ fun k _ ↦
        continuous_abs.measurable.comp
          ((measurable_goalEmpiricalFisher11_entry hp₀ n α_star_A j k).sub
            measurable_const)).const_mul _
  have h2 : Measurable (fun s : Fin n → (Fin p → ℝ) × ℝ × ℝ ↦
      ((p₀ : ℝ) ^ 3 * R ^ 3 / 24) * (Real.sqrt (n : ℝ))⁻¹ *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin p₀,
          |(Matrix.of fun i j ↦ (s i).1 j) i ⟨j.1, j.2.trans_le hp₀⟩| ^ 3)) :=
    (((Finset.measurable_fun_sum Finset.univ fun i _ ↦
      Finset.measurable_fun_sum Finset.univ fun j _ ↦
        (continuous_abs.measurable.comp (hX_m i _)).pow_const 3).const_mul _).const_mul _)
  have h3 : Measurable (fun s : Fin n → (Fin p → ℝ) × ℝ × ℝ ↦
      (lam₁ / Real.sqrt (n : ℝ)) * R * ∑ j : Fin p₀,
        |goalAdaptiveWeights γ n (fun i ↦ (s i).2.2) (fun i ↦ (s i).2.1)
          (Matrix.of fun i j ↦ (s i).1 j) ⟨j.1, j.2.trans_le hp₀⟩|) :=
    (Finset.measurable_fun_sum Finset.univ fun j _ ↦
      continuous_abs.measurable.comp
        (measurable_goalAdaptiveWeight_entry γ n ⟨j.1, j.2.trans_le hp₀⟩)).const_mul _
  exact ((h1.add h2).add h3).add measurable_const

omit [IsProbabilityMeasure P] in
private lemma aemeasurable_goalLocalRemainderEnvelope (hp₀ : p₀ ≤ p)
    {X : ℕ → Ω → Fin p → ℝ} {A Y : ℕ → Ω → ℝ}
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, A i ω, Y i ω))
      (fun ω ↦ (X 0 ω, A 0 ω, Y 0 ω)) P P)
    (γ : ℝ) (lam₁ lam₂ : ℕ → ℝ) (F11 : Matrix (Fin p₀) (Fin p₀) ℝ)
    (α_star_A : EuclideanSpace ℝ (Fin p₀)) (R : ℝ) (n : ℕ) :
    AEMeasurable (fun ω ↦ goalLocalRemainderEnvelope hp₀ n (streamDesignMatrix X n ω)
      (lam₁ n) (lam₂ n)
      (goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω) (streamDesignMatrix X n ω))
      F11 α_star_A R) P := by
  have heq : (fun ω ↦ goalLocalRemainderEnvelope hp₀ n (streamDesignMatrix X n ω)
      (lam₁ n) (lam₂ n)
      (goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω) (streamDesignMatrix X n ω))
      F11 α_star_A R) =
      (fun s : Fin n → (Fin p → ℝ) × ℝ × ℝ ↦
        goalLocalRemainderEnvelope hp₀ n (Matrix.of fun i j ↦ (s i).1 j) (lam₁ n) (lam₂ n)
          (goalAdaptiveWeights γ n (fun i ↦ (s i).2.2) (fun i ↦ (s i).2.1)
            (Matrix.of fun i j ↦ (s i).1 j)) F11 α_star_A R) ∘
        (fun ω (i : Fin n) ↦ (X i ω, A i ω, Y i ω)) := by
    ext ω
    have hdes : streamDesignMatrix X n ω = Matrix.of fun i j ↦ X i.1 ω j := by
      ext i j; simp [streamDesignMatrix_apply]
    dsimp only [Function.comp_apply]
    rw [hdes]
  rw [heq]
  exact (measurable_goalLocalRemainderEnvelope hp₀ n γ (lam₁ n) (lam₂ n) F11 α_star_A R)
    |>.comp_aemeasurable (aemeasurable_pi_iff.mpr fun i ↦ (hident i).aemeasurable_fst)

private lemma goalLocalRemainderEnvelope_nonneg (hp₀ : p₀ ≤ p) (n : ℕ)
    (X : Matrix (Fin n) (Fin p) ℝ) {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁) (lam₂ : ℝ)
    (w : Fin p → ℝ) (F11 : Matrix (Fin p₀) (Fin p₀) ℝ)
    (α_star_A : EuclideanSpace ℝ (Fin p₀)) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ goalLocalRemainderEnvelope hp₀ n X lam₁ lam₂ w F11 α_star_A R := by
  rw [goalLocalRemainderEnvelope]
  have h1 : 0 ≤ (1 / 2 : ℝ) * R ^ 2 * ∑ j : Fin p₀, ∑ k : Fin p₀,
      |goalEmpiricalFisher11 hp₀ n X α_star_A j k - F11 j k| :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have h2 : 0 ≤ ((p₀ : ℝ) ^ 3 * R ^ 3 / 24) * (Real.sqrt (n : ℝ))⁻¹ *
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin p₀, |X i ⟨j.1, j.2.trans_le hp₀⟩| ^ 3) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))
  have h3 : 0 ≤ (lam₁ / Real.sqrt (n : ℝ)) * R * ∑ j : Fin p₀, |w ⟨j.1, j.2.trans_le hp₀⟩| :=
    mul_nonneg (mul_nonneg (div_nonneg hlam₁ (Real.sqrt_nonneg _)) hR)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have h4 : 0 ≤ (|lam₂| / Real.sqrt (n : ℝ)) *
      ∑ j : Fin p₀, (2 * |α_star_A.ofLp j| * R + R ^ 2) :=
    mul_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
  linarith

/-- **Huber–White sandwich asymptotic normality of the active-subspace GOAL estimator**:
for any measurable sequence $\tilde{\alpha}_{n,\mathcal{A}}$ minimizing the active-subspace GOAL
objective with high probability under conditions (C.1)–(C.4),
$\sqrt{n}(\tilde{\alpha}_{n,\mathcal{A}} - \alpha^*_{\mathcal{A}}) \xrightarrow{d}
\mathcal{N}(0, \mathbf{F}_{11}^{-1} \Sigma_{\mathcal{A}} \mathbf{F}_{11}^{-1})$. -/
theorem tendstoInDistribution_oracleActiveGoal_sandwich {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (hp₀ : p₀ ≤ p)
    {X : ℕ → Ω → Fin p → ℝ} {A Y : ℕ → Ω → ℝ}
    {β_A_star : ℝ} {β_star : Fin p → ℝ} {γ : ℝ} {lam₁ lam₂ : ℕ → ℝ}
    {α_star_A : EuclideanSpace ℝ (Fin p₀)}
    {α_tilde_A : ℕ → Ω → EuclideanSpace ℝ (Fin p₀)}
    {Z_lim : Ω' → EuclideanSpace ℝ (Fin p₀)}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, A i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, A i ω, Y i ω))
      (fun ω ↦ (X 0 ω, A 0 ω, Y 0 ω)) P P)
    (hA_bin : ∀ᵐ ω ∂P, A 0 ω = 0 ∨ A 0 ω = 1)
    (hF11 : (parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp).PosDef)
    (hΓ_out : (designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω))).PosDef)
    (hLp_out : ∀ k : Option (Fin p),
      MemLp (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) 2 P)
    (hint_out : ∀ k : Option (Fin p),
      Integrable (fun ω ↦ (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) P)
    (horth_out : ∀ k : Option (Fin p),
      ∫ ω, (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k ∂P = 0)
    (hX_L3 : ∀ j : Fin p₀, MemLp (fun ω ↦ X 0 ω ⟨j.1, j.2.trans_le hp₀⟩) 3 P)
    (hscore_mean : ∀ j : Fin p₀,
      ∫ ω, (A 0 ω - Real.sigmoid (∑ l : Fin p₀,
        X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) *
        X 0 ω ⟨j.1, j.2.trans_le hp₀⟩ ∂P = 0)
    (hβ_act : ∀ j : Fin p₀, β_star ⟨j.1, j.2.trans_le hp₀⟩ ≠ 0)
    (hlam₁_nn : ∀ n, 0 ≤ lam₁ n) (hlam₂_nn : ∀ n, 0 ≤ lam₂ n)
    (hlam₁_rate : Tendsto (fun n : ℕ ↦ lam₁ n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    (hlam₂_rate : Tendsto (fun n : ℕ ↦ lam₂ n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    (hα_meas : ∀ n, AEMeasurable (α_tilde_A n) P)
    (hα_min : ∃ E_ev : ℕ → Set Ω,
      Tendsto (fun n : ℕ ↦ P.real (E_ev n)ᶜ) atTop (𝓝 0) ∧
        ∀ n : ℕ, ∀ ω ∈ E_ev n, IsMinOn (fun u : EuclideanSpace ℝ (Fin p₀) ↦
          goalObjective n (fun i ↦ A i ω) (streamDesignMatrix X n ω) (lam₁ n) (lam₂ n)
            (goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω) (streamDesignMatrix X n ω))
            (goalActiveEmbed hp₀ u)) Set.univ (α_tilde_A n ω))
    (hZ_lim : HasLaw Z_lim (multivariateGaussian 0
      ((parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp)⁻¹ *
        parsimoniousScoreCovMatrix hp₀ P (A 0) (X 0) α_star_A.ofLp *
        (parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp)⁻¹.transpose)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • (α_tilde_A n ω - α_star_A))
      atTop Z_lim (fun _ ↦ P) P' := by
  have hX_L2 (j : Fin p₀) : MemLp (fun ω ↦ X 0 ω ⟨j.1, j.2.trans_le hp₀⟩) 2 P :=
    hLp_out (some ⟨j.1, j.2.trans_le hp₀⟩)
  have hscore_Lp : ∀ j : Fin p₀, MemLp (fun ω ↦
      ((A 0 ω - Real.sigmoid (∑ l : Fin p₀, X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) -
        (fun k : Fin p₀ ↦ X 0 ω ⟨k.1, k.2.trans_le hp₀⟩) ⬝ᵥ 0) *
        X 0 ω ⟨j.1, j.2.trans_le hp₀⟩) 2 P := fun j ↦ by
    simp only [dotProduct_zero, sub_zero]
    have hXA_meas : AEMeasurable (fun ω ↦ (X 0 ω, A 0 ω)) P :=
      (measurable_fst.comp_aemeasurable (hident 0).aemeasurable_fst).prodMk
        (measurable_fst.comp_aemeasurable
          (measurable_snd.comp_aemeasurable (hident 0).aemeasurable_fst))
    have hmeas : AEStronglyMeasurable (fun ω ↦
        (A 0 ω - Real.sigmoid (∑ l : Fin p₀, X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) *
          X 0 ω ⟨j.1, j.2.trans_le hp₀⟩) P :=
      ((measurable_parsimoniousScoreCoord hp₀ α_star_A j).comp_aemeasurable
        hXA_meas).aestronglyMeasurable
    refine (hX_L2 j).norm.mono' hmeas ?_
    filter_upwards [hA_bin] with ω hAω
    have hsig_le := Real.sigmoid_le_one (x := ∑ l : Fin p₀,
      X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)
    have hsig_nonneg := Real.sigmoid_nonneg (x := ∑ l : Fin p₀,
      X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)
    have hs_bd : |A 0 ω - Real.sigmoid (∑ l : Fin p₀,
        X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)| ≤ 1 := by
      obtain h0 | h1 := hAω
      · rw [h0, abs_le]; constructor <;> linarith
      · rw [h1, abs_le]; constructor <;> linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs_bd
  have hSigma_eq : parsimoniousScoreCovMatrix hp₀ P (A 0) (X 0) α_star_A.ofLp =
      olsScoreCovMatrix P (fun ω (j : Fin p₀) ↦ X 0 ω ⟨j.1, j.2.trans_le hp₀⟩)
        (fun ω ↦ A 0 ω - Real.sigmoid (∑ l : Fin p₀,
          X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) 0 := by
    ext j k; simp only [parsimoniousScoreCovMatrix_apply, olsScoreCovMatrix_apply,
      dotProduct_zero, sub_zero]
    congr 1; ext ω; ring
  have hSigma_psd : (parsimoniousScoreCovMatrix hp₀ P (A 0) (X 0) α_star_A.ofLp).PosSemidef :=
    hSigma_eq ▸ olsScoreCovMatrix_posSemidef hscore_Lp
  have hb_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦ Real.sqrt (n : ℝ) • (α_tilde_A n ω - α_star_A)) P :=
    fun n ↦ (measurable_const_smul (Real.sqrt (n : ℝ))).comp_aemeasurable
      ((hα_meas n).sub_const α_star_A)
  let Φ_XA : (Fin p → ℝ) × ℝ × ℝ → (Fin p → ℝ) × ℝ := fun t ↦ (t.1, t.2.1)
  have hΦ_XA : Measurable Φ_XA := measurable_fst.prodMk measurable_snd.fst
  have hU_clt := tendstoInDistribution_goalActiveScoreVec hp₀
    (hindep.comp (fun _ ↦ Φ_XA) (fun _ ↦ hΦ_XA))
    (fun i ↦ (hident i).comp hΦ_XA) hA_bin hX_L2 hscore_mean
    (HasLaw.id (μ := multivariateGaussian 0
      (parsimoniousScoreCovMatrix hp₀ P (A 0) (X 0) α_star_A.ofLp)))
  obtain ⟨E_ev, hE_tendsto, hE_min⟩ := hα_min
  have hmin_ev : ∃ E_ev' : ℕ → Set Ω,
      Tendsto (fun n : ℕ ↦ P.real (E_ev' n)ᶜ) atTop (𝓝 0) ∧
        ∀ n : ℕ, ∀ ω ∈ E_ev' n,
          ConvexOn ℝ Set.univ (goalLocalExcess hp₀ n (fun i ↦ A i ω) (streamDesignMatrix X n ω)
            (lam₁ n) (lam₂ n)
            (goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω) (streamDesignMatrix X n ω))
            α_star_A) ∧
          IsMinOn (goalLocalExcess hp₀ n (fun i ↦ A i ω) (streamDesignMatrix X n ω)
            (lam₁ n) (lam₂ n)
            (goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω) (streamDesignMatrix X n ω))
            α_star_A) Set.univ (Real.sqrt (n : ℝ) • (α_tilde_A n ω - α_star_A)) := by
    refine ⟨fun n ↦ if 1 ≤ n then E_ev n else ∅, ?_, fun n ω hω ↦ ?_⟩
    · refine hE_tendsto.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      simp [hn1]
    · by_cases hn1 : 1 ≤ n
      · simp only [hn1, ↓reduceIte] at hω
        exact ⟨convexOn_univ_goalLocalExcess hp₀ n _ _ (hlam₁_nn n) (hlam₂_nn n)
          (fun j ↦ goalAdaptiveWeights_nonneg γ n _ _ _ j) α_star_A,
          isMinOn_univ_goalLocalExcess_of_isMinOn_active hn1 hp₀ _ _ _ _ _ _ _ (hE_min n ω hω)⟩
      · simp [hn1] at hω
  have hB_bound : ∀ R : ℝ, 0 < R → ∀ n : ℕ, ∀ ω,
      ∀ b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p₀)) R,
        |goalLocalExcess hp₀ n (fun i ↦ A i ω) (streamDesignMatrix X n ω) (lam₁ n) (lam₂ n)
            (goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω) (streamDesignMatrix X n ω))
            α_star_A b -
          halfQuadLinearObj (parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp)
            (goalActiveScoreVec hp₀ n (fun i ↦ A i ω) (streamDesignMatrix X n ω) α_star_A) b| ≤
        goalLocalRemainderEnvelope hp₀ n (streamDesignMatrix X n ω) (lam₁ n) (lam₂ n)
          (goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω) (streamDesignMatrix X n ω))
          (parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp) α_star_A R := by
    intro R hR n ω b hb
    by_cases hn1 : 1 ≤ n
    · exact abs_goalLocalExcess_sub_halfQuad_le hn1 hp₀ _ _ (hlam₁_nn n) (lam₂ n) _
        (parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp) α_star_A hR.le hb
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos (by omega)
      subst hn0
      exact abs_goalLocalExcess_sub_halfQuad_zero_le hp₀ _ _ (lam₁ 0) (lam₂ 0) _ _ α_star_A hR hb
  have hB_prob : ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
      Tendsto (fun n : ℕ ↦ P.real {ω | η ≤ goalLocalRemainderEnvelope hp₀ n
        (streamDesignMatrix X n ω) (lam₁ n) (lam₂ n)
        (goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω) (streamDesignMatrix X n ω))
        (parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp) α_star_A R}) atTop (𝓝 0) :=
    fun R hR η hη ↦ by
      have hconv := tendsto_measureReal_dist_ge_of_tendsto_ae
        (aemeasurable_goalLocalRemainderEnvelope hp₀ hident γ lam₁ lam₂ _ α_star_A R)
        (ae_tendsto_goalLocalRemainderEnvelope hp₀ hindep hident hΓ_out hLp_out hint_out
          horth_out hX_L3 hβ_act hlam₁_rate hlam₂_rate α_star_A R) hη
      refine hconv.congr fun n ↦ ?_
      congr 1; ext ω
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
        abs_of_nonneg (goalLocalRemainderEnvelope_nonneg hp₀ n _ (hlam₁_nn n) _ _ _ _ hR.le)]
  exact tendstoInDistribution_huber_sandwich_of_convexOn_envelope hF11 hSigma_psd hb_meas hU_clt
    (HasLaw.id (μ := multivariateGaussian 0
      (parsimoniousScoreCovMatrix hp₀ P (A 0) (X 0) α_star_A.ofLp)))
    hZ_lim hmin_ev hB_bound hB_prob

/-- **Theorem 1(2) active-subspace asymptotic normality under parsimonious conditional
specification**: when $P[A_0 \mid X_{0,\mathcal{A}}] = \sigma(X_{0,\mathcal{A}}^{\mathsf{T}}
\alpha^*_{\mathcal{A}})$ $P$-a.s., Bartlett's identity equates $\Sigma_{\mathcal{A}} =
\mathbf{F}_{11}$, giving $\sqrt{n}(\tilde{\alpha}_{n,\mathcal{A}} - \alpha^*_{\mathcal{A}})
\xrightarrow{d} \mathcal{N}(0, \mathbf{F}_{11}^{-1})$. -/
theorem tendstoInDistribution_oracleActiveGoal {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (hp₀ : p₀ ≤ p)
    {X : ℕ → Ω → Fin p → ℝ} {A Y : ℕ → Ω → ℝ}
    {β_A_star : ℝ} {β_star : Fin p → ℝ} {γ : ℝ} {lam₁ lam₂ : ℕ → ℝ}
    {α_star_A : EuclideanSpace ℝ (Fin p₀)}
    {α_tilde_A : ℕ → Ω → EuclideanSpace ℝ (Fin p₀)}
    {Z_lim : Ω' → EuclideanSpace ℝ (Fin p₀)}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, A i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, A i ω, Y i ω))
      (fun ω ↦ (X 0 ω, A 0 ω, Y 0 ω)) P P)
    (hA_bin : ∀ᵐ ω ∂P, A 0 ω = 0 ∨ A 0 ω = 1)
    (hce : P[A 0 | MeasurableSpace.comap
        (fun ω (j : Fin p₀) ↦ X 0 ω ⟨j.1, j.2.trans_le hp₀⟩) inferInstance] =ᵐ[P]
      fun ω ↦ Real.sigmoid (∑ l : Fin p₀, X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l))
    (hF11 : (parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp).PosDef)
    (hΓ_out : (designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω))).PosDef)
    (hLp_out : ∀ k : Option (Fin p),
      MemLp (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) 2 P)
    (hint_out : ∀ k : Option (Fin p),
      Integrable (fun ω ↦ (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) P)
    (horth_out : ∀ k : Option (Fin p),
      ∫ ω, (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k ∂P = 0)
    (hX_L3 : ∀ j : Fin p₀, MemLp (fun ω ↦ X 0 ω ⟨j.1, j.2.trans_le hp₀⟩) 3 P)
    (hβ_act : ∀ j : Fin p₀, β_star ⟨j.1, j.2.trans_le hp₀⟩ ≠ 0)
    (hlam₁_nn : ∀ n, 0 ≤ lam₁ n) (hlam₂_nn : ∀ n, 0 ≤ lam₂ n)
    (hlam₁_rate : Tendsto (fun n : ℕ ↦ lam₁ n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    (hlam₂_rate : Tendsto (fun n : ℕ ↦ lam₂ n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    (hα_meas : ∀ n, AEMeasurable (α_tilde_A n) P)
    (hα_min : ∃ E_ev : ℕ → Set Ω,
      Tendsto (fun n ↦ P.real (E_ev n)ᶜ) atTop (𝓝 0) ∧
        ∀ n, ∀ ω ∈ E_ev n, IsMinOn (fun u : EuclideanSpace ℝ (Fin p₀) ↦
          goalObjective n (fun i ↦ A i ω) (streamDesignMatrix X n ω) (lam₁ n) (lam₂ n)
            (goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω) (streamDesignMatrix X n ω))
            (goalActiveEmbed hp₀ u)) Set.univ (α_tilde_A n ω))
    (hZ_lim : HasLaw Z_lim
      (multivariateGaussian 0 (parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp)⁻¹) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • (α_tilde_A n ω - α_star_A))
      atTop Z_lim (fun _ ↦ P) P' := by
  have hX_L2 : ∀ j : Fin p, MemLp (fun ω ↦ X 0 ω j) 2 P := fun j ↦ hLp_out (some j)
  have hscore_mean : ∀ j : Fin p₀,
      ∫ ω, (A 0 ω - Real.sigmoid (∑ l : Fin p₀,
        X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l)) *
        X 0 ω ⟨j.1, j.2.trans_le hp₀⟩ ∂P = 0 :=
    integral_parsimoniousScore_eq_zero hp₀ hA_bin hX_L2 hce
  have hbart := parsimoniousScoreCovMatrix_eq_parsimoniousFisherMatrix hp₀ hA_bin hX_L2 hce
  have hF11_symm : (parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp)ᵀ =
      parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hF11.isHermitian.eq
  have hsand_eq : (parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp)⁻¹ *
      parsimoniousScoreCovMatrix hp₀ P (A 0) (X 0) α_star_A.ofLp *
      (parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp)⁻¹.transpose =
      (parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp)⁻¹ := by
    rw [hbart, Matrix.transpose_nonsing_inv, hF11_symm,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hF11.det_pos.ne'), Matrix.one_mul]
  exact tendstoInDistribution_oracleActiveGoal_sandwich hp₀ hindep hident hA_bin hF11 hΓ_out
    hLp_out hint_out horth_out hX_L3 hscore_mean hβ_act hlam₁_nn hlam₂_nn hlam₁_rate hlam₂_rate
    hα_meas hα_min (hsand_eq.symm ▸ hZ_lim)

end StochasticActiveAsymptotics

end Papers.arxiv_2310_00250
