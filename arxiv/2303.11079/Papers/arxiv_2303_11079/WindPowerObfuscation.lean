module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir Dvorkin, Audun Botterud,
"Differentially Private Algorithms for Synthetic Power System Datasets",
arXiv:2303.11079 (v1), https://arxiv.org/abs/2303.11079.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_11079.RidgeSensitivity

/-!
# Privacy-Preserving Wind Power Dataset Release (WPO Algorithm)

This module formalizes Section III.A (Algorithm 1 `\label{alg:WPO}`, Equations (3a)–(3c),
Equations (4a)–(4b), and Theorem 5 `\label{th:DP_WPO}`), Appendix B, and
Section V.A of Dvorkin and Botterud (`arXiv:2303.11079v1`), building on
`Papers.arxiv_2303_11079.RidgeSensitivity`:

1. **Algorithm 1 private transcript (Steps 1–2)**: `wpoInitMeasure`, `wpoWeightsMeasure`,
   `wpoLossMeasure`, `wpoTranscriptMeasure`, and sequential composition privacy
   (`isAlphaDP_wpoTranscriptMeasure`, `isAlphaDP_wpoTranscriptMeasure_of_split`).
2. **Step 3 post-processing optimization (Equations (3a)–(3c), (4a)–(4b))**: unit box `wpoBoxSet`,
   bilevel and convex reformulation predicates (`wpoBilevelObj`, `wpoBilevelFeasible`,
   `wpoReformulatedFeasible`, `wpoReducedObj`), bilevel-to-reduced equivalence
   (`wpoBilevelFeasible_iff_eq`, `wpoBilevelObj_eq_wpoReducedObj_of_bilevel`), and global minimum
   attainment (`exists_isMinOn_wpoReducedObj`).
3. **Theorem 5 (`\label{th:DP_WPO}`, Appendix B)**: end-to-end WPO mechanism outputting synthetic
   measurements in `Fin m → ℝ` (`wpoMechanism`, `isAlphaDP_wpoMechanism`,
   `isAlphaDP_wpoMechanism_of_split`, `isAlphaDP_wpoMechanism_exact`).
4. **Genuine Step-3 argmin witness & Section V.A setup**: explicit measurable global minimizer
   `wpoPost1D` on $m = 1, p = 1$ with $X = [1]$, $\lambda = 1$ (`isMinOn_wpoReducedObj_wpoPost1D`,
   `measurable_wpoPost1D`, `isAlphaDP_wpoMechanism_wpoPost1D`), Gaussian RBF design matrix
   (`gaussianRbfFeature`, `gaussianRbfDesignMatrix`), projected-Laplace baseline
   (`unitIntervalProj`, `projectedLaplaceMechanism`, `isAlphaDP_projectedLaplace`), and concrete
   $2 \times 1$ witness (`exampleDesignMatrix`, `isAlphaDP_wpoMechanism_exampleDesignMatrix`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

From `main.tex`:

- Algorithm 1 and post-processing:
  `wpoInitMeasure`, `wpoWeightsMeasure`, `wpoLossMeasure`, `wpoTranscriptMeasure`, `wpoBoxSet`,
  `wpoBilevelObj`, `wpoBilevelFeasible`, `wpoReformulatedFeasible`, `wpoReducedObj`,
  `wpoBilevelFeasible_iff_eq`, `wpoBilevelObj_eq_wpoReducedObj_of_bilevel`,
  `exists_isMinOn_wpoReducedObj`.
- Theorem 5 (`\label{th:DP_WPO}`, Appendix B `\label{app:th_WPO}`): `wpoMechanism`,
  `isAlphaDP_wpoTranscriptMeasure`, `isAlphaDP_wpoMechanism`, `isAlphaDP_wpoMechanism_of_split`,
  `isAlphaDP_wpoMechanism_exact`, `wpoPost1D`, `isAlphaDP_wpoMechanism_wpoPost1D`.
- Section V.A setup: `gaussianRbfFeature`, `gaussianRbfDesignMatrix`, `unitIntervalProj`,
  `projectedLaplaceMechanism`, `isAlphaDP_projectedLaplace`, `exampleDesignMatrix`,
  `isAlphaDP_wpoMechanism_exampleDesignMatrix`.
-/

public section

namespace Papers.arxiv_2303_11079

open InformationTheory MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal Matrix

/-! ### Algorithm 1: Private transcript (Steps 1–2) -/

section WPOTranscript

variable {m p : ℕ}

/-- Step 1 of Algorithm 1: noisy initialization
$\tilde{y}^0 = y + \mathrm{Lap}(\alpha / \varepsilon_1)^m$. -/
noncomputable def wpoInitMeasure (α ε₁ : ℝ) (y : Fin m → ℝ) : Measure (Fin m → ℝ) :=
  laplacePiMeasure y (α / ε₁)

/-- Unfolding formula for `wpoInitMeasure`. -/
lemma wpoInitMeasure_def (α ε₁ : ℝ) (y : Fin m → ℝ) :
    wpoInitMeasure α ε₁ y = laplacePiMeasure y (α / ε₁) := by rfl

/-- `wpoInitMeasure α ε₁ y` is a probability measure for $\alpha, \varepsilon_1 > 0$. -/
theorem isProbabilityMeasure_wpoInitMeasure {α ε₁ : ℝ} (hα : 0 < α) (hε₁ : 0 < ε₁)
    (y : Fin m → ℝ) : IsProbabilityMeasure (wpoInitMeasure α ε₁ y) := by
  rw [wpoInitMeasure_def]
  exact isProbabilityMeasure_laplacePiMeasure (div_pos hα hε₁) y

/-- Step 1 satisfies $\varepsilon_1$-DP for $\alpha$-adjacent datasets. -/
theorem isAlphaDP_wpoInitMeasure {α ε₁ : ℝ} (hα : 0 < α) (hε₁ : 0 < ε₁) :
    IsAlphaDP α ε₁ (wpoInitMeasure (m := m) α ε₁) :=
  isAlphaDP_laplaceId hα hε₁

/-- Step 2a of Algorithm 1: noisy ridge weights
$\bar{\beta} = \beta(y) + \mathrm{Lap}(\delta_\beta / \varepsilon_2)^p$. -/
noncomputable def wpoWeightsMeasure (X : Matrix (Fin m) (Fin p) ℝ) (lam δ_β ε₂ : ℝ)
    (y : Fin m → ℝ) : Measure (Fin p → ℝ) :=
  laplacePiMeasure (ridgeEstimate X y lam) (δ_β / ε₂)

/-- Unfolding formula for `wpoWeightsMeasure`. -/
lemma wpoWeightsMeasure_def (X : Matrix (Fin m) (Fin p) ℝ) (lam δ_β ε₂ : ℝ) (y : Fin m → ℝ) :
    wpoWeightsMeasure X lam δ_β ε₂ y =
      laplacePiMeasure (ridgeEstimate X y lam) (δ_β / ε₂) := by rfl

/-- `wpoWeightsMeasure` is a probability measure for $\delta_\beta, \varepsilon_2 > 0$. -/
theorem isProbabilityMeasure_wpoWeightsMeasure (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ)
    {δ_β ε₂ : ℝ} (hδ : 0 < δ_β) (hε₂ : 0 < ε₂) (y : Fin m → ℝ) :
    IsProbabilityMeasure (wpoWeightsMeasure X lam δ_β ε₂ y) := by
  rw [wpoWeightsMeasure_def]
  exact isProbabilityMeasure_laplacePiMeasure (div_pos hδ hε₂) (ridgeEstimate X y lam)

/-- Step 2a satisfies $\varepsilon_2$-DP under any valid weight sensitivity bound $\delta_\beta$. -/
theorem isAlphaDP_wpoWeightsMeasure (X : Matrix (Fin m) (Fin p) ℝ) (lam α : ℝ) {δ_β ε₂ : ℝ}
    (hδ : 0 < δ_β) (hε₂ : 0 < ε₂) (hSens : ridgeWeightSensitivityBound X lam α ≤ δ_β) :
    IsAlphaDP α ε₂ (wpoWeightsMeasure X lam δ_β ε₂) :=
  isAlphaDP_laplacePiMeasure hδ hε₂
    (hasAlphaL1Sensitivity_iff.mpr fun _ _ hAdj ↦
      (sum_abs_ridgeEstimate_sub_le X lam hAdj).trans hSens)

/-- Step 2b of Algorithm 1: noisy residual loss
$\bar{\ell} = \ell(y) + \mathrm{Lap}(\delta_\ell / \varepsilon_2)$. -/
noncomputable def wpoLossMeasure (X : Matrix (Fin m) (Fin p) ℝ) (lam δ_ℓ ε₂ : ℝ)
    (y : Fin m → ℝ) : Measure ℝ :=
  TauCeti.Probability.laplaceMeasure (ridgeLoss X lam y) (δ_ℓ / ε₂)

/-- Unfolding formula for `wpoLossMeasure`. -/
lemma wpoLossMeasure_def (X : Matrix (Fin m) (Fin p) ℝ) (lam δ_ℓ ε₂ : ℝ) (y : Fin m → ℝ) :
    wpoLossMeasure X lam δ_ℓ ε₂ y =
      TauCeti.Probability.laplaceMeasure (ridgeLoss X lam y) (δ_ℓ / ε₂) := by rfl

/-- `wpoLossMeasure` is a probability measure for $\delta_\ell, \varepsilon_2 > 0$. -/
theorem isProbabilityMeasure_wpoLossMeasure (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ)
    {δ_ℓ ε₂ : ℝ} (hδ : 0 < δ_ℓ) (hε₂ : 0 < ε₂) (y : Fin m → ℝ) :
    IsProbabilityMeasure (wpoLossMeasure X lam δ_ℓ ε₂ y) := by
  rw [wpoLossMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (div_pos hδ hε₂)
    (ridgeLoss X lam y)

/-- Step 2b satisfies $\varepsilon_2$-DP under any valid loss sensitivity bound $\delta_\ell$. -/
theorem isAlphaDP_wpoLossMeasure (X : Matrix (Fin m) (Fin p) ℝ) (lam α : ℝ) {δ_ℓ ε₂ : ℝ}
    (hδ : 0 < δ_ℓ) (hε₂ : 0 < ε₂) (hSens : ridgeLossSensitivityBound X lam α ≤ δ_ℓ) :
    IsAlphaDP α ε₂ (wpoLossMeasure X lam δ_ℓ ε₂) :=
  isAlphaDP_laplaceMeasure hδ hε₂
    (hasAlphaScalarSensitivity_iff.mpr fun _ _ hAdj ↦
      (abs_ridgeLoss_sub_le X lam hAdj).trans hSens)

/-- Joint distribution of the private transcript $(\tilde{y}^0, \bar{\beta}, \bar{\ell})$ from
Steps 1 and 2 of Algorithm 1. -/
noncomputable def wpoTranscriptMeasure (X : Matrix (Fin m) (Fin p) ℝ)
    (lam α δ_β δ_ℓ ε₁ ε₂ : ℝ) (y : Fin m → ℝ) :
    Measure ((Fin m → ℝ) × (Fin p → ℝ) × ℝ) :=
  (wpoInitMeasure α ε₁ y).prod
    ((wpoWeightsMeasure X lam δ_β ε₂ y).prod (wpoLossMeasure X lam δ_ℓ ε₂ y))

/-- Unfolding formula for `wpoTranscriptMeasure`. -/
lemma wpoTranscriptMeasure_def (X : Matrix (Fin m) (Fin p) ℝ)
    (lam α δ_β δ_ℓ ε₁ ε₂ : ℝ) (y : Fin m → ℝ) :
    wpoTranscriptMeasure X lam α δ_β δ_ℓ ε₁ ε₂ y =
      (wpoInitMeasure α ε₁ y).prod
        ((wpoWeightsMeasure X lam δ_β ε₂ y).prod (wpoLossMeasure X lam δ_ℓ ε₂ y)) := by rfl

/-- `wpoTranscriptMeasure` is a probability measure whenever all scale parameters are positive. -/
theorem isProbabilityMeasure_wpoTranscriptMeasure (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ)
    {α δ_β δ_ℓ ε₁ ε₂ : ℝ} (hα : 0 < α) (hδ_β : 0 < δ_β) (hδ_ℓ : 0 < δ_ℓ)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (y : Fin m → ℝ) :
    IsProbabilityMeasure (wpoTranscriptMeasure X lam α δ_β δ_ℓ ε₁ ε₂ y) := by
  have _ := isProbabilityMeasure_wpoInitMeasure (m := m) hα hε₁ y
  have _ := isProbabilityMeasure_wpoWeightsMeasure X lam hδ_β hε₂ y
  have _ := isProbabilityMeasure_wpoLossMeasure X lam hδ_ℓ hε₂ y
  rw [wpoTranscriptMeasure_def]
  infer_instance

/-- Sequential composition for Steps 1–2: `wpoTranscriptMeasure` satisfies
$(\varepsilon_1 + 2\varepsilon_2)$-DP for $\alpha$-adjacent datasets. -/
theorem isAlphaDP_wpoTranscriptMeasure (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ)
    {α δ_β δ_ℓ ε₁ ε₂ : ℝ} (hα : 0 < α) (hδ_β : 0 < δ_β) (hδ_ℓ : 0 < δ_ℓ)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hSens_β : ridgeWeightSensitivityBound X lam α ≤ δ_β)
    (hSens_ℓ : ridgeLossSensitivityBound X lam α ≤ δ_ℓ) :
    IsAlphaDP α (ε₁ + 2 * ε₂) (wpoTranscriptMeasure X lam α δ_β δ_ℓ ε₁ ε₂) := by
  have hProd := (isAlphaDP_wpoInitMeasure (m := m) hα hε₁).prod
    ((isAlphaDP_wpoWeightsMeasure X lam α hδ_β hε₂ hSens_β).prod
      (isAlphaDP_wpoLossMeasure X lam α hδ_ℓ hε₂ hSens_ℓ))
  have hEq : ε₁ + (ε₂ + ε₂) = ε₁ + 2 * ε₂ := by ring
  rwa [hEq] at hProd

/-- Budget-split transcript privacy: setting $\varepsilon_1 = \varepsilon / 2$ and
$\varepsilon_2 = \varepsilon / 4$ gives $\varepsilon$-DP. -/
theorem isAlphaDP_wpoTranscriptMeasure_of_split (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ)
    {α δ_β δ_ℓ ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (hδ_β : 0 < δ_β) (hδ_ℓ : 0 < δ_ℓ)
    (hSens_β : ridgeWeightSensitivityBound X lam α ≤ δ_β)
    (hSens_ℓ : ridgeLossSensitivityBound X lam α ≤ δ_ℓ) :
    IsAlphaDP α ε (wpoTranscriptMeasure X lam α δ_β δ_ℓ (ε / 2) (ε / 4)) := by
  have hε₁ : 0 < ε / 2 := by linarith
  have hε₂ : 0 < ε / 4 := by linarith
  have h := isAlphaDP_wpoTranscriptMeasure X lam hα hδ_β hδ_ℓ hε₁ hε₂ hSens_β hSens_ℓ
  have hEq : ε / 2 + 2 * (ε / 4) = ε := by ring
  rwa [hEq] at h

end WPOTranscript

/-! ### Step 3 post-processing optimization and Theorem 5 -/

section WPOPostProcessing

variable {m p : ℕ}

/-- Normalized wind power feasible box $[0, 1]^m$. -/
def wpoBoxSet (m : ℕ) : Set (Fin m → ℝ) :=
  {yTilde | ∀ i : Fin m, 0 ≤ yTilde i ∧ yTilde i ≤ 1}

/-- Unfolding formula for `wpoBoxSet`. -/
lemma wpoBoxSet_def (m : ℕ) :
    wpoBoxSet m = {yTilde : Fin m → ℝ | ∀ i : Fin m, 0 ≤ yTilde i ∧ yTilde i ≤ 1} := by rfl

/-- Membership characterization for `wpoBoxSet`. -/
@[simp, grind =]
lemma mem_wpoBoxSet_iff {yTilde : Fin m → ℝ} :
    yTilde ∈ wpoBoxSet m ↔ ∀ i : Fin m, 0 ≤ yTilde i ∧ yTilde i ≤ 1 := Iff.rfl

/-- The feasible wind power box $[0, 1]^m$ is compact. -/
theorem isCompact_wpoBoxSet (m : ℕ) : IsCompact (wpoBoxSet m) := by
  have hEq : wpoBoxSet m = Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) := by
    ext yTilde
    simp [mem_wpoBoxSet_iff, Pi.le_def, forall_and]
  rw [hEq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The feasible wind power box $[0, 1]^m$ is nonempty (containing $0$). -/
theorem nonempty_wpoBoxSet (m : ℕ) : (wpoBoxSet m).Nonempty :=
  ⟨0, mem_wpoBoxSet_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- Step 3 post-processing upper-level objective:
$|\bar{\ell} - \ell| + \gamma_\beta \|\bar{\beta} - \beta\|_2 +
\gamma_y \|\tilde{y}^0 - \tilde{y}\|_2$. -/
noncomputable def wpoBilevelObj (γ_β γ_y : ℝ) (y0 : Fin m → ℝ) (βBar : Fin p → ℝ) (lBar : ℝ)
    (yTilde : Fin m → ℝ) (β : Fin p → ℝ) (l : ℝ) : ℝ :=
  |lBar - l| + γ_β * ‖WithLp.toLp 2 (βBar - β)‖ + γ_y * ‖WithLp.toLp 2 (y0 - yTilde)‖

/-- Unfolding formula for `wpoBilevelObj`. -/
lemma wpoBilevelObj_def (γ_β γ_y : ℝ) (y0 : Fin m → ℝ) (βBar : Fin p → ℝ) (lBar : ℝ)
    (yTilde : Fin m → ℝ) (β : Fin p → ℝ) (l : ℝ) :
    wpoBilevelObj γ_β γ_y y0 βBar lBar yTilde β l =
      |lBar - l| + γ_β * ‖WithLp.toLp 2 (βBar - β)‖ +
        γ_y * ‖WithLp.toLp 2 (y0 - yTilde)‖ := by rfl

/-- Bilevel feasible triple $(\tilde{y}, \beta, \ell)$ for Step 3 of Algorithm 1. -/
def wpoBilevelFeasible (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ)
    (yTilde : Fin m → ℝ) (β : Fin p → ℝ) (l : ℝ) : Prop :=
  yTilde ∈ wpoBoxSet m ∧ IsMinOn (ridgeObjective X yTilde lam) Set.univ β ∧
    l = ridgeLoss X lam yTilde

/-- Characterization of `wpoBilevelFeasible`. -/
@[simp, grind =]
lemma wpoBilevelFeasible_iff {X : Matrix (Fin m) (Fin p) ℝ} {lam : ℝ}
    {yTilde : Fin m → ℝ} {β : Fin p → ℝ} {l : ℝ} :
    wpoBilevelFeasible X lam yTilde β l ↔
      yTilde ∈ wpoBoxSet m ∧ IsMinOn (ridgeObjective X yTilde lam) Set.univ β ∧
        l = ridgeLoss X lam yTilde := Iff.rfl

/-- Convex reformulation feasibility for Step 3: $\tilde{y} \in [0, 1]^m$,
$\beta = (X^\top X + \lambda I_p)^{-1} X^\top \tilde{y}$, and
$\|X \beta - \tilde{y}\|_2 \le \ell$. -/
def wpoReformulatedFeasible (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ)
    (yTilde : Fin m → ℝ) (β : Fin p → ℝ) (l : ℝ) : Prop :=
  yTilde ∈ wpoBoxSet m ∧ β = ridgeEstimate X yTilde lam ∧
    ‖WithLp.toLp 2 (X *ᵥ β - yTilde)‖ ≤ l

/-- Characterization of `wpoReformulatedFeasible`. -/
@[simp, grind =]
lemma wpoReformulatedFeasible_iff {X : Matrix (Fin m) (Fin p) ℝ} {lam : ℝ}
    {yTilde : Fin m → ℝ} {β : Fin p → ℝ} {l : ℝ} :
    wpoReformulatedFeasible X lam yTilde β l ↔
      yTilde ∈ wpoBoxSet m ∧ β = ridgeEstimate X yTilde lam ∧
        ‖WithLp.toLp 2 (X *ᵥ β - yTilde)‖ ≤ l := Iff.rfl

/-- Equivalence between bilevel feasibility and the closed-form lower-level solution for
$\lambda > 0$. -/
theorem wpoBilevelFeasible_iff_eq (X : Matrix (Fin m) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (yTilde : Fin m → ℝ) (β : Fin p → ℝ) (l : ℝ) :
    wpoBilevelFeasible X lam yTilde β l ↔
      yTilde ∈ wpoBoxSet m ∧ β = ridgeEstimate X yTilde lam ∧
        l = ridgeLoss X lam yTilde := by
  simp only [wpoBilevelFeasible_iff, isMinOn_ridgeObjective_iff X yTilde hlam β]

/-- Every bilevel feasible triple for $\lambda > 0$ satisfies the convex reformulation constraints
with equality in the conic loss constraint. -/
lemma wpoReformulatedFeasible_of_bilevel {X : Matrix (Fin m) (Fin p) ℝ} {lam : ℝ}
    (hlam : 0 < lam) {yTilde : Fin m → ℝ} {β : Fin p → ℝ} {l : ℝ}
    (h : wpoBilevelFeasible X lam yTilde β l) :
    wpoReformulatedFeasible X lam yTilde β l := by
  rcases (wpoBilevelFeasible_iff_eq X hlam yTilde β l).mp h with ⟨hy, rfl, rfl⟩
  exact ⟨hy, rfl, by rw [ridgeLoss_def]⟩

/-- Reduced Step 3 post-processing objective on $\tilde{y} \in [0, 1]^m$ obtained by substituting
$\beta(\tilde{y})$ and $\ell(\tilde{y})$ into `wpoBilevelObj`. -/
noncomputable def wpoReducedObj (X : Matrix (Fin m) (Fin p) ℝ) (lam γ_β γ_y : ℝ)
    (y0 : Fin m → ℝ) (βBar : Fin p → ℝ) (lBar : ℝ) (yTilde : Fin m → ℝ) : ℝ :=
  wpoBilevelObj γ_β γ_y y0 βBar lBar yTilde
    (ridgeEstimate X yTilde lam) (ridgeLoss X lam yTilde)

/-- Unfolding formula for `wpoReducedObj`. -/
lemma wpoReducedObj_def (X : Matrix (Fin m) (Fin p) ℝ) (lam γ_β γ_y : ℝ)
    (y0 : Fin m → ℝ) (βBar : Fin p → ℝ) (lBar : ℝ) (yTilde : Fin m → ℝ) :
    wpoReducedObj X lam γ_β γ_y y0 βBar lBar yTilde =
      |lBar - ridgeLoss X lam yTilde| +
        γ_β * ‖WithLp.toLp 2 (βBar - ridgeEstimate X yTilde lam)‖ +
        γ_y * ‖WithLp.toLp 2 (y0 - yTilde)‖ := by rfl

/-- On any bilevel feasible triple $(\tilde{y}, \beta, \ell)$ with $\lambda > 0$, `wpoBilevelObj`
agrees with `wpoReducedObj` at $\tilde{y}$. -/
theorem wpoBilevelObj_eq_wpoReducedObj_of_bilevel {X : Matrix (Fin m) (Fin p) ℝ}
    {lam γ_β γ_y : ℝ} (hlam : 0 < lam) {y0 : Fin m → ℝ} {βBar : Fin p → ℝ} {lBar : ℝ}
    {yTilde : Fin m → ℝ} {β : Fin p → ℝ} {l : ℝ}
    (hFeas : wpoBilevelFeasible X lam yTilde β l) :
    wpoBilevelObj γ_β γ_y y0 βBar lBar yTilde β l =
      wpoReducedObj X lam γ_β γ_y y0 βBar lBar yTilde := by
  rcases (wpoBilevelFeasible_iff_eq X hlam yTilde β l).mp hFeas with ⟨_, rfl, rfl⟩
  rfl

/-- Tightening the conic loss constraint weakly decreases `wpoBilevelObj` whenever
$\bar{\ell} \le \ell(\tilde{y})$. -/
lemma wpoReducedObj_le_wpoBilevelObj_of_reformulated {X : Matrix (Fin m) (Fin p) ℝ}
    {lam γ_β γ_y : ℝ} {y0 : Fin m → ℝ} {βBar : Fin p → ℝ} {lBar : ℝ}
    {yTilde : Fin m → ℝ} {β : Fin p → ℝ} {l : ℝ}
    (hFeas : wpoReformulatedFeasible X lam yTilde β l)
    (hlBar : lBar ≤ ridgeLoss X lam yTilde) :
    wpoReducedObj X lam γ_β γ_y y0 βBar lBar yTilde ≤
      wpoBilevelObj γ_β γ_y y0 βBar lBar yTilde β l := by
  rcases hFeas with ⟨_, rfl, hConic⟩
  rw [← ridgeLoss_def] at hConic
  rw [wpoReducedObj_def, wpoBilevelObj_def]
  have hAbs : |lBar - ridgeLoss X lam yTilde| ≤ |lBar - l| := by
    rw [abs_of_nonpos (sub_nonpos.mpr hlBar),
      abs_of_nonpos (sub_nonpos.mpr (hlBar.trans hConic))]
    linarith
  linarith

/-- Continuity of the Step 3 reduced objective `wpoReducedObj`. -/
theorem continuous_wpoReducedObj (X : Matrix (Fin m) (Fin p) ℝ) (lam γ_β γ_y : ℝ)
    (y0 : Fin m → ℝ) (βBar : Fin p → ℝ) (lBar : ℝ) :
    Continuous (wpoReducedObj X lam γ_β γ_y y0 βBar lBar) := by
  have hEq : wpoReducedObj X lam γ_β γ_y y0 βBar lBar =
      fun yTilde ↦ |lBar - ridgeLoss X lam yTilde| +
        γ_β * ‖WithLp.toLp 2 (βBar - ridgeEstimate X yTilde lam)‖ +
        γ_y * ‖WithLp.toLp 2 (y0 - yTilde)‖ :=
    funext (wpoReducedObj_def X lam γ_β γ_y y0 βBar lBar)
  rw [hEq]
  exact ((continuous_abs.comp (continuous_const.sub (continuous_ridgeLoss X lam))).add
    (continuous_const.mul
      (continuous_euclideanNorm.comp
        (continuous_const.sub (continuous_ridgeEstimate X lam))))).add
    (continuous_const.mul (continuous_euclideanNorm.comp (continuous_const.sub continuous_id)))

/-- Minimum attainment for Step 3 of Algorithm 1: `wpoReducedObj` attains its global minimum on
the compact nonempty unit box $[0, 1]^m$. -/
theorem exists_isMinOn_wpoReducedObj (X : Matrix (Fin m) (Fin p) ℝ) (lam γ_β γ_y : ℝ)
    (y0 : Fin m → ℝ) (βBar : Fin p → ℝ) (lBar : ℝ) :
    ∃ yTilde ∈ wpoBoxSet m,
      IsMinOn (wpoReducedObj X lam γ_β γ_y y0 βBar lBar) (wpoBoxSet m) yTilde :=
  (isCompact_wpoBoxSet m).exists_isMinOn (nonempty_wpoBoxSet m)
    (continuous_wpoReducedObj X lam γ_β γ_y y0 βBar lBar).continuousOn

/-- Full end-to-end WPO mechanism (Algorithm 1): pushforward of the private transcript
$(\tilde{y}^0, \bar{\beta}, \bar{\ell})$ under a measurable Step 3 post-processing solver
`post` outputting synthetic measurements in $\mathbb{R}^m$. -/
noncomputable def wpoMechanism (X : Matrix (Fin m) (Fin p) ℝ)
    (lam α δ_β δ_ℓ ε₁ ε₂ : ℝ)
    (post : ((Fin m → ℝ) × (Fin p → ℝ) × ℝ) → (Fin m → ℝ))
    (y : Fin m → ℝ) : Measure (Fin m → ℝ) :=
  (wpoTranscriptMeasure X lam α δ_β δ_ℓ ε₁ ε₂ y).map post

/-- Unfolding formula for `wpoMechanism`. -/
lemma wpoMechanism_def (X : Matrix (Fin m) (Fin p) ℝ)
    (lam α δ_β δ_ℓ ε₁ ε₂ : ℝ)
    (post : ((Fin m → ℝ) × (Fin p → ℝ) × ℝ) → (Fin m → ℝ))
    (y : Fin m → ℝ) :
    wpoMechanism X lam α δ_β δ_ℓ ε₁ ε₂ post y =
      (wpoTranscriptMeasure X lam α δ_β δ_ℓ ε₁ ε₂ y).map post := by rfl

/-- General privacy guarantee for Algorithm 1: `wpoMechanism` satisfies
$(\varepsilon_1 + 2 \varepsilon_2)$-DP for any measurable Step 3 solver `post`. -/
theorem isAlphaDP_wpoMechanism (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ)
    {α δ_β δ_ℓ ε₁ ε₂ : ℝ} (hα : 0 < α) (hδ_β : 0 < δ_β) (hδ_ℓ : 0 < δ_ℓ)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hSens_β : ridgeWeightSensitivityBound X lam α ≤ δ_β)
    (hSens_ℓ : ridgeLossSensitivityBound X lam α ≤ δ_ℓ)
    {post : ((Fin m → ℝ) × (Fin p → ℝ) × ℝ) → (Fin m → ℝ)} (hpost : Measurable post) :
    IsAlphaDP α (ε₁ + 2 * ε₂) (wpoMechanism X lam α δ_β δ_ℓ ε₁ ε₂ post) :=
  (isAlphaDP_wpoTranscriptMeasure X lam hα hδ_β hδ_ℓ hε₁ hε₂ hSens_β hSens_ℓ).map hpost

/-- Theorem 5: setting $\varepsilon_1 = \varepsilon / 2$ and $\varepsilon_2 = \varepsilon / 4$
renders Algorithm 1 $\varepsilon$-DP for $\alpha$-adjacent wind power datasets. -/
theorem isAlphaDP_wpoMechanism_of_split (X : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ)
    {α δ_β δ_ℓ ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (hδ_β : 0 < δ_β) (hδ_ℓ : 0 < δ_ℓ)
    (hSens_β : ridgeWeightSensitivityBound X lam α ≤ δ_β)
    (hSens_ℓ : ridgeLossSensitivityBound X lam α ≤ δ_ℓ)
    {post : ((Fin m → ℝ) × (Fin p → ℝ) × ℝ) → (Fin m → ℝ)} (hpost : Measurable post) :
    IsAlphaDP α ε (wpoMechanism X lam α δ_β δ_ℓ (ε / 2) (ε / 4) post) :=
  (isAlphaDP_wpoTranscriptMeasure_of_split X lam hα hε hδ_β hδ_ℓ hSens_β hSens_ℓ).map hpost

/-- Exact specialization of Theorem 5 using the Lemma 1 sensitivity bounds
`ridgeWeightSensitivityBound` and `ridgeLossSensitivityBound`. -/
theorem isAlphaDP_wpoMechanism_exact [NeZero m] (X : Matrix (Fin m) (Fin p) ℝ)
    {lam α ε : ℝ} (hX : X ≠ 0) (hlam : 0 < lam) (hα : 0 < α) (hε : 0 < ε)
    {post : ((Fin m → ℝ) × (Fin p → ℝ) × ℝ) → (Fin m → ℝ)} (hpost : Measurable post) :
    IsAlphaDP α ε
      (wpoMechanism X lam α
        (ridgeWeightSensitivityBound X lam α)
        (ridgeLossSensitivityBound X lam α)
        (ε / 2) (ε / 4) post) :=
  isAlphaDP_wpoMechanism_of_split X lam hα hε
    (ridgeWeightSensitivityBound_pos hX hlam hα)
    (ridgeLossSensitivityBound_pos X hlam hα)
    le_rfl le_rfl hpost

end WPOPostProcessing

/-! ### Genuine Step-3 argmin post-processing witness on $m = 1, p = 1$ -/

section GenuineStep3Witness

/-- Unit $1 \times 1$ design matrix $X = [1]$ for the explicit Step-3 argmin witness. -/
def wpoDesignMatrix1D : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of ![![(1 : ℝ)]]

private lemma wpoDesignMatrix1D_ne_zero : wpoDesignMatrix1D ≠ 0 := by
  intro hZero
  have h00 : wpoDesignMatrix1D 0 0 = 0 := by rw [hZero]; rfl
  norm_num [wpoDesignMatrix1D] at h00

private lemma ridgeEstimate_wpoDesignMatrix1D (y : Fin 1 → ℝ) :
    ridgeEstimate wpoDesignMatrix1D y 1 = ![y 0 / 2] := by
  have hNormEq := congr_fun (ridgeMatrix_mulVec_ridgeEstimate wpoDesignMatrix1D y zero_lt_one) 0
  have h00 : wpoDesignMatrix1D 0 0 = 1 := rfl
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, ridgeMatrix_apply,
    Matrix.transpose_apply, ↓reduceIte, h00] at hNormEq
  ext i; fin_cases i
  change ridgeEstimate wpoDesignMatrix1D y 1 0 = y 0 / 2
  linarith

private lemma ridgeLoss_wpoDesignMatrix1D (y : Fin 1 → ℝ) :
    ridgeLoss wpoDesignMatrix1D 1 y = |y 0| / 2 := by
  rw [ridgeLoss_eq_sqrt_sum, ridgeEstimate_wpoDesignMatrix1D, Fin.sum_univ_one,
    Real.sqrt_sq_eq_abs]
  have hSub : (wpoDesignMatrix1D *ᵥ ![y 0 / 2]) 0 - y 0 = -(y 0 / 2) := by
    simp only [wpoDesignMatrix1D, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero]; ring
  rw [hSub, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma clamp01_mem (x : ℝ) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

private lemma clamp01_eq_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  simp only [clamp01, min_eq_right h1, max_eq_right h0]

private noncomputable def wpoObj1D (γ_β γ_y : ℝ)
    (t : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ) (u : ℝ) : ℝ :=
  |t.2.2 - u / 2| + γ_β * |t.2.1 0 - u / 2| + γ_y * |t.1 0 - u|

private lemma wpoReducedObj_wpoDesignMatrix1D (γ_β γ_y : ℝ)
    (t : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ) {y : Fin 1 → ℝ} (hy : 0 ≤ y 0) :
    wpoReducedObj wpoDesignMatrix1D 1 γ_β γ_y t.1 t.2.1 t.2.2 y = wpoObj1D γ_β γ_y t (y 0) := by
  have hNorm1 : ∀ u : Fin 1 → ℝ, ‖WithLp.toLp 2 u‖ = |u 0| := fun u ↦ by
    rw [euclideanNorm_eq_sqrt_sum, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
  rw [wpoReducedObj_def, ridgeLoss_wpoDesignMatrix1D, abs_of_nonneg hy,
    ridgeEstimate_wpoDesignMatrix1D, hNorm1, hNorm1]
  simp [wpoObj1D]

private noncomputable def pickMin {α : Type*} (obj : α → ℝ → ℝ) (x y : α → ℝ) (t : α) : ℝ :=
  if obj t (x t) ≤ obj t (y t) then x t else y t

private lemma pickMin_mem {α : Type*} {obj : α → ℝ → ℝ} {x y : α → ℝ} {t : α}
    (hx : 0 ≤ x t ∧ x t ≤ 1) (hy : 0 ≤ y t ∧ y t ≤ 1) :
    0 ≤ pickMin obj x y t ∧ pickMin obj x y t ≤ 1 := by
  simp only [pickMin]; split_ifs <;> assumption

private lemma obj_pickMin_eq_min {α : Type*} (obj : α → ℝ → ℝ) (x y : α → ℝ) (t : α) :
    obj t (pickMin obj x y t) = min (obj t (x t)) (obj t (y t)) := by
  simp only [pickMin]; split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

private lemma measurable_wpoObj1D_comp (γ_β γ_y : ℝ)
    {c : ((Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ) → ℝ} (hc : Measurable c) :
    Measurable fun t ↦ wpoObj1D γ_β γ_y t (c t) := by
  unfold wpoObj1D
  have habs : Measurable (abs : ℝ → ℝ) := continuous_abs.measurable
  exact ((habs.comp ((measurable_snd.comp measurable_snd).sub (hc.div_const 2))).add
    (measurable_const.mul (habs.comp
      (((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)).sub
        (hc.div_const 2))))).add
    (measurable_const.mul
      (habs.comp (((measurable_pi_apply 0).comp measurable_fst).sub hc)))

private lemma abs_sub_affine_on_avoid {a u d k : ℝ} (had : a < d) (hau : a ≤ u) (hud : u ≤ d)
    (hk : ¬ (a < k ∧ k < d)) :
    |k - u| = (1 - (u - a) / (d - a)) * |k - a| + ((u - a) / (d - a)) * |k - d| := by
  have hda : d - a ≠ 0 := (sub_pos.mpr had).ne'
  rcases le_or_gt k a with hka | hak
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    field_simp [hda]; ring
  · have hdk : d ≤ k := not_lt.mp fun hkd ↦ hk ⟨hak, hkd⟩
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    field_simp [hda]; ring

private noncomputable def wpoPost1DScalar (γ_β γ_y : ℝ)
    (t : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ) : ℝ :=
  pickMin (wpoObj1D γ_β γ_y) (fun _ ↦ 0)
    (pickMin (wpoObj1D γ_β γ_y) (fun _ ↦ 1)
      (pickMin (wpoObj1D γ_β γ_y) (fun t ↦ clamp01 (2 * t.2.1 0))
        (pickMin (wpoObj1D γ_β γ_y) (fun t ↦ clamp01 (2 * t.2.2))
          (fun t ↦ clamp01 (t.1 0))))) t

/-- Explicit measurable Step-3 argmin post-processing solver for $X = [1]$ and $\lambda = 1$,
evaluating the piecewise-linear reduced objective on the five breakpoints
$\{0, 1, \mathrm{clamp}_{[0,1]}(2 \bar{\beta}), \mathrm{clamp}_{[0,1]}(2 \bar{\ell}),
\mathrm{clamp}_{[0,1]}(\tilde{y}^0)\}$ and returning a global minimizer in $[0, 1]^1$. -/
noncomputable def wpoPost1D (γ_β γ_y : ℝ) (t : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ) : Fin 1 → ℝ :=
  fun _ ↦ wpoPost1DScalar γ_β γ_y t

/-- Measurability of the explicit Step-3 argmin solver `wpoPost1D`. -/
theorem measurable_wpoPost1D (γ_β γ_y : ℝ) : Measurable (wpoPost1D γ_β γ_y) := by
  have hClamp : Measurable clamp01 :=
    (continuous_const.max (continuous_const.min continuous_id)).measurable
  have hPick : ∀ {x y : ((Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ) → ℝ}, Measurable x → Measurable y →
      Measurable (pickMin (wpoObj1D γ_β γ_y) x y) := fun hx hy ↦
    Measurable.ite (measurableSet_le (measurable_wpoObj1D_comp γ_β γ_y hx)
      (measurable_wpoObj1D_comp γ_β γ_y hy)) hx hy
  have hc2 : Measurable (fun t : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ clamp01 (2 * t.2.1 0)) :=
    hClamp.comp (measurable_const.mul
      ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)))
  have hc3 : Measurable (fun t : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ clamp01 (2 * t.2.2)) :=
    hClamp.comp (measurable_const.mul (measurable_snd.comp measurable_snd))
  have hc4 : Measurable (fun t : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ clamp01 (t.1 0)) :=
    hClamp.comp ((measurable_pi_apply 0).comp measurable_fst)
  exact measurable_pi_iff.mpr fun _ ↦
    hPick measurable_const (hPick measurable_const (hPick hc2 (hPick hc3 hc4)))

private lemma wpoPost1DScalar_mem (γ_β γ_y : ℝ) (t : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ) :
    0 ≤ wpoPost1DScalar γ_β γ_y t ∧ wpoPost1DScalar γ_β γ_y t ≤ 1 :=
  pickMin_mem ⟨le_rfl, zero_le_one⟩ (pickMin_mem ⟨zero_le_one, le_rfl⟩
    (pickMin_mem (clamp01_mem _) (pickMin_mem (clamp01_mem _) (clamp01_mem _))))

/-- For every transcript $t$, `wpoPost1D γ_β γ_y t` lies in $[0, 1]^1$ and globally minimizes
`wpoReducedObj` on $[0, 1]^1$ for $X = [1]$ and $\lambda = 1$. -/
theorem isMinOn_wpoReducedObj_wpoPost1D (γ_β γ_y : ℝ)
    (t : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ) :
    wpoPost1D γ_β γ_y t ∈ wpoBoxSet 1 ∧
      IsMinOn (wpoReducedObj wpoDesignMatrix1D 1 γ_β γ_y t.1 t.2.1 t.2.2)
        (wpoBoxSet 1) (wpoPost1D γ_β γ_y t) := by
  refine ⟨mem_wpoBoxSet_iff.mpr fun _ ↦ wpoPost1DScalar_mem γ_β γ_y t, fun y hy ↦ ?_⟩
  have hy0 : 0 ≤ y 0 ∧ y 0 ≤ 1 := (mem_wpoBoxSet_iff.mp hy) 0
  change wpoReducedObj wpoDesignMatrix1D 1 γ_β γ_y t.1 t.2.1 t.2.2 (wpoPost1D γ_β γ_y t) ≤
    wpoReducedObj wpoDesignMatrix1D 1 γ_β γ_y t.1 t.2.1 t.2.2 y
  rw [wpoReducedObj_wpoDesignMatrix1D γ_β γ_y t (wpoPost1DScalar_mem γ_β γ_y t).1,
    wpoReducedObj_wpoDesignMatrix1D γ_β γ_y t hy0.1]
  set u := y 0
  set f := wpoObj1D γ_β γ_y t
  set uStar := wpoPost1DScalar γ_β γ_y t
  change f uStar ≤ f u
  let S : Finset ℝ :=
    {0, 1, clamp01 (2 * t.2.1 0), clamp01 (2 * t.2.2), clamp01 (t.1 0)}
  have hLeS : ∀ c ∈ S, f uStar ≤ f c := by
    have hMin : f uStar = min (f 0) (min (f 1) (min (f (clamp01 (2 * t.2.1 0)))
        (min (f (clamp01 (2 * t.2.2))) (f (clamp01 (t.1 0)))))) := by
      simp only [f, uStar, wpoPost1DScalar, obj_pickMin_eq_min]
    intro c hc
    rw [hMin]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hMem01 : ∀ c ∈ S, 0 ≤ c ∧ c ≤ 1 := by
    intro c hc
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact clamp01_mem _
    · exact clamp01_mem _
    · exact clamp01_mem _
  let L := S.filter (· ≤ u)
  let R := S.filter (u ≤ ·)
  have hL : L.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp [S], hy0.1⟩⟩
  have hR : R.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨by simp [S], hy0.2⟩⟩
  let a := L.max' hL
  let d := R.min' hR
  have haS : a ∈ S := (Finset.mem_filter.mp (Finset.max'_mem L hL)).1
  have hdS : d ∈ S := (Finset.mem_filter.mp (Finset.min'_mem R hR)).1
  have hau : a ≤ u := (Finset.mem_filter.mp (Finset.max'_mem L hL)).2
  have hud : u ≤ d := (Finset.mem_filter.mp (Finset.min'_mem R hR)).2
  by_cases had : a < d
  · have hAvoidKink : ∀ k : ℝ, clamp01 k ∈ S → ¬ (a < k ∧ k < d) := by
      intro k hkS ⟨hak, hkd⟩
      have hClamp := clamp01_eq_self ((hMem01 a haS).1.trans hak.le)
        (hkd.le.trans (hMem01 d hdS).2)
      rcases le_total (clamp01 k) u with hcu | huc
      · have hLe : clamp01 k ≤ a := Finset.le_max' L _ (Finset.mem_filter.mpr ⟨hkS, hcu⟩)
        linarith
      · have hGe : d ≤ clamp01 k := Finset.min'_le R _ (Finset.mem_filter.mpr ⟨hkS, huc⟩)
        linarith
    have hA1 := abs_sub_affine_on_avoid had hau hud (hAvoidKink (2 * t.2.2) (by simp [S]))
    have hA2 := abs_sub_affine_on_avoid had hau hud (hAvoidKink (2 * t.2.1 0) (by simp [S]))
    have hA3 := abs_sub_affine_on_avoid had hau hud (hAvoidKink (t.1 0) (by simp [S]))
    set θ := (u - a) / (d - a)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hau) (sub_pos.mpr had).le
    have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr had)).mpr (sub_le_sub_right hud a)
    have hHalf : ∀ r x : ℝ, |r - x / 2| = (1 / 2 : ℝ) * |2 * r - x| := fun r x ↦ by
      have hEq : r - x / 2 = (1 / 2 : ℝ) * (2 * r - x) := by ring
      rw [hEq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hLin : f u = (1 - θ) * f a + θ * f d := by
      change wpoObj1D γ_β γ_y t u =
        (1 - θ) * wpoObj1D γ_β γ_y t a + θ * wpoObj1D γ_β γ_y t d
      simp only [wpoObj1D, hHalf]; rw [hA1, hA2, hA3]; dsimp only [θ]; ring
    have hfa : f uStar ≤ f a := hLeS a haS
    have hfd : f uStar ≤ f d := hLeS d hdS
    nlinarith
  · rw [le_antisymm (hud.trans (not_lt.mp had)) hau]
    exact hLeS a haS

/-- Genuine end-to-end witness for Algorithm 1 and Theorem 5: `wpoPost1D γ_β γ_y` is measurable,
globally minimizes the Step 3 reduced objective on $[0, 1]^1$ for every transcript, and yields an
$\varepsilon$-DP WPO mechanism with the exact Lemma 1 sensitivities. -/
theorem isAlphaDP_wpoMechanism_wpoPost1D (γ_β γ_y : ℝ) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    (∀ t, wpoPost1D γ_β γ_y t ∈ wpoBoxSet 1 ∧
      IsMinOn (wpoReducedObj wpoDesignMatrix1D 1 γ_β γ_y t.1 t.2.1 t.2.2)
        (wpoBoxSet 1) (wpoPost1D γ_β γ_y t)) ∧
    Measurable (wpoPost1D γ_β γ_y) ∧
    IsAlphaDP α ε
      (wpoMechanism wpoDesignMatrix1D 1 α
        (ridgeWeightSensitivityBound wpoDesignMatrix1D 1 α)
        (ridgeLossSensitivityBound wpoDesignMatrix1D 1 α)
        (ε / 2) (ε / 4) (wpoPost1D γ_β γ_y)) :=
  ⟨isMinOn_wpoReducedObj_wpoPost1D γ_β γ_y,
    measurable_wpoPost1D γ_β γ_y,
    isAlphaDP_wpoMechanism_exact wpoDesignMatrix1D wpoDesignMatrix1D_ne_zero zero_lt_one hα hε
      (measurable_wpoPost1D γ_β γ_y)⟩

end GenuineStep3Witness

/-! ### Section V.A experimental setup, projected-Laplace baseline, and $2 \times 1$ witness -/

section ExperimentalSetup

variable {m p : ℕ}

/-- Gaussian radial basis function feature $\varphi_\mu(x) = \exp(-(\frac{1}{2}|x - \mu|)^2)$. -/
noncomputable def gaussianRbfFeature (μ x : ℝ) : ℝ :=
  Real.exp (-((1 / 2 : ℝ) * |x - μ|) ^ 2)

/-- Unfolding formula for `gaussianRbfFeature`. -/
lemma gaussianRbfFeature_def (μ x : ℝ) :
    gaussianRbfFeature μ x = Real.exp (-((1 / 2 : ℝ) * |x - μ|) ^ 2) := by rfl

/-- Positivity of `gaussianRbfFeature`: $\varphi_\mu(x) > 0$. -/
lemma gaussianRbfFeature_pos (μ x : ℝ) : 0 < gaussianRbfFeature μ x := Real.exp_pos _

/-- At the center $x = \mu$, the Gaussian RBF feature equals $1$. -/
@[simp]
lemma gaussianRbfFeature_self (μ : ℝ) : gaussianRbfFeature μ μ = 1 := by
  simp [gaussianRbfFeature_def]

/-- Upper bound $\varphi_\mu(x) \le 1$ for `gaussianRbfFeature`. -/
lemma gaussianRbfFeature_le_one (μ x : ℝ) : gaussianRbfFeature μ x ≤ 1 := by
  rw [gaussianRbfFeature_def, Real.exp_le_one_iff, neg_nonpos]; exact sq_nonneg _

/-- Gaussian RBF design matrix $X_{i j} = \varphi_{\mu_j}(x_i)$. -/
noncomputable def gaussianRbfDesignMatrix (x : Fin m → ℝ) (μ : Fin p → ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i j ↦ gaussianRbfFeature (μ j) (x i)

/-- Entrywise evaluation of `gaussianRbfDesignMatrix`. -/
@[simp, grind =]
lemma gaussianRbfDesignMatrix_apply (x : Fin m → ℝ) (μ : Fin p → ℝ) (i : Fin m) (j : Fin p) :
    gaussianRbfDesignMatrix x μ i j = gaussianRbfFeature (μ j) (x i) := by rfl

/-- Coordinatewise projection of a vector onto the normalized box $[0, 1]^m$. -/
def unitIntervalProj (y : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ max 0 (min 1 (y i))

/-- Coordinatewise evaluation of `unitIntervalProj`. -/
@[simp, grind =]
lemma unitIntervalProj_apply (y : Fin m → ℝ) (i : Fin m) :
    unitIntervalProj y i = max 0 (min 1 (y i)) := by rfl

/-- Continuity of `unitIntervalProj`. -/
theorem continuous_unitIntervalProj : Continuous (unitIntervalProj (m := m)) :=
  continuous_pi fun i ↦ continuous_const.max (continuous_const.min (continuous_apply i))

/-- Measurability of `unitIntervalProj`. -/
theorem measurable_unitIntervalProj : Measurable (unitIntervalProj (m := m)) :=
  continuous_unitIntervalProj.measurable

/-- Every projected vector `unitIntervalProj y` belongs to $[0, 1]^m$. -/
lemma unitIntervalProj_mem_wpoBoxSet (y : Fin m → ℝ) : unitIntervalProj y ∈ wpoBoxSet m :=
  mem_wpoBoxSet_iff.mpr fun i ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 (y i))⟩

/-- Reference projected-Laplace mechanism on $[0, 1]^m$. -/
noncomputable def projectedLaplaceMechanism (α ε : ℝ) (y : Fin m → ℝ) : Measure (Fin m → ℝ) :=
  (laplacePiMeasure y (α / ε)).map unitIntervalProj

/-- Unfolding formula for `projectedLaplaceMechanism`. -/
lemma projectedLaplaceMechanism_def (α ε : ℝ) (y : Fin m → ℝ) :
    projectedLaplaceMechanism α ε y = (laplacePiMeasure y (α / ε)).map unitIntervalProj := by rfl

/-- The reference projected-Laplace mechanism satisfies $\varepsilon$-DP for $\alpha$-adjacent
datasets whenever $\alpha > 0$ and $\varepsilon > 0$. -/
theorem isAlphaDP_projectedLaplace {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    IsAlphaDP α ε (projectedLaplaceMechanism (m := m) α ε) :=
  (isAlphaDP_laplaceId hα hε).map measurable_unitIntervalProj

/-- Concrete $2 \times 1$ design matrix $X = [[1], [2]]^\top \in \mathbb{R}^{2 \times 1}$. -/
def exampleDesignMatrix : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![(1 : ℝ)], ![(2 : ℝ)]]

/-- `exampleDesignMatrix` is nonzero. -/
lemma exampleDesignMatrix_ne_zero : exampleDesignMatrix ≠ 0 := by
  intro hZero
  have h00 : exampleDesignMatrix 0 0 = 0 := by rw [hZero]; rfl
  norm_num [exampleDesignMatrix] at h00

/-- Non-vacuity witness on `exampleDesignMatrix` with $\lambda = 1$, $\alpha = 1$,
$\varepsilon = 1$. -/
theorem isAlphaDP_wpoMechanism_exampleDesignMatrix :
    0 < ridgeWeightSensitivityBound exampleDesignMatrix 1 1 ∧
      0 < ridgeLossSensitivityBound exampleDesignMatrix 1 1 ∧
      IsAlphaDP 1 1
        (wpoMechanism exampleDesignMatrix 1 1
          (ridgeWeightSensitivityBound exampleDesignMatrix 1 1)
          (ridgeLossSensitivityBound exampleDesignMatrix 1 1)
          (1 / 2) (1 / 4) (fun t ↦ unitIntervalProj t.1)) :=
  ⟨ridgeWeightSensitivityBound_pos exampleDesignMatrix_ne_zero zero_lt_one zero_lt_one,
    ridgeLossSensitivityBound_pos exampleDesignMatrix zero_lt_one zero_lt_one,
    isAlphaDP_wpoMechanism_exact exampleDesignMatrix exampleDesignMatrix_ne_zero
      zero_lt_one zero_lt_one zero_lt_one (measurable_unitIntervalProj.comp measurable_fst)⟩

end ExperimentalSetup

end Papers.arxiv_2303_11079
