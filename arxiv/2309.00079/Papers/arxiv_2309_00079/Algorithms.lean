module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias D. Cattaneo, Jason M. Klusowski,
   Boris Shigida, "On the Implicit Bias of Adam", arXiv:2309.00079 (v4),
   https://arxiv.org/abs/2309.00079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Adam
public import Papers.arxiv_2309_00079.Defs
public import Papers.arxiv_2309_00079.ExpAvg

/-!
# Optimization Algorithms and Modified ODEs for RMSProp and Adam

This module formalizes the discrete iterations, closed-form moment representations, auxiliary
functions ($R^{(n)}, M^{(n)}, L^{(n)}, \bar{L}^{(n)}, P^{(n)}, \bar{P}^{(n)}$), modified ODE
vector fields, and piecewise ODE solution predicates for all four adaptive optimization
algorithms in *On the Implicit Bias of Adam* (`arXiv:2309.00079v4`) by Matias D. Cattaneo,
Jason M. Klusowski, and Boris Shigida:

1. RMSProp with $\varepsilon$ outside the square root (`def:rmsprop-outside`, Appendix B,
`main.tex`).
2. RMSProp with $\varepsilon$ inside the square root (`def:rmsprop-inside`, Appendix C, `main.tex`).
3. Adam with $\varepsilon$ outside the square root (`def:adam-outside`, Appendix D, `main.tex`),
   including an exact trajectory equivalence bridging to the canonical
   `Optimization.adamRollout` carrier (`adamOutsideState_eq_adamRollout`).
4. Adam with $\varepsilon$ inside the square root (`def:adam` in Section 1.2 and
   `def:adam-inside` in Appendix E, `main.tex`).

## Main declarations

* `Papers.«arxiv-2309.00079».rmspropOutsideParam`, `rmspropInsideParam`, `adamOutsideParam`,
  `adamInsideParam`: Discrete iterates of the four algorithms.
* `Papers.«arxiv-2309.00079».rmspropOutsideODEVec`, `rmspropInsideODEVec`, `adamOutsideODEVec`,
  `adamInsideODEVec`: Piecewise modified ODE vector fields.
* `Papers.«arxiv-2309.00079».IsRMSPropOutsideODESolution`, `IsRMSPropInsideODESolution`,
  `IsAdamOutsideODESolution`, `IsAdamInsideODESolution`: Piecewise ODE solution predicates.
* `Papers.«arxiv-2309.00079».adamOutsideParams`, `batchGradMap`,
  `adamOutsideState_eq_adamRollout`: Exact equivalence between `adamOutsideState` and
  `Optimization.adamRollout`.

## Source correspondence

* `main.tex`, Section 1.2 (`def:adam`, Definition 1.1)
* `main.tex`, Section 3 (`eq:modified-adam-nth-step-modified-equation`, auxiliary functions)
* `main.tex`, Appendix B (`def:rmsprop-outside`, Definition B.1, `eq:rmsprop-iteration`,
  `eq:nth-step-modified-equation`)
* `main.tex`, Appendix C (`def:rmsprop-inside`, Definition C.1, `eq:mod-rmsprop-iteration`,
  `eq:mod-nth-step-modified-equation`, `eq:r-p-modified-rmsprop`)
* `main.tex`, Appendix D (`def:adam-outside`, Definition D.1, `eq:adam-iteration`,
  `eq:adam-nth-step-modified-equation`, `eq:r-p-adam`)
* `main.tex`, Appendix E (`def:adam-inside`, Definition E.1, `eq:mod-adam-iteration`,
  `eq:mod-adam-nth-step-modified-equation`, `eq:r-p-modified-adam`)
-/

public section

namespace Papers.arxiv_2309_00079

open Set
open scoped BigOperators

/-! ### 1. RMSProp with $\varepsilon$ Outside the Square Root (Definition B.1) -/

/-- Second-moment accumulator $\boldsymbol{\nu}^{(n)}$ and parameter $\boldsymbol{\theta}^{(n)}$
for RMSProp with $\varepsilon$ outside the square root (`def:rmsprop-outside`,
`eq:rmsprop-iteration`, `main.tex`, Appendix B). -/
noncomputable def rmspropOutsideState {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (θ₀ : ParamSpace p) : ℕ → ParamSpace p × ParamSpace p
  | 0 => (0, θ₀)
  | n + 1 =>
    let prev := rmspropOutsideState E ρ ε h θ₀ n
    let ν := prev.1
    let θ := prev.2
    let ν' : ParamSpace p := WithLp.toLp 2 fun j : Fin p ↦
      ρ * ν.ofLp j + (1 - ρ) * (partial1 (E n) j θ) ^ 2
    let θ' : ParamSpace p := WithLp.toLp 2 fun j : Fin p ↦
      θ.ofLp j - (h / (Real.sqrt (ν'.ofLp j) + ε)) * partial1 (E n) j θ
    (ν', θ')

/-- Second-moment vector $\boldsymbol{\nu}^{(n)}$ for RMSProp with $\varepsilon$ outside. -/
noncomputable def rmspropOutsideNu {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) : ParamSpace p :=
  (rmspropOutsideState E ρ ε h θ₀ n).1

/-- Discrete iterate $\boldsymbol{\theta}^{(n)}$ for RMSProp with $\varepsilon$ outside. -/
noncomputable def rmspropOutsideParam {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) : ParamSpace p :=
  (rmspropOutsideState E ρ ε h θ₀ n).2

@[simp]
lemma rmspropOutsideNu_zero {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (θ₀ : ParamSpace p) :
    rmspropOutsideNu E ρ ε h θ₀ 0 = 0 := by rfl

@[simp]
lemma rmspropOutsideParam_zero {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (θ₀ : ParamSpace p) :
    rmspropOutsideParam E ρ ε h θ₀ 0 = θ₀ := by rfl

/-- Closed form for $\nu_j^{(n+1)}$ in RMSProp with $\varepsilon$ outside:
$\nu_j^{(n+1)} = \sum_{k=0}^n \rho^{n-k}(1-\rho)(\nabla_j E_k(\theta^{(k)}))^2$. -/
lemma rmspropOutsideNu_succ_apply {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) (j : Fin p) :
    (rmspropOutsideNu E ρ ε h θ₀ (n + 1)).ofLp j =
      rawExpAvg ρ n (fun k ↦ (partial1 (E k) j (rmspropOutsideParam E ρ ε h θ₀ k)) ^ 2) := by
  induction n with
  | zero =>
    simp [rmspropOutsideNu, rmspropOutsideParam, rmspropOutsideState, rawExpAvg_def]
  | succ n ih =>
    rw [rawExpAvg_succ, ← ih]
    rfl

/-- One-step update formula for $\theta_j^{(n+1)}$ in RMSProp with $\varepsilon$ outside. -/
lemma rmspropOutsideParam_succ_apply {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) (j : Fin p) :
    (rmspropOutsideParam E ρ ε h θ₀ (n + 1)).ofLp j =
      (rmspropOutsideParam E ρ ε h θ₀ n).ofLp j -
        (h / (Real.sqrt (rawExpAvg ρ n
          (fun k ↦ (partial1 (E k) j (rmspropOutsideParam E ρ ε h θ₀ k)) ^ 2)) + ε)) *
          partial1 (E n) j (rmspropOutsideParam E ρ ε h θ₀ n) := by
  rw [← rmspropOutsideNu_succ_apply]
  rfl

/-- Auxiliary function $R_j^{(n)}(\theta)$ for RMSProp with $\varepsilon$ outside
(`def:rmsprop-outside`, `main.tex`, Appendix B). -/
noncomputable def rmspropOutsideR {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  Real.sqrt (rawExpAvg ρ n (fun k ↦ (partial1 (E k) j θ) ^ 2))

/-- Definitional unfolding of `rmspropOutsideR`. -/
lemma rmspropOutsideR_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    rmspropOutsideR E ρ n j θ =
      Real.sqrt (rawExpAvg ρ n (fun k ↦ (partial1 (E k) j θ) ^ 2)) := by rfl

/-- Auxiliary function $P_j^{(n)}(\theta)$ for RMSProp with $\varepsilon$ outside
(`def:rmsprop-outside`, `main.tex`, Appendix B). -/
noncomputable def rmspropOutsideP {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  rawExpAvg ρ n fun k ↦
    partial1 (E k) j θ *
      ∑ i : Fin p, partial2 (E k) i j θ *
        ∑ l ∈ Finset.Ico k n, partial1 (E l) i θ / (rmspropOutsideR E ρ l i θ + ε)

/-- Definitional unfolding of `rmspropOutsideP`. -/
lemma rmspropOutsideP_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    rmspropOutsideP E ρ ε n j θ = rawExpAvg ρ n fun k ↦
      partial1 (E k) j θ *
        ∑ i : Fin p, partial2 (E k) i j θ *
          ∑ l ∈ Finset.Ico k n, partial1 (E l) i θ / (rmspropOutsideR E ρ l i θ + ε) := by rfl

/-- Auxiliary function $\bar{P}_j^{(n)}(\theta)$ for RMSProp with $\varepsilon$ outside
(`def:rmsprop-outside`, `main.tex`, Appendix B). -/
noncomputable def rmspropOutsidePBar {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  rawExpAvg ρ n fun k ↦
    partial1 (E k) j θ *
      ∑ i : Fin p, partial2 (E k) i j θ *
        (partial1 (E n) i θ / (rmspropOutsideR E ρ n i θ + ε))

/-- Definitional unfolding of `rmspropOutsidePBar`. -/
lemma rmspropOutsidePBar_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    rmspropOutsidePBar E ρ ε n j θ = rawExpAvg ρ n fun k ↦
      partial1 (E k) j θ *
        ∑ i : Fin p, partial2 (E k) i j θ *
          (partial1 (E n) i θ / (rmspropOutsideR E ρ n i θ + ε)) := by rfl

/-- Right-hand side vector field of the $n$-th step modified ODE for RMSProp with $\varepsilon$
outside (`eq:nth-step-modified-equation`, `main.tex`, Appendix B). -/
noncomputable def rmspropOutsideODEVec {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (n : ℕ) (θ : ParamSpace p) : ParamSpace p :=
  WithLp.toLp 2 fun j : Fin p ↦
    -partial1 (E n) j θ / (rmspropOutsideR E ρ n j θ + ε) +
      h * ((partial1 (E n) j θ *
              (2 * rmspropOutsideP E ρ ε n j θ + rmspropOutsidePBar E ρ ε n j θ)) /
            (2 * (rmspropOutsideR E ρ n j θ + ε) ^ 2 * rmspropOutsideR E ρ n j θ) -
          (∑ i : Fin p, partial2 (E n) i j θ *
            (partial1 (E n) i θ / (rmspropOutsideR E ρ n i θ + ε))) /
            (2 * (rmspropOutsideR E ρ n j θ + ε)))

/-- Coordinate evaluation of `rmspropOutsideODEVec`. -/
@[simp]
lemma rmspropOutsideODEVec_ofLp_apply {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (n : ℕ) (θ : ParamSpace p) (j : Fin p) :
    (rmspropOutsideODEVec E ρ ε h n θ).ofLp j =
      -partial1 (E n) j θ / (rmspropOutsideR E ρ n j θ + ε) +
        h * ((partial1 (E n) j θ *
                (2 * rmspropOutsideP E ρ ε n j θ + rmspropOutsidePBar E ρ ε n j θ)) /
              (2 * (rmspropOutsideR E ρ n j θ + ε) ^ 2 * rmspropOutsideR E ρ n j θ) -
            (∑ i : Fin p, partial2 (E n) i j θ *
              (partial1 (E n) i θ / (rmspropOutsideR E ρ n i θ + ε))) /
              (2 * (rmspropOutsideR E ρ n j θ + ε))) := by rfl

/-- Predicate stating that $\tilde{\theta} : \mathbb{R} \to \mathbb{R}^p$ is a continuous piecewise
solution to the modified ODE (`eq:nth-step-modified-equation`) for RMSProp with $\varepsilon$
outside on each step interval $[n h, (n+1) h]$ with $\tilde{\theta}(0) = \theta^{(0)}$
(`def:rmsprop-outside`, `main.tex`, Appendix B). -/
structure IsRMSPropOutsideODESolution {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (θ₀ : ParamSpace p) (θ_tilde : ℝ → ParamSpace p) : Prop where
  /-- Initial condition $\tilde{\theta}(0) = \theta^{(0)}$. -/
  init : θ_tilde 0 = θ₀
  /-- On each step interval $[n h, (n+1) h]$, $\tilde{\theta}$ satisfies the $n$-th modified ODE. -/
  step_ode : ∀ (n : ℕ) (t : ℝ), t ∈ Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h) →
    HasDerivWithinAt θ_tilde (rmspropOutsideODEVec E ρ ε h n (θ_tilde t))
      (Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)) t

/-- Horizon-scoped piecewise ODE solution predicate for RMSProp with $\varepsilon$ outside,
requiring the $n$-th modified ODE only for $n \le N$ (i.e. on $[0, (N + 1) h]$). -/
structure IsRMSPropOutsideODESolutionOn {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (N : ℕ) (θ₀ : ParamSpace p) (θ_tilde : ℝ → ParamSpace p) : Prop where
  /-- Initial condition $\tilde{\theta}(0) = \theta^{(0)}$. -/
  init : θ_tilde 0 = θ₀
  /-- On each step interval $[n h, (n+1) h]$ with $n \le N$, $\tilde{\theta}$ satisfies the
  $n$-th modified ODE. -/
  step_ode : ∀ (n : ℕ), n ≤ N → ∀ (t : ℝ), t ∈ Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h) →
    HasDerivWithinAt θ_tilde (rmspropOutsideODEVec E ρ ε h n (θ_tilde t))
      (Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)) t

/-- A global RMSProp-outside piecewise ODE solution restricts to any finite horizon $N$. -/
lemma IsRMSPropOutsideODESolution.toOn {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {ρ ε h : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hODE : IsRMSPropOutsideODESolution E ρ ε h θ₀ θ_tilde) (N : ℕ) :
    IsRMSPropOutsideODESolutionOn E ρ ε h N θ₀ θ_tilde :=
  ⟨hODE.init, fun n _ t ht ↦ hODE.step_ode n t ht⟩

/-! ### 2. RMSProp with $\varepsilon$ Inside the Square Root (Definition C.1) -/

/-- Second-moment accumulator $\boldsymbol{\nu}^{(n)}$ and parameter $\boldsymbol{\theta}^{(n)}$
for RMSProp with $\varepsilon$ inside the square root (`def:rmsprop-inside`,
`eq:mod-rmsprop-iteration`, `main.tex`, Appendix C). -/
noncomputable def rmspropInsideState {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (θ₀ : ParamSpace p) : ℕ → ParamSpace p × ParamSpace p
  | 0 => (0, θ₀)
  | n + 1 =>
    let prev := rmspropInsideState E ρ ε h θ₀ n
    let ν := prev.1
    let θ := prev.2
    let ν' : ParamSpace p := WithLp.toLp 2 fun j : Fin p ↦
      ρ * ν.ofLp j + (1 - ρ) * (partial1 (E n) j θ) ^ 2
    let θ' : ParamSpace p := WithLp.toLp 2 fun j : Fin p ↦
      θ.ofLp j - (h / Real.sqrt (ν'.ofLp j + ε)) * partial1 (E n) j θ
    (ν', θ')

/-- Second-moment vector $\boldsymbol{\nu}^{(n)}$ for RMSProp with $\varepsilon$ inside. -/
noncomputable def rmspropInsideNu {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) : ParamSpace p :=
  (rmspropInsideState E ρ ε h θ₀ n).1

/-- Discrete iterate $\boldsymbol{\theta}^{(n)}$ for RMSProp with $\varepsilon$ inside. -/
noncomputable def rmspropInsideParam {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) : ParamSpace p :=
  (rmspropInsideState E ρ ε h θ₀ n).2

@[simp]
lemma rmspropInsideNu_zero {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (θ₀ : ParamSpace p) :
    rmspropInsideNu E ρ ε h θ₀ 0 = 0 := by rfl

@[simp]
lemma rmspropInsideParam_zero {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (θ₀ : ParamSpace p) :
    rmspropInsideParam E ρ ε h θ₀ 0 = θ₀ := by rfl

/-- Closed form for $\nu_j^{(n+1)}$ in RMSProp with $\varepsilon$ inside. -/
lemma rmspropInsideNu_succ_apply {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) (j : Fin p) :
    (rmspropInsideNu E ρ ε h θ₀ (n + 1)).ofLp j =
      rawExpAvg ρ n (fun k ↦ (partial1 (E k) j (rmspropInsideParam E ρ ε h θ₀ k)) ^ 2) := by
  induction n with
  | zero =>
    simp [rmspropInsideNu, rmspropInsideParam, rmspropInsideState, rawExpAvg_def]
  | succ n ih =>
    rw [rawExpAvg_succ, ← ih]
    rfl

/-- One-step update formula for $\theta_j^{(n+1)}$ in RMSProp with $\varepsilon$ inside. -/
lemma rmspropInsideParam_succ_apply {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) (j : Fin p) :
    (rmspropInsideParam E ρ ε h θ₀ (n + 1)).ofLp j =
      (rmspropInsideParam E ρ ε h θ₀ n).ofLp j -
        (h / Real.sqrt (rawExpAvg ρ n
          (fun k ↦ (partial1 (E k) j (rmspropInsideParam E ρ ε h θ₀ k)) ^ 2) + ε)) *
          partial1 (E n) j (rmspropInsideParam E ρ ε h θ₀ n) := by
  rw [← rmspropInsideNu_succ_apply]
  rfl

/-- Auxiliary function $R_j^{(n)}(\theta)$ for RMSProp with $\varepsilon$ inside
(`eq:r-p-modified-rmsprop`, `main.tex`, Appendix C). -/
noncomputable def rmspropInsideR {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  Real.sqrt (rawExpAvg ρ n (fun k ↦ (partial1 (E k) j θ) ^ 2) + ε)

/-- Definitional unfolding of `rmspropInsideR`. -/
lemma rmspropInsideR_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    rmspropInsideR E ρ ε n j θ =
      Real.sqrt (rawExpAvg ρ n (fun k ↦ (partial1 (E k) j θ) ^ 2) + ε) := by rfl

/-- Auxiliary function $P_j^{(n)}(\theta)$ for RMSProp with $\varepsilon$ inside
(`eq:r-p-modified-rmsprop`, `main.tex`, Appendix C). -/
noncomputable def rmspropInsideP {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  rawExpAvg ρ n fun k ↦
    partial1 (E k) j θ *
      ∑ i : Fin p, partial2 (E k) i j θ *
        ∑ l ∈ Finset.Ico k n, partial1 (E l) i θ / rmspropInsideR E ρ ε l i θ

/-- Definitional unfolding of `rmspropInsideP`. -/
lemma rmspropInsideP_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    rmspropInsideP E ρ ε n j θ = rawExpAvg ρ n fun k ↦
      partial1 (E k) j θ *
        ∑ i : Fin p, partial2 (E k) i j θ *
          ∑ l ∈ Finset.Ico k n, partial1 (E l) i θ / rmspropInsideR E ρ ε l i θ := by rfl

/-- Auxiliary function $\bar{P}_j^{(n)}(\theta)$ for RMSProp with $\varepsilon$ inside
(`eq:r-p-modified-rmsprop`, `main.tex`, Appendix C). -/
noncomputable def rmspropInsidePBar {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  rawExpAvg ρ n fun k ↦
    partial1 (E k) j θ *
      ∑ i : Fin p, partial2 (E k) i j θ *
        (partial1 (E n) i θ / rmspropInsideR E ρ ε n i θ)

/-- Definitional unfolding of `rmspropInsidePBar`. -/
lemma rmspropInsidePBar_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    rmspropInsidePBar E ρ ε n j θ = rawExpAvg ρ n fun k ↦
      partial1 (E k) j θ *
        ∑ i : Fin p, partial2 (E k) i j θ *
          (partial1 (E n) i θ / rmspropInsideR E ρ ε n i θ) := by rfl

/-- Right-hand side vector field of the $n$-th step modified ODE for RMSProp with $\varepsilon$
inside (`eq:mod-nth-step-modified-equation`, `main.tex`, Appendix C). -/
noncomputable def rmspropInsideODEVec {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (n : ℕ) (θ : ParamSpace p) : ParamSpace p :=
  WithLp.toLp 2 fun j : Fin p ↦
    -partial1 (E n) j θ / rmspropInsideR E ρ ε n j θ +
      h * ((partial1 (E n) j θ *
              (2 * rmspropInsideP E ρ ε n j θ + rmspropInsidePBar E ρ ε n j θ)) /
            (2 * (rmspropInsideR E ρ ε n j θ) ^ 3) -
          (∑ i : Fin p, partial2 (E n) i j θ *
            (partial1 (E n) i θ / rmspropInsideR E ρ ε n i θ)) /
            (2 * rmspropInsideR E ρ ε n j θ))

/-- Coordinate evaluation of `rmspropInsideODEVec`. -/
@[simp]
lemma rmspropInsideODEVec_ofLp_apply {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (n : ℕ) (θ : ParamSpace p) (j : Fin p) :
    (rmspropInsideODEVec E ρ ε h n θ).ofLp j =
      -partial1 (E n) j θ / rmspropInsideR E ρ ε n j θ +
        h * ((partial1 (E n) j θ *
                (2 * rmspropInsideP E ρ ε n j θ + rmspropInsidePBar E ρ ε n j θ)) /
              (2 * (rmspropInsideR E ρ ε n j θ) ^ 3) -
            (∑ i : Fin p, partial2 (E n) i j θ *
              (partial1 (E n) i θ / rmspropInsideR E ρ ε n i θ)) /
              (2 * rmspropInsideR E ρ ε n j θ)) := by rfl

/-- Predicate stating that $\tilde{\theta} : \mathbb{R} \to \mathbb{R}^p$ is a continuous piecewise
solution to the modified ODE (`eq:mod-nth-step-modified-equation`) for RMSProp with $\varepsilon$
inside on each step interval $[n h, (n+1) h]$ with $\tilde{\theta}(0) = \theta^{(0)}$
(`def:rmsprop-inside`, `main.tex`, Appendix C). -/
structure IsRMSPropInsideODESolution {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε h : ℝ) (θ₀ : ParamSpace p) (θ_tilde : ℝ → ParamSpace p) : Prop where
  /-- Initial condition $\tilde{\theta}(0) = \theta^{(0)}$. -/
  init : θ_tilde 0 = θ₀
  /-- On each step interval $[n h, (n+1) h]$, $\tilde{\theta}$ satisfies the $n$-th modified ODE. -/
  step_ode : ∀ (n : ℕ) (t : ℝ), t ∈ Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h) →
    HasDerivWithinAt θ_tilde (rmspropInsideODEVec E ρ ε h n (θ_tilde t))
      (Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)) t

/-! ### 3. Adam with $\varepsilon$ Outside the Square Root (Definition D.1) & Bridge -/

/-- State $(\boldsymbol{\nu}^{(n)}, \mathbf{m}^{(n)}, \boldsymbol{\theta}^{(n)})$ for Adam with
$\varepsilon$ outside the square root (`def:adam-outside`, `main.tex`, Appendix D). -/
noncomputable def adamOutsideState {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) : ℕ → ParamSpace p × ParamSpace p × ParamSpace p
  | 0 => (0, 0, θ₀)
  | n + 1 =>
    let prev := adamOutsideState E β ρ ε h θ₀ n
    let ν := prev.1
    let m := prev.2.1
    let θ := prev.2.2
    let ν' : ParamSpace p := WithLp.toLp 2 fun j : Fin p ↦
      ρ * ν.ofLp j + (1 - ρ) * (partial1 (E n) j θ) ^ 2
    let m' : ParamSpace p := WithLp.toLp 2 fun j : Fin p ↦
      β * m.ofLp j + (1 - β) * partial1 (E n) j θ
    let θ' : ParamSpace p := WithLp.toLp 2 fun j : Fin p ↦
      θ.ofLp j - h * ((m'.ofLp j / (1 - β ^ (n + 1))) /
        (Real.sqrt (ν'.ofLp j / (1 - ρ ^ (n + 1))) + ε))
    (ν', m', θ')

/-- Second-moment vector $\boldsymbol{\nu}^{(n)}$ for Adam with $\varepsilon$ outside. -/
noncomputable def adamOutsideNu {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) : ParamSpace p :=
  (adamOutsideState E β ρ ε h θ₀ n).1

/-- First-moment vector $\mathbf{m}^{(n)}$ for Adam with $\varepsilon$ outside. -/
noncomputable def adamOutsideM {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) : ParamSpace p :=
  (adamOutsideState E β ρ ε h θ₀ n).2.1

/-- Discrete iterate $\boldsymbol{\theta}^{(n)}$ for Adam with $\varepsilon$ outside. -/
noncomputable def adamOutsideParam {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) : ParamSpace p :=
  (adamOutsideState E β ρ ε h θ₀ n).2.2

@[simp]
lemma adamOutsideNu_zero {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) :
    adamOutsideNu E β ρ ε h θ₀ 0 = 0 := by rfl

@[simp]
lemma adamOutsideM_zero {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) :
    adamOutsideM E β ρ ε h θ₀ 0 = 0 := by rfl

@[simp]
lemma adamOutsideParam_zero {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) :
    adamOutsideParam E β ρ ε h θ₀ 0 = θ₀ := by rfl

/-- Closed form for $\nu_j^{(n+1)}$ in Adam with $\varepsilon$ outside. -/
lemma adamOutsideNu_succ_apply {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) (j : Fin p) :
    (adamOutsideNu E β ρ ε h θ₀ (n + 1)).ofLp j =
      rawExpAvg ρ n (fun k ↦ (partial1 (E k) j (adamOutsideParam E β ρ ε h θ₀ k)) ^ 2) := by
  induction n with
  | zero =>
    simp [adamOutsideNu, adamOutsideParam, adamOutsideState, rawExpAvg_def]
  | succ n ih =>
    rw [rawExpAvg_succ, ← ih]
    rfl

/-- Closed form for $m_j^{(n+1)}$ in Adam with $\varepsilon$ outside. -/
lemma adamOutsideM_succ_apply {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) (j : Fin p) :
    (adamOutsideM E β ρ ε h θ₀ (n + 1)).ofLp j =
      rawExpAvg β n (fun k ↦ partial1 (E k) j (adamOutsideParam E β ρ ε h θ₀ k)) := by
  induction n with
  | zero =>
    simp [adamOutsideM, adamOutsideParam, adamOutsideState, rawExpAvg_def]
  | succ n ih =>
    rw [rawExpAvg_succ, ← ih]
    rfl

/-- Rewritten closed-form update (`eq:adam-iteration`, `main.tex`, Appendix D) for Adam with
$\varepsilon$ outside in terms of the exponential averaging operator `expAvg`. -/
lemma adamOutsideParam_succ_apply {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) (j : Fin p) :
    (adamOutsideParam E β ρ ε h θ₀ (n + 1)).ofLp j =
      (adamOutsideParam E β ρ ε h θ₀ n).ofLp j -
        h * (expAvg β n (fun k ↦ partial1 (E k) j (adamOutsideParam E β ρ ε h θ₀ k)) /
          (Real.sqrt (expAvg ρ n
            (fun k ↦ (partial1 (E k) j (adamOutsideParam E β ρ ε h θ₀ k)) ^ 2)) + ε)) := by
  change (adamOutsideParam E β ρ ε h θ₀ n).ofLp j -
      h * (((adamOutsideM E β ρ ε h θ₀ (n + 1)).ofLp j / (1 - β ^ (n + 1))) /
        (Real.sqrt ((adamOutsideNu E β ρ ε h θ₀ (n + 1)).ofLp j / (1 - ρ ^ (n + 1))) + ε)) = _
  rw [adamOutsideM_succ_apply, adamOutsideNu_succ_apply, expAvg_def, expAvg_def]
  simp only [one_div, inv_mul_eq_div]

/-- Canonical `Optimization.AdamParams` corresponding to `(β, ρ, ε, h)`. -/
def adamOutsideParams (β ρ ε h : ℝ) : Optimization.AdamParams where
  lr := h
  beta1 := β
  beta2 := ρ
  eps := ε

@[simp] lemma adamOutsideParams_lr (β ρ ε h : ℝ) :
    (adamOutsideParams β ρ ε h).lr = h := by rfl
@[simp] lemma adamOutsideParams_beta1 (β ρ ε h : ℝ) :
    (adamOutsideParams β ρ ε h).beta1 = β := by rfl
@[simp] lemma adamOutsideParams_beta2 (β ρ ε h : ℝ) :
    (adamOutsideParams β ρ ε h).beta2 = ρ := by rfl
@[simp] lemma adamOutsideParams_eps (β ρ ε h : ℝ) :
    (adamOutsideParams β ρ ε h).eps = ε := by rfl

/-- Admissibility of `adamOutsideParams` matches the hyperparameter range. -/
lemma adamOutsideParams_isAdmissible_iff (β ρ ε h : ℝ) :
    (adamOutsideParams β ρ ε h).IsAdmissible ↔
      0 < h ∧ β ∈ Ico (0 : ℝ) 1 ∧ ρ ∈ Ico (0 : ℝ) 1 ∧ 0 < ε := by
  simp [Optimization.AdamParams.isAdmissible_iff, Set.mem_Ico, and_assoc]

/-- Coordinatewise gradient oracle on `Fin p → ℝ` induced by mini-batch losses `E`. -/
noncomputable def batchGradMap {p : ℕ} (E : ℕ → ParamSpace p → ℝ) :
    ℕ → (Fin p → ℝ) → (Fin p → ℝ) :=
  fun k θ j ↦ partial1 (E k) j (WithLp.toLp 2 θ)

/-- Coordinate evaluation of `batchGradMap`. -/
@[simp]
lemma batchGradMap_apply {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (k : ℕ) (θ : Fin p → ℝ) (j : Fin p) :
    batchGradMap E k θ j = partial1 (E k) j (WithLp.toLp 2 θ) := by rfl

/-- Exact trajectory equivalence between `adamOutsideState` and the canonical
`Optimization.adamRollout` state on `Fin p → ℝ`. -/
theorem adamOutsideState_eq_adamRollout {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) :
    let st := Optimization.adamRollout (adamOutsideParams β ρ ε h) (batchGradMap E)
      n (Optimization.AdamState.init θ₀.ofLp)
    (adamOutsideNu E β ρ ε h θ₀ n).ofLp = st.secondMoment ∧
      (adamOutsideM E β ρ ε h θ₀ n).ofLp = st.firstMoment ∧
      (adamOutsideParam E β ρ ε h θ₀ n).ofLp = st.params := by
  induction n with
  | zero =>
    simp [Optimization.adamRollout_zero, Optimization.AdamState.init_def]
  | succ n ih =>
    dsimp only at ih ⊢
    rcases ih with ⟨ihNu, ihM, ihP⟩
    have hstep : (Optimization.adamRollout (adamOutsideParams β ρ ε h) (batchGradMap E)
        n (Optimization.AdamState.init θ₀.ofLp)).step = n := by
      simp [Optimization.adamRollout_step]
    rw [Optimization.adamRollout_succ, hstep]
    have hgrad : batchGradMap E n
        (Optimization.adamRollout (adamOutsideParams β ρ ε h) (batchGradMap E)
          n (Optimization.AdamState.init θ₀.ofLp)).params =
        fun j ↦ partial1 (E n) j (adamOutsideParam E β ρ ε h θ₀ n) := by
      ext j
      rw [batchGradMap_apply, ← ihP]
    refine ⟨?_, ?_, ?_⟩
    · ext j
      rw [Optimization.adamStep_secondMoment, hgrad, ← ihNu]
      rfl
    · ext j
      rw [Optimization.adamStep_firstMoment, hgrad, ← ihM]
      rfl
    · ext j
      rw [Optimization.adamStep_params, hstep, hgrad, ← ihP, ← ihM, ← ihNu]
      rfl

/-- Exact parameter equivalence between `adamOutsideParam` and `Optimization.adamRollout`. -/
theorem adamOutsideParam_eq_adamRollout_params {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) :
    adamOutsideParam E β ρ ε h θ₀ n =
      WithLp.toLp 2 (Optimization.adamRollout (adamOutsideParams β ρ ε h) (batchGradMap E)
        n (Optimization.AdamState.init θ₀.ofLp)).params := by
  ext j
  exact congrFun (adamOutsideState_eq_adamRollout E β ρ ε h θ₀ n).2.2 j

/-- Auxiliary function $R_j^{(n)}(\theta)$ for Adam with $\varepsilon$ outside
(`eq:r-p-adam`, `main.tex`, Appendix D). -/
noncomputable def adamOutsideR {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  Real.sqrt (expAvg ρ n (fun k ↦ (partial1 (E k) j θ) ^ 2))

/-- Definitional unfolding of `adamOutsideR`. -/
lemma adamOutsideR_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    adamOutsideR E ρ n j θ = Real.sqrt (expAvg ρ n (fun k ↦ (partial1 (E k) j θ) ^ 2)) := by rfl

/-- Auxiliary function $M_j^{(n)}(\theta)$ for Adam (`eq:r-p-adam` and
`eq:r-p-modified-adam`, `main.tex`, Appendices D & E). -/
noncomputable def adamM {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  expAvg β n (fun k ↦ partial1 (E k) j θ)

/-- Definitional unfolding of `adamM`. -/
lemma adamM_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    adamM E β n j θ = expAvg β n (fun k ↦ partial1 (E k) j θ) := by rfl

/-- Auxiliary function $L_j^{(n)}(\theta)$ for Adam with $\varepsilon$ outside
(`eq:r-p-adam`, `main.tex`, Appendix D). -/
noncomputable def adamOutsideL {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  expAvg β n fun k ↦
    ∑ i : Fin p, partial2 (E k) i j θ *
      ∑ l ∈ Finset.Ico k n, adamM E β l i θ / (adamOutsideR E ρ l i θ + ε)

/-- Definitional unfolding of `adamOutsideL`. -/
lemma adamOutsideL_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    adamOutsideL E β ρ ε n j θ = expAvg β n fun k ↦
      ∑ i : Fin p, partial2 (E k) i j θ *
        ∑ l ∈ Finset.Ico k n, adamM E β l i θ / (adamOutsideR E ρ l i θ + ε) := by rfl

/-- Auxiliary function $\bar{L}_j^{(n)}(\theta)$ for Adam with $\varepsilon$ outside
(`eq:r-p-adam`, `main.tex`, Appendix D). -/
noncomputable def adamOutsideLBar {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  expAvg β n fun k ↦
    ∑ i : Fin p, partial2 (E k) i j θ *
      (adamM E β n i θ / (adamOutsideR E ρ n i θ + ε))

/-- Definitional unfolding of `adamOutsideLBar`. -/
lemma adamOutsideLBar_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    adamOutsideLBar E β ρ ε n j θ = expAvg β n fun k ↦
      ∑ i : Fin p, partial2 (E k) i j θ *
        (adamM E β n i θ / (adamOutsideR E ρ n i θ + ε)) := by rfl

/-- Auxiliary function $P_j^{(n)}(\theta)$ for Adam with $\varepsilon$ outside
(`eq:r-p-adam`, `main.tex`, Appendix D). -/
noncomputable def adamOutsideP {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  expAvg ρ n fun k ↦
    partial1 (E k) j θ *
      ∑ i : Fin p, partial2 (E k) i j θ *
        ∑ l ∈ Finset.Ico k n, adamM E β l i θ / (adamOutsideR E ρ l i θ + ε)

/-- Definitional unfolding of `adamOutsideP`. -/
lemma adamOutsideP_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    adamOutsideP E β ρ ε n j θ = expAvg ρ n fun k ↦
      partial1 (E k) j θ *
        ∑ i : Fin p, partial2 (E k) i j θ *
          ∑ l ∈ Finset.Ico k n, adamM E β l i θ / (adamOutsideR E ρ l i θ + ε) := by rfl

/-- Auxiliary function $\bar{P}_j^{(n)}(\theta)$ for Adam with $\varepsilon$ outside
(`eq:r-p-adam`, `main.tex`, Appendix D). -/
noncomputable def adamOutsidePBar {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  expAvg ρ n fun k ↦
    partial1 (E k) j θ *
      ∑ i : Fin p, partial2 (E k) i j θ *
        (adamM E β n i θ / (adamOutsideR E ρ n i θ + ε))

/-- Definitional unfolding of `adamOutsidePBar`. -/
lemma adamOutsidePBar_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    adamOutsidePBar E β ρ ε n j θ = expAvg ρ n fun k ↦
      partial1 (E k) j θ *
        ∑ i : Fin p, partial2 (E k) i j θ *
          (adamM E β n i θ / (adamOutsideR E ρ n i θ + ε)) := by rfl

/-- Right-hand side vector field of the $n$-th step modified ODE for Adam with $\varepsilon$
outside (`eq:adam-nth-step-modified-equation`, `main.tex`, Appendix D). -/
noncomputable def adamOutsideODEVec {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (n : ℕ) (θ : ParamSpace p) : ParamSpace p :=
  WithLp.toLp 2 fun j : Fin p ↦
    -adamM E β n j θ / (adamOutsideR E ρ n j θ + ε) +
      h * ((adamM E β n j θ *
              (2 * adamOutsideP E β ρ ε n j θ + adamOutsidePBar E β ρ ε n j θ)) /
            (2 * (adamOutsideR E ρ n j θ + ε) ^ 2 * adamOutsideR E ρ n j θ) -
          (2 * adamOutsideL E β ρ ε n j θ + adamOutsideLBar E β ρ ε n j θ) /
            (2 * (adamOutsideR E ρ n j θ + ε)))

/-- Coordinate evaluation of `adamOutsideODEVec`. -/
@[simp]
lemma adamOutsideODEVec_ofLp_apply {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (n : ℕ) (θ : ParamSpace p) (j : Fin p) :
    (adamOutsideODEVec E β ρ ε h n θ).ofLp j =
      -adamM E β n j θ / (adamOutsideR E ρ n j θ + ε) +
        h * ((adamM E β n j θ *
                (2 * adamOutsideP E β ρ ε n j θ + adamOutsidePBar E β ρ ε n j θ)) /
              (2 * (adamOutsideR E ρ n j θ + ε) ^ 2 * adamOutsideR E ρ n j θ) -
            (2 * adamOutsideL E β ρ ε n j θ + adamOutsideLBar E β ρ ε n j θ) /
              (2 * (adamOutsideR E ρ n j θ + ε))) := by rfl

/-- Predicate stating that $\tilde{\theta} : \mathbb{R} \to \mathbb{R}^p$ is a continuous piecewise
solution to the modified ODE (`eq:adam-nth-step-modified-equation`) for Adam with $\varepsilon$
outside on each step interval $[n h, (n+1) h]$ with $\tilde{\theta}(0) = \theta^{(0)}$
(`def:adam-outside`, `main.tex`, Appendix D). -/
structure IsAdamOutsideODESolution {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) (θ_tilde : ℝ → ParamSpace p) : Prop where
  /-- Initial condition $\tilde{\theta}(0) = \theta^{(0)}$. -/
  init : θ_tilde 0 = θ₀
  /-- On each step interval $[n h, (n+1) h]$, $\tilde{\theta}$ satisfies the $n$-th modified ODE. -/
  step_ode : ∀ (n : ℕ) (t : ℝ), t ∈ Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h) →
    HasDerivWithinAt θ_tilde (adamOutsideODEVec E β ρ ε h n (θ_tilde t))
      (Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)) t

/-- Horizon-scoped piecewise ODE solution predicate for Adam with $\varepsilon$ outside,
requiring the $n$-th modified ODE only for $n \le N$ (i.e. on $[0, (N + 1) h]$). -/
structure IsAdamOutsideODESolutionOn {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (N : ℕ) (θ₀ : ParamSpace p) (θ_tilde : ℝ → ParamSpace p) : Prop where
  /-- Initial condition $\tilde{\theta}(0) = \theta^{(0)}$. -/
  init : θ_tilde 0 = θ₀
  /-- On each step interval $[n h, (n+1) h]$ with $n \le N$, $\tilde{\theta}$ satisfies the
  $n$-th modified ODE. -/
  step_ode : ∀ (n : ℕ), n ≤ N → ∀ (t : ℝ), t ∈ Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h) →
    HasDerivWithinAt θ_tilde (adamOutsideODEVec E β ρ ε h n (θ_tilde t))
      (Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)) t

/-- A global Adam-outside piecewise ODE solution restricts to any finite horizon $N$. -/
lemma IsAdamOutsideODESolution.toOn {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {β ρ ε h : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hODE : IsAdamOutsideODESolution E β ρ ε h θ₀ θ_tilde) (N : ℕ) :
    IsAdamOutsideODESolutionOn E β ρ ε h N θ₀ θ_tilde :=
  ⟨hODE.init, fun n _ t ht ↦ hODE.step_ode n t ht⟩

/-! ### 4. Adam with $\varepsilon$ Inside the Square Root (Definition 1.1 / Definition E.1) -/

/-- State $(\boldsymbol{\nu}^{(n)}, \mathbf{m}^{(n)}, \boldsymbol{\theta}^{(n)})$ for Adam with
$\varepsilon$ inside the square root (`def:adam` in Section 1.2 and
`def:adam-inside` in Appendix E, `main.tex`). -/
noncomputable def adamInsideState {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) : ℕ → ParamSpace p × ParamSpace p × ParamSpace p
  | 0 => (0, 0, θ₀)
  | n + 1 =>
    let prev := adamInsideState E β ρ ε h θ₀ n
    let ν := prev.1
    let m := prev.2.1
    let θ := prev.2.2
    let ν' : ParamSpace p := WithLp.toLp 2 fun j : Fin p ↦
      ρ * ν.ofLp j + (1 - ρ) * (partial1 (E n) j θ) ^ 2
    let m' : ParamSpace p := WithLp.toLp 2 fun j : Fin p ↦
      β * m.ofLp j + (1 - β) * partial1 (E n) j θ
    let θ' : ParamSpace p := WithLp.toLp 2 fun j : Fin p ↦
      θ.ofLp j - h * ((m'.ofLp j / (1 - β ^ (n + 1))) /
        Real.sqrt (ν'.ofLp j / (1 - ρ ^ (n + 1)) + ε))
    (ν', m', θ')

/-- Second-moment vector $\boldsymbol{\nu}^{(n)}$ for Adam (`def:adam`, `main.tex:121-125`). -/
noncomputable def adamInsideNu {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) : ParamSpace p :=
  (adamInsideState E β ρ ε h θ₀ n).1

/-- First-moment vector $\mathbf{m}^{(n)}$ for Adam (`def:adam`, `main.tex:121-125`). -/
noncomputable def adamInsideM {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) : ParamSpace p :=
  (adamInsideState E β ρ ε h θ₀ n).2.1

/-- Discrete iterate $\boldsymbol{\theta}^{(n)}$ for Adam (`def:adam`, `main.tex:121-126` and
`def:adam-inside`, `sa.tex:509-517`). -/
noncomputable def adamInsideParam {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) : ParamSpace p :=
  (adamInsideState E β ρ ε h θ₀ n).2.2

@[simp]
lemma adamInsideNu_zero {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) :
    adamInsideNu E β ρ ε h θ₀ 0 = 0 := by rfl

@[simp]
lemma adamInsideM_zero {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) :
    adamInsideM E β ρ ε h θ₀ 0 = 0 := by rfl

@[simp]
lemma adamInsideParam_zero {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) :
    adamInsideParam E β ρ ε h θ₀ 0 = θ₀ := by rfl

/-- Closed form for $\nu_j^{(n+1)}$ in Adam (`def:adam`, `main.tex:124`). -/
lemma adamInsideNu_succ_apply {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) (j : Fin p) :
    (adamInsideNu E β ρ ε h θ₀ (n + 1)).ofLp j =
      rawExpAvg ρ n (fun k ↦ (partial1 (E k) j (adamInsideParam E β ρ ε h θ₀ k)) ^ 2) := by
  induction n with
  | zero =>
    simp [adamInsideNu, adamInsideParam, adamInsideState, rawExpAvg_def]
  | succ n ih =>
    rw [rawExpAvg_succ, ← ih]
    rfl

/-- Closed form for $m_j^{(n+1)}$ in Adam (`def:adam`, `main.tex:124`). -/
lemma adamInsideM_succ_apply {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) (j : Fin p) :
    (adamInsideM E β ρ ε h θ₀ (n + 1)).ofLp j =
      rawExpAvg β n (fun k ↦ partial1 (E k) j (adamInsideParam E β ρ ε h θ₀ k)) := by
  induction n with
  | zero =>
    simp [adamInsideM, adamInsideParam, adamInsideState, rawExpAvg_def]
  | succ n ih =>
    rw [rawExpAvg_succ, ← ih]
    rfl

/-- Rewritten closed-form update for Adam (`def:adam`, Section 1.2 and
`def:adam-inside`, Appendix E, `main.tex`) in terms of `expAvg`. -/
lemma adamInsideParam_succ_apply {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) (n : ℕ) (j : Fin p) :
    (adamInsideParam E β ρ ε h θ₀ (n + 1)).ofLp j =
      (adamInsideParam E β ρ ε h θ₀ n).ofLp j -
        h * (expAvg β n (fun k ↦ partial1 (E k) j (adamInsideParam E β ρ ε h θ₀ k)) /
          Real.sqrt (expAvg ρ n
            (fun k ↦ (partial1 (E k) j (adamInsideParam E β ρ ε h θ₀ k)) ^ 2) + ε)) := by
  change (adamInsideParam E β ρ ε h θ₀ n).ofLp j -
      h * (((adamInsideM E β ρ ε h θ₀ (n + 1)).ofLp j / (1 - β ^ (n + 1))) /
        Real.sqrt ((adamInsideNu E β ρ ε h θ₀ (n + 1)).ofLp j / (1 - ρ ^ (n + 1)) + ε)) = _
  rw [adamInsideM_succ_apply, adamInsideNu_succ_apply, expAvg_def, expAvg_def]
  simp only [one_div, inv_mul_eq_div]

/-- Auxiliary function $R_j^{(n)}(\theta)$ for Adam with $\varepsilon$ inside
(Section 3 and `eq:r-p-modified-adam`, Appendix E, `main.tex`). -/
noncomputable def adamInsideR {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  Real.sqrt (expAvg ρ n (fun k ↦ (partial1 (E k) j θ) ^ 2) + ε)

/-- Definitional unfolding of `adamInsideR`. -/
lemma adamInsideR_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    adamInsideR E ρ ε n j θ =
      Real.sqrt (expAvg ρ n (fun k ↦ (partial1 (E k) j θ) ^ 2) + ε) := by rfl

/-- Auxiliary function $L_j^{(n)}(\theta)$ for Adam with $\varepsilon$ inside
(Section 3 and `eq:r-p-modified-adam`, Appendix E, `main.tex`). -/
noncomputable def adamInsideL {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  expAvg β n fun k ↦
    ∑ i : Fin p, partial2 (E k) i j θ *
      ∑ l ∈ Finset.Ico k n, adamM E β l i θ / adamInsideR E ρ ε l i θ

/-- Definitional unfolding of `adamInsideL`. -/
lemma adamInsideL_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    adamInsideL E β ρ ε n j θ = expAvg β n fun k ↦
      ∑ i : Fin p, partial2 (E k) i j θ *
        ∑ l ∈ Finset.Ico k n, adamM E β l i θ / adamInsideR E ρ ε l i θ := by rfl

/-- Auxiliary function $\bar{L}_j^{(n)}(\theta)$ for Adam with $\varepsilon$ inside
(Section 3 and `eq:r-p-modified-adam`, Appendix E, `main.tex`). -/
noncomputable def adamInsideLBar {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  expAvg β n fun k ↦
    ∑ i : Fin p, partial2 (E k) i j θ *
      (adamM E β n i θ / adamInsideR E ρ ε n i θ)

/-- Definitional unfolding of `adamInsideLBar`. -/
lemma adamInsideLBar_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    adamInsideLBar E β ρ ε n j θ = expAvg β n fun k ↦
      ∑ i : Fin p, partial2 (E k) i j θ *
        (adamM E β n i θ / adamInsideR E ρ ε n i θ) := by rfl

/-- Auxiliary function $P_j^{(n)}(\theta)$ for Adam with $\varepsilon$ inside
(Section 3 and `eq:r-p-modified-adam`, Appendix E, `main.tex`). -/
noncomputable def adamInsideP {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  expAvg ρ n fun k ↦
    partial1 (E k) j θ *
      ∑ i : Fin p, partial2 (E k) i j θ *
        ∑ l ∈ Finset.Ico k n, adamM E β l i θ / adamInsideR E ρ ε l i θ

/-- Definitional unfolding of `adamInsideP`. -/
lemma adamInsideP_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    adamInsideP E β ρ ε n j θ = expAvg ρ n fun k ↦
      partial1 (E k) j θ *
        ∑ i : Fin p, partial2 (E k) i j θ *
          ∑ l ∈ Finset.Ico k n, adamM E β l i θ / adamInsideR E ρ ε l i θ := by rfl

/-- Auxiliary function $\bar{P}_j^{(n)}(\theta)$ for Adam with $\varepsilon$ inside
(Section 3 and `eq:r-p-modified-adam`, Appendix E, `main.tex`). -/
noncomputable def adamInsidePBar {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  expAvg ρ n fun k ↦
    partial1 (E k) j θ *
      ∑ i : Fin p, partial2 (E k) i j θ *
        (adamM E β n i θ / adamInsideR E ρ ε n i θ)

/-- Definitional unfolding of `adamInsidePBar`. -/
lemma adamInsidePBar_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    adamInsidePBar E β ρ ε n j θ = expAvg ρ n fun k ↦
      partial1 (E k) j θ *
        ∑ i : Fin p, partial2 (E k) i j θ *
          (adamM E β n i θ / adamInsideR E ρ ε n i θ) := by rfl

/-- Right-hand side vector field of the $n$-th step modified ODE for Adam with $\varepsilon$
inside (`eq:modified-adam-nth-step-modified-equation` in Section 3 and
`eq:mod-adam-nth-step-modified-equation` in Appendix E, `main.tex`). -/
noncomputable def adamInsideODEVec {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (n : ℕ) (θ : ParamSpace p) : ParamSpace p :=
  WithLp.toLp 2 fun j : Fin p ↦
    -adamM E β n j θ / adamInsideR E ρ ε n j θ +
      h * ((adamM E β n j θ *
              (2 * adamInsideP E β ρ ε n j θ + adamInsidePBar E β ρ ε n j θ)) /
            (2 * (adamInsideR E ρ ε n j θ) ^ 3) -
          (2 * adamInsideL E β ρ ε n j θ + adamInsideLBar E β ρ ε n j θ) /
            (2 * adamInsideR E ρ ε n j θ))

/-- Coordinate evaluation of `adamInsideODEVec`. -/
@[simp]
lemma adamInsideODEVec_ofLp_apply {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (n : ℕ) (θ : ParamSpace p) (j : Fin p) :
    (adamInsideODEVec E β ρ ε h n θ).ofLp j =
      -adamM E β n j θ / adamInsideR E ρ ε n j θ +
        h * ((adamM E β n j θ *
                (2 * adamInsideP E β ρ ε n j θ + adamInsidePBar E β ρ ε n j θ)) /
              (2 * (adamInsideR E ρ ε n j θ) ^ 3) -
            (2 * adamInsideL E β ρ ε n j θ + adamInsideLBar E β ρ ε n j θ) /
              (2 * adamInsideR E ρ ε n j θ)) := by rfl

/-- Predicate stating that $\tilde{\theta} : \mathbb{R} \to \mathbb{R}^p$ is a continuous piecewise
solution to the modified ODE (`eq:modified-adam-nth-step-modified-equation`) for Adam with
$\varepsilon$ inside on each step interval $[n h, (n+1) h]$ with $\tilde{\theta}(0) = \theta^{(0)}$
(Section 3 and `def:adam-inside`, Appendix E, `main.tex`). -/
structure IsAdamInsideODESolution {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε h : ℝ) (θ₀ : ParamSpace p) (θ_tilde : ℝ → ParamSpace p) : Prop where
  /-- Initial condition $\tilde{\theta}(0) = \theta^{(0)}$. -/
  init : θ_tilde 0 = θ₀
  /-- On each step interval $[n h, (n+1) h]$, $\tilde{\theta}$ satisfies the $n$-th modified ODE. -/
  step_ode : ∀ (n : ℕ) (t : ℝ), t ∈ Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h) →
    HasDerivWithinAt θ_tilde (adamInsideODEVec E β ρ ε h n (θ_tilde t))
      (Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)) t

end Papers.arxiv_2309_00079
