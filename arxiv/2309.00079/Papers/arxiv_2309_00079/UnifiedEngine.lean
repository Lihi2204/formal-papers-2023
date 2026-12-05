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

public import Papers.arxiv_2309_00079.Algorithms

/-!
# Standing Assumptions, Uniform Constants, and Unified Auxiliary Engine

This module formalizes the standing hyperparameter, smoothness, and denominator lower-bound
assumptions, explicit uniform bounding constants $C_5$–$C_{24}$ and $D_1$–$D_3$, the unified
$(\varepsilon_{\mathrm{in}}, \varepsilon_{\mathrm{out}})$ engine (`genAvg`, `genR`, `genM`,
`genL`, `genLBar`, `genP`, `genPBar`, `genODEVec`, `genMDeriv`, `genRDeriv`, `genMainQuotDeriv`),
the 16 specialized uniform `abs_*_le` bounds, and the `HasC1On`, `HasC2On`, and
`StepCalculusSummary` predicates for *On the Implicit Bias of Adam* (`arXiv:2309.00079v4`) by
Matias D. Cattaneo, Jason M. Klusowski, and Boris Shigida.

## Main declarations

* `Papers.«arxiv-2309.00079».RMSPropOutsideAssumptions`, `RMSPropInsideAssumptions`,
  `AdamOutsideAssumptions`, `AdamInsideAssumptions`: Standing assumptions (Assumptions B.2, C.2,
  D.2, E.2) and derived inside-$\varepsilon$ lower bounds.
* `Papers.«arxiv-2309.00079».constC5` – `constC24`, `constD1` – `constD3`, `adamConstL`,
  `adamConstD1`, `adamConstC8`, `adamConstDerL`, `adamConstC18`, `adamConstD2`, `adamConstD3`:
  Explicit uniform bounding constants and their `_def` / sign / specialization lemmas.
* `Papers.«arxiv-2309.00079».genAvg`, `genR`, `genM`, `genL`, `genLBar`, `genP`, `genPBar`,
  `genODEVec`, `genMDeriv`, `genRDeriv`, `genMainQuotDeriv`: Unified engine and specialization
  identities.
* `Papers.«arxiv-2309.00079».abs_rmspropOutsideP_le` – `abs_adamInsideODEVec_le`: Uniform bounds
  on auxiliary functions and modified ODE velocities ($D_1$).
* `Papers.«arxiv-2309.00079».HasC1On`, `HasC2On`, `StepCalculusSummary`: Appendix F calculus
  predicates along $\tilde{\theta}$.

## Source correspondence

* `main.tex`, Appendices B–E (Assumptions B.2, C.2, D.2, E.2)
* `main.tex`, Appendix F, Lemmas F.1–F.2 (`lem:trivial-p-bounds`, $C_5, C_6, D_1$)
* `main.tex`, Appendix F, Lemmas F.3–F.6 (`lem:first-derivatives`, `lem:second-derivatives`,
  $C_7$–$C_{24}$, $D_2$, $D_3$)

## Formalization notes

* `constC16` repairs the denominator typo in the second term of $C_{16}$ in Lemma F.3
  (`main.tex`), replacing $(R + \varepsilon)^4$ with $R^2 (R + \varepsilon)^2$ (see
  `README.md#formalization-notes`).
* `RMSPropOutsideAssumptions.r_lower` and `AdamOutsideAssumptions.r_lower` enforce the lower bound
  $R_j^{(l)}(\tilde{\theta}(t)) \ge R$ along the finite-horizon trajectory interval
  $[0, (\lfloor T/h \rfloor + 1) h]$ rather than only at discrete grid points (Assumptions B.2
  and D.2, `main.tex`; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2309_00079

open Set
open scoped BigOperators

/-! ### 1. Standing Assumptions -/

/-- Standing assumptions for RMSProp with $\varepsilon$ outside the square root (Assumption B.2). -/
structure RMSPropOutsideAssumptions {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε T h M₁ M₂ M₃ M₄ R : ℝ) (θ_tilde : ℝ → ParamSpace p) : Prop where
  /-- Decay rate $\rho \in (0, 1)$. -/
  hρ : ρ ∈ Ioo (0 : ℝ) 1
  /-- Positive numerical stability parameter $\varepsilon > 0$. -/
  hε : 0 < ε
  /-- Positive time horizon $T > 0$. -/
  hT : 0 < T
  /-- Step size $h \in (0, T]$. -/
  hh : h ∈ Ioc (0 : ℝ) T
  /-- Positive denominator lower bound $R > 0$. -/
  hR : 0 < R
  /-- Uniform fourth-order smoothness of $E_k$. -/
  smooth : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄
  /-- Lower bound $R_j^{(l)}(\tilde{\theta}(t)) \ge R$ along the finite-horizon trajectory
  $t \in [0, (\lfloor T/h \rfloor + 1) h]$ for $l \le \lfloor T/h \rfloor$. -/
  r_lower : ∀ (l : ℕ), l ≤ Nat.floor (T / h) → ∀ (j : Fin p) (t : ℝ),
    t ∈ Icc (0 : ℝ) (((Nat.floor (T / h) + 1 : ℕ) : ℝ) * h) →
    R ≤ rmspropOutsideR E ρ l j (θ_tilde t)
  /-- Trajectory squared-gradient lower bound at grid points $\tilde{\theta}(k h)$ for
  $n \le \lfloor T/h \rfloor$. -/
  traj_sq_lower : ∀ (n : ℕ), n ≤ Nat.floor (T / h) → ∀ (j : Fin p),
    R ^ 2 ≤ rawExpAvg ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2)

/-- Standing assumptions for RMSProp with $\varepsilon$ inside the square root (Assumption C.2). -/
structure RMSPropInsideAssumptions {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (ρ ε T h M₁ M₂ M₃ M₄ : ℝ) : Prop where
  /-- Decay rate $\rho \in (0, 1)$. -/
  hρ : ρ ∈ Ioo (0 : ℝ) 1
  /-- Positive numerical stability parameter $\varepsilon > 0$. -/
  hε : 0 < ε
  /-- Positive time horizon $T > 0$. -/
  hT : 0 < T
  /-- Step size $h \in (0, T]$. -/
  hh : h ∈ Ioc (0 : ℝ) T
  /-- Uniform fourth-order smoothness of $E_k$. -/
  smooth : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄

/-- Standing assumptions for Adam with $\varepsilon$ outside the square root (Assumption D.2). -/
structure AdamOutsideAssumptions {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε T h M₁ M₂ M₃ M₄ R : ℝ) (θ_tilde : ℝ → ParamSpace p) : Prop where
  /-- First-moment decay rate $\beta \in (0, 1)$. -/
  hβ : β ∈ Ioo (0 : ℝ) 1
  /-- Second-moment decay rate $\rho \in (0, 1)$. -/
  hρ : ρ ∈ Ioo (0 : ℝ) 1
  /-- Positive numerical stability parameter $\varepsilon > 0$. -/
  hε : 0 < ε
  /-- Positive time horizon $T > 0$. -/
  hT : 0 < T
  /-- Step size $h \in (0, T]$. -/
  hh : h ∈ Ioc (0 : ℝ) T
  /-- Positive denominator lower bound $R > 0$. -/
  hR : 0 < R
  /-- Uniform fourth-order smoothness of $E_k$. -/
  smooth : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄
  /-- Lower bound $R_j^{(l)}(\tilde{\theta}(t)) \ge R$ along the finite-horizon trajectory
  $t \in [0, (\lfloor T/h \rfloor + 1) h]$ for $l \le \lfloor T/h \rfloor$. -/
  r_lower : ∀ (l : ℕ), l ≤ Nat.floor (T / h) → ∀ (j : Fin p) (t : ℝ),
    t ∈ Icc (0 : ℝ) (((Nat.floor (T / h) + 1 : ℕ) : ℝ) * h) →
    R ≤ adamOutsideR E ρ l j (θ_tilde t)
  /-- Trajectory squared-gradient lower bound at grid points $\tilde{\theta}(k h)$ for
  $n \le \lfloor T/h \rfloor$. -/
  traj_sq_lower : ∀ (n : ℕ), n ≤ Nat.floor (T / h) → ∀ (j : Fin p),
    R ^ 2 ≤ expAvg ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2)

/-- Standing assumptions for Adam with $\varepsilon$ inside the square root (Assumption E.2). -/
structure AdamInsideAssumptions {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β ρ ε T h M₁ M₂ M₃ M₄ : ℝ) : Prop where
  /-- First-moment decay rate $\beta \in (0, 1)$. -/
  hβ : β ∈ Ioo (0 : ℝ) 1
  /-- Second-moment decay rate $\rho \in (0, 1)$. -/
  hρ : ρ ∈ Ioo (0 : ℝ) 1
  /-- Positive numerical stability parameter $\varepsilon > 0$. -/
  hε : 0 < ε
  /-- Positive time horizon $T > 0$. -/
  hT : 0 < T
  /-- Step size $h \in (0, T]$. -/
  hh : h ∈ Ioc (0 : ℝ) T
  /-- Uniform fourth-order smoothness of $E_k$. -/
  smooth : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄

/-- Automatic lower bound $R_j^{(n)}(\theta) \ge \sqrt{\varepsilon}$ for RMSProp inside. -/
lemma RMSPropInsideAssumptions.r_lower {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {ρ ε T h M₁ M₂ M₃ M₄ : ℝ} (hAss : RMSPropInsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄)
    (n : ℕ) (j : Fin p) (θ : ParamSpace p) : Real.sqrt ε ≤ rmspropInsideR E ρ ε n j θ := by
  rw [rmspropInsideR_def]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (rawExpAvg_sq_nonneg hAss.hρ n _))
/-- Automatic trajectory squared-gradient lower bound for RMSProp inside. -/
lemma RMSPropInsideAssumptions.traj_sq_lower {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {ρ ε T h M₁ M₂ M₃ M₄ : ℝ} (hAss : RMSPropInsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄)
    (θ_tilde : ℝ → ParamSpace p) (n : ℕ) (j : Fin p) : (Real.sqrt ε) ^ 2 ≤
      rawExpAvg ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) + ε := by
  rw [Real.sq_sqrt hAss.hε.le]; exact le_add_of_nonneg_left (rawExpAvg_sq_nonneg hAss.hρ n _)
/-- Automatic lower bound $R_j^{(n)}(\theta) \ge \sqrt{\varepsilon}$ for Adam inside. -/
lemma AdamInsideAssumptions.r_lower {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {β ρ ε T h M₁ M₂ M₃ M₄ : ℝ} (hAss : AdamInsideAssumptions E β ρ ε T h M₁ M₂ M₃ M₄)
    (n : ℕ) (j : Fin p) (θ : ParamSpace p) : Real.sqrt ε ≤ adamInsideR E ρ ε n j θ := by
  rw [adamInsideR_def]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (expAvg_sq_nonneg hAss.hρ n _))
/-- Automatic trajectory squared-gradient lower bound for Adam inside. -/
lemma AdamInsideAssumptions.traj_sq_lower {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {β ρ ε T h M₁ M₂ M₃ M₄ : ℝ} (hAss : AdamInsideAssumptions E β ρ ε T h M₁ M₂ M₃ M₄)
    (θ_tilde : ℝ → ParamSpace p) (n : ℕ) (j : Fin p) : (Real.sqrt ε) ^ 2 ≤
      expAvg ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) + ε := by
  rw [Real.sq_sqrt hAss.hε.le]; exact le_add_of_nonneg_left (expAvg_sq_nonneg hAss.hρ n _)

/-! ### 2. Explicit Uniform Bounding Constants -/

/-- Uniform bound $C_5$ on $|P_j^{(n)}(\theta)|$. -/
noncomputable def constC5 (p : ℕ) (M₁ M₂ R ε ρ : ℝ) : ℝ :=
  (p : ℝ) * (M₁ ^ 2 * M₂ / (R + ε)) * (ρ / (1 - ρ))
lemma constC5_def (p : ℕ) (M₁ M₂ R ε ρ : ℝ) :
    constC5 p M₁ M₂ R ε ρ = (p : ℝ) * (M₁ ^ 2 * M₂ / (R + ε)) * (ρ / (1 - ρ)) := by rfl
/-- Uniform bound $C_6$ on $|\bar{P}_j^{(n)}(\theta)|$. -/
noncomputable def constC6 (p : ℕ) (M₁ M₂ R ε : ℝ) : ℝ := (p : ℝ) * (M₁ ^ 2 * M₂ / (R + ε))
lemma constC6_def (p : ℕ) (M₁ M₂ R ε : ℝ) :
    constC6 p M₁ M₂ R ε = (p : ℝ) * (M₁ ^ 2 * M₂ / (R + ε)) := by rfl
/-- Uniform first-derivative bound $D_1$ on $|\dot{\tilde{\theta}}_j(t)|$ for RMSProp. -/
noncomputable def constD1 (p : ℕ) (M₁ M₂ R ε ρ T : ℝ) : ℝ :=
  M₁ / (R + ε) + T * ((M₁ * (2 * constC5 p M₁ M₂ R ε ρ + constC6 p M₁ M₂ R ε)) /
    (2 * (R + ε) ^ 2 * R) + ((p : ℝ) * M₁ * M₂) / (2 * (R + ε) ^ 2))
lemma constD1_def (p : ℕ) (M₁ M₂ R ε ρ T : ℝ) : constD1 p M₁ M₂ R ε ρ T = M₁ / (R + ε) +
    T * ((M₁ * (2 * constC5 p M₁ M₂ R ε ρ + constC6 p M₁ M₂ R ε)) / (2 * (R + ε) ^ 2 * R) +
      ((p : ℝ) * M₁ * M₂) / (2 * (R + ε) ^ 2)) := by rfl
/-- Uniform bound $C_7$ on $|\frac{\mathrm{d}}{\mathrm{d}t} \nabla_j E_k(\tilde{\theta}(t))|$. -/
noncomputable def constC7 (p : ℕ) (M₂ D₁ : ℝ) : ℝ := (p : ℝ) * M₂ * D₁
lemma constC7_def (p : ℕ) (M₂ D₁ : ℝ) : constC7 p M₂ D₁ = (p : ℝ) * M₂ * D₁ := by rfl
/-- Uniform bound $C_8$ on the weighted first-order ODE residual for RMSProp. -/
noncomputable def constC8 (p : ℕ) (M₁ M₂ R ε ρ : ℝ) : ℝ :=
  (p : ℝ) * M₂ * ((M₁ * (2 * constC5 p M₁ M₂ R ε ρ + constC6 p M₁ M₂ R ε)) /
    (2 * (R + ε) ^ 2 * R) + ((p : ℝ) * M₁ * M₂) / (2 * (R + ε) ^ 2))
lemma constC8_def (p : ℕ) (M₁ M₂ R ε ρ : ℝ) : constC8 p M₁ M₂ R ε ρ = (p : ℝ) * M₂ *
    ((M₁ * (2 * constC5 p M₁ M₂ R ε ρ + constC6 p M₁ M₂ R ε)) / (2 * (R + ε) ^ 2 * R) +
      ((p : ℝ) * M₁ * M₂) / (2 * (R + ε) ^ 2)) := by rfl
/-- Uniform bound $C_9$ on single-step gradient-ratio sums. -/
noncomputable def constC9 (p : ℕ) (M₁ M₂ R ε : ℝ) : ℝ := (p : ℝ) * (M₁ * M₂ / (R + ε))
lemma constC9_def (p : ℕ) (M₁ M₂ R ε : ℝ) :
    constC9 p M₁ M₂ R ε = (p : ℝ) * (M₁ * M₂ / (R + ε)) := by rfl
/-- Uniform bound $C_{10}$ on the first term in $\frac{\mathrm{d}}{\mathrm{d}t} P_j^{(n)}$. -/
noncomputable def constC10 (p : ℕ) (M₁ M₂ R ε ρ D₁ : ℝ) : ℝ :=
  D₁ * (p : ℝ) ^ 2 * (M₁ * M₂ ^ 2 / (R + ε)) * (ρ / (1 - ρ))
lemma constC10_def (p : ℕ) (M₁ M₂ R ε ρ D₁ : ℝ) : constC10 p M₁ M₂ R ε ρ D₁ =
    D₁ * (p : ℝ) ^ 2 * (M₁ * M₂ ^ 2 / (R + ε)) * (ρ / (1 - ρ)) := by rfl
/-- Uniform bound $C_{11}$ on $|\frac{\mathrm{d}}{\mathrm{d}t} R_j^{(n)}(\tilde{\theta}(t))|$. -/
noncomputable def constC11 (p : ℕ) (M₁ M₂ R D₁ : ℝ) : ℝ := D₁ * (p : ℝ) * M₁ * M₂ / R
lemma constC11_def (p : ℕ) (M₁ M₂ R D₁ : ℝ) :
    constC11 p M₁ M₂ R D₁ = D₁ * (p : ℝ) * M₁ * M₂ / R := by rfl
/-- Uniform bound $C_{12}$ in $\frac{\mathrm{d}}{\mathrm{d}t} P_j^{(n)}$. -/
noncomputable def constC12 (p : ℕ) (M₁ M₃ R ε D₁ : ℝ) : ℝ :=
  D₁ * (p : ℝ) ^ 2 * (M₁ * M₃ / (R + ε))
lemma constC12_def (p : ℕ) (M₁ M₃ R ε D₁ : ℝ) :
    constC12 p M₁ M₃ R ε D₁ = D₁ * (p : ℝ) ^ 2 * (M₁ * M₃ / (R + ε)) := by rfl
/-- Uniform bound $C_{13}$ on the derivative of single-step gradient-ratio sums. -/
noncomputable def constC13 (p : ℕ) (M₁ M₂ M₃ R ε D₁ : ℝ) : ℝ := constC12 p M₁ M₃ R ε D₁ +
  (p : ℝ) * M₂ * (D₁ * (p : ℝ) * M₂ / (R + ε) + (M₁ / (R + ε) ^ 2) * constC11 p M₁ M₂ R D₁)
lemma constC13_def (p : ℕ) (M₁ M₂ M₃ R ε D₁ : ℝ) : constC13 p M₁ M₂ M₃ R ε D₁ =
    constC12 p M₁ M₃ R ε D₁ + (p : ℝ) * M₂ *
      (D₁ * (p : ℝ) * M₂ / (R + ε) + (M₁ / (R + ε) ^ 2) * constC11 p M₁ M₂ R D₁) := by rfl
/-- Simplified algebraic form of $C_{13}$. -/
lemma constC13_eq (p : ℕ) (M₁ M₂ M₃ : ℝ) {R ε D₁ : ℝ} (hR : R ≠ 0) (hRε : R + ε ≠ 0) :
    constC13 p M₁ M₂ M₃ R ε D₁ =
      D₁ * (p : ℝ) ^ 2 / (R + ε) * (M₁ * M₃ + M₂ ^ 2 + M₁ ^ 2 * M₂ ^ 2 / ((R + ε) * R)) := by
  rw [constC13_def, constC12_def, constC11_def]; field_simp [hR, hRε]; ring
/-- Uniform bound $C_{14}$ on the second term in $\frac{\mathrm{d}}{\mathrm{d}t} P_j^{(n)}$. -/
noncomputable def constC14 (p : ℕ) (M₁ M₂ M₃ R ε ρ D₁ : ℝ) : ℝ :=
  M₁ * constC13 p M₁ M₂ M₃ R ε D₁ * (ρ / (1 - ρ))
lemma constC14_def (p : ℕ) (M₁ M₂ M₃ R ε ρ D₁ : ℝ) : constC14 p M₁ M₂ M₃ R ε ρ D₁ =
    M₁ * constC13 p M₁ M₂ M₃ R ε D₁ * (ρ / (1 - ρ)) := by rfl
/-- Uniform bound $C_{15}$ on
$|\frac{\mathrm{d}}{\mathrm{d}t} \bar{P}_j^{(n)}(\tilde{\theta}(t))|$. -/
noncomputable def constC15 (p : ℕ) (M₁ M₂ M₃ R ε D₁ : ℝ) : ℝ :=
  D₁ * (p : ℝ) ^ 2 * M₁ * M₂ ^ 2 / (R + ε) + D₁ * (p : ℝ) ^ 2 * M₁ ^ 2 * M₃ / (R + ε) +
    D₁ * (p : ℝ) ^ 2 * M₁ * M₂ ^ 2 / (R + ε) +
    (p : ℝ) * M₁ ^ 2 * M₂ * constC11 p M₁ M₂ R D₁ / (R + ε) ^ 2
lemma constC15_def (p : ℕ) (M₁ M₂ M₃ R ε D₁ : ℝ) : constC15 p M₁ M₂ M₃ R ε D₁ =
    D₁ * (p : ℝ) ^ 2 * M₁ * M₂ ^ 2 / (R + ε) + D₁ * (p : ℝ) ^ 2 * M₁ ^ 2 * M₃ / (R + ε) +
      D₁ * (p : ℝ) ^ 2 * M₁ * M₂ ^ 2 / (R + ε) +
      (p : ℝ) * M₁ ^ 2 * M₂ * constC11 p M₁ M₂ R D₁ / (R + ε) ^ 2 := by rfl
/-- Uniform bound $C_{16}$ on
$|\frac{\mathrm{d}}{\mathrm{d}t} ((R_j^{(n)} + \varepsilon)^{-2} (R_j^{(n)})^{-1})|$. -/
noncomputable def constC16 (p : ℕ) (M₁ M₂ R ε D₁ : ℝ) : ℝ :=
  2 * constC11 p M₁ M₂ R D₁ / (R * (R + ε) ^ 3) + constC11 p M₁ M₂ R D₁ / (R ^ 2 * (R + ε) ^ 2)
lemma constC16_def (p : ℕ) (M₁ M₂ R ε D₁ : ℝ) : constC16 p M₁ M₂ R ε D₁ =
    2 * constC11 p M₁ M₂ R D₁ / (R * (R + ε) ^ 3) +
      constC11 p M₁ M₂ R D₁ / (R ^ 2 * (R + ε) ^ 2) := by rfl
/-- Uniform bound $C_{17}$ on the derivative of the first order-$h$ term in the modified ODE. -/
noncomputable def constC17 (p : ℕ) (M₁ M₂ M₃ R ε ρ D₁ : ℝ) : ℝ :=
  (D₁ * (p : ℝ) * M₂ * (2 * constC5 p M₁ M₂ R ε ρ + constC6 p M₁ M₂ R ε)) /
      (2 * (R + ε) ^ 2 * R) +
    (M₁ * (2 * (constC10 p M₁ M₂ R ε ρ D₁ + constC14 p M₁ M₂ M₃ R ε ρ D₁) +
      constC15 p M₁ M₂ M₃ R ε D₁)) / (2 * (R + ε) ^ 2 * R) +
    (M₁ * (2 * constC5 p M₁ M₂ R ε ρ + constC6 p M₁ M₂ R ε) * constC16 p M₁ M₂ R ε D₁) / 2
lemma constC17_def (p : ℕ) (M₁ M₂ M₃ R ε ρ D₁ : ℝ) : constC17 p M₁ M₂ M₃ R ε ρ D₁ =
    (D₁ * (p : ℝ) * M₂ * (2 * constC5 p M₁ M₂ R ε ρ + constC6 p M₁ M₂ R ε)) /
        (2 * (R + ε) ^ 2 * R) +
      (M₁ * (2 * (constC10 p M₁ M₂ R ε ρ D₁ + constC14 p M₁ M₂ M₃ R ε ρ D₁) +
        constC15 p M₁ M₂ M₃ R ε D₁)) / (2 * (R + ε) ^ 2 * R) +
      (M₁ * (2 * constC5 p M₁ M₂ R ε ρ + constC6 p M₁ M₂ R ε) *
        constC16 p M₁ M₂ R ε D₁) / 2 := by rfl
/-- Uniform bound $C_{18}$ on the derivative of the second order-$h$ term in RMSProp's ODE. -/
noncomputable def constC18 (p : ℕ) (M₁ M₂ M₃ R ε D₁ : ℝ) : ℝ :=
  (1 / (2 * (R + ε))) * ((p : ℝ) ^ 2 * D₁ * M₁ * M₃ / (R + ε) +
      (p : ℝ) ^ 2 * D₁ * M₂ ^ 2 / (R + ε) +
      (p : ℝ) * M₁ * M₂ * constC11 p M₁ M₂ R D₁ / (R + ε) ^ 2) +
    (1 / 2) * ((p : ℝ) * M₁ * M₂ / (R + ε)) * (constC11 p M₁ M₂ R D₁ / (R + ε) ^ 2)
lemma constC18_def (p : ℕ) (M₁ M₂ M₃ R ε D₁ : ℝ) : constC18 p M₁ M₂ M₃ R ε D₁ =
    (1 / (2 * (R + ε))) * ((p : ℝ) ^ 2 * D₁ * M₁ * M₃ / (R + ε) +
        (p : ℝ) ^ 2 * D₁ * M₂ ^ 2 / (R + ε) +
        (p : ℝ) * M₁ * M₂ * constC11 p M₁ M₂ R D₁ / (R + ε) ^ 2) +
      (1 / 2) * ((p : ℝ) * M₁ * M₂ / (R + ε)) * (constC11 p M₁ M₂ R D₁ / (R + ε) ^ 2) := by rfl
/-- Uniform bound $C_{19}$ on
$|\frac{\mathrm{d}^2}{\mathrm{d}t^2} \nabla_j E_k(\tilde{\theta}(t))|$. -/
noncomputable def constC19 (p : ℕ) (M₂ M₃ D₁ D₂ : ℝ) : ℝ :=
  (p : ℝ) ^ 2 * M₃ * D₁ ^ 2 + (p : ℝ) * M₂ * D₂
lemma constC19_def (p : ℕ) (M₂ M₃ D₁ D₂ : ℝ) :
    constC19 p M₂ M₃ D₁ D₂ = (p : ℝ) ^ 2 * M₃ * D₁ ^ 2 + (p : ℝ) * M₂ * D₂ := by rfl
/-- Uniform bound $C_{20}$ on
$|\frac{\mathrm{d}^2}{\mathrm{d}t^2} R_j^{(n)}(\tilde{\theta}(t))|$. -/
noncomputable def constC20 (p : ℕ) (M₁ M₂ M₃ R D₁ D₂ : ℝ) : ℝ :=
  constC11 p M₁ M₂ R D₁ / R ^ 2 * (p : ℝ) * M₁ * M₂ * D₁ +
    (1 / R) * (p : ℝ) ^ 2 * M₂ ^ 2 * D₁ ^ 2 +
    (1 / R) * (p : ℝ) ^ 2 * M₁ * M₃ * D₁ ^ 2 + (1 / R) * (p : ℝ) * M₁ * M₂ * D₂
lemma constC20_def (p : ℕ) (M₁ M₂ M₃ R D₁ D₂ : ℝ) : constC20 p M₁ M₂ M₃ R D₁ D₂ =
    constC11 p M₁ M₂ R D₁ / R ^ 2 * (p : ℝ) * M₁ * M₂ * D₁ +
      (1 / R) * (p : ℝ) ^ 2 * M₂ ^ 2 * D₁ ^ 2 + (1 / R) * (p : ℝ) ^ 2 * M₁ * M₃ * D₁ ^ 2 +
      (1 / R) * (p : ℝ) * M₁ * M₂ * D₂ := by rfl
/-- Uniform bound $C_{21}$ on
$|\frac{\mathrm{d}^2}{\mathrm{d}t^2} (R_j^{(n)} + \varepsilon)^{-2}|$. -/
noncomputable def constC21 (p : ℕ) (M₁ M₂ M₃ R ε D₁ D₂ : ℝ) : ℝ :=
  6 * constC11 p M₁ M₂ R D₁ ^ 2 / (R + ε) ^ 4 + 2 * constC20 p M₁ M₂ M₃ R D₁ D₂ / (R + ε) ^ 3
lemma constC21_def (p : ℕ) (M₁ M₂ M₃ R ε D₁ D₂ : ℝ) : constC21 p M₁ M₂ M₃ R ε D₁ D₂ =
    6 * constC11 p M₁ M₂ R D₁ ^ 2 / (R + ε) ^ 4 +
      2 * constC20 p M₁ M₂ M₃ R D₁ D₂ / (R + ε) ^ 3 := by rfl
/-- Uniform bound $C_{22}$ on $|\frac{\mathrm{d}^2}{\mathrm{d}t^2} (R_j^{(n)})^{-1}|$. -/
noncomputable def constC22 (p : ℕ) (M₁ M₂ M₃ R D₁ D₂ : ℝ) : ℝ :=
  2 * constC11 p M₁ M₂ R D₁ ^ 2 / R ^ 3 + constC20 p M₁ M₂ M₃ R D₁ D₂ / R ^ 2
lemma constC22_def (p : ℕ) (M₁ M₂ M₃ R D₁ D₂ : ℝ) : constC22 p M₁ M₂ M₃ R D₁ D₂ =
    2 * constC11 p M₁ M₂ R D₁ ^ 2 / R ^ 3 + constC20 p M₁ M₂ M₃ R D₁ D₂ / R ^ 2 := by rfl
/-- Uniform bound $C_{23}$ on
$|\frac{\mathrm{d}^2}{\mathrm{d}t^2} ((R_j^{(n)} + \varepsilon)^{-2} (R_j^{(n)})^{-1})|$. -/
noncomputable def constC23 (p : ℕ) (M₁ M₂ M₃ R ε D₁ D₂ : ℝ) : ℝ :=
  constC21 p M₁ M₂ M₃ R ε D₁ D₂ / R + 4 * constC11 p M₁ M₂ R D₁ ^ 2 / (R ^ 2 * (R + ε) ^ 3) +
    constC22 p M₁ M₂ M₃ R D₁ D₂ / (R + ε) ^ 2
lemma constC23_def (p : ℕ) (M₁ M₂ M₃ R ε D₁ D₂ : ℝ) : constC23 p M₁ M₂ M₃ R ε D₁ D₂ =
    constC21 p M₁ M₂ M₃ R ε D₁ D₂ / R + 4 * constC11 p M₁ M₂ R D₁ ^ 2 / (R ^ 2 * (R + ε) ^ 3) +
      constC22 p M₁ M₂ M₃ R D₁ D₂ / (R + ε) ^ 2 := by rfl
/-- Uniform bound $C_{24}$ on the second derivative of single-step gradient-ratio sums. -/
noncomputable def constC24 (p : ℕ) (M₁ M₂ M₃ M₄ R ε D₁ D₂ : ℝ) : ℝ := (p : ℝ) *
  (2 * constC11 p M₁ M₂ R D₁ * (D₁ * M₂ ^ 2 * (p : ℝ) + D₁ * M₁ * M₃ * (p : ℝ)) / (R + ε) ^ 2 +
    M₁ * M₂ * (2 * constC11 p M₁ M₂ R D₁ ^ 2 / (R + ε) ^ 3 +
      constC20 p M₁ M₂ M₃ R D₁ D₂ / (R + ε) ^ 2) +
    (2 * D₁ ^ 2 * M₂ * M₃ * (p : ℝ) ^ 2 + M₂ * (D₁ ^ 2 * M₃ * (p : ℝ) ^ 2 + D₂ * M₂ * (p : ℝ)) +
      M₁ * (D₁ ^ 2 * M₄ * (p : ℝ) ^ 2 + D₂ * M₃ * (p : ℝ))) / (R + ε))
lemma constC24_def (p : ℕ) (M₁ M₂ M₃ M₄ R ε D₁ D₂ : ℝ) : constC24 p M₁ M₂ M₃ M₄ R ε D₁ D₂ =
    (p : ℝ) * (2 * constC11 p M₁ M₂ R D₁ * (D₁ * M₂ ^ 2 * (p : ℝ) + D₁ * M₁ * M₃ * (p : ℝ)) /
        (R + ε) ^ 2 + M₁ * M₂ * (2 * constC11 p M₁ M₂ R D₁ ^ 2 / (R + ε) ^ 3 +
        constC20 p M₁ M₂ M₃ R D₁ D₂ / (R + ε) ^ 2) +
      (2 * D₁ ^ 2 * M₂ * M₃ * (p : ℝ) ^ 2 + M₂ * (D₁ ^ 2 * M₃ * (p : ℝ) ^ 2 + D₂ * M₂ * (p : ℝ)) +
        M₁ * (D₁ ^ 2 * M₄ * (p : ℝ) ^ 2 + D₂ * M₃ * (p : ℝ))) / (R + ε)) := by rfl
/-- Uniform bound on $|L_j^{(n)}(\theta)|$ for Adam. -/
noncomputable def adamConstL (p : ℕ) (M₁ M₂ R ε β : ℝ) : ℝ :=
  constC9 p M₁ M₂ R ε * (β / (1 - β))
lemma adamConstL_def (p : ℕ) (M₁ M₂ R ε β : ℝ) :
    adamConstL p M₁ M₂ R ε β = constC9 p M₁ M₂ R ε * (β / (1 - β)) := by rfl
/-- Uniform first-derivative bound $D_1$ on $|\dot{\tilde{\theta}}_j(t)|$ for Adam. -/
noncomputable def adamConstD1 (p : ℕ) (M₁ M₂ R ε β ρ T : ℝ) : ℝ :=
  M₁ / (R + ε) + T * ((M₁ * (2 * constC5 p M₁ M₂ R ε ρ + constC6 p M₁ M₂ R ε)) /
    (2 * (R + ε) ^ 2 * R) + ((1 + β) / (1 - β)) * ((p : ℝ) * M₁ * M₂) / (2 * (R + ε) ^ 2))
lemma adamConstD1_def (p : ℕ) (M₁ M₂ R ε β ρ T : ℝ) : adamConstD1 p M₁ M₂ R ε β ρ T =
    M₁ / (R + ε) + T * ((M₁ * (2 * constC5 p M₁ M₂ R ε ρ + constC6 p M₁ M₂ R ε)) /
      (2 * (R + ε) ^ 2 * R) + ((1 + β) / (1 - β)) * ((p : ℝ) * M₁ * M₂) /
      (2 * (R + ε) ^ 2)) := by rfl
/-- Uniform bound on the weighted first-order ODE residual for Adam. -/
noncomputable def adamConstC8 (p : ℕ) (M₁ M₂ R ε β ρ : ℝ) : ℝ :=
  (p : ℝ) * M₂ * ((M₁ * (2 * constC5 p M₁ M₂ R ε ρ + constC6 p M₁ M₂ R ε)) /
    (2 * (R + ε) ^ 2 * R) + ((1 + β) / (1 - β)) * ((p : ℝ) * M₁ * M₂) / (2 * (R + ε) ^ 2))
lemma adamConstC8_def (p : ℕ) (M₁ M₂ R ε β ρ : ℝ) : adamConstC8 p M₁ M₂ R ε β ρ =
    (p : ℝ) * M₂ * ((M₁ * (2 * constC5 p M₁ M₂ R ε ρ + constC6 p M₁ M₂ R ε)) /
      (2 * (R + ε) ^ 2 * R) + ((1 + β) / (1 - β)) * ((p : ℝ) * M₁ * M₂) /
      (2 * (R + ε) ^ 2)) := by rfl
/-- Uniform bound on $|\frac{\mathrm{d}}{\mathrm{d}t} L_j^{(n)}(\tilde{\theta}(t))|$ for Adam. -/
noncomputable def adamConstDerL (p : ℕ) (M₁ M₂ M₃ R ε β D₁ : ℝ) : ℝ :=
  constC13 p M₁ M₂ M₃ R ε D₁ * (β / (1 - β))
lemma adamConstDerL_def (p : ℕ) (M₁ M₂ M₃ R ε β D₁ : ℝ) :
    adamConstDerL p M₁ M₂ M₃ R ε β D₁ = constC13 p M₁ M₂ M₃ R ε D₁ * (β / (1 - β)) := by rfl
/-- Uniform bound on the derivative of the second order-$h$ term in Adam's modified ODE. -/
noncomputable def adamConstC18 (p : ℕ) (M₁ M₂ M₃ R ε β D₁ : ℝ) : ℝ :=
  ((1 + β) / (1 - β)) * constC18 p M₁ M₂ M₃ R ε D₁
lemma adamConstC18_def (p : ℕ) (M₁ M₂ M₃ R ε β D₁ : ℝ) : adamConstC18 p M₁ M₂ M₃ R ε β D₁ =
    ((1 + β) / (1 - β)) * constC18 p M₁ M₂ M₃ R ε D₁ := by rfl
/-- Uniform second-derivative bound $D_2$ on $|\ddot{\tilde{\theta}}_j(t)|$ for Adam. -/
noncomputable def adamConstD2 (p : ℕ) (M₁ M₂ M₃ R ε β ρ T : ℝ) : ℝ :=
  let D₁ := adamConstD1 p M₁ M₂ R ε β ρ T
  constC7 p M₂ D₁ / (R + ε) + M₁ * constC11 p M₁ M₂ R D₁ / (R + ε) ^ 2 +
    T * (constC17 p M₁ M₂ M₃ R ε ρ D₁ + adamConstC18 p M₁ M₂ M₃ R ε β D₁)
lemma adamConstD2_def (p : ℕ) (M₁ M₂ M₃ R ε β ρ T : ℝ) : adamConstD2 p M₁ M₂ M₃ R ε β ρ T =
    let D₁ := adamConstD1 p M₁ M₂ R ε β ρ T
    constC7 p M₂ D₁ / (R + ε) + M₁ * constC11 p M₁ M₂ R D₁ / (R + ε) ^ 2 +
      T * (constC17 p M₁ M₂ M₃ R ε ρ D₁ + adamConstC18 p M₁ M₂ M₃ R ε β D₁) := by rfl
/-- Uniform second-derivative bound $D_2$ on $|\ddot{\tilde{\theta}}_j(t)|$ for RMSProp. -/
noncomputable def constD2 (p : ℕ) (M₁ M₂ M₃ R ε ρ T : ℝ) : ℝ :=
  adamConstD2 p M₁ M₂ M₃ R ε 0 ρ T
lemma constD2_def (p : ℕ) (M₁ M₂ M₃ R ε ρ T : ℝ) :
    constD2 p M₁ M₂ M₃ R ε ρ T = adamConstD2 p M₁ M₂ M₃ R ε 0 ρ T := by rfl
/-- Uniform third-derivative bound $D_3$ on $|\dddot{\tilde{\theta}}_j(t)|$ for Adam. -/
noncomputable def adamConstD3 (p : ℕ) (M₁ M₂ M₃ M₄ R ε β ρ T : ℝ) : ℝ :=
  let D₁ := adamConstD1 p M₁ M₂ R ε β ρ T; let D₂ := adamConstD2 p M₁ M₂ M₃ R ε β ρ T
  let C₇ := constC7 p M₂ D₁; let C₉ := constC9 p M₁ M₂ R ε; let C₁₁ := constC11 p M₁ M₂ R D₁
  let C₁₃ := constC13 p M₁ M₂ M₃ R ε D₁; let C₁₆ := constC16 p M₁ M₂ R ε D₁
  let C₁₉ := constC19 p M₂ M₃ D₁ D₂; let C₂₀ := constC20 p M₁ M₂ M₃ R D₁ D₂
  let C₂₃ := constC23 p M₁ M₂ M₃ R ε D₁ D₂; let C₂₄ := constC24 p M₁ M₂ M₃ M₄ R ε D₁ D₂
  let inv1 := C₁₁ / (R + ε) ^ 2; let inv2 := 2 * C₁₁ ^ 2 / (R + ε) ^ 3 + C₂₀ / (R + ε) ^ 2
  let b2T0 := C₁₉ / (R + ε) + 2 * C₇ * inv1 + M₁ * inv2
  let pB0 := 2 * constC5 p M₁ M₂ R ε ρ + constC6 p M₁ M₂ R ε
  let pB1 := 2 * (constC10 p M₁ M₂ R ε ρ D₁ + constC14 p M₁ M₂ M₃ R ε ρ D₁) +
    constC15 p M₁ M₂ M₃ R ε D₁
  let pBar2 := C₁₉ * C₉ + 2 * C₇ * C₁₃ + M₁ * C₂₄
  let pB2 := 2 * (pBar2 * (ρ / (1 - ρ))) + pBar2; let βf := (1 + β) / (1 - β)
  let b2T1 := (1 / 2) * ((C₁₉ * pB0 + 2 * C₇ * pB1 + M₁ * pB2) * (1 / ((R + ε) ^ 2 * R)) +
    2 * (C₇ * pB0 + M₁ * pB1) * C₁₆ + (M₁ * pB0) * C₂₃)
  b2T0 + T * (b2T1 + (1 / 2) * ((βf * C₂₄) / (R + ε) + 2 * (βf * C₁₃) * inv1 + (βf * C₉) * inv2))
lemma adamConstD3_def (p : ℕ) (M₁ M₂ M₃ M₄ R ε β ρ T : ℝ) : adamConstD3 p M₁ M₂ M₃ M₄ R ε β ρ T =
    let D₁ := adamConstD1 p M₁ M₂ R ε β ρ T; let D₂ := adamConstD2 p M₁ M₂ M₃ R ε β ρ T
    let C₇ := constC7 p M₂ D₁; let C₉ := constC9 p M₁ M₂ R ε; let C₁₁ := constC11 p M₁ M₂ R D₁
    let C₁₃ := constC13 p M₁ M₂ M₃ R ε D₁; let C₁₆ := constC16 p M₁ M₂ R ε D₁
    let C₁₉ := constC19 p M₂ M₃ D₁ D₂; let C₂₀ := constC20 p M₁ M₂ M₃ R D₁ D₂
    let C₂₃ := constC23 p M₁ M₂ M₃ R ε D₁ D₂; let C₂₄ := constC24 p M₁ M₂ M₃ M₄ R ε D₁ D₂
    let inv1 := C₁₁ / (R + ε) ^ 2; let inv2 := 2 * C₁₁ ^ 2 / (R + ε) ^ 3 + C₂₀ / (R + ε) ^ 2
    let b2T0 := C₁₉ / (R + ε) + 2 * C₇ * inv1 + M₁ * inv2
    let pB0 := 2 * constC5 p M₁ M₂ R ε ρ + constC6 p M₁ M₂ R ε
    let pB1 := 2 * (constC10 p M₁ M₂ R ε ρ D₁ + constC14 p M₁ M₂ M₃ R ε ρ D₁) +
      constC15 p M₁ M₂ M₃ R ε D₁
    let pBar2 := C₁₉ * C₉ + 2 * C₇ * C₁₃ + M₁ * C₂₄
    let pB2 := 2 * (pBar2 * (ρ / (1 - ρ))) + pBar2; let βf := (1 + β) / (1 - β)
    let b2T1 := (1 / 2) * ((C₁₉ * pB0 + 2 * C₇ * pB1 + M₁ * pB2) * (1 / ((R + ε) ^ 2 * R)) +
      2 * (C₇ * pB0 + M₁ * pB1) * C₁₆ + (M₁ * pB0) * C₂₃)
    b2T0 + T * (b2T1 +
      (1 / 2) * ((βf * C₂₄) / (R + ε) + 2 * (βf * C₁₃) * inv1 + (βf * C₉) * inv2)) := by rfl
/-- Uniform third-derivative bound $D_3$ on $|\dddot{\tilde{\theta}}_j(t)|$ for RMSProp. -/
noncomputable def constD3 (p : ℕ) (M₁ M₂ M₃ M₄ R ε ρ T : ℝ) : ℝ :=
  adamConstD3 p M₁ M₂ M₃ M₄ R ε 0 ρ T
lemma constD3_def (p : ℕ) (M₁ M₂ M₃ M₄ R ε ρ T : ℝ) :
    constD3 p M₁ M₂ M₃ M₄ R ε ρ T = adamConstD3 p M₁ M₂ M₃ M₄ R ε 0 ρ T := by rfl
@[simp] lemma adamConstD1_zero (p : ℕ) (M₁ M₂ R ε ρ T : ℝ) :
    adamConstD1 p M₁ M₂ R ε 0 ρ T = constD1 p M₁ M₂ R ε ρ T := by
  simp [adamConstD1_def, constD1_def]
@[simp] lemma adamConstC8_zero (p : ℕ) (M₁ M₂ R ε ρ : ℝ) :
    adamConstC8 p M₁ M₂ R ε 0 ρ = constC8 p M₁ M₂ R ε ρ := by simp [adamConstC8_def, constC8_def]
@[simp] lemma adamConstC18_zero (p : ℕ) (M₁ M₂ M₃ R ε D₁ : ℝ) :
    adamConstC18 p M₁ M₂ M₃ R ε 0 D₁ = constC18 p M₁ M₂ M₃ R ε D₁ := by
  simp [adamConstC18_def, constC18_def]
/-- Expanded formula for `constD2`. -/
lemma constD2_eq (p : ℕ) (M₁ M₂ M₃ R ε ρ T : ℝ) : constD2 p M₁ M₂ M₃ R ε ρ T =
    constC7 p M₂ (constD1 p M₁ M₂ R ε ρ T) / (R + ε) +
      M₁ * constC11 p M₁ M₂ R (constD1 p M₁ M₂ R ε ρ T) / (R + ε) ^ 2 +
      T * (constC17 p M₁ M₂ M₃ R ε ρ (constD1 p M₁ M₂ R ε ρ T) +
        constC18 p M₁ M₂ M₃ R ε (constD1 p M₁ M₂ R ε ρ T)) := by simp [constD2_def, adamConstD2_def]
/-- Nonnegativity of `constC5`. -/
lemma constC5_nonneg (p : ℕ) {M₁ M₂ R ε ρ : ℝ} (hM₂ : 0 ≤ M₂) (hR : 0 < R)
    (hε : 0 ≤ ε) (hρ : ρ ∈ Ico (0 : ℝ) 1) : 0 ≤ constC5 p M₁ M₂ R ε ρ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2; have hρ0 : 0 ≤ ρ := hρ.1
  have hRε : 0 < R + ε := by linarith
  rw [constC5_def]; positivity
/-- Strict positivity of `adamConstD1`. -/
lemma adamConstD1_pos (p : ℕ) {M₁ M₂ R ε β ρ T : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 ≤ M₂)
    (hR : 0 < R) (hε : 0 ≤ ε) (hβ : β ∈ Ico (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hT : 0 ≤ T) :
    0 < adamConstD1 p M₁ M₂ R ε β ρ T := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2; have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have h1pβ : 0 < 1 + β := by linarith [hβ.1]
  have hρ0 : 0 ≤ ρ := hρ.1.le; have hRε : 0 < R + ε := by linarith
  simp only [adamConstD1_def, constC5_def, constC6_def]
  exact add_pos_of_pos_of_nonneg (div_pos hM₁ hRε) (by positivity)
/-- Strict positivity of `constD1`. -/
lemma constD1_pos (p : ℕ) {M₁ M₂ R ε ρ T : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 ≤ M₂) (hR : 0 < R)
    (hε : 0 ≤ ε) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hT : 0 ≤ T) : 0 < constD1 p M₁ M₂ R ε ρ T :=
  adamConstD1_zero p M₁ M₂ R ε ρ T ▸ adamConstD1_pos p hM₁ hM₂ hR hε ⟨le_rfl, zero_lt_one⟩ hρ hT
/-- Nonnegativity of `adamConstD2`. -/
lemma adamConstD2_nonneg (p : ℕ) {M₁ M₂ M₃ R ε β ρ T : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 ≤ M₂)
    (hM₃ : 0 ≤ M₃) (hR : 0 < R) (hε : 0 ≤ ε) (hβ : β ∈ Ico (0 : ℝ) 1)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hT : 0 ≤ T) : 0 ≤ adamConstD2 p M₁ M₂ M₃ R ε β ρ T := by
  have hD₁ := (adamConstD1_pos p hM₁ hM₂ hR hε hβ hρ hT).le
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2; have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have h1pβ : 0 < 1 + β := by linarith [hβ.1]
  have hρ0 : 0 ≤ ρ := hρ.1.le; have hRε : 0 < R + ε := by linarith
  simp only [adamConstD2_def, constC7_def, constC11_def, constC17_def, adamConstC18_def,
    constC18_def, constC5_def, constC6_def, constC10_def, constC14_def, constC13_def,
    constC12_def, constC15_def, constC16_def]; positivity
/-- Nonnegativity of `constD2`. -/
lemma constD2_nonneg (p : ℕ) {M₁ M₂ M₃ R ε ρ T : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 ≤ M₂)
    (hM₃ : 0 ≤ M₃) (hR : 0 < R) (hε : 0 ≤ ε) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hT : 0 ≤ T) :
    0 ≤ constD2 p M₁ M₂ M₃ R ε ρ T :=
  adamConstD2_nonneg p hM₁ hM₂ hM₃ hR hε ⟨le_rfl, zero_lt_one⟩ hρ hT
/-- Nonnegativity of `adamConstD3`. -/
lemma adamConstD3_nonneg (p : ℕ) {M₁ M₂ M₃ M₄ R ε β ρ T : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 ≤ M₂)
    (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄) (hR : 0 < R) (hε : 0 ≤ ε)
    (hβ : β ∈ Ico (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hT : 0 ≤ T) :
    0 ≤ adamConstD3 p M₁ M₂ M₃ M₄ R ε β ρ T := by
  have hD₁ := (adamConstD1_pos p hM₁ hM₂ hR hε hβ hρ hT).le
  have hD₂ := adamConstD2_nonneg p hM₁ hM₂ hM₃ hR hε hβ hρ hT
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2; have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have h1pβ : 0 < 1 + β := by linarith [hβ.1]
  have hρ0 : 0 ≤ ρ := hρ.1.le; have hRε : 0 < R + ε := by linarith
  simp only [adamConstD3_def, constC7_def, constC9_def, constC11_def, constC13_def, constC12_def,
    constC16_def, constC19_def, constC20_def, constC21_def, constC22_def, constC23_def,
    constC24_def, constC5_def, constC6_def, constC10_def, constC14_def, constC15_def]; positivity
/-- Nonnegativity of `constD3`. -/
lemma constD3_nonneg (p : ℕ) {M₁ M₂ M₃ M₄ R ε ρ T : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 ≤ M₂)
    (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄) (hR : 0 < R) (hε : 0 ≤ ε)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hT : 0 ≤ T) : 0 ≤ constD3 p M₁ M₂ M₃ M₄ R ε ρ T :=
  adamConstD3_nonneg p hM₁ hM₂ hM₃ hM₄ hR hε ⟨le_rfl, zero_lt_one⟩ hρ hT

/-! ### 3. Unified Exponential Averaging and Unified Engine -/

/-- Unified exponential average: normalized (`true`) or unnormalized (`false`). -/
noncomputable def genAvg (norm : Bool) (γ : ℝ) (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  if norm then expAvg γ n a else rawExpAvg γ n a
lemma genAvg_def (norm : Bool) (γ : ℝ) (n : ℕ) (a : ℕ → ℝ) :
    genAvg norm γ n a = if norm then expAvg γ n a else rawExpAvg γ n a := by rfl
@[simp] lemma genAvg_true (γ : ℝ) (n : ℕ) (a : ℕ → ℝ) : genAvg true γ n a = expAvg γ n a := by rfl
@[simp] lemma genAvg_false (γ : ℝ) (n : ℕ) (a : ℕ → ℝ) :
    genAvg false γ n a = rawExpAvg γ n a := by rfl
/-- Scalar weight inside `genAvg`. -/
noncomputable def avgWeight (norm : Bool) (γ : ℝ) (n k : ℕ) : ℝ :=
  if norm then (1 / (1 - γ ^ (n + 1))) * (γ ^ (n - k) * (1 - γ)) else γ ^ (n - k) * (1 - γ)
/-- Sum representation of `genAvg` via `avgWeight`. -/
lemma genAvg_eq_sum (norm : Bool) (γ : ℝ) (n : ℕ) (a : ℕ → ℝ) :
    genAvg norm γ n a = ∑ k ∈ Finset.range (n + 1), avgWeight norm γ n k * a k := by
  cases norm <;> simp [genAvg, avgWeight, expAvg_def, rawExpAvg_def, Finset.mul_sum, mul_assoc]
/-- Nonnegativity of `avgWeight` for $\gamma \in [0, 1)$. -/
lemma avgWeight_nonneg {norm : Bool} {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (n k : ℕ) :
    0 ≤ avgWeight norm γ n k := by
  have h1 : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2.le; have hpow : 0 ≤ γ ^ (n - k) := pow_nonneg hγ.1 _
  have hd : 0 ≤ 1 - γ ^ (n + 1) := (sub_pos.mpr (pow_lt_one₀ hγ.1 hγ.2 (Nat.succ_ne_zero n))).le
  cases norm <;> [exact mul_nonneg hpow h1;
    exact mul_nonneg (one_div_nonneg.mpr hd) (mul_nonneg hpow h1)]
private lemma sum_avgWeight_le_one {norm : Bool} {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), avgWeight norm γ n k ≤ 1 := by
  have hsum : ∑ k ∈ Finset.range (n + 1), avgWeight norm γ n k = genAvg norm γ n (fun _ ↦ 1) := by
    rw [genAvg_eq_sum]; simp
  rw [hsum]; cases norm
  · simp only [genAvg_false, rawExpAvg_const, mul_one]
    have : 0 ≤ γ ^ (n + 1) := pow_nonneg hγ.1 _; linarith
  · have hne : 1 - γ ^ (n + 1) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hγ.1 hγ.2 (Nat.succ_ne_zero n))).ne'
    simp [genAvg_true, expAvg_def, rawExpAvg_const, hne]
private lemma sum_avgWeight_mul_sub_le {norm : Bool} {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), avgWeight norm γ n k * ((n - k : ℕ) : ℝ) ≤ γ / (1 - γ) := by
  rw [← genAvg_eq_sum]; have hexp := expAvg_sub_le hγ n
  have hden : 0 < 1 - γ ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hγ.1 hγ.2 (Nat.succ_ne_zero n))
  cases norm
  · simp only [genAvg_false]; rw [expAvg_def] at hexp
    have hnn : 0 ≤ rawExpAvg γ n (fun k ↦ ((n - k : ℕ) : ℝ)) := by
      rw [rawExpAvg_def]; exact Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (mul_nonneg (pow_nonneg hγ.1 _) (sub_nonneg.mpr hγ.2.le)) (Nat.cast_nonneg _)
    have hle1 : 1 - γ ^ (n + 1) ≤ 1 := by have : 0 ≤ γ ^ (n + 1) := pow_nonneg hγ.1 _; linarith
    exact (le_mul_of_one_le_left hnn (one_le_one_div hden hle1)).trans hexp
  · simpa [genAvg_true] using hexp
/-- Uniform absolute bound on `genAvg` for bounded sequences. -/
lemma abs_genAvg_le (norm : Bool) {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (n : ℕ)
    {a : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ k ≤ n, |a k| ≤ B) : |genAvg norm γ n a| ≤ B := by
  rw [genAvg_eq_sum]
  calc |∑ k ∈ Finset.range (n + 1), avgWeight norm γ n k * a k|
      ≤ ∑ k ∈ Finset.range (n + 1), |avgWeight norm γ n k * a k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), avgWeight norm γ n k * B := Finset.sum_le_sum fun k hk ↦ by
        have hw := avgWeight_nonneg (norm := norm) hγ n k; rw [abs_mul, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hw
    _ = (∑ k ∈ Finset.range (n + 1), avgWeight norm γ n k) * B := by rw [Finset.sum_mul]
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right (sum_avgWeight_le_one hγ n) hB
    _ = B := one_mul B
/-- Lag-weighted absolute bound on `genAvg`. -/
lemma abs_genAvg_lag_le (norm : Bool) {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (n : ℕ)
    {a : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ k ≤ n, |a k| ≤ ((n - k : ℕ) : ℝ) * B) :
    |genAvg norm γ n a| ≤ B * (γ / (1 - γ)) := by
  rw [genAvg_eq_sum]
  calc |∑ k ∈ Finset.range (n + 1), avgWeight norm γ n k * a k|
      ≤ ∑ k ∈ Finset.range (n + 1), |avgWeight norm γ n k * a k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), avgWeight norm γ n k * (((n - k : ℕ) : ℝ) * B) :=
        Finset.sum_le_sum fun k hk ↦ by
          have hw := avgWeight_nonneg (norm := norm) hγ n k; rw [abs_mul, abs_of_nonneg hw]
          exact mul_le_mul_of_nonneg_left
            (ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hw
    _ = (∑ k ∈ Finset.range (n + 1), avgWeight norm γ n k * ((n - k : ℕ) : ℝ)) * B := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ (γ / (1 - γ)) * B := mul_le_mul_of_nonneg_right (sum_avgWeight_mul_sub_le hγ n) hB
    _ = B * (γ / (1 - γ)) := mul_comm _ _
/-- Unified denominator $R_j^{(n)}(\theta)$. -/
noncomputable def genR {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool)
    (ρ ε_in : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  Real.sqrt (genAvg normR ρ n (fun k ↦ (partial1 (E k) j θ) ^ 2) + ε_in)
lemma genR_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool)
    (ρ ε_in : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : genR E normR ρ ε_in n j θ =
      Real.sqrt (genAvg normR ρ n (fun k ↦ (partial1 (E k) j θ) ^ 2) + ε_in) := by rfl
/-- Unified first-moment numerator $M_j^{(n)}(\theta)$. -/
noncomputable def genM {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (β : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  expAvg β n (fun k ↦ partial1 (E k) j θ)
lemma genM_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (β : ℝ) (n : ℕ) (j : Fin p)
    (θ : ParamSpace p) : genM E β n j θ = expAvg β n (fun k ↦ partial1 (E k) j θ) := by rfl
/-- Unified auxiliary function $L_j^{(n)}(\theta)$. -/
noncomputable def genL {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool)
    (β ρ ε_in ε_out : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  expAvg β n fun k ↦ ∑ i : Fin p, partial2 (E k) i j θ *
    ∑ l ∈ Finset.Ico k n, genM E β l i θ / (genR E normR ρ ε_in l i θ + ε_out)
lemma genL_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool)
    (β ρ ε_in ε_out : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    genL E normR β ρ ε_in ε_out n j θ = expAvg β n fun k ↦
      ∑ i : Fin p, partial2 (E k) i j θ *
        ∑ l ∈ Finset.Ico k n, genM E β l i θ / (genR E normR ρ ε_in l i θ + ε_out) := by rfl
/-- Unified auxiliary function $\bar{L}_j^{(n)}(\theta)$. -/
noncomputable def genLBar {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool)
    (β ρ ε_in ε_out : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  expAvg β n fun k ↦
    ∑ i : Fin p, partial2 (E k) i j θ * (genM E β n i θ / (genR E normR ρ ε_in n i θ + ε_out))
lemma genLBar_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool)
    (β ρ ε_in ε_out : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    genLBar E normR β ρ ε_in ε_out n j θ = expAvg β n fun k ↦
      ∑ i : Fin p, partial2 (E k) i j θ *
        (genM E β n i θ / (genR E normR ρ ε_in n i θ + ε_out)) := by rfl
/-- Unified auxiliary function $P_j^{(n)}(\theta)$. -/
noncomputable def genP {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool)
    (β ρ ε_in ε_out : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  genAvg normR ρ n fun k ↦ partial1 (E k) j θ * ∑ i : Fin p, partial2 (E k) i j θ *
    ∑ l ∈ Finset.Ico k n, genM E β l i θ / (genR E normR ρ ε_in l i θ + ε_out)
lemma genP_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool)
    (β ρ ε_in ε_out : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    genP E normR β ρ ε_in ε_out n j θ = genAvg normR ρ n fun k ↦
      partial1 (E k) j θ * ∑ i : Fin p, partial2 (E k) i j θ *
        ∑ l ∈ Finset.Ico k n, genM E β l i θ / (genR E normR ρ ε_in l i θ + ε_out) := by rfl
/-- Unified auxiliary function $\bar{P}_j^{(n)}(\theta)$. -/
noncomputable def genPBar {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool)
    (β ρ ε_in ε_out : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) : ℝ :=
  genAvg normR ρ n fun k ↦ partial1 (E k) j θ * ∑ i : Fin p, partial2 (E k) i j θ *
    (genM E β n i θ / (genR E normR ρ ε_in n i θ + ε_out))
lemma genPBar_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool)
    (β ρ ε_in ε_out : ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    genPBar E normR β ρ ε_in ε_out n j θ = genAvg normR ρ n fun k ↦
      partial1 (E k) j θ * ∑ i : Fin p, partial2 (E k) i j θ *
        (genM E β n i θ / (genR E normR ρ ε_in n i θ + ε_out)) := by rfl
/-- Unified modified ODE vector field covering all four algorithms. -/
noncomputable def genODEVec {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool)
    (β ρ ε_in ε_out h : ℝ) (n : ℕ) (θ : ParamSpace p) : ParamSpace p :=
  WithLp.toLp 2 fun j : Fin p ↦ -genM E β n j θ / (genR E normR ρ ε_in n j θ + ε_out) +
    h * ((genM E β n j θ *
            (2 * genP E normR β ρ ε_in ε_out n j θ + genPBar E normR β ρ ε_in ε_out n j θ)) /
          (2 * (genR E normR ρ ε_in n j θ + ε_out) ^ 2 * genR E normR ρ ε_in n j θ) -
        (2 * genL E normR β ρ ε_in ε_out n j θ + genLBar E normR β ρ ε_in ε_out n j θ) /
          (2 * (genR E normR ρ ε_in n j θ + ε_out)))
@[simp] lemma genODEVec_ofLp_apply {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool)
    (β ρ ε_in ε_out h : ℝ) (n : ℕ) (θ : ParamSpace p) (j : Fin p) :
    (genODEVec E normR β ρ ε_in ε_out h n θ).ofLp j =
      -genM E β n j θ / (genR E normR ρ ε_in n j θ + ε_out) +
        h * ((genM E β n j θ *
                (2 * genP E normR β ρ ε_in ε_out n j θ + genPBar E normR β ρ ε_in ε_out n j θ)) /
              (2 * (genR E normR ρ ε_in n j θ + ε_out) ^ 2 * genR E normR ρ ε_in n j θ) -
            (2 * genL E normR β ρ ε_in ε_out n j θ + genLBar E normR β ρ ε_in ε_out n j θ) /
              (2 * (genR E normR ρ ε_in n j θ + ε_out))) := by rfl
/-- Directional time derivative of $M_j^{(n)}(\theta)$ along $v$. -/
noncomputable def genMDeriv {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (β : ℝ) (n : ℕ) (j : Fin p)
    (θ v : ParamSpace p) : ℝ :=
  expAvg β n fun k ↦ ∑ i : Fin p, partial2 (E k) i j θ * v.ofLp i
lemma genMDeriv_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (β : ℝ) (n : ℕ) (j : Fin p)
    (θ v : ParamSpace p) : genMDeriv E β n j θ v =
      expAvg β n fun k ↦ ∑ i : Fin p, partial2 (E k) i j θ * v.ofLp i := by rfl
/-- Directional time derivative of $R_j^{(n)}(\theta)$ along $v$. -/
noncomputable def genRDeriv {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool)
    (ρ ε_in : ℝ) (n : ℕ) (j : Fin p) (θ v : ParamSpace p) : ℝ :=
  (genR E normR ρ ε_in n j θ)⁻¹ *
    genAvg normR ρ n (fun k ↦ partial1 (E k) j θ * ∑ i : Fin p, partial2 (E k) i j θ * v.ofLp i)
lemma genRDeriv_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool)
    (ρ ε_in : ℝ) (n : ℕ) (j : Fin p) (θ v : ParamSpace p) :
    genRDeriv E normR ρ ε_in n j θ v = (genR E normR ρ ε_in n j θ)⁻¹ * genAvg normR ρ n
      (fun k ↦ partial1 (E k) j θ * ∑ i : Fin p, partial2 (E k) i j θ * v.ofLp i) := by rfl
/-- Directional time derivative of
$M_j^{(n)}(\theta) / (R_j^{(n)}(\theta) + \varepsilon_{\mathrm{out}})$ along $v$. -/
noncomputable def genMainQuotDeriv {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool)
    (β ρ ε_in ε_out : ℝ) (n : ℕ) (j : Fin p) (θ v : ParamSpace p) : ℝ :=
  genMDeriv E β n j θ v / (genR E normR ρ ε_in n j θ + ε_out) -
    genM E β n j θ * genRDeriv E normR ρ ε_in n j θ v / (genR E normR ρ ε_in n j θ + ε_out) ^ 2
lemma genMainQuotDeriv_def {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool)
    (β ρ ε_in ε_out : ℝ) (n : ℕ) (j : Fin p) (θ v : ParamSpace p) :
    genMainQuotDeriv E normR β ρ ε_in ε_out n j θ v =
      genMDeriv E β n j θ v / (genR E normR ρ ε_in n j θ + ε_out) -
        genM E β n j θ * genRDeriv E normR ρ ε_in n j θ v /
          (genR E normR ρ ε_in n j θ + ε_out) ^ 2 := by rfl
/-- Specialization of `genR` to RMSProp outside. -/
lemma genR_ro {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (ρ : ℝ) (n j θ) :
    genR E false ρ 0 n j θ = rmspropOutsideR E ρ n j θ := by simp [genR_def, rmspropOutsideR_def]
/-- Specialization of `genR` to RMSProp inside. -/
lemma genR_ri {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (ρ ε : ℝ) (n j θ) :
    genR E false ρ ε n j θ = rmspropInsideR E ρ ε n j θ := by simp [genR_def, rmspropInsideR_def]
/-- Specialization of `genR` to Adam outside. -/
lemma genR_ao {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (ρ : ℝ) (n j θ) :
    genR E true ρ 0 n j θ = adamOutsideR E ρ n j θ := by simp [genR_def, adamOutsideR_def]
/-- Specialization of `genR` to Adam inside. -/
lemma genR_ai {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (ρ ε : ℝ) (n j θ) :
    genR E true ρ ε n j θ = adamInsideR E ρ ε n j θ := by simp [genR_def, adamInsideR_def]
/-- Specialization of `genM` at $\beta = 0$. -/
lemma genM_zero {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (n : ℕ) (j : Fin p) (θ : ParamSpace p) :
    genM E 0 n j θ = partial1 (E n) j θ := by rw [genM_def, expAvg_zero]
/-- Specialization of `genM` to `adamM`. -/
lemma genM_adam {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (β : ℝ) (n : ℕ) (j : Fin p)
    (θ : ParamSpace p) : genM E β n j θ = adamM E β n j θ := by rw [genM_def, adamM_def]
/-- Specialization of `genL` at $\beta = 0$. -/
lemma genL_zero {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool) (ρ ε_in ε_out : ℝ)
    (n : ℕ) (j : Fin p) (θ : ParamSpace p) : genL E normR 0 ρ ε_in ε_out n j θ = 0 := by
  simp [genL_def]
/-- Specialization of `genLBar` at $\beta = 0$. -/
lemma genLBar_zero {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool) (ρ ε_in ε_out : ℝ)
    (n : ℕ) (j : Fin p) (θ : ParamSpace p) : genLBar E normR 0 ρ ε_in ε_out n j θ =
      ∑ i : Fin p, partial2 (E n) i j θ *
        (partial1 (E n) i θ / (genR E normR ρ ε_in n i θ + ε_out)) := by
  simp [genLBar_def, genM_zero]
/-- Specialization of `genP` to RMSProp outside. -/
lemma genP_ro {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (ρ ε : ℝ) (n j θ) :
    genP E false 0 ρ 0 ε n j θ = rmspropOutsideP E ρ ε n j θ := by
  simp only [genP_def, genAvg_false, genM_zero, genR_ro, rmspropOutsideP_def]
/-- Specialization of `genPBar` to RMSProp outside. -/
lemma genPBar_ro {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (ρ ε : ℝ) (n j θ) :
    genPBar E false 0 ρ 0 ε n j θ = rmspropOutsidePBar E ρ ε n j θ := by
  simp only [genPBar_def, genAvg_false, genM_zero, genR_ro, rmspropOutsidePBar_def]
/-- Specialization of `genP` to RMSProp inside. -/
lemma genP_ri {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (ρ ε : ℝ) (n j θ) :
    genP E false 0 ρ ε 0 n j θ = rmspropInsideP E ρ ε n j θ := by
  simp only [genP_def, genAvg_false, genM_zero, genR_ri, add_zero, rmspropInsideP_def]
/-- Specialization of `genPBar` to RMSProp inside. -/
lemma genPBar_ri {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (ρ ε : ℝ) (n j θ) :
    genPBar E false 0 ρ ε 0 n j θ = rmspropInsidePBar E ρ ε n j θ := by
  simp only [genPBar_def, genAvg_false, genM_zero, genR_ri, add_zero, rmspropInsidePBar_def]
/-- Specialization of `genL` to Adam outside. -/
lemma genL_ao {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (β ρ ε : ℝ) (n j θ) :
    genL E true β ρ 0 ε n j θ = adamOutsideL E β ρ ε n j θ := by
  simp only [genL_def, genM_adam, genR_ao, adamOutsideL_def]
/-- Specialization of `genLBar` to Adam outside. -/
lemma genLBar_ao {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (β ρ ε : ℝ) (n j θ) :
    genLBar E true β ρ 0 ε n j θ = adamOutsideLBar E β ρ ε n j θ := by
  simp only [genLBar_def, genM_adam, genR_ao, adamOutsideLBar_def]
/-- Specialization of `genP` to Adam outside. -/
lemma genP_ao {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (β ρ ε : ℝ) (n j θ) :
    genP E true β ρ 0 ε n j θ = adamOutsideP E β ρ ε n j θ := by
  simp only [genP_def, genAvg_true, genM_adam, genR_ao, adamOutsideP_def]
/-- Specialization of `genPBar` to Adam outside. -/
lemma genPBar_ao {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (β ρ ε : ℝ) (n j θ) :
    genPBar E true β ρ 0 ε n j θ = adamOutsidePBar E β ρ ε n j θ := by
  simp only [genPBar_def, genAvg_true, genM_adam, genR_ao, adamOutsidePBar_def]
/-- Specialization of `genL` to Adam inside. -/
lemma genL_ai {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (β ρ ε : ℝ) (n j θ) :
    genL E true β ρ ε 0 n j θ = adamInsideL E β ρ ε n j θ := by
  simp only [genL_def, genM_adam, genR_ai, add_zero, adamInsideL_def]
/-- Specialization of `genLBar` to Adam inside. -/
lemma genLBar_ai {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (β ρ ε : ℝ) (n j θ) :
    genLBar E true β ρ ε 0 n j θ = adamInsideLBar E β ρ ε n j θ := by
  simp only [genLBar_def, genM_adam, genR_ai, add_zero, adamInsideLBar_def]
/-- Specialization of `genP` to Adam inside. -/
lemma genP_ai {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (β ρ ε : ℝ) (n j θ) :
    genP E true β ρ ε 0 n j θ = adamInsideP E β ρ ε n j θ := by
  simp only [genP_def, genAvg_true, genM_adam, genR_ai, add_zero, adamInsideP_def]
/-- Specialization of `genPBar` to Adam inside. -/
lemma genPBar_ai {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (β ρ ε : ℝ) (n j θ) :
    genPBar E true β ρ ε 0 n j θ = adamInsidePBar E β ρ ε n j θ := by
  simp only [genPBar_def, genAvg_true, genM_adam, genR_ai, add_zero, adamInsidePBar_def]
/-- Specialization of `genODEVec` to RMSProp outside. -/
lemma genODEVec_ro {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (ρ ε h : ℝ) (n θ) :
    genODEVec E false 0 ρ 0 ε h n θ = rmspropOutsideODEVec E ρ ε h n θ := by
  ext j; simp [genM_zero, genR_ro, genP_ro, genPBar_ro, genL_zero, genLBar_zero]
/-- Specialization of `genODEVec` to RMSProp inside. -/
lemma genODEVec_ri {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (ρ ε h : ℝ) (n θ) :
    genODEVec E false 0 ρ ε 0 h n θ = rmspropInsideODEVec E ρ ε h n θ := by
  ext j; simp only [genODEVec_ofLp_apply, rmspropInsideODEVec_ofLp_apply, genM_zero, genR_ri,
    genP_ri, genPBar_ri, genL_zero, genLBar_zero, add_zero]; ring
/-- Specialization of `genODEVec` to Adam outside. -/
lemma genODEVec_ao {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (β ρ ε h : ℝ) (n θ) :
    genODEVec E true β ρ 0 ε h n θ = adamOutsideODEVec E β ρ ε h n θ := by
  ext j; simp [genM_adam, genR_ao, genP_ao, genPBar_ao, genL_ao, genLBar_ao]
/-- Specialization of `genODEVec` to Adam inside. -/
lemma genODEVec_ai {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (β ρ ε h : ℝ) (n θ) :
    genODEVec E true β ρ ε 0 h n θ = adamInsideODEVec E β ρ ε h n θ := by
  ext j; simp only [genODEVec_ofLp_apply, adamInsideODEVec_ofLp_apply, genM_adam, genR_ai,
    genP_ai, genPBar_ai, genL_ai, genLBar_ai, add_zero]; ring

/-! ### 4. Unified Uniform Bounds -/

/-- Uniform bound on $|M_j^{(n)}(\theta)|$. -/
lemma gen_abs_M_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {M₁ M₂ M₃ M₄ β : ℝ}
    (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄) (hβ : β ∈ Ico (0 : ℝ) 1)
    (n : ℕ) (j : Fin p) (θ : ParamSpace p) : |genM E β n j θ| ≤ M₁ := by
  simpa [genAvg_def, genM_def] using
    abs_genAvg_le true hβ n hs.m1_pos.le (fun k _ ↦ hs.bound_partial1 k j θ)
private lemma gen_abs_inner_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {β ρ ε_in ε_out M₁ M₂ M₃ M₄ R : ℝ} (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hβ : β ∈ Ico (0 : ℝ) 1) (hR : 0 < R) (hε_out : 0 ≤ ε_out) (k l : ℕ) (j : Fin p)
    (θ : ParamSpace p) (hr : ∀ i : Fin p, R ≤ genR E normR ρ ε_in l i θ) :
    |∑ i : Fin p, partial2 (E k) i j θ *
      (genM E β l i θ / (genR E normR ρ ε_in l i θ + ε_out))| ≤ constC9 p M₁ M₂ R ε_out := by
  have hM₁ := hs.m1_pos.le; have hM₂ := hs.m2_pos.le; have hRε : 0 < R + ε_out := by linarith
  calc |∑ i : Fin p, partial2 (E k) i j θ * _|
      ≤ ∑ i : Fin p, |partial2 (E k) i j θ * _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin p, M₂ * (M₁ / (R + ε_out)) := Finset.sum_le_sum fun i _ ↦ by
        have hden : R + ε_out ≤ genR E normR ρ ε_in l i θ + ε_out := by linarith [hr i]
        have hpos : 0 < genR E normR ρ ε_in l i θ + ε_out := hRε.trans_le hden
        rw [abs_mul, abs_div, abs_of_pos hpos]; exact mul_le_mul (hs.bound_partial2 k i j θ)
          (div_le_div₀ hM₁ (gen_abs_M_le hs hβ l i θ) hRε hden)
          (div_nonneg (abs_nonneg _) hpos.le) hM₂
    _ = constC9 p M₁ M₂ R ε_out := by
        rw [constC9_def]; simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
/-- Uniform bound on the partial sum $\sum_i \nabla_{ij} E_k(\theta) \sum_{l=k}^{n-1}
M_i^{(l)}(\theta) / (R_i^{(l)}(\theta) + \varepsilon_{\mathrm{out}})$. -/
lemma gen_abs_partial_sum_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {β ρ ε_in ε_out M₁ M₂ M₃ M₄ R : ℝ} (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hβ : β ∈ Ico (0 : ℝ) 1) (hR : 0 < R) (hε_out : 0 ≤ ε_out) (k n : ℕ) (j : Fin p)
    (θ : ParamSpace p) (hr : ∀ l ≤ n, ∀ i : Fin p, R ≤ genR E normR ρ ε_in l i θ) :
    |∑ i : Fin p, partial2 (E k) i j θ *
      ∑ l ∈ Finset.Ico k n, genM E β l i θ / (genR E normR ρ ε_in l i θ + ε_out)| ≤
      ((n - k : ℕ) : ℝ) * constC9 p M₁ M₂ R ε_out := by
  have heq : (∑ i : Fin p, partial2 (E k) i j θ * ∑ l ∈ Finset.Ico k n,
        genM E β l i θ / (genR E normR ρ ε_in l i θ + ε_out)) = ∑ l ∈ Finset.Ico k n, ∑ i : Fin p,
      partial2 (E k) i j θ * (genM E β l i θ / (genR E normR ρ ε_in l i θ + ε_out)) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [heq]
  calc |∑ l ∈ Finset.Ico k n, _| ≤ ∑ l ∈ Finset.Ico k n, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ Finset.Ico k n, constC9 p M₁ M₂ R ε_out := Finset.sum_le_sum fun l hl ↦
        gen_abs_inner_le hs hβ hR hε_out k l j θ (hr l (Finset.mem_Ico.mp hl).2.le)
    _ = ((n - k : ℕ) : ℝ) * constC9 p M₁ M₂ R ε_out := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
/-- Uniform bound on $|P_j^{(n)}(\theta)|$. -/
lemma gen_abs_P_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {β ρ ε_in ε_out M₁ M₂ M₃ M₄ R : ℝ} (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hβ : β ∈ Ico (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hR : 0 < R) (hε_out : 0 ≤ ε_out)
    (n : ℕ) (j : Fin p) (θ : ParamSpace p)
    (hr : ∀ l ≤ n, ∀ i : Fin p, R ≤ genR E normR ρ ε_in l i θ) :
    |genP E normR β ρ ε_in ε_out n j θ| ≤ constC5 p M₁ M₂ R ε_out ρ := by
  have hM₁ := hs.m1_pos.le; have hM₂ := hs.m2_pos.le; have hRε : 0 < R + ε_out := by linarith
  have hC : 0 ≤ M₁ * constC9 p M₁ M₂ R ε_out := by rw [constC9_def]; positivity
  rw [genP_def]
  have havg := abs_genAvg_lag_le normR ⟨hρ.1.le, hρ.2⟩ n hC fun k _ ↦ by
    rw [abs_mul]
    calc _ ≤ M₁ * (((n - k : ℕ) : ℝ) * constC9 p M₁ M₂ R ε_out) :=
          mul_le_mul (hs.bound_partial1 k j θ)
            (gen_abs_partial_sum_le hs hβ hR hε_out k n j θ hr) (abs_nonneg _) hM₁
      _ = ((n - k : ℕ) : ℝ) * (M₁ * constC9 p M₁ M₂ R ε_out) := by ring
  refine havg.trans (le_of_eq ?_); rw [constC5_def, constC9_def]; ring
/-- Uniform bound on $|\bar{P}_j^{(n)}(\theta)|$. -/
lemma gen_abs_PBar_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {β ρ ε_in ε_out M₁ M₂ M₃ M₄ R : ℝ} (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hβ : β ∈ Ico (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hR : 0 < R) (hε_out : 0 ≤ ε_out)
    (n : ℕ) (j : Fin p) (θ : ParamSpace p)
    (hr : ∀ l ≤ n, ∀ i : Fin p, R ≤ genR E normR ρ ε_in l i θ) :
    |genPBar E normR β ρ ε_in ε_out n j θ| ≤ constC6 p M₁ M₂ R ε_out := by
  have hM₁ := hs.m1_pos.le; have hM₂ := hs.m2_pos.le; have hRε : 0 < R + ε_out := by linarith
  have hC : 0 ≤ M₁ * constC9 p M₁ M₂ R ε_out := by rw [constC9_def]; positivity
  rw [genPBar_def]
  have havg := abs_genAvg_le normR ⟨hρ.1.le, hρ.2⟩ n hC fun k _ ↦ by
    rw [abs_mul]; exact mul_le_mul (hs.bound_partial1 k j θ)
      (gen_abs_inner_le hs hβ hR hε_out k n j θ (hr n le_rfl)) (abs_nonneg _) hM₁
  refine havg.trans (le_of_eq ?_); rw [constC6_def, constC9_def]; ring
/-- Uniform bound on $|L_j^{(n)}(\theta)|$. -/
lemma gen_abs_L_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {β ρ ε_in ε_out M₁ M₂ M₃ M₄ R : ℝ} (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hβ : β ∈ Ico (0 : ℝ) 1) (hR : 0 < R) (hε_out : 0 ≤ ε_out) (n : ℕ) (j : Fin p)
    (θ : ParamSpace p) (hr : ∀ l ≤ n, ∀ i : Fin p, R ≤ genR E normR ρ ε_in l i θ) :
    |genL E normR β ρ ε_in ε_out n j θ| ≤ adamConstL p M₁ M₂ R ε_out β := by
  have hM₁ := hs.m1_pos.le; have hM₂ := hs.m2_pos.le; have hRε : 0 < R + ε_out := by linarith
  have hC : 0 ≤ constC9 p M₁ M₂ R ε_out := by rw [constC9_def]; positivity
  simpa [genL_def, genAvg_def, adamConstL_def] using abs_genAvg_lag_le true hβ n hC (a := fun k ↦
      ∑ i : Fin p, partial2 (E k) i j θ *
        ∑ l ∈ Finset.Ico k n, genM E β l i θ / (genR E normR ρ ε_in l i θ + ε_out))
    fun k _ ↦ gen_abs_partial_sum_le hs hβ hR hε_out k n j θ hr
/-- Uniform bound on $|\bar{L}_j^{(n)}(\theta)|$. -/
lemma gen_abs_LBar_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {β ρ ε_in ε_out M₁ M₂ M₃ M₄ R : ℝ} (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hβ : β ∈ Ico (0 : ℝ) 1) (hR : 0 < R) (hε_out : 0 ≤ ε_out) (n : ℕ) (j : Fin p)
    (θ : ParamSpace p) (hr : ∀ l ≤ n, ∀ i : Fin p, R ≤ genR E normR ρ ε_in l i θ) :
    |genLBar E normR β ρ ε_in ε_out n j θ| ≤ constC9 p M₁ M₂ R ε_out := by
  have hM₁ := hs.m1_pos.le; have hM₂ := hs.m2_pos.le; have hRε : 0 < R + ε_out := by linarith
  have hC : 0 ≤ constC9 p M₁ M₂ R ε_out := by rw [constC9_def]; positivity
  simpa [genLBar_def, genAvg_def] using abs_genAvg_le true hβ n hC (a := fun k ↦
      ∑ i : Fin p, partial2 (E k) i j θ *
        (genM E β n i θ / (genR E normR ρ ε_in n i θ + ε_out)))
    fun k _ ↦ gen_abs_inner_le hs hβ hR hε_out k n j θ (hr n le_rfl)
/-- Uniform $O(h)$ bound on the residual between `genODEVec` and
$-M_j^{(n)}/(R_j^{(n)} + \varepsilon_{\mathrm{out}})$. -/
lemma gen_odeVec_residual_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {β ρ ε_in ε_out h M₁ M₂ M₃ M₄ R : ℝ} (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hβ : β ∈ Ico (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε_out : 0 ≤ ε_out) (hh : 0 < h)
    (hR : 0 < R) (n : ℕ) (j : Fin p) (θ : ParamSpace p)
    (hr : ∀ l ≤ n, ∀ i : Fin p, R ≤ genR E normR ρ ε_in l i θ) :
    |(genODEVec E normR β ρ ε_in ε_out h n θ).ofLp j +
      genM E β n j θ / (genR E normR ρ ε_in n j θ + ε_out)| ≤
      h * ((M₁ * (2 * constC5 p M₁ M₂ R ε_out ρ + constC6 p M₁ M₂ R ε_out)) /
          (2 * (R + ε_out) ^ 2 * R) +
        ((1 + β) / (1 - β)) * ((p : ℝ) * M₁ * M₂) / (2 * (R + ε_out) ^ 2)) := by
  have hM₁ := hs.m1_pos.le; have hM₂ := hs.m2_pos.le; have hRε : 0 < R + ε_out := by linarith
  have hrj := hr n le_rfl j; have hrj_pos : 0 < genR E normR ρ ε_in n j θ := hR.trans_le hrj
  have hrε_le : R + ε_out ≤ genR E normR ρ ε_in n j θ + ε_out := by linarith
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2; have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have h1pβ : 0 < 1 + β := by linarith [hβ.1]
  have hρ0 : 0 ≤ ρ := hρ.1.le
  have hM := gen_abs_M_le hs hβ n j θ; have hP := gen_abs_P_le hs hβ hρ hR hε_out n j θ hr
  have hPB := gen_abs_PBar_le hs hβ hρ hR hε_out n j θ hr
  have hL := gen_abs_L_le hs hβ hR hε_out n j θ hr
  have hLB := gen_abs_LBar_le hs hβ hR hε_out n j θ hr
  have hPsum : |2 * genP E normR β ρ ε_in ε_out n j θ + genPBar E normR β ρ ε_in ε_out n j θ| ≤
      2 * constC5 p M₁ M₂ R ε_out ρ + constC6 p M₁ M₂ R ε_out := by
    have h1 := abs_add_le (2 * genP E normR β ρ ε_in ε_out n j θ)
      (genPBar E normR β ρ ε_in ε_out n j θ)
    rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1; linarith
  have hLLB : |2 * genL E normR β ρ ε_in ε_out n j θ + genLBar E normR β ρ ε_in ε_out n j θ| ≤
      ((1 + β) / (1 - β)) * constC9 p M₁ M₂ R ε_out := by
    have h1 := abs_add_le (2 * genL E normR β ρ ε_in ε_out n j θ)
      (genLBar E normR β ρ ε_in ε_out n j θ)
    rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1
    have h2 : 2 * adamConstL p M₁ M₂ R ε_out β + constC9 p M₁ M₂ R ε_out =
        ((1 + β) / (1 - β)) * constC9 p M₁ M₂ R ε_out := by
      rw [adamConstL_def]; field_simp [h1β.ne']; ring
    linarith
  have hP0 : 0 ≤ 2 * constC5 p M₁ M₂ R ε_out ρ + constC6 p M₁ M₂ R ε_out := by
    rw [constC5_def, constC6_def]; positivity
  have hLLB0 : 0 ≤ ((1 + β) / (1 - β)) * constC9 p M₁ M₂ R ε_out := by
    rw [constC9_def]; positivity
  have hden1 : 0 < 2 * (genR E normR ρ ε_in n j θ + ε_out) ^ 2 * genR E normR ρ ε_in n j θ := by
    positivity
  have hden2 : 0 < 2 * (genR E normR ρ ε_in n j θ + ε_out) := by positivity
  have ht1 : |(genM E β n j θ * (2 * genP E normR β ρ ε_in ε_out n j θ +
        genPBar E normR β ρ ε_in ε_out n j θ)) /
      (2 * (genR E normR ρ ε_in n j θ + ε_out) ^ 2 * genR E normR ρ ε_in n j θ)| ≤
      (M₁ * (2 * constC5 p M₁ M₂ R ε_out ρ + constC6 p M₁ M₂ R ε_out)) /
        (2 * (R + ε_out) ^ 2 * R) := by
    rw [abs_div, abs_mul, abs_of_pos hden1]
    exact div_le_div₀ (by positivity) (mul_le_mul hM hPsum (abs_nonneg _) hM₁)
      (by positivity) (by gcongr)
  have ht2 : |(2 * genL E normR β ρ ε_in ε_out n j θ + genLBar E normR β ρ ε_in ε_out n j θ) /
      (2 * (genR E normR ρ ε_in n j θ + ε_out))| ≤
      ((1 + β) / (1 - β)) * ((p : ℝ) * M₁ * M₂) / (2 * (R + ε_out) ^ 2) := by
    rw [abs_div, abs_of_pos hden2]
    have hcalc : (((1 + β) / (1 - β)) * constC9 p M₁ M₂ R ε_out) / (2 * (R + ε_out)) =
        ((1 + β) / (1 - β)) * ((p : ℝ) * M₁ * M₂) / (2 * (R + ε_out) ^ 2) := by
      rw [constC9_def]; field_simp [hRε.ne', h1β.ne']
    rw [← hcalc]; exact div_le_div₀ hLLB0 hLLB (by positivity) (by gcongr)
  have hres : (genODEVec E normR β ρ ε_in ε_out h n θ).ofLp j +
      genM E β n j θ / (genR E normR ρ ε_in n j θ + ε_out) = h * ((genM E β n j θ *
        (2 * genP E normR β ρ ε_in ε_out n j θ + genPBar E normR β ρ ε_in ε_out n j θ)) /
          (2 * (genR E normR ρ ε_in n j θ + ε_out) ^ 2 * genR E normR ρ ε_in n j θ) -
        (2 * genL E normR β ρ ε_in ε_out n j θ + genLBar E normR β ρ ε_in ε_out n j θ) /
          (2 * (genR E normR ρ ε_in n j θ + ε_out))) := by simp [genODEVec_ofLp_apply]; ring
  rw [hres, abs_mul, abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ht1 ht2)) hh.le
/-- Uniform $D_1$ bound on coordinates of `genODEVec`. -/
lemma gen_abs_odeVec_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R : ℝ} (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hβ : β ∈ Ico (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε_out : 0 ≤ ε_out) (hh : h ∈ Ioc (0 : ℝ) T)
    (hR : 0 < R) (n : ℕ) (j : Fin p) (θ : ParamSpace p)
    (hr : ∀ l ≤ n, ∀ i : Fin p, R ≤ genR E normR ρ ε_in l i θ) :
    |(genODEVec E normR β ρ ε_in ε_out h n θ).ofLp j| ≤ adamConstD1 p M₁ M₂ R ε_out β ρ T := by
  have hM₁ := hs.m1_pos.le; have hM₂ := hs.m2_pos.le; have hRε : 0 < R + ε_out := by linarith
  have hrε_le : R + ε_out ≤ genR E normR ρ ε_in n j θ + ε_out := by linarith [hr n le_rfl j]
  have hmain : |-genM E β n j θ / (genR E normR ρ ε_in n j θ + ε_out)| ≤ M₁ / (R + ε_out) := by
    rw [abs_div, abs_neg, abs_of_pos (hRε.trans_le hrε_le)]
    exact div_le_div₀ hM₁ (gen_abs_M_le hs hβ n j θ) hRε hrε_le
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2; have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have h1pβ : 0 < 1 + β := by linarith [hβ.1]
  have hρ0 : 0 ≤ ρ := hρ.1.le
  have hcoeff : 0 ≤ (M₁ * (2 * constC5 p M₁ M₂ R ε_out ρ + constC6 p M₁ M₂ R ε_out)) /
      (2 * (R + ε_out) ^ 2 * R) + ((1 + β) / (1 - β)) * ((p : ℝ) * M₁ * M₂) /
      (2 * (R + ε_out) ^ 2) := by rw [constC5_def, constC6_def]; positivity
  have htri : |(genODEVec E normR β ρ ε_in ε_out h n θ).ofLp j| ≤
      |-genM E β n j θ / (genR E normR ρ ε_in n j θ + ε_out)| +
      |(genODEVec E normR β ρ ε_in ε_out h n θ).ofLp j +
        genM E β n j θ / (genR E normR ρ ε_in n j θ + ε_out)| := by
    simpa [neg_div, neg_add_cancel_left] using abs_add_le
      (-genM E β n j θ / (genR E normR ρ ε_in n j θ + ε_out))
      ((genODEVec E normR β ρ ε_in ε_out h n θ).ofLp j +
        genM E β n j θ / (genR E normR ρ ε_in n j θ + ε_out))
  calc |(genODEVec E normR β ρ ε_in ε_out h n θ).ofLp j| ≤ M₁ / (R + ε_out) + h * _ :=
        htri.trans (add_le_add hmain (gen_odeVec_residual_le hs hβ hρ hε_out hh.1 hR n j θ hr))
    _ ≤ adamConstD1 p M₁ M₂ R ε_out β ρ T := by rw [adamConstD1_def]; gcongr; exact hh.2
/-- Uniform $O(h)$ bound on the weighted first-order ODE residual. -/
lemma gen_sol_der_first_order {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {β ρ ε_in ε_out h M₁ M₂ M₃ M₄ R : ℝ} (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hβ : β ∈ Ico (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε_out : 0 ≤ ε_out) (hh : 0 < h)
    (hR : 0 < R) (k n : ℕ) (j : Fin p) (θ : ParamSpace p)
    (hr : ∀ l ≤ n, ∀ i : Fin p, R ≤ genR E normR ρ ε_in l i θ) :
    |∑ i : Fin p, partial2 (E k) i j θ *
      ((genODEVec E normR β ρ ε_in ε_out h n θ).ofLp i +
        genM E β n i θ / (genR E normR ρ ε_in n i θ + ε_out))| ≤
      adamConstC8 p M₁ M₂ R ε_out β ρ * h := by
  have hM₂ := hs.m2_pos.le
  calc |∑ i : Fin p, partial2 (E k) i j θ * _|
      ≤ ∑ i : Fin p, |partial2 (E k) i j θ * _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin p, M₂ * _ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hs.bound_partial2 k i j θ)
          (gen_odeVec_residual_le hs hβ hρ hε_out hh hR n i θ hr) (abs_nonneg _) hM₂
    _ = adamConstC8 p M₁ M₂ R ε_out β ρ * h := by
        rw [adamConstC8_def]; simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-! ### 5. Specialized Uniform Bounds and `StepCalculusSummary` -/

/-- Lemma F.1 (`eq:p-bound`) for RMSProp with $\varepsilon$ outside at a point $\theta$
where $R_i^{(l)}(\theta) \ge R$ for $l \le n$. -/
lemma abs_rmspropOutsideP_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {ρ ε T h M₁ M₂ M₃ M₄ R : ℝ}
    {θ_tilde : ℝ → ParamSpace p} (hAss : RMSPropOutsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (n : ℕ) (j : Fin p) (θ : ParamSpace p)
    (hr : ∀ l ≤ n, ∀ i : Fin p, R ≤ rmspropOutsideR E ρ l i θ) :
    |rmspropOutsideP E ρ ε n j θ| ≤ constC5 p M₁ M₂ R ε ρ :=
  (genP_ro E ρ ε n j θ).symm ▸ gen_abs_P_le hAss.smooth ⟨le_rfl, zero_lt_one⟩ hAss.hρ hAss.hR
    hAss.hε.le n j θ (fun l hl i ↦ by rw [genR_ro]; exact hr l hl i)
/-- Lemma F.1 (`eq:p-bar-bound`) for RMSProp with $\varepsilon$ outside at a point $\theta$
where $R_i^{(l)}(\theta) \ge R$ for $l \le n$. -/
lemma abs_rmspropOutsidePBar_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {ρ ε T h M₁ M₂ M₃ M₄ R : ℝ}
    {θ_tilde : ℝ → ParamSpace p} (hAss : RMSPropOutsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (n : ℕ) (j : Fin p) (θ : ParamSpace p)
    (hr : ∀ l ≤ n, ∀ i : Fin p, R ≤ rmspropOutsideR E ρ l i θ) :
    |rmspropOutsidePBar E ρ ε n j θ| ≤ constC6 p M₁ M₂ R ε :=
  (genPBar_ro E ρ ε n j θ).symm ▸ gen_abs_PBar_le hAss.smooth ⟨le_rfl, zero_lt_one⟩ hAss.hρ hAss.hR
    hAss.hε.le n j θ (fun l hl i ↦ by rw [genR_ro]; exact hr l hl i)
/-- Lemma F.1 (`eq:p-bound`) for RMSProp with $\varepsilon$ inside. -/
lemma abs_rmspropInsideP_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {ρ ε T h M₁ M₂ M₃ M₄ : ℝ}
    (hAss : RMSPropInsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄) (n j θ) :
    |rmspropInsideP E ρ ε n j θ| ≤ constC5 p M₁ M₂ (Real.sqrt ε) 0 ρ :=
  (genP_ri E ρ ε n j θ).symm ▸ gen_abs_P_le hAss.smooth ⟨le_rfl, zero_lt_one⟩ hAss.hρ
    (Real.sqrt_pos.mpr hAss.hε) le_rfl n j θ (fun l _ i ↦ by rw [genR_ri]; exact hAss.r_lower l i θ)
/-- Lemma F.1 (`eq:p-bar-bound`) for RMSProp with $\varepsilon$ inside. -/
lemma abs_rmspropInsidePBar_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {ρ ε T h M₁ M₂ M₃ M₄ : ℝ}
    (hAss : RMSPropInsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄) (n j θ) :
    |rmspropInsidePBar E ρ ε n j θ| ≤ constC6 p M₁ M₂ (Real.sqrt ε) 0 :=
  (genPBar_ri E ρ ε n j θ).symm ▸ gen_abs_PBar_le hAss.smooth ⟨le_rfl, zero_lt_one⟩ hAss.hρ
    (Real.sqrt_pos.mpr hAss.hε) le_rfl n j θ (fun l _ i ↦ by rw [genR_ri]; exact hAss.r_lower l i θ)
/-- Uniform gradient-moment bound $|M_j^{(n)}(\theta)| \le M_1$ for Adam. -/
lemma abs_adamM_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {M₁ M₂ M₃ M₄ β : ℝ}
    (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄) (hβ : β ∈ Ioo (0 : ℝ) 1) (n j θ) :
    |adamM E β n j θ| ≤ M₁ :=
  (genM_adam E β n j θ).symm ▸ gen_abs_M_le hs ⟨hβ.1.le, hβ.2⟩ n j θ
/-- Uniform bound on $|L_j^{(n)}(\theta)|$ for Adam with $\varepsilon$ outside at $\theta$. -/
lemma abs_adamOutsideL_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {β ρ ε T h M₁ M₂ M₃ M₄ R : ℝ}
    {θ_tilde : ℝ → ParamSpace p} (hAss : AdamOutsideAssumptions E β ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (n : ℕ) (j : Fin p) (θ : ParamSpace p)
    (hr : ∀ l ≤ n, ∀ i : Fin p, R ≤ adamOutsideR E ρ l i θ) :
    |adamOutsideL E β ρ ε n j θ| ≤ adamConstL p M₁ M₂ R ε β :=
  (genL_ao E β ρ ε n j θ).symm ▸ gen_abs_L_le hAss.smooth ⟨hAss.hβ.1.le, hAss.hβ.2⟩ hAss.hR
    hAss.hε.le n j θ (fun l hl i ↦ by rw [genR_ao]; exact hr l hl i)
/-- Uniform bound on $|\bar{L}_j^{(n)}(\theta)|$ for Adam with $\varepsilon$ outside at $\theta$. -/
lemma abs_adamOutsideLBar_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {β ρ ε T h M₁ M₂ M₃ M₄ R : ℝ}
    {θ_tilde : ℝ → ParamSpace p} (hAss : AdamOutsideAssumptions E β ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (n : ℕ) (j : Fin p) (θ : ParamSpace p)
    (hr : ∀ l ≤ n, ∀ i : Fin p, R ≤ adamOutsideR E ρ l i θ) :
    |adamOutsideLBar E β ρ ε n j θ| ≤ constC9 p M₁ M₂ R ε :=
  (genLBar_ao E β ρ ε n j θ).symm ▸ gen_abs_LBar_le hAss.smooth ⟨hAss.hβ.1.le, hAss.hβ.2⟩ hAss.hR
    hAss.hε.le n j θ (fun l hl i ↦ by rw [genR_ao]; exact hr l hl i)
/-- Uniform bound on $|P_j^{(n)}(\theta)|$ for Adam with $\varepsilon$ outside at $\theta$. -/
lemma abs_adamOutsideP_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {β ρ ε T h M₁ M₂ M₃ M₄ R : ℝ}
    {θ_tilde : ℝ → ParamSpace p} (hAss : AdamOutsideAssumptions E β ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (n : ℕ) (j : Fin p) (θ : ParamSpace p)
    (hr : ∀ l ≤ n, ∀ i : Fin p, R ≤ adamOutsideR E ρ l i θ) :
    |adamOutsideP E β ρ ε n j θ| ≤ constC5 p M₁ M₂ R ε ρ :=
  (genP_ao E β ρ ε n j θ).symm ▸ gen_abs_P_le hAss.smooth ⟨hAss.hβ.1.le, hAss.hβ.2⟩ hAss.hρ
    hAss.hR hAss.hε.le n j θ (fun l hl i ↦ by rw [genR_ao]; exact hr l hl i)
/-- Uniform bound on $|\bar{P}_j^{(n)}(\theta)|$ for Adam with $\varepsilon$ outside at $\theta$. -/
lemma abs_adamOutsidePBar_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {β ρ ε T h M₁ M₂ M₃ M₄ R : ℝ}
    {θ_tilde : ℝ → ParamSpace p} (hAss : AdamOutsideAssumptions E β ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (n : ℕ) (j : Fin p) (θ : ParamSpace p)
    (hr : ∀ l ≤ n, ∀ i : Fin p, R ≤ adamOutsideR E ρ l i θ) :
    |adamOutsidePBar E β ρ ε n j θ| ≤ constC6 p M₁ M₂ R ε :=
  (genPBar_ao E β ρ ε n j θ).symm ▸ gen_abs_PBar_le hAss.smooth ⟨hAss.hβ.1.le, hAss.hβ.2⟩ hAss.hρ
    hAss.hR hAss.hε.le n j θ (fun l hl i ↦ by rw [genR_ao]; exact hr l hl i)
/-- Uniform bound on $|L_j^{(n)}(\theta)|$ for Adam with $\varepsilon$ inside. -/
lemma abs_adamInsideL_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {β ρ ε T h M₁ M₂ M₃ M₄ : ℝ}
    (hAss : AdamInsideAssumptions E β ρ ε T h M₁ M₂ M₃ M₄) (n j θ) :
    |adamInsideL E β ρ ε n j θ| ≤ adamConstL p M₁ M₂ (Real.sqrt ε) 0 β :=
  (genL_ai E β ρ ε n j θ).symm ▸ gen_abs_L_le hAss.smooth ⟨hAss.hβ.1.le, hAss.hβ.2⟩
    (Real.sqrt_pos.mpr hAss.hε) le_rfl n j θ (fun l _ i ↦ by rw [genR_ai]; exact hAss.r_lower l i θ)
/-- Uniform bound on $|\bar{L}_j^{(n)}(\theta)|$ for Adam with $\varepsilon$ inside. -/
lemma abs_adamInsideLBar_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {β ρ ε T h M₁ M₂ M₃ M₄ : ℝ}
    (hAss : AdamInsideAssumptions E β ρ ε T h M₁ M₂ M₃ M₄) (n j θ) :
    |adamInsideLBar E β ρ ε n j θ| ≤ constC9 p M₁ M₂ (Real.sqrt ε) 0 :=
  (genLBar_ai E β ρ ε n j θ).symm ▸ gen_abs_LBar_le hAss.smooth ⟨hAss.hβ.1.le, hAss.hβ.2⟩
    (Real.sqrt_pos.mpr hAss.hε) le_rfl n j θ (fun l _ i ↦ by rw [genR_ai]; exact hAss.r_lower l i θ)
/-- Uniform bound on $|P_j^{(n)}(\theta)|$ for Adam with $\varepsilon$ inside. -/
lemma abs_adamInsideP_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {β ρ ε T h M₁ M₂ M₃ M₄ : ℝ}
    (hAss : AdamInsideAssumptions E β ρ ε T h M₁ M₂ M₃ M₄) (n j θ) :
    |adamInsideP E β ρ ε n j θ| ≤ constC5 p M₁ M₂ (Real.sqrt ε) 0 ρ :=
  (genP_ai E β ρ ε n j θ).symm ▸ gen_abs_P_le hAss.smooth ⟨hAss.hβ.1.le, hAss.hβ.2⟩ hAss.hρ
    (Real.sqrt_pos.mpr hAss.hε) le_rfl n j θ (fun l _ i ↦ by rw [genR_ai]; exact hAss.r_lower l i θ)
/-- Uniform bound on $|\bar{P}_j^{(n)}(\theta)|$ for Adam with $\varepsilon$ inside. -/
lemma abs_adamInsidePBar_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {β ρ ε T h M₁ M₂ M₃ M₄ : ℝ}
    (hAss : AdamInsideAssumptions E β ρ ε T h M₁ M₂ M₃ M₄) (n j θ) :
    |adamInsidePBar E β ρ ε n j θ| ≤ constC6 p M₁ M₂ (Real.sqrt ε) 0 :=
  (genPBar_ai E β ρ ε n j θ).symm ▸ gen_abs_PBar_le hAss.smooth ⟨hAss.hβ.1.le, hAss.hβ.2⟩ hAss.hρ
    (Real.sqrt_pos.mpr hAss.hε) le_rfl n j θ (fun l _ i ↦ by rw [genR_ai]; exact hAss.r_lower l i θ)
/-- Uniform bound $D_1$ on $|\dot{\tilde{\theta}}_j(t)|$ for RMSProp with $\varepsilon$ outside
at a point $\theta$ where $R_i^{(l)}(\theta) \ge R$ for $l \le n$. -/
lemma abs_rmspropOutsideODEVec_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {ρ ε T h M₁ M₂ M₃ M₄ R : ℝ}
    {θ_tilde : ℝ → ParamSpace p} (hAss : RMSPropOutsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (n : ℕ) (j : Fin p) (θ : ParamSpace p)
    (hr : ∀ l ≤ n, ∀ i : Fin p, R ≤ rmspropOutsideR E ρ l i θ) :
    |(rmspropOutsideODEVec E ρ ε h n θ).ofLp j| ≤ constD1 p M₁ M₂ R ε ρ T := by
  rw [← genODEVec_ro, ← adamConstD1_zero]; exact gen_abs_odeVec_le hAss.smooth
    ⟨le_rfl, zero_lt_one⟩ hAss.hρ hAss.hε.le hAss.hh hAss.hR n j θ
    (fun l hl i ↦ by rw [genR_ro]; exact hr l hl i)
/-- Uniform bound $D_1$ on $|\dot{\tilde{\theta}}_j(t)|$ for RMSProp with $\varepsilon$ inside. -/
lemma abs_rmspropInsideODEVec_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {ρ ε T h M₁ M₂ M₃ M₄ : ℝ}
    (hAss : RMSPropInsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄) (n j θ) :
    |(rmspropInsideODEVec E ρ ε h n θ).ofLp j| ≤ constD1 p M₁ M₂ (Real.sqrt ε) 0 ρ T := by
  rw [← genODEVec_ri, ← adamConstD1_zero]; exact gen_abs_odeVec_le hAss.smooth
    ⟨le_rfl, zero_lt_one⟩ hAss.hρ le_rfl hAss.hh (Real.sqrt_pos.mpr hAss.hε) n j θ
    (fun l _ i ↦ by rw [genR_ri]; exact hAss.r_lower l i θ)
/-- Uniform bound $D_1$ on $|\dot{\tilde{\theta}}_j(t)|$ for Adam with $\varepsilon$ outside
at a point $\theta$ where $R_i^{(l)}(\theta) \ge R$ for $l \le n$. -/
lemma abs_adamOutsideODEVec_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {β ρ ε T h M₁ M₂ M₃ M₄ R : ℝ}
    {θ_tilde : ℝ → ParamSpace p} (hAss : AdamOutsideAssumptions E β ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (n : ℕ) (j : Fin p) (θ : ParamSpace p)
    (hr : ∀ l ≤ n, ∀ i : Fin p, R ≤ adamOutsideR E ρ l i θ) :
    |(adamOutsideODEVec E β ρ ε h n θ).ofLp j| ≤ adamConstD1 p M₁ M₂ R ε β ρ T :=
  (genODEVec_ao E β ρ ε h n θ).symm ▸ gen_abs_odeVec_le hAss.smooth ⟨hAss.hβ.1.le, hAss.hβ.2⟩
    hAss.hρ hAss.hε.le hAss.hh hAss.hR n j θ (fun l hl i ↦ by rw [genR_ao]; exact hr l hl i)
/-- Uniform bound $D_1$ on $|\dot{\tilde{\theta}}_j(t)|$ for Adam with $\varepsilon$ inside. -/
lemma abs_adamInsideODEVec_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {β ρ ε T h M₁ M₂ M₃ M₄ : ℝ}
    (hAss : AdamInsideAssumptions E β ρ ε T h M₁ M₂ M₃ M₄) (n j θ) :
    |(adamInsideODEVec E β ρ ε h n θ).ofLp j| ≤ adamConstD1 p M₁ M₂ (Real.sqrt ε) 0 β ρ T :=
  (genODEVec_ai E β ρ ε h n θ).symm ▸ gen_abs_odeVec_le hAss.smooth ⟨hAss.hβ.1.le, hAss.hβ.2⟩
    hAss.hρ le_rfl hAss.hh (Real.sqrt_pos.mpr hAss.hε) n j θ
    (fun l _ i ↦ by rw [genR_ai]; exact hAss.r_lower l i θ)
/-- Predicate asserting existence of a first derivative on $s$ uniformly bounded by $B_1$. -/
def HasC1On (s : Set ℝ) (f : ℝ → ℝ) (B₁ : ℝ) : Prop :=
  ∃ f' : ℝ → ℝ, (∀ t ∈ s, HasDerivWithinAt f (f' t) s t) ∧ (∀ t ∈ s, |f' t| ≤ B₁)
/-- Definitional characterization of `HasC1On`. -/
lemma hasC1On_iff (s : Set ℝ) (f : ℝ → ℝ) (B₁ : ℝ) : HasC1On s f B₁ ↔
    ∃ f' : ℝ → ℝ, (∀ t ∈ s, HasDerivWithinAt f (f' t) s t) ∧ (∀ t ∈ s, |f' t| ≤ B₁) := by rfl
/-- Predicate asserting existence of first and second derivatives on $s$ with second derivative
uniformly bounded by $B_2$. -/
def HasC2On (s : Set ℝ) (f : ℝ → ℝ) (B₂ : ℝ) : Prop :=
  ∃ f' f'' : ℝ → ℝ, (∀ t ∈ s, HasDerivWithinAt f (f' t) s t) ∧
    (∀ t ∈ s, HasDerivWithinAt f' (f'' t) s t) ∧ (∀ t ∈ s, |f'' t| ≤ B₂)
/-- Definitional characterization of `HasC2On`. -/
lemma hasC2On_iff (s : Set ℝ) (f : ℝ → ℝ) (B₂ : ℝ) : HasC2On s f B₂ ↔
    ∃ f' f'' : ℝ → ℝ, (∀ t ∈ s, HasDerivWithinAt f (f' t) s t) ∧
      (∀ t ∈ s, HasDerivWithinAt f' (f'' t) s t) ∧ (∀ t ∈ s, |f'' t| ≤ B₂) := by rfl

/-- Unified Appendix F calculus summary covering first-, second-, and third-order trajectory
bounds along a piecewise modified ODE solution over steps $0, \dots, N$. -/
structure StepCalculusSummary {p : ℕ} (E : ℕ → ParamSpace p → ℝ)
    (R_fn M_fn P_fn PBar_fn L_fn LBar_fn : ℕ → Fin p → ParamSpace p → ℝ)
    (MDeriv_fn RDeriv_fn MainQuotDeriv_fn : ℕ → Fin p → ParamSpace p → ParamSpace p → ℝ)
    (ODE_fn : ℕ → ParamSpace p → ParamSpace p)
    (M₁ M₂ M₃ M₄ R ε_out β ρ T h D₁ D₂ D₃ : ℝ) (N : ℕ) (θ_tilde : ℝ → ParamSpace p) : Prop where
  /-- Uniform bound $D_1$ on each coordinate of `ODE_fn` along $\tilde{\theta}$. -/
  ode_bound : ∀ (m : ℕ), m ≤ N → ∀ (j : Fin p) (t : ℝ),
    t ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h) → |(ODE_fn m (θ_tilde t)).ofLp j| ≤ D₁
  /-- Order-$h$ residual bound between `ODE_fn` and $-M/(R + \varepsilon_{\mathrm{out}})$
  along $\tilde{\theta}$. -/
  ode_residual : ∀ (m : ℕ), m ≤ N → ∀ (j : Fin p) (t : ℝ),
    t ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h) →
    |(ODE_fn m (θ_tilde t)).ofLp j + M_fn m j (θ_tilde t) / (R_fn m j (θ_tilde t) + ε_out)| ≤ h *
      ((M₁ * (2 * constC5 p M₁ M₂ R ε_out ρ + constC6 p M₁ M₂ R ε_out)) /
          (2 * (R + ε_out) ^ 2 * R) +
        ((1 + β) / (1 - β)) * ((p : ℝ) * M₁ * M₂) / (2 * (R + ε_out) ^ 2))
  /-- Weighted first-order ODE residual bound (`eq:sol-der-first-order`) along $\tilde{\theta}$. -/
  sol_der_first_order : ∀ (k m : ℕ), k ≤ N → m ≤ N → ∀ (j : Fin p) (t : ℝ),
    t ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h) →
    |∑ i : Fin p, partial2 (E k) i j (θ_tilde t) *
      ((ODE_fn m (θ_tilde t)).ofLp i + M_fn m i (θ_tilde t) / (R_fn m i (θ_tilde t) + ε_out))| ≤
      adamConstC8 p M₁ M₂ R ε_out β ρ * h
  /-- Partial-sum bound (`eq:second-first-grad-over-r-partial-sum-bound`) along $\tilde{\theta}$. -/
  partial_sum_bound : ∀ (k n : ℕ), k ≤ N → n ≤ N → ∀ (j : Fin p) (t : ℝ),
    t ∈ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h) →
    |∑ i : Fin p, partial2 (E k) i j (θ_tilde t) * ∑ l ∈ Finset.Ico k n,
      M_fn l i (θ_tilde t) / (R_fn l i (θ_tilde t) + ε_out)| ≤
      ((n - k : ℕ) : ℝ) * constC9 p M₁ M₂ R ε_out
  /-- First derivative and $C_7$ bound for $\nabla_j E_k(\tilde{\theta}(t))$. -/
  partial1_deriv : ∀ (m : ℕ), m ≤ N → ∀ (k : ℕ), k ≤ N → ∀ (j : Fin p),
    ∀ t ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h),
    HasDerivWithinAt (fun τ ↦ partial1 (E k) j (θ_tilde τ))
      (∑ i : Fin p, partial2 (E k) i j (θ_tilde t) * (ODE_fn m (θ_tilde t)).ofLp i)
      (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h)) t ∧
    |∑ i : Fin p, partial2 (E k) i j (θ_tilde t) * (ODE_fn m (θ_tilde t)).ofLp i| ≤ constC7 p M₂ D₁
  /-- First derivative and $C_7$ bound for $M_j^{(n)}(\tilde{\theta}(t))$. -/
  M_deriv : ∀ (m : ℕ), m ≤ N → ∀ (n : ℕ), n ≤ N → ∀ (j : Fin p),
    ∀ t ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h),
    HasDerivWithinAt (fun τ ↦ M_fn n j (θ_tilde τ))
      (MDeriv_fn n j (θ_tilde t) (ODE_fn m (θ_tilde t)))
      (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h)) t ∧
    |MDeriv_fn n j (θ_tilde t) (ODE_fn m (θ_tilde t))| ≤ constC7 p M₂ D₁
  /-- First derivative and $C_{11}$ bound for $R_j^{(n)}(\tilde{\theta}(t))$. -/
  R_deriv : ∀ (m : ℕ), m ≤ N → ∀ (n : ℕ), n ≤ N → ∀ (j : Fin p),
    ∀ t ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h),
    HasDerivWithinAt (fun τ ↦ R_fn n j (θ_tilde τ))
      (RDeriv_fn n j (θ_tilde t) (ODE_fn m (θ_tilde t)))
      (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h)) t ∧
    |RDeriv_fn n j (θ_tilde t) (ODE_fn m (θ_tilde t))| ≤ constC11 p M₁ M₂ R D₁
  /-- First derivative bound for $(R_j^{(n)}(\tilde{\theta}(t)))^{-1}$. -/
  R_inv_deriv : ∀ (m : ℕ), m ≤ N → ∀ (n : ℕ), n ≤ N → ∀ (j : Fin p),
    HasC1On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ (R_fn n j (θ_tilde τ))⁻¹) (constC11 p M₁ M₂ R D₁ / R ^ 2)
  /-- First derivative bound for
  $(R_j^{(n)}(\tilde{\theta}(t)) + \varepsilon_{\mathrm{out}})^{-1}$. -/
  R_eps_inv_deriv : ∀ (m : ℕ), m ≤ N → ∀ (n : ℕ), n ≤ N → ∀ (j : Fin p),
    HasC1On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ (R_fn n j (θ_tilde τ) + ε_out)⁻¹) (constC11 p M₁ M₂ R D₁ / (R + ε_out) ^ 2)
  /-- First derivative bound for
  $(R_j^{(n)}(\tilde{\theta}(t)) + \varepsilon_{\mathrm{out}})^{-2}$. -/
  R_eps_sq_inv_deriv : ∀ (m : ℕ), m ≤ N → ∀ (n : ℕ), n ≤ N → ∀ (j : Fin p),
    HasC1On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ ((R_fn n j (θ_tilde τ) + ε_out) ^ 2)⁻¹)
      (2 * constC11 p M₁ M₂ R D₁ / (R + ε_out) ^ 3)
  /-- First derivative bound $C_{16}$ for $(R + \varepsilon_{\mathrm{out}})^{-2} R^{-1}$. -/
  R_eps_sq_mul_R_inv_deriv : ∀ (m : ℕ), m ≤ N → ∀ (n : ℕ), n ≤ N → ∀ (j : Fin p),
    HasC1On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ ((R_fn n j (θ_tilde τ) + ε_out) ^ 2 * R_fn n j (θ_tilde τ))⁻¹)
      (constC16 p M₁ M₂ R ε_out D₁)
  /-- First derivative bound $C_{13}$ for single-step inner gradient-ratio sums. -/
  inner_deriv : ∀ (m : ℕ), m ≤ N → ∀ (k : ℕ), k ≤ N → ∀ (l : ℕ), l ≤ N → ∀ (j : Fin p),
    HasC1On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ ∑ i : Fin p, partial2 (E k) i j (θ_tilde τ) *
        (M_fn l i (θ_tilde τ) / (R_fn l i (θ_tilde τ) + ε_out))) (constC13 p M₁ M₂ M₃ R ε_out D₁)
  /-- First derivative bound $C_{10} + C_{14}$ for $P_j^{(n)}(\tilde{\theta}(t))$. -/
  P_deriv : ∀ (m : ℕ), m ≤ N → ∀ (n : ℕ), n ≤ N → ∀ (j : Fin p),
    HasC1On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ P_fn n j (θ_tilde τ))
      (constC10 p M₁ M₂ R ε_out ρ D₁ + constC14 p M₁ M₂ M₃ R ε_out ρ D₁)
  /-- First derivative bound $C_{15}$ for $\bar{P}_j^{(n)}(\tilde{\theta}(t))$. -/
  PBar_deriv : ∀ (m : ℕ), m ≤ N → ∀ (n : ℕ), n ≤ N → ∀ (j : Fin p),
    HasC1On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ PBar_fn n j (θ_tilde τ)) (constC15 p M₁ M₂ M₃ R ε_out D₁)
  /-- First derivative bound for $L_j^{(n)}(\tilde{\theta}(t))$. -/
  L_deriv : ∀ (m : ℕ), m ≤ N → ∀ (n : ℕ), n ≤ N → ∀ (j : Fin p),
    HasC1On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ L_fn n j (θ_tilde τ)) (adamConstDerL p M₁ M₂ M₃ R ε_out β D₁)
  /-- First derivative bound $C_{13}$ for $\bar{L}_j^{(n)}(\tilde{\theta}(t))$. -/
  LBar_deriv : ∀ (m : ℕ), m ≤ N → ∀ (n : ℕ), n ≤ N → ∀ (j : Fin p),
    HasC1On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ LBar_fn n j (θ_tilde τ)) (constC13 p M₁ M₂ M₃ R ε_out D₁)
  /-- First derivative bound $C_{17}$ for the first $O(h)$ term in the modified ODE. -/
  huge1_deriv : ∀ (m : ℕ), m ≤ N → ∀ (n : ℕ), n ≤ N → ∀ (j : Fin p),
    HasC1On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ (M_fn n j (θ_tilde τ) * (2 * P_fn n j (θ_tilde τ) + PBar_fn n j (θ_tilde τ))) /
        (2 * (R_fn n j (θ_tilde τ) + ε_out) ^ 2 * R_fn n j (θ_tilde τ)))
      (constC17 p M₁ M₂ M₃ R ε_out ρ D₁)
  /-- First derivative bound $C_{18}$ for the second $O(h)$ term in the modified ODE. -/
  huge2_deriv : ∀ (m : ℕ), m ≤ N → ∀ (n : ℕ), n ≤ N → ∀ (j : Fin p),
    HasC1On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ (2 * L_fn n j (θ_tilde τ) + LBar_fn n j (θ_tilde τ)) /
        (2 * (R_fn n j (θ_tilde τ) + ε_out))) (adamConstC18 p M₁ M₂ M₃ R ε_out β D₁)
  /-- Second derivative bound $C_{19}$ for $\nabla_j E_k(\tilde{\theta}(t))$. -/
  partial1_d2 : ∀ (m : ℕ), m ≤ N → ∀ (k : ℕ), k ≤ N → ∀ (j : Fin p),
    HasC1On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ ∑ i : Fin p, partial2 (E k) i j (θ_tilde τ) * (ODE_fn m (θ_tilde τ)).ofLp i)
      (constC19 p M₂ M₃ D₁ D₂)
  /-- Second derivative bound $C_{19}$ for $M_j^{(n)}(\tilde{\theta}(t))$. -/
  M_d2 : ∀ (m : ℕ), m ≤ N → ∀ (n : ℕ), n ≤ N → ∀ (j : Fin p),
    HasC1On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ MDeriv_fn n j (θ_tilde τ) (ODE_fn m (θ_tilde τ))) (constC19 p M₂ M₃ D₁ D₂)
  /-- Second derivative bound $C_{20}$ for $R_j^{(n)}(\tilde{\theta}(t))$. -/
  R_d2 : ∀ (m : ℕ), m ≤ N → ∀ (n : ℕ), n ≤ N → ∀ (j : Fin p),
    HasC1On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ RDeriv_fn n j (θ_tilde τ) (ODE_fn m (θ_tilde τ))) (constC20 p M₁ M₂ M₃ R D₁ D₂)
  /-- Second derivative bound $C_{21}$ for $(R + \varepsilon_{\mathrm{out}})^{-2}$. -/
  R_eps_sq_inv_d2 : ∀ (m : ℕ), m ≤ N → ∀ (n : ℕ), n ≤ N → ∀ (j : Fin p),
    HasC2On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ ((R_fn n j (θ_tilde τ) + ε_out) ^ 2)⁻¹) (constC21 p M₁ M₂ M₃ R ε_out D₁ D₂)
  /-- Second derivative bound $C_{22}$ for $R^{-1}$. -/
  R_inv_d2 : ∀ (m : ℕ), m ≤ N → ∀ (n : ℕ), n ≤ N → ∀ (j : Fin p),
    HasC2On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ (R_fn n j (θ_tilde τ))⁻¹) (constC22 p M₁ M₂ M₃ R D₁ D₂)
  /-- Second derivative bound $C_{23}$ for $(R + \varepsilon_{\mathrm{out}})^{-2} R^{-1}$. -/
  R_eps_sq_mul_R_inv_d2 : ∀ (m : ℕ), m ≤ N → ∀ (n : ℕ), n ≤ N → ∀ (j : Fin p),
    HasC2On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ ((R_fn n j (θ_tilde τ) + ε_out) ^ 2 * R_fn n j (θ_tilde τ))⁻¹)
      (constC23 p M₁ M₂ M₃ R ε_out D₁ D₂)
  /-- Second derivative bound $(n-k) C_{24}$ for the inner partial sum. -/
  partial_sum_d2 : ∀ (m : ℕ), m ≤ N → ∀ (k : ℕ), k ≤ N → ∀ (n : ℕ), n ≤ N → ∀ (j : Fin p),
    HasC2On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ ∑ i : Fin p, partial2 (E k) i j (θ_tilde τ) *
        ∑ l ∈ Finset.Ico k n, M_fn l i (θ_tilde τ) / (R_fn l i (θ_tilde τ) + ε_out))
      (((n - k : ℕ) : ℝ) * constC24 p M₁ M₂ M₃ M₄ R ε_out D₁ D₂)
  /-- Second ($D_2$) and third ($D_3$) derivatives of the ODE velocity along $\tilde{\theta}$,
  plus the $O(h)$ second-derivative closeness estimate. -/
  ode_d2_d3 : ∀ (m : ℕ), m ≤ N → ∀ (j : Fin p), ∃ g'' g''' : ℝ → ℝ,
    (∀ t ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h), HasDerivWithinAt
      (fun τ ↦ (ODE_fn m (θ_tilde τ)).ofLp j) (g'' t)
      (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h)) t) ∧
    (∀ t ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h),
      HasDerivWithinAt g'' (g''' t) (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h)) t) ∧
    (∀ t ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h), |g'' t| ≤ D₂) ∧
    (∀ t ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h), |g''' t| ≤ D₃) ∧
    (∀ t ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h),
      |g'' t + MainQuotDeriv_fn m j (θ_tilde t) (ODE_fn m (θ_tilde t))| ≤
        h * (constC17 p M₁ M₂ M₃ R ε_out ρ D₁ + adamConstC18 p M₁ M₂ M₃ R ε_out β D₁))

end Papers.arxiv_2309_00079
