module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Xuemei Liu, "An Inexact
   Deflected Subgradient Algorithm in Infinite Dimensional spaces", arXiv:2302.02072,
   https://arxiv.org/abs/2302.02072v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02072.PrimalConvergence

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Algorithm DSG-2: Step-Size Rule, Convergence Dichotomy, and Hilbert Witnesses

This module formalizes Section 4.3 ("Algorithm DSG-2") of Regina S. Burachik and Xuemei Liu,
*"An Inexact Deflected Subgradient Algorithm in Infinite Dimensional spaces"*
(`arXiv:2302.02072v1`), under standard Lean axioms, together with concrete non-degenerate
infinite-dimensional witnesses on $\ell^2(\mathbb{N})$ realizing both branches of the Theorem 4.5
dichotomy.

## Main declarations

* Algorithm DSG-2 parameters, step-size interval, and execution traces:
  `IsDSG2Params`, `IsDSG2StepSize`, `isDSG2StepSize_iff_mul_toReal`, `isDSG2StepSize_iff_div`,
  `exists_isDSG2StepSize`, `IsDSG2Run`, `IsDSG2StopAt`, `IsDSG2Trace`, `IsDSG2Trace.isDSGTrace`,
  `IsDSG2Run.stepSize_div_bounds`, `IsDSG2StopAt.stepSize_div_bounds`.
* Convergence dichotomy and dual-boundedness stopping criterion (Theorem 4.5, Corollary 4.3):
  `dsg2_unbounded_and_primalConvergence_of_isDSG2Run`, `dsg2_stops_iff_isBounded_dualSeq`,
  `dsg2_convergence_dichotomy`, `dsg2_convergence_dichotomy_of_coercive`,
  `dsg2_convergence_dichotomy_of_condCoercive`.
* Infinite-dimensional Hilbert witnesses on $\ell^2(\mathbb{N})$ for both branches of Theorem 4.5:
  `exists_dsg2_stopping_witness_lp2`, `exists_dsg2_unbounded_witness_lp2`.

## Source correspondence

* `main.tex`, `\label{sk_DSG2}` (Section 4.3, eq. (19)):
  `IsDSG2Params`, `IsDSG2StepSize`, `isDSG2StepSize_iff_div`, `IsDSG2Run`, `IsDSG2StopAt`,
  `IsDSG2Trace`.
* `main.tex`, `\label{primalCvg}` (Theorem 4.5) and
  `\label{boundedDualIFF-2}` (Corollary 4.3): `dsg2_convergence_dichotomy`,
  `dsg2_convergence_dichotomy_of_coercive`, `dsg2_convergence_dichotomy_of_condCoercive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_02072

open Bornology Filter Function Metric Set Topology
open scoped BigOperators ENNReal InnerProductSpace

private lemma ereal_ne_bot_of_nonneg {x : EReal} (hx : 0 ≤ x) : x ≠ ⊥ :=
  (lt_of_lt_of_le (EReal.bot_lt_coe 0) (by simpa only [EReal.coe_zero] using hx)).ne'

/-! ### 1. Algorithm DSG-2 parameters, step-size interval, and execution traces -/

section DSG2Definitions

/-- Exogenous parameter conditions for Algorithm DSG-2: $\beta > 0$ and $\{\theta_k\} \subset
\mathbb{R}_+$ with $0 \le \theta_k \le \beta$ for all $k \in \mathbb{N}$ and $\sum_k \theta_k =
+\infty$ (`¬ Summable θ`). -/
def IsDSG2Params (β : ℝ) (θ : ℕ → ℝ) : Prop :=
  0 < β ∧ (∀ k, 0 ≤ θ k ∧ θ k ≤ β) ∧ ¬ Summable θ

/-- Definitional unfolding of `IsDSG2Params`. -/
theorem isDSG2Params_def (β : ℝ) (θ : ℕ → ℝ) :
    IsDSG2Params β θ ↔ 0 < β ∧ (∀ k, 0 ≤ θ k ∧ θ k ≤ β) ∧ ¬ Summable θ := Iff.rfl

@[simp, grind =] theorem isDSG2Params_iff {β : ℝ} {θ : ℕ → ℝ} :
    IsDSG2Params β θ ↔ 0 < β ∧ (∀ k, 0 ≤ θ k ∧ θ k ≤ β) ∧ ¬ Summable θ := Iff.rfl

/-- Admissible Step-2 step-size selection for Algorithm DSG-2 in division-free
`EReal` product form: $s_k > 0$, $\sigma(z) < +\infty$, $\theta_k \le s_k \sigma(z) \le \beta$. -/
def IsDSG2StepSize {H : Type*} (θk β : ℝ) (σ : H → EReal) (z : H) (sk : ℝ) : Prop :=
  0 < sk ∧ σ z ≠ ⊤ ∧ (θk : EReal) ≤ (sk : EReal) * σ z ∧ (sk : EReal) * σ z ≤ (β : EReal)

/-- Definitional unfolding of `IsDSG2StepSize`. -/
theorem isDSG2StepSize_def {H : Type*} (θk β : ℝ) (σ : H → EReal) (z : H) (sk : ℝ) :
    IsDSG2StepSize θk β σ z sk ↔ 0 < sk ∧ σ z ≠ ⊤ ∧ (θk : EReal) ≤ (sk : EReal) * σ z ∧
      (sk : EReal) * σ z ≤ (β : EReal) := Iff.rfl

@[simp, grind =] theorem isDSG2StepSize_iff {H : Type*} {θk β : ℝ} {σ : H → EReal} {z : H}
    {sk : ℝ} : IsDSG2StepSize θk β σ z sk ↔ 0 < sk ∧ σ z ≠ ⊤ ∧ (θk : EReal) ≤ (sk : EReal) * σ z ∧
      (sk : EReal) * σ z ≤ (β : EReal) := Iff.rfl

/-- Real-product characterization of `IsDSG2StepSize` whenever $0 \le \sigma(z)$. -/
theorem isDSG2StepSize_iff_mul_toReal {H : Type*} {θk β : ℝ} {σ : H → EReal} {z : H}
    (hσ_nn : 0 ≤ σ z) {sk : ℝ} : IsDSG2StepSize θk β σ z sk ↔
      0 < sk ∧ σ z ≠ ⊤ ∧ θk ≤ sk * (σ z).toReal ∧ sk * (σ z).toReal ≤ β := by
  have hbot : σ z ≠ ⊥ := ereal_ne_bot_of_nonneg hσ_nn
  refine ⟨fun ⟨hs, htop, h1, h2⟩ ↦ ⟨hs, htop,
    EReal.coe_le_coe_iff.mp (by rwa [EReal.coe_mul, EReal.coe_toReal htop hbot]),
    EReal.coe_le_coe_iff.mp (by rwa [EReal.coe_mul, EReal.coe_toReal htop hbot])⟩,
    fun ⟨hs, htop, h1, h2⟩ ↦ ⟨hs, htop, ?_, ?_⟩⟩ <;>
    (rw [← EReal.coe_toReal htop hbot, ← EReal.coe_mul]; apply EReal.coe_le_coe_iff.mpr; assumption)

/-- Exact quotient characterization of `IsDSG2StepSize` (`\label{sk_DSG2}`,
$s_k \in [\theta_k / \sigma(z), \beta / \sigma(z)]$) whenever $0 < \sigma(z) < +\infty$. -/
theorem isDSG2StepSize_iff_div {H : Type*} {θk β : ℝ} {σ : H → EReal} {z : H}
    (hσ_pos : 0 < σ z) (hσ_top : σ z ≠ ⊤) {sk : ℝ} :
    IsDSG2StepSize θk β σ z sk ↔ 0 < sk ∧ θk / (σ z).toReal ≤ sk ∧ sk ≤ β / (σ z).toReal := by
  have hsz_pos : 0 < (σ z).toReal := EReal.coe_pos.mp
    (by rwa [EReal.coe_toReal hσ_top (ereal_ne_bot_of_nonneg hσ_pos.le)])
  rw [isDSG2StepSize_iff_mul_toReal hσ_pos.le, div_le_iff₀ hsz_pos, le_div_iff₀ hsz_pos]
  exact ⟨fun ⟨hs, _, h1, h2⟩ ↦ ⟨hs, h1, h2⟩, fun ⟨hs, h1, h2⟩ ↦ ⟨hs, hσ_top, h1, h2⟩⟩

/-- Existence of an admissible DSG-2 step-size whenever $0 \le \theta_k \le \beta$, $\beta > 0$,
and $0 < \sigma(z) < +\infty$ (witnessed by $s_k = (\theta_k + \beta) / (2 \sigma(z)) > 0$). -/
theorem exists_isDSG2StepSize {H : Type*} {θk β : ℝ} (hθ0 : 0 ≤ θk) (hθβ : θk ≤ β)
    (hβ : 0 < β) {σ : H → EReal} {z : H} (hσ_pos : 0 < σ z) (hσ_top : σ z ≠ ⊤) :
    ∃ sk : ℝ, IsDSG2StepSize θk β σ z sk := by
  have hsz_pos : 0 < (σ z).toReal := EReal.coe_pos.mp
    (by rwa [EReal.coe_toReal hσ_top (ereal_ne_bot_of_nonneg hσ_pos.le)])
  exact ⟨((θk + β) / 2) / (σ z).toReal, (isDSG2StepSize_iff_div hσ_pos hσ_top).mpr
    ⟨div_pos (half_pos (add_pos_of_nonneg_of_pos hθ0 hβ)) hsz_pos,
      div_le_div_of_nonneg_right (by linarith [hθβ]) hsz_pos.le,
      div_le_div_of_nonneg_right (by linarith [hθβ]) hsz_pos.le⟩⟩

variable {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An infinite (non-stopping) execution of Algorithm DSG-2 with parameters $(\beta, \theta)$ and
step-size selection `IsDSG2StepSize` at every iteration $k \in \mathbb{N}$. -/
def IsDSG2Run (f : X × H → EReal) (A : H → H) (σ : H → EReal) (αmax β : ℝ)
    (x : ℕ → X) (z y : ℕ → H) (c r αseq θ s : ℕ → ℝ) : Prop :=
  IsDSG2Params β θ ∧ IsDSGRun f A σ αmax x z y c r αseq s ∧
    ∀ k, IsDSG2StepSize (θ k) β σ (z k) (s k)

/-- Definitional unfolding of `IsDSG2Run`. -/
theorem isDSG2Run_def (f : X × H → EReal) (A : H → H) (σ : H → EReal) (αmax β : ℝ)
    (x : ℕ → X) (z y : ℕ → H) (c r αseq θ s : ℕ → ℝ) :
    IsDSG2Run f A σ αmax β x z y c r αseq θ s ↔ IsDSG2Params β θ ∧
      IsDSGRun f A σ αmax x z y c r αseq s ∧ ∀ k, IsDSG2StepSize (θ k) β σ (z k) (s k) := Iff.rfl

@[simp, grind =] theorem isDSG2Run_iff {f : X × H → EReal} {A : H → H} {σ : H → EReal} {αmax β : ℝ}
    {x : ℕ → X} {z y : ℕ → H} {c r αseq θ s : ℕ → ℝ} :
    IsDSG2Run f A σ αmax β x z y c r αseq θ s ↔ IsDSG2Params β θ ∧
      IsDSGRun f A σ αmax x z y c r αseq s ∧ ∀ k, IsDSG2StepSize (θ k) β σ (z k) (s k) := Iff.rfl

/-- A finite execution of Algorithm DSG-2 stopping at Step 1(b) at outer iteration
$\bar k \in \mathbb{N}$ with tolerance $\varepsilon > 0$ and `IsDSG2StepSize` for $k < \bar k$. -/
def IsDSG2StopAt (f : X × H → EReal) (A : H → H) (σ : H → EReal) (ε αmax β : ℝ) (kbar : ℕ)
    (x : ℕ → X) (z y : ℕ → H) (c r αseq θ s : ℕ → ℝ) : Prop :=
  IsDSG2Params β θ ∧ IsDSGStopAt f A σ ε αmax kbar x z y c r αseq s ∧
    ∀ k < kbar, IsDSG2StepSize (θ k) β σ (z k) (s k)

/-- Definitional unfolding of `IsDSG2StopAt`. -/
theorem isDSG2StopAt_def (f : X × H → EReal) (A : H → H) (σ : H → EReal) (ε αmax β : ℝ)
    (kbar : ℕ) (x : ℕ → X) (z y : ℕ → H) (c r αseq θ s : ℕ → ℝ) :
    IsDSG2StopAt f A σ ε αmax β kbar x z y c r αseq θ s ↔ IsDSG2Params β θ ∧
      IsDSGStopAt f A σ ε αmax kbar x z y c r αseq s ∧
        ∀ k < kbar, IsDSG2StepSize (θ k) β σ (z k) (s k) := Iff.rfl

@[simp, grind =] theorem isDSG2StopAt_iff {f : X × H → EReal} {A : H → H} {σ : H → EReal}
    {ε αmax β : ℝ} {kbar : ℕ} {x : ℕ → X} {z y : ℕ → H} {c r αseq θ s : ℕ → ℝ} :
    IsDSG2StopAt f A σ ε αmax β kbar x z y c r αseq θ s ↔ IsDSG2Params β θ ∧
      IsDSGStopAt f A σ ε αmax kbar x z y c r αseq s ∧
        ∀ k < kbar, IsDSG2StepSize (θ k) β σ (z k) (s k) := Iff.rfl

/-- General (either infinite or finitely stopping) execution trace of Algorithm DSG-2. -/
def IsDSG2Trace (f : X × H → EReal) (A : H → H) (σ : H → EReal) (ε αmax β : ℝ)
    (x : ℕ → X) (z y : ℕ → H) (c r αseq θ s : ℕ → ℝ) : Prop :=
  (0 < ε ∧ IsDSG2Run f A σ αmax β x z y c r αseq θ s) ∨
    ∃ kbar : ℕ, IsDSG2StopAt f A σ ε αmax β kbar x z y c r αseq θ s

/-- Definitional unfolding of `IsDSG2Trace`. -/
theorem isDSG2Trace_def (f : X × H → EReal) (A : H → H) (σ : H → EReal) (ε αmax β : ℝ)
    (x : ℕ → X) (z y : ℕ → H) (c r αseq θ s : ℕ → ℝ) :
    IsDSG2Trace f A σ ε αmax β x z y c r αseq θ s ↔
      (0 < ε ∧ IsDSG2Run f A σ αmax β x z y c r αseq θ s) ∨
        ∃ kbar : ℕ, IsDSG2StopAt f A σ ε αmax β kbar x z y c r αseq θ s := Iff.rfl

@[simp, grind =] theorem isDSG2Trace_iff {f : X × H → EReal} {A : H → H} {σ : H → EReal}
    {ε αmax β : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq θ s : ℕ → ℝ} :
    IsDSG2Trace f A σ ε αmax β x z y c r αseq θ s ↔
      (0 < ε ∧ IsDSG2Run f A σ αmax β x z y c r αseq θ s) ∨
        ∃ kbar : ℕ, IsDSG2StopAt f A σ ε αmax β kbar x z y c r αseq θ s := Iff.rfl

/-- Every execution trace of Algorithm DSG-2 is a valid execution trace of Algorithm 4.1 (DSG). -/
theorem IsDSG2Trace.isDSGTrace {f : X × H → EReal} {A : H → H} {σ : H → EReal} {ε αmax β : ℝ}
    {x : ℕ → X} {z y : ℕ → H} {c r αseq θ s : ℕ → ℝ}
    (htrace : IsDSG2Trace f A σ ε αmax β x z y c r αseq θ s) :
    IsDSGTrace f A σ ε αmax x z y c r αseq s := by
  rcases isDSG2Trace_iff.mp htrace with ⟨hε, hrun2⟩ | ⟨kbar, hstop2⟩
  · exact isDSGTrace_iff.mpr (Or.inl ⟨hε, (isDSG2Run_iff.mp hrun2).2.1⟩)
  · exact isDSGTrace_iff.mpr (Or.inr ⟨kbar, (isDSG2StopAt_iff.mp hstop2).2.1⟩)

/-- Along an infinite `IsDSG2Run` under `IsZeroUniqueMinimizer σ`, every iterate satisfies
$0 < \sigma(z_k) < +\infty$ and $\theta_k / \sigma(z_k) \le s_k \le \beta / \sigma(z_k)$. -/
theorem IsDSG2Run.stepSize_div_bounds {f : X × H → EReal} {A : H → H} {σ : H → EReal}
    (hσ : IsZeroUniqueMinimizer σ) {αmax β : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq θ s : ℕ → ℝ}
    (hrun2 : IsDSG2Run f A σ αmax β x z y c r αseq θ s) (k : ℕ) :
    0 < σ (z k) ∧ σ (z k) ≠ ⊤ ∧ θ k / (σ (z k)).toReal ≤ s k ∧ s k ≤ β / (σ (z k)).toReal := by
  rcases isDSG2Run_iff.mp hrun2 with ⟨_, hrun, hstep2⟩
  have hpos : 0 < σ (z k) :=
    (isZeroUniqueMinimizer_iff.mp hσ).2 (z k) ((isDSGRun_iff.mp hrun).2.2.2.2.2.2.2.1 k)
  have htop : σ (z k) ≠ ⊤ := (isDSG2StepSize_iff.mp (hstep2 k)).2.1
  rcases (isDSG2StepSize_iff_div hpos htop).mp (hstep2 k) with ⟨_, h1, h2⟩
  exact ⟨hpos, htop, h1, h2⟩

/-- Along a stopping `IsDSG2StopAt` run under `IsZeroUniqueMinimizer σ`, every active Step-2
iteration $k < \bar k$ satisfies $0 < \sigma(z_k) < +\infty$ and
$\theta_k / \sigma(z_k) \le s_k \le \beta / \sigma(z_k)$. -/
theorem IsDSG2StopAt.stepSize_div_bounds {f : X × H → EReal} {A : H → H} {σ : H → EReal}
    (hσ : IsZeroUniqueMinimizer σ) {ε αmax β : ℝ} {kbar : ℕ}
    {x : ℕ → X} {z y : ℕ → H} {c r αseq θ s : ℕ → ℝ}
    (hstop2 : IsDSG2StopAt f A σ ε αmax β kbar x z y c r αseq θ s) {k : ℕ} (hk : k < kbar) :
    0 < σ (z k) ∧ σ (z k) ≠ ⊤ ∧ θ k / (σ (z k)).toReal ≤ s k ∧ s k ≤ β / (σ (z k)).toReal := by
  rcases isDSG2StopAt_iff.mp hstop2 with ⟨_, hstop, hstep2⟩
  have hpos : 0 < σ (z k) := (isZeroUniqueMinimizer_iff.mp hσ).2 (z k)
    ((isDSGStopAt_iff.mp hstop).2.2.2.2.2.2.2.2.1 k hk).1
  have htop : σ (z k) ≠ ⊤ := (isDSG2StepSize_iff.mp (hstep2 k hk)).2.1
  rcases (isDSG2StepSize_iff_div hpos htop).mp (hstep2 k hk) with ⟨_, h1, h2⟩
  exact ⟨hpos, htop, h1, h2⟩

end DSG2Definitions

/-! ### 2. Theorem 4.5 and Corollary 4.3: convergence dichotomy of Algorithm DSG-2 -/

section DSG2ConvergenceDichotomy

private lemma not_summable_and_not_isBounded_of_isDSG2Run {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f : X × H → EReal}
    {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ) (hσ_nn : ∀ w, 0 ≤ σ w) {αmax β : ℝ}
    {x : ℕ → X} {z y : ℕ → H} {c r αseq θ s : ℕ → ℝ}
    (hrun2 : IsDSG2Run f A σ αmax β x z y c r αseq θ s) :
    ¬ Summable (fun k ↦ s k * (σ (z k)).toReal) ∧ ¬ IsBounded (range fun k ↦ (y k, c k)) := by
  rcases isDSG2Run_iff.mp hrun2 with ⟨hparams, hrun, hstep2⟩
  rcases isDSG2Params_iff.mp hparams with ⟨_, hθ_bnd, hθ_nsum⟩
  have hθ_le : ∀ k, θ k ≤ s k * (σ (z k)).toReal := fun k ↦
    ((isDSG2StepSize_iff_mul_toReal (hσ_nn (z k))).mp (hstep2 k)).2.2.1
  have hnot_sum : ¬ Summable (fun k ↦ s k * (σ (z k)).toReal) :=
    fun hsum ↦ hθ_nsum (Summable.of_nonneg_of_le (fun k ↦ (hθ_bnd k).1) hθ_le hsum)
  exact ⟨hnot_sum, mt (isBounded_dualSeq_iff_summable hA0 hσ_nn hrun).mp hnot_sum⟩

/-- **Stopping vs. dual boundedness for Algorithm DSG-2.** In a real Hilbert space $H$, under
`IsNormBoundedBy A σ` and $\sigma \ge 0$, an execution trace of Algorithm DSG-2 stops at some
finite iteration $\bar k \in \mathbb{N}$ if and only if $\{(y_k, c_k)\}$ is norm-bounded. -/
theorem dsg2_stops_iff_isBounded_dualSeq {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : X × H → EReal} {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hσ_nn : ∀ w, 0 ≤ σ w) {ε αmax β : ℝ} {x : ℕ → X} {z y : ℕ → H}
    {c r αseq θ s : ℕ → ℝ} (htrace : IsDSG2Trace f A σ ε αmax β x z y c r αseq θ s) :
    (∃ kbar : ℕ, IsDSG2StopAt f A σ ε αmax β kbar x z y c r αseq θ s) ↔
      IsBounded (range fun k ↦ (y k, c k)) := by
  refine ⟨fun ⟨kbar, hstop2⟩ ↦ ?_, fun hbdd ↦ ?_⟩
  · have htail := (isDSGStopAt_iff.mp (isDSG2StopAt_iff.mp hstop2).2.1).2.2.2.2.2.2.2.2.2.2.2
    refine (((Finset.range (kbar + 1)).finite_toSet).image
      fun k ↦ (y k, c k)).isBounded.subset fun _ ⟨k, hk_eq⟩ ↦ ?_
    rw [← hk_eq]; by_cases hk : k ≤ kbar
    · exact mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    · rcases htail k (le_of_not_ge hk) with ⟨_, _, hyk, hck⟩
      exact ⟨kbar, Finset.mem_range.mpr (Nat.lt_succ_self kbar), Prod.ext hyk.symm hck.symm⟩
  · rcases isDSG2Trace_iff.mp htrace with ⟨_, hrun2⟩ | hex_stop
    · exact False.elim ((not_summable_and_not_isBounded_of_isDSG2Run hA0 hσ_nn hrun2).2 hbdd)
    · exact hex_stop

/-- **Infinite-run branch of Theorem 4.5.** Along any infinite `IsDSG2Run`
with $\alpha_k \ge \bar\alpha > 0$ under `(H0)`, `(H2)`, `(A_0)`, `(A_1)`, `IsWeakLsc σ`,
`IsZeroUniqueMinimizer σ`, and `\eqref{prop}` (`HasBoundedVanishingSeq σ`), the series
$\sum_k s_k \sigma(z_k)$ diverges, the dual sequence $\{(y_k, c_k)\}$ is unbounded,
$\sigma(z_k) \to 0$, $z_k \rightharpoonup 0$ weakly in $H$, $q(y_k, c_k) \to M_P = M_D$, $\{x_k\}$
is norm-bounded with at least one weak accumulation point, and every weak accumulation point
belongs to $S(P)$. -/
theorem dsg2_unbounded_and_primalConvergence_of_isDSG2Run {X H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH2 : IsProperWeakLevelCompact f) {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hA1 : IsInnerWeakUsc A) (hσ_lsc : IsWeakLsc σ)
    (hσ_zero : IsZeroUniqueMinimizer σ) (hprop : HasBoundedVanishingSeq σ) {αmax β αbar : ℝ}
    (hαbar : 0 < αbar) {x : ℕ → X} {z y : ℕ → H} {c r αseq θ s : ℕ → ℝ}
    (hrun2 : IsDSG2Run f A σ αmax β x z y c r αseq θ s) (hα_ge : ∀ k, αbar ≤ αseq k) :
    ¬ Summable (fun k ↦ s k * (σ (z k)).toReal) ∧ ¬ IsBounded (range fun k ↦ (y k, c k)) ∧
      Tendsto (fun k ↦ σ (z k)) atTop (𝓝 (0 : EReal)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H 0)) ∧
      Tendsto (fun k ↦ dualFun f A σ (y k) (c k)) atTop (𝓝 (dualValue (dualFun f A σ))) ∧
      Tendsto (fun k ↦ dualFun f A σ (y k) (c k)) atTop (𝓝 (primalValue φ)) ∧
      primalValue φ = dualValue (dualFun f A σ) ∧ IsBounded (range x) ∧
      (∃ xbar : X, IsWeakAccumulationPt x xbar) ∧
      (∀ xbar : X, IsWeakAccumulationPt x xbar → xbar ∈ primalSolSet φ) ∧
      (∀ xbar : X, MapClusterPt (toWeakSpace ℝ X xbar) atTop (fun k ↦ toWeakSpace ℝ X (x k)) →
        xbar ∈ primalSolSet φ) := by
  have hrun : IsDSGRun f A σ αmax x z y c r αseq s := (isDSG2Run_iff.mp hrun2).2.1
  rcases not_summable_and_not_isBounded_of_isDSG2Run hA0 hσ_zero.nonneg hrun2 with
    ⟨hnot_sum, hunbdd⟩
  have hσ_lim : Tendsto (fun k ↦ σ (z k)) atTop (𝓝 (0 : EReal)) :=
    tendsto_sigma_zero_of_not_summable hparam (isProperWeakLsc_iff.mp hH0).1
      (isProperWeakLevelCompact_iff.mp hH2).1.ne_bot hA0 hσ_zero hαbar hrun hα_ge hnot_sum
  have hz_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H 0)) :=
    tendsto_weak_zero_of_hasBoundedVanishingSeq hσ_lsc hσ_zero hprop hσ_lim
  rcases primalConvergence_of_tendsto_weak_zero hparam hH0 hH2 hA0 hA1 hσ_zero hrun hz_weak with
    ⟨hq_md, hq_mp, hstrong, hx_bdd, hex_acc, hacc_sol, hcl_sol⟩
  exact ⟨hnot_sum, hunbdd, hσ_lim, hz_weak, hq_md, hq_mp, hstrong, hx_bdd, hex_acc, hacc_sol,
    hcl_sol⟩

/-- **Theorem 4.5: exclusive convergence dichotomy of Algorithm DSG-2.**
Along any execution trace of Algorithm DSG-2 with $\alpha_k \ge \bar\alpha > 0$ under `(H0)`,
`(H2)`, `(A_0)`, `(A_1)`, `IsWeakLsc σ`, `IsZeroUniqueMinimizer σ`, and `\eqref{prop}`
(`HasBoundedVanishingSeq σ`), *exactly one* (`Xor`) of the following two cases occurs:
* **(a)** DSG-2 stops at some finite iteration $\bar k \in \mathbb{N}$, $x_{\bar k}$ and
  $(y_{\bar k}, c_{\bar k})$ are $\varepsilon$-optimal primal and dual solutions respectively, and
  $\{(y_k, c_k)\}$ is bounded;
* **(b)** $\{(y_k, c_k)\}$ is unbounded, $z_k \rightharpoonup 0$ weakly in $H$,
  $q(y_k, c_k) \to M_P$ (with $M_P = M_D$), $\{x_k\}$ is bounded with at least one weak
  accumulation point, and every weak accumulation point of $\{x_k\}$ is a primal solution. -/
theorem dsg2_convergence_dichotomy {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH2 : IsProperWeakLevelCompact f) {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hA1 : IsInnerWeakUsc A) (hσ_lsc : IsWeakLsc σ)
    (hσ_zero : IsZeroUniqueMinimizer σ) (hprop : HasBoundedVanishingSeq σ) {ε αmax β αbar : ℝ}
    (hαbar : 0 < αbar) {x : ℕ → X} {z y : ℕ → H} {c r αseq θ s : ℕ → ℝ}
    (htrace : IsDSG2Trace f A σ ε αmax β x z y c r αseq θ s) (hα_ge : ∀ k, αbar ≤ αseq k) :
    Xor ((∃ kbar : ℕ, IsDSG2StopAt f A σ ε αmax β kbar x z y c r αseq θ s ∧
        IsEpsOptimalPrimal φ ε (x kbar) ∧ IsEpsOptimalDual (dualFun f A σ) ε (y kbar) (c kbar)) ∧
        IsBounded (range fun k ↦ (y k, c k)))
      (¬ IsBounded (range fun k ↦ (y k, c k)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H 0)) ∧
        Tendsto (fun k ↦ dualFun f A σ (y k) (c k)) atTop (𝓝 (primalValue φ)) ∧
        primalValue φ = dualValue (dualFun f A σ) ∧ IsBounded (range x) ∧
        (∃ xbar : X, IsWeakAccumulationPt x xbar) ∧
        (∀ xbar : X, IsWeakAccumulationPt x xbar → xbar ∈ primalSolSet φ) ∧
        (∀ xbar : X, MapClusterPt (toWeakSpace ℝ X xbar) atTop (fun k ↦ toWeakSpace ℝ X (x k)) →
          xbar ∈ primalSolSet φ)) := by
  have hσ0 : σ 0 = 0 := (isZeroUniqueMinimizer_iff.mp hσ_zero).1
  rcases isDSG2Trace_iff.mp htrace with ⟨_, hrun2⟩ | ⟨kbar, hstop2⟩
  · rcases dsg2_unbounded_and_primalConvergence_of_isDSG2Run hparam hH0 hH2 hA0 hA1 hσ_lsc hσ_zero
      hprop hαbar hrun2 hα_ge with
        ⟨_, hunbdd, _, hz_weak, _, hq_mp, hstrong, hx_bdd, hex_acc, hacc_sol, hcl_sol⟩
    exact Or.inr ⟨⟨hunbdd, hz_weak, hq_mp, hstrong, hx_bdd, hex_acc, hacc_sol, hcl_sol⟩,
      fun ⟨_, hbdd⟩ ↦ hunbdd hbdd⟩
  · rcases isEpsOptimal_of_isDSGStopAt hparam hA0 hσ0 hσ_zero.nonneg
      (isDSG2StopAt_iff.mp hstop2).2.1 with ⟨hp, hd, hbdd⟩
    exact Or.inl ⟨⟨⟨kbar, hstop2, hp, hd⟩, hbdd⟩, fun ⟨hunbdd, _⟩ ↦ hunbdd hbdd⟩

/-- **Corollary 4.3 (`\label{boundedDualIFF-2}`, coercive case).** When $\sigma$ is a coercive
augmenting function (`IsAugmentingCoercive σ`) and $\alpha_k \ge \bar\alpha > 0$, the exclusive
convergence dichotomy of Theorem 4.5 holds for Algorithm DSG-2. -/
theorem dsg2_convergence_dichotomy_of_coercive {X H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH2 : IsProperWeakLevelCompact f) {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hA1 : IsInnerWeakUsc A) (hσ : IsAugmentingCoercive σ)
    {ε αmax β αbar : ℝ} (hαbar : 0 < αbar) {x : ℕ → X} {z y : ℕ → H} {c r αseq θ s : ℕ → ℝ}
    (htrace : IsDSG2Trace f A σ ε αmax β x z y c r αseq θ s) (hα_ge : ∀ k, αbar ≤ αseq k) :
    Xor ((∃ kbar : ℕ, IsDSG2StopAt f A σ ε αmax β kbar x z y c r αseq θ s ∧
        IsEpsOptimalPrimal φ ε (x kbar) ∧ IsEpsOptimalDual (dualFun f A σ) ε (y kbar) (c kbar)) ∧
        IsBounded (range fun k ↦ (y k, c k)))
      (¬ IsBounded (range fun k ↦ (y k, c k)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H 0)) ∧
        Tendsto (fun k ↦ dualFun f A σ (y k) (c k)) atTop (𝓝 (primalValue φ)) ∧
        primalValue φ = dualValue (dualFun f A σ) ∧ IsBounded (range x) ∧
        (∃ xbar : X, IsWeakAccumulationPt x xbar) ∧
        (∀ xbar : X, IsWeakAccumulationPt x xbar → xbar ∈ primalSolSet φ) ∧
        (∀ xbar : X, MapClusterPt (toWeakSpace ℝ X xbar) atTop (fun k ↦ toWeakSpace ℝ X (x k)) →
          xbar ∈ primalSolSet φ)) := by
  rcases isAugmentingCoercive_iff.mp hσ with ⟨_, hσ_lsc, _, hσ_zero⟩
  exact dsg2_convergence_dichotomy hparam hH0 hH2 hA0 hA1 hσ_lsc hσ_zero
    hσ.hasBoundedVanishingSeq hαbar htrace hα_ge

/-- **Corollary 4.3 (`\label{boundedDualIFF-2}`, conditionally coercive case).** When $\sigma$ is a
conditionally coercive augmenting function (`IsAugmentingCondCoercive σ Kσ`) and
$\alpha_k \ge \bar\alpha > 0$, the exclusive convergence dichotomy of Theorem 4.5 holds for
Algorithm DSG-2. -/
theorem dsg2_convergence_dichotomy_of_condCoercive {X H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH2 : IsProperWeakLevelCompact f) {A : H → H} {σ : H → EReal}
    {Kσ : ℝ} (hA0 : IsNormBoundedBy A σ) (hA1 : IsInnerWeakUsc A)
    (hσ : IsAugmentingCondCoercive σ Kσ) {ε αmax β αbar : ℝ} (hαbar : 0 < αbar)
    {x : ℕ → X} {z y : ℕ → H} {c r αseq θ s : ℕ → ℝ}
    (htrace : IsDSG2Trace f A σ ε αmax β x z y c r αseq θ s) (hα_ge : ∀ k, αbar ≤ αseq k) :
    Xor ((∃ kbar : ℕ, IsDSG2StopAt f A σ ε αmax β kbar x z y c r αseq θ s ∧
        IsEpsOptimalPrimal φ ε (x kbar) ∧ IsEpsOptimalDual (dualFun f A σ) ε (y kbar) (c kbar)) ∧
        IsBounded (range fun k ↦ (y k, c k)))
      (¬ IsBounded (range fun k ↦ (y k, c k)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H 0)) ∧
        Tendsto (fun k ↦ dualFun f A σ (y k) (c k)) atTop (𝓝 (primalValue φ)) ∧
        primalValue φ = dualValue (dualFun f A σ) ∧ IsBounded (range x) ∧
        (∃ xbar : X, IsWeakAccumulationPt x xbar) ∧
        (∀ xbar : X, IsWeakAccumulationPt x xbar → xbar ∈ primalSolSet φ) ∧
        (∀ xbar : X, MapClusterPt (toWeakSpace ℝ X xbar) atTop (fun k ↦ toWeakSpace ℝ X (x k)) →
          xbar ∈ primalSolSet φ)) := by
  rcases isAugmentingCondCoercive_iff.mp hσ with ⟨_, hσ_lsc, _, _, hσ_zero⟩
  exact dsg2_convergence_dichotomy hparam hH0 hH2 hA0 hA1 hσ_lsc hσ_zero
    hσ.hasBoundedVanishingSeq hαbar htrace hα_ge

end DSG2ConvergenceDichotomy

/-! ### 3. Infinite-dimensional Hilbert witnesses on $\ell^2(\mathbb{N})$ -/

section DSG2HilbertWitnesses

private abbrev Lp2 : Type := ↥(lp (fun _ : ℕ ↦ ℝ) 2)
private noncomputable def lp2E0 : Lp2 := lp.single 2 0 (1 : ℝ)
private noncomputable def lp2Phi (x : Lp2) : EReal := ((‖x‖ : ℝ) : EReal)
private noncomputable def lp2F (p : Lp2 × Lp2) : EReal := ((‖p.1‖ + ‖p.2‖ : ℝ) : EReal)
private noncomputable def lp2Zero : Lp2 → Lp2 := fun _ ↦ 0

private lemma lp2_norm_model_props :
    IsDualizingParam lp2Phi lp2F ∧ IsProperWeakLsc lp2Phi ∧ IsLevelWeaklyCompact lp2Phi ∧
      IsProperWeakLevelCompact lp2F ∧ IsNormBoundedBy lp2Zero lp2Phi ∧ IsInnerWeakUsc lp2Zero ∧
      IsAugmentingCoercive lp2Phi ∧ ‖lp2E0‖ = 1 ∧ IsDSG2Params 2 (fun _ ↦ (1 : ℝ)) ∧
      (∀ c : ℝ, 0 ≤ c → dualFun lp2F lp2Zero lp2Phi 0 c = 0) ∧
      (∀ (c r : ℝ) (z : Lp2), 0 ≤ c → (1 + c) * ‖z‖ ≤ r →
        ((0 : Lp2), z) ∈ approxLagMinimizerSet lp2F lp2Zero lp2Phi r 0 c) := by
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ Lp2) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  have hφ_prop : IsProper lp2Phi := isProper_iff.mpr
    ⟨fun x ↦ EReal.bot_lt_coe _, ⟨0, mem_effectiveDomain_iff.mpr (EReal.coe_lt_top _)⟩⟩
  have hcoerc : IsCoercive lp2Phi := isCoercive_iff_forall_sublevelSet_isBounded.mpr fun α ↦
    isBounded_iff_forall_norm_le.mpr ⟨α, fun x hx ↦
      EReal.coe_le_coe_iff.mp ((mem_sublevelSet_iff (g := lp2Phi)).mp hx)⟩
  have hf_lsc : IsWeakLsc lp2F := by
    have hfst := isWeakLsc_coe_norm.comp_isWeakWeakContinuous
      (isWeakWeakContinuous_clm (ContinuousLinearMap.fst ℝ Lp2 Lp2))
    have hsnd := isWeakLsc_coe_norm.comp_isWeakWeakContinuous
      (isWeakWeakContinuous_clm (ContinuousLinearMap.snd ℝ Lp2 Lp2))
    have hf_eq : lp2F = fun p : Lp2 × Lp2 ↦ ((‖p.1‖ : ℝ) : EReal) + ((‖p.2‖ : ℝ) : EReal) := by
      ext p; simp [lp2F, ← EReal.coe_add]
    exact hf_eq ▸ hfst.add hsnd
  have hf_wlc : IsWeaklyLevelCompact lp2F := isWeaklyLevelCompact_iff.mpr fun zbar α ↦ by
    refine ⟨univ, Metric.closedBall 0 α, ?_, mem_univ zbar,
      isWeaklyCompact_of_isBounded_isClosed_convex hrefl isBounded_closedBall isClosed_closedBall
        (convex_closedBall 0 α), fun z _ x hx ↦ ?_⟩
    · rw [isWeaklyOpen_iff, image_univ_of_surjective (toWeakSpace ℝ Lp2).surjective]
      exact isOpen_univ
    · have hle : ‖x‖ + ‖z‖ ≤ α := EReal.coe_le_coe_iff.mp
        ((mem_sublevelSet_iff (g := fun x ↦ lp2F (x, z))).mp hx)
      exact mem_closedBall_zero_iff.mpr (by linarith [norm_nonneg z])
  have hA0 : IsNormBoundedBy lp2Zero lp2Phi := isNormBoundedBy_iff.mpr fun z ↦ by
    dsimp only [lp2Zero, lp2Phi]; exact EReal.coe_le_coe_iff.mpr (by simp [norm_nonneg z])
  have hσ_aug : IsAugmentingCoercive lp2Phi := isAugmentingCoercive_iff.mpr
    ⟨hφ_prop, isWeakLsc_coe_norm, hcoerc, isZeroUniqueMinimizer_iff.mpr
      ⟨by simp [lp2Phi], fun z hz ↦ EReal.coe_pos.mpr (norm_pos_iff.mpr hz)⟩⟩
  have he₀_norm : ‖lp2E0‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1; rw [lp.norm_single two_pos, norm_one]
  have hq0 : ∀ c : ℝ, 0 ≤ c → dualFun lp2F lp2Zero lp2Phi 0 c = 0 := fun c hc ↦ by
    rw [dualFun_eq_iInf_prod]
    refine le_antisymm ((iInf_le (fun p : Lp2 × Lp2 ↦ augLagTerm lp2F lp2Zero lp2Phi p.1 0 c p.2)
      (0, 0)).trans (by simp [augLagTerm_apply, lp2F, lp2Zero, lp2Phi])) (le_iInf fun ⟨x, z⟩ ↦ ?_)
    rw [augLagTerm_apply, lp2F, lp2Zero, lp2Phi, inner_zero_left, EReal.coe_zero, sub_zero,
      ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_nonneg]
    positivity
  refine ⟨isDualizingParam_iff.mpr fun x ↦ by simp [lp2F, lp2Phi],
    isProperWeakLsc_iff.mpr ⟨hφ_prop, isWeakLsc_coe_norm⟩,
    isLevelWeaklyCompact_iff.mpr
      ((isCoercive_iff_forall_sublevelSet_isWeaklyCompact hrefl isWeakLsc_coe_norm).mp hcoerc),
    isProperWeakLevelCompact_iff.mpr ⟨isProper_iff.mpr ⟨fun _ ↦ EReal.bot_lt_coe _,
      ⟨(0, 0), mem_effectiveDomain_iff.mpr (EReal.coe_lt_top _)⟩⟩, hf_lsc, hf_wlc⟩,
    hA0, isInnerWeakUsc_iff.mpr fun _ ↦ by simpa [lp2Zero] using isWeakUsc_const (0 : EReal),
    hσ_aug, he₀_norm, isDSG2Params_iff.mpr ⟨by norm_num, fun _ ↦ by norm_num,
      fun hsum ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)⟩,
    hq0, fun c r z hc hcr ↦ ?_⟩
  rw [mem_approxLagMinimizerSet_iff, hq0 c hc, zero_add, augLagTerm_apply, lp2F, lp2Zero, lp2Phi,
    norm_zero, zero_add, inner_zero_left, EReal.coe_zero, sub_zero, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- **Non-degenerate infinite-dimensional witness for Branch (a) of Theorem 4.5 on
$\ell^2(\mathbb{N})$.** On the real Hilbert space $X = H = \ell^2(\mathbb{N})$, there exist data
$(\varphi, f, A, \sigma)$ satisfying all standing assumptions (`IsDualizingParam`, `(H0)`–`(H2)`,
`(A_0)`–`(A_1)`, `IsAugmentingCoercive`) and an Algorithm DSG-2 trace that executes Step 2 at
$k = 0$ ($z_0 \neq 0$) and stops at $\bar k = 1$ with $\varepsilon$-optimal primal and dual
solutions and a bounded dual sequence. -/
theorem exists_dsg2_stopping_witness_lp2 :
    let H : Type := ↥(lp (fun _ : ℕ ↦ ℝ) 2)
    ∃ (φ : H → EReal) (f : H × H → EReal) (A : H → H) (σ : H → EReal)
      (ε αmax β αbar : ℝ) (x z y : ℕ → H) (c r αseq θ s : ℕ → ℝ),
      IsDualizingParam φ f ∧ IsProperWeakLsc φ ∧ IsLevelWeaklyCompact φ ∧
        IsProperWeakLevelCompact f ∧ IsNormBoundedBy A σ ∧ IsInnerWeakUsc A ∧
        IsAugmentingCoercive σ ∧ 0 < αbar ∧ (∀ k, αbar ≤ αseq k) ∧
        IsDSG2Trace f A σ ε αmax β x z y c r αseq θ s ∧
        IsDSG2StopAt f A σ ε αmax β 1 x z y c r αseq θ s ∧ z 0 ≠ 0 ∧
        IsEpsOptimalPrimal φ ε (x 1) ∧ IsEpsOptimalDual (dualFun f A σ) ε (y 1) (c 1) ∧
        IsBounded (range fun k ↦ (y k, c k)) := by
  intro H
  rcases lp2_norm_model_props with
    ⟨hparam, hH0, hH1, hH2, hA0, hA1, hσ_aug, he₀_norm, hparams, hq0, hmem_crit⟩
  let z : ℕ → Lp2 := fun k ↦ if k = 0 then (1 / 4 : ℝ) • lp2E0 else 0
  let c : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 3 / 2
  let r : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hz0_norm : ‖z 0‖ = 1 / 4 := by
    change ‖(1 / 4 : ℝ) • lp2E0‖ = 1 / 4
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
  have hz0_ne : z 0 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz0_norm; norm_num at hz0_norm
  have hr_lim : Tendsto r atTop (𝓝 0) := tendsto_const_nhds.congr'
    (eventually_atTop.mpr ⟨1, fun k hk ↦ by simp [r, Nat.one_le_iff_ne_zero.mp hk]⟩)
  have hstop : IsDSGStopAt lp2F lp2Zero lp2Phi 1 1 1 (fun _ ↦ 0) z (fun _ ↦ 0) c r
      (fun _ ↦ 1 / 2) (fun _ ↦ 4) := isDSGStopAt_iff.mpr (by
    refine ⟨zero_lt_one, by simp [c], ?_, zero_lt_one, fun _ ↦ by norm_num,
      fun k ↦ by by_cases hk : k = 0 <;> simp [r, hk], hr_lim,
      fun k hk ↦ ?_, fun k hk ↦ ?_, by simp [z], by simp [r], fun k hk ↦ ?_⟩
    · simp only [c, ↓reduceIte]; rw [hq0 0 le_rfl]; exact EReal.bot_lt_coe 0
    · interval_cases k
      · exact hmem_crit 0 1 (z 0) le_rfl (by rw [hz0_norm]; norm_num)
      · exact hmem_crit (3 / 2) 0 0 (by norm_num) (by simp)
    · rcases Nat.lt_one_iff.mp hk with rfl
      refine ⟨hz0_ne, by norm_num, isDSGStep_iff.mpr ⟨by simp [lp2Zero], ?_⟩⟩
      simp only [c, lp2Phi, one_ne_zero, ↓reduceIte, EReal.coe_zero, zero_add]
      rw [hz0_norm, ← EReal.coe_mul]; exact EReal.coe_eq_coe_iff.mpr (by norm_num)
    · simp [z, c, Nat.one_le_iff_ne_zero.mp hk])
  have hstop2 : IsDSG2StopAt lp2F lp2Zero lp2Phi 1 1 2 1 (fun _ ↦ 0) z (fun _ ↦ 0) c r
      (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 4) := isDSG2StopAt_iff.mpr ⟨hparams, hstop, fun k hk ↦ by
    rcases Nat.lt_one_iff.mp hk with rfl
    refine isDSG2StepSize_iff.mpr ⟨by norm_num, EReal.coe_ne_top _, ?_, ?_⟩ <;>
      (dsimp only [lp2Phi]; rw [hz0_norm, ← EReal.coe_mul];
        exact EReal.coe_le_coe_iff.mpr (by norm_num))⟩
  rcases isAugmentingCoercive_iff.mp hσ_aug with ⟨_, _, _, hσ_zero⟩
  rcases isEpsOptimal_of_isDSGStopAt hparam hA0 (isZeroUniqueMinimizer_iff.mp hσ_zero).1
    hσ_zero.nonneg hstop with ⟨hp, hd, hbdd⟩
  exact ⟨lp2Phi, lp2F, lp2Zero, lp2Phi, 1, 1, 2, 1 / 2, fun _ ↦ 0, z, fun _ ↦ 0, c, r,
    fun _ ↦ 1 / 2, fun _ ↦ 1, fun _ ↦ 4, hparam, hH0, hH1, hH2, hA0, hA1, hσ_aug, by norm_num,
    fun _ ↦ le_rfl, isDSG2Trace_iff.mpr (Or.inr ⟨1, hstop2⟩), hstop2, hz0_ne, hp, hd, hbdd⟩

/-- **Non-degenerate infinite-dimensional witness for Branch (b) of Theorem 4.5 on
$\ell^2(\mathbb{N})$.** On the real Hilbert space $X = H = \ell^2(\mathbb{N})$, there exist data
$(\varphi, f, A, \sigma)$ satisfying all standing assumptions (`IsDualizingParam`, `(H0)`–`(H2)`,
`(A_0)`–`(A_1)`, `IsAugmentingCoercive`) and an infinite Algorithm DSG-2 trace generating an
unbounded dual sequence $\{(y_k, c_k)\}$, with $z_k \rightharpoonup 0$, $q(y_k, c_k) \to M_P = M_D$,
bounded $\{x_k\}$, and all weak accumulation points of $\{x_k\}$ in $S(P)$. -/
theorem exists_dsg2_unbounded_witness_lp2 :
    let H : Type := ↥(lp (fun _ : ℕ ↦ ℝ) 2)
    ∃ (φ : H → EReal) (f : H × H → EReal) (A : H → H) (σ : H → EReal)
      (ε αmax β αbar : ℝ) (x z y : ℕ → H) (c r αseq θ s : ℕ → ℝ),
      IsDualizingParam φ f ∧ IsProperWeakLsc φ ∧ IsLevelWeaklyCompact φ ∧
        IsProperWeakLevelCompact f ∧ IsNormBoundedBy A σ ∧ IsInnerWeakUsc A ∧
        IsAugmentingCoercive σ ∧ 0 < αbar ∧ (∀ k, αbar ≤ αseq k) ∧
        IsDSG2Trace f A σ ε αmax β x z y c r αseq θ s ∧
        IsDSG2Run f A σ αmax β x z y c r αseq θ s ∧ ¬ IsBounded (range fun k ↦ (y k, c k)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H 0)) ∧
        Tendsto (fun k ↦ dualFun f A σ (y k) (c k)) atTop (𝓝 (primalValue φ)) ∧
        primalValue φ = dualValue (dualFun f A σ) ∧ IsBounded (range x) ∧
        (∀ xbar : H, IsWeakAccumulationPt x xbar → xbar ∈ primalSolSet φ) := by
  intro H
  rcases lp2_norm_model_props with
    ⟨hparam, hH0, hH1, hH2, hA0, hA1, hσ_aug, he₀_norm, hparams, hq0, hmem_crit⟩
  let z : ℕ → Lp2 := fun k ↦ (1 / ((k : ℝ) + 2) ^ 3) • lp2E0
  let c : ℕ → ℝ := fun k ↦ (3 / 2 : ℝ) * (k : ℝ)
  let r : ℕ → ℝ := fun k ↦ 2 / ((k : ℝ) + 1)
  let s : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) ^ 3
  have hzk_norm : ∀ k : ℕ, ‖z k‖ = 1 / ((k : ℝ) + 2) ^ 3 := fun k ↦ by
    change ‖(1 / ((k : ℝ) + 2) ^ 3) • lp2E0‖ = 1 / ((k : ℝ) + 2) ^ 3
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
  have hprod_one : ∀ k : ℕ, s k * ‖z k‖ = 1 := fun k ↦ by
    rw [hzk_norm k]; exact mul_one_div_cancel (pow_ne_zero 3 (by positivity))
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have heq : r = fun k : ℕ ↦ (2 : ℝ) * (1 / ((k : ℝ) + 1)) := by ext k; simp [r, div_eq_mul_inv]
    rw [heq]; simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  have hrun : IsDSGRun lp2F lp2Zero lp2Phi 1 (fun _ ↦ 0) z (fun _ ↦ 0) c r (fun _ ↦ 1 / 2) s :=
    isDSGRun_iff.mpr (by
      refine ⟨by simp [c], ?_, zero_lt_one, fun _ ↦ by norm_num,
        fun k ↦ by dsimp only [r]; positivity, hr_lim, fun k ↦ ?_, fun k h0 ↦ ?_,
        fun k ↦ by dsimp only [s]; positivity, fun k ↦ ?_⟩
      · dsimp only [c]; rw [Nat.cast_zero, mul_zero, hq0 0 le_rfl]; exact EReal.bot_lt_coe 0
      · refine hmem_crit (c k) (r k) (z k) (by dsimp only [c]; positivity) ?_
        rw [hzk_norm k]
        change (1 + (3 / 2 : ℝ) * (k : ℝ)) * (1 / ((k : ℝ) + 2) ^ 3) ≤ 2 / ((k : ℝ) + 1)
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (k : ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 3]
      · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) ^ 3 := by positivity
        rw [← hzk_norm k, h0, norm_zero] at hpos; exact lt_irrefl 0 hpos
      · refine isDSGStep_iff.mpr ⟨by simp [lp2Zero], ?_⟩
        dsimp only [c, lp2Phi]; rw [← EReal.coe_mul, mul_assoc, hprod_one k, ← EReal.coe_add,
          EReal.coe_eq_coe_iff, Nat.cast_add, Nat.cast_one]; ring)
  have hrun2 : IsDSG2Run lp2F lp2Zero lp2Phi 1 2 (fun _ ↦ 0) z (fun _ ↦ 0) c r
      (fun _ ↦ 1 / 2) (fun _ ↦ 1) s := isDSG2Run_iff.mpr
    ⟨hparams, hrun, fun k ↦ isDSG2StepSize_iff.mpr ⟨by dsimp only [s]; positivity,
      EReal.coe_ne_top _,
      by dsimp only [lp2Phi]; rw [← EReal.coe_mul, hprod_one k, EReal.coe_one],
      by dsimp only [lp2Phi]; rw [← EReal.coe_mul, hprod_one k]
         exact EReal.coe_le_coe_iff.mpr (by norm_num)⟩⟩
  rcases isAugmentingCoercive_iff.mp hσ_aug with ⟨_, hσ_lsc, _, hσ_zero⟩
  rcases dsg2_unbounded_and_primalConvergence_of_isDSG2Run hparam hH0 hH2 hA0 hA1 hσ_lsc hσ_zero
    hσ_aug.hasBoundedVanishingSeq (by norm_num : (0 : ℝ) < 1 / 2) hrun2 (fun _ ↦ le_rfl) with
      ⟨_, hunbdd, _, hz_weak, _, hq_mp, hstrong, hx_bdd, _, hacc_sol, _⟩
  exact ⟨lp2Phi, lp2F, lp2Zero, lp2Phi, 1, 1, 2, 1 / 2, fun _ ↦ 0, z, fun _ ↦ 0, c, r,
    fun _ ↦ 1 / 2, fun _ ↦ 1, s, hparam, hH0, hH1, hH2, hA0, hA1, hσ_aug, by norm_num,
    fun _ ↦ le_rfl, isDSG2Trace_iff.mpr (Or.inl ⟨zero_lt_one, hrun2⟩), hrun2, hunbdd, hz_weak,
    hq_mp, hstrong, hx_bdd, hacc_sol⟩

end DSG2HilbertWitnesses

end Papers.arxiv_2302_02072
