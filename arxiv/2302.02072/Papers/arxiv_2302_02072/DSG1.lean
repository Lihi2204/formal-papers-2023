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

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2302_02072.PrimalConvergence

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Algorithm DSG-1: Primal Convergence and Strong Dual Convergence

Section 4.2 ("Algorithm DSG-1", lines 1620–1869) of Regina S. Burachik and Xuemei Liu, *"An Inexact
Deflected Subgradient Algorithm in Infinite Dimensional spaces"* (`arXiv:2302.02072v1`), under
standard Lean axioms, with an infinite-dimensional $\ell^2(\mathbb{N})$ witness.

## Main declarations

* Step-size bounds: `dsg1Lower`, `dsg1Upper`, `dsg1_stepBounds_chain`,
  `mem_dsg1StepBounds_of_mem_Icc`, `IsDSG1Run`, `IsDSGRun.isDSG1Run_const`.
* Primal convergence: `tendsto_weak_zero_of_isDSG1Run_of_isBounded`,
  `tendsto_weak_zero_of_isDSG1Run`, `dsg1_primalConvergence`,
  `dsg1_primalConvergence_of_condCoercive`, `dsg1_primalConvergence_of_coercive`.
* Dual convergence & witness: `dsg1_strongDualConvergence_of_isBounded`,
  `dsg1_mapClusterPt_mem_dualSolSet`, `dsg1_weakAccumulationPt_mem_dualSolSet`,
  `IsErrorControlledBySigma`, `isBounded_c_of_isBounded_y`,
  `isBounded_dualSeq_of_dualSolSet_nonempty_of_isBounded_z_sigma`,
  `isBounded_dualSeq_of_dualSolSet_nonempty_coercive`,
  `isBounded_dualSeq_of_dualSolSet_nonempty_condCoercive`,
  `dsg1_strongDualConvergence_of_coercive`, `dsg1_strongDualConvergence_of_condCoercive`,
  `dsg1_isBounded_dualSeq_iff_dualSolSet_nonempty_coercive`,
  `dsg1_isBounded_dualSeq_iff_dualSolSet_nonempty_condCoercive`, `exists_dsg1_witness_lp2`.

## Source correspondence

* `main.tex`, Remark 4.5, `\label{primalCvg1}`
  (Theorem 4.2), Corollary 4.1, `\label{dualCvg1}` (Theorem 4.3), $(\Gamma_0)$, `\label{ycBounded}`
  (Lemma 4.3), Remark 4.6, `\label{seq-dual}` (Proposition 4.5), `\label{dualconv}` (Theorem 4.4),
  `\label{boundedDualIFF}` (Corollary 4.2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_02072

open Bornology Filter Function Metric Set Topology
open scoped ENNReal InnerProductSpace

private lemma ereal_ne_bot_of_nonneg {x : EReal} (hx : 0 ≤ x) : x ≠ ⊥ :=
  (lt_of_lt_of_le (EReal.bot_lt_coe 0) (by simpa only [EReal.coe_zero] using hx)).ne'

private lemma continuous_toWeakSpace {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun x : E ↦ toWeakSpace ℝ E x) :=
  (isStrongWeakContinuous_iff_continuous (h := id)).mp
    (isWeakWeakContinuous_clm (ContinuousLinearMap.id ℝ E)).isStrongWeakContinuous

private lemma mapClusterPt_eval_strongDual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {q : E}
    (hcl : MapClusterPt (toWeakSpace ℝ E q) atTop (fun k ↦ toWeakSpace ℝ E (u k)))
    (ℓ : StrongDual ℝ E) : MapClusterPt (ℓ q) atTop (fun k ↦ ℓ (u k)) := by
  let g : WeakSpace ℝ E → ℝ := fun w ↦ ℓ ((toWeakSpace ℝ E).symm w)
  have hg : Continuous g := WeakBilin.eval_continuous (topDualPairing ℝ E).flip ℓ
  simpa only [g, Function.comp_def, LinearEquiv.symm_apply_apply] using
    (mapClusterPt_comp (φ := fun k ↦ toWeakSpace ℝ E (u k)) (u := g)).mpr
      (hg.continuousAt.mapClusterPt (mapClusterPt_def.mp hcl))

/-! ### 1. DSG-1 step-size bounds and execution predicate -/

section DSG1StepBounds

variable {X H : Type*} [SeminormedAddCommGroup H]

/-- Lower step-size bound $\eta_k = \min\{\eta, \|A(z)\| + \|z\|\}$ of Algorithm DSG-1. -/
noncomputable def dsg1Lower (η : ℝ) (A : H → H) (z : H) : ℝ := min η (‖A z‖ + ‖z‖)

/-- Definitional equality for `dsg1Lower`. -/
theorem dsg1Lower_def (η : ℝ) (A : H → H) (z : H) : dsg1Lower η A z = min η (‖A z‖ + ‖z‖) := by rfl

@[simp, grind =] theorem dsg1Lower_apply (η : ℝ) (A : H → H) (z : H) :
    dsg1Lower η A z = min η (‖A z‖ + ‖z‖) := by rfl

/-- Extended-real upper step-size bound $\beta_k = \max\{\beta, \sigma(z) + \|z\|\}$ of DSG-1. -/
noncomputable def dsg1Upper (β : ℝ) (σ : H → EReal) (z : H) : EReal :=
  max (β : EReal) (σ z + ((‖z‖ : ℝ) : EReal))

/-- Definitional equality for `dsg1Upper`. -/
theorem dsg1Upper_def (β : ℝ) (σ : H → EReal) (z : H) :
    dsg1Upper β σ z = max (β : EReal) (σ z + ((‖z‖ : ℝ) : EReal)) := by rfl

@[simp, grind =] theorem dsg1Upper_apply (β : ℝ) (σ : H → EReal) (z : H) :
    dsg1Upper β σ z = max (β : EReal) (σ z + ((‖z‖ : ℝ) : EReal)) := by rfl

/-- Ordering chain $\eta_k \le \|A(z)\| + \|z\| \le \sigma(z) + \|z\| \le \beta_k$ under `(A_0)`. -/
theorem dsg1_stepBounds_chain {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ)
    (η β : ℝ) (z : H) : ((dsg1Lower η A z : ℝ) : EReal) ≤ ((‖A z‖ + ‖z‖ : ℝ) : EReal) ∧
      ((‖A z‖ + ‖z‖ : ℝ) : EReal) ≤ σ z + ((‖z‖ : ℝ) : EReal) ∧
      σ z + ((‖z‖ : ℝ) : EReal) ≤ dsg1Upper β σ z :=
  ⟨EReal.coe_le_coe_iff.mpr (min_le_right η _),
    EReal.coe_add ‖A z‖ ‖z‖ ▸ add_le_add (isNormBoundedBy_iff.mp hA0 z) le_rfl,
    le_max_right (β : EReal) _⟩

/-- Every constant step-size $s_0 \in [\eta, \beta]$ ($\eta > 0$) lies in $(0, \infty) \cap
[\eta_k, \beta_k]$ at every $z \in H$. -/
theorem mem_dsg1StepBounds_of_mem_Icc {η β s₀ : ℝ} (hη : 0 < η) (hs₀ : s₀ ∈ Icc η β)
    (A : H → H) (σ : H → EReal) (z : H) :
    0 < s₀ ∧ dsg1Lower η A z ≤ s₀ ∧ (s₀ : EReal) ≤ dsg1Upper β σ z :=
  ⟨lt_of_lt_of_le hη hs₀.1, (min_le_left η _).trans hs₀.1,
    (EReal.coe_le_coe_iff.mpr hs₀.2).trans (le_max_left (β : EReal) _)⟩

variable [InnerProductSpace ℝ H]

/-- Infinite DSG-1 execution with $0 < \eta < \beta$ and $s_k \in [\eta_k, \beta_k]$. -/
def IsDSG1Run (f : X × H → EReal) (A : H → H) (σ : H → EReal) (αmax η β : ℝ)
    (x : ℕ → X) (z y : ℕ → H) (c r αseq s : ℕ → ℝ) : Prop :=
  0 < η ∧ η < β ∧ IsDSGRun f A σ αmax x z y c r αseq s ∧
    ∀ k, dsg1Lower η A (z k) ≤ s k ∧ (s k : EReal) ≤ dsg1Upper β σ (z k)

/-- Definitional unfolding of `IsDSG1Run`. -/
theorem isDSG1Run_def (f : X × H → EReal) (A : H → H) (σ : H → EReal) (αmax η β : ℝ)
    (x : ℕ → X) (z y : ℕ → H) (c r αseq s : ℕ → ℝ) : IsDSG1Run f A σ αmax η β x z y c r αseq s ↔
      0 < η ∧ η < β ∧ IsDSGRun f A σ αmax x z y c r αseq s ∧
        ∀ k, dsg1Lower η A (z k) ≤ s k ∧ (s k : EReal) ≤ dsg1Upper β σ (z k) := Iff.rfl

@[simp, grind =] theorem isDSG1Run_iff {f : X × H → EReal} {A : H → H} {σ : H → EReal}
    {αmax η β : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ} :
    IsDSG1Run f A σ αmax η β x z y c r αseq s ↔ 0 < η ∧ η < β ∧
      IsDSGRun f A σ αmax x z y c r αseq s ∧
        ∀ k, dsg1Lower η A (z k) ≤ s k ∧ (s k : EReal) ≤ dsg1Upper β σ (z k) := Iff.rfl

/-- Constant step-sizes $s_k = s_0 \in [\eta, \beta]$ ($0 < \eta < \beta$) satisfy `IsDSG1Run`. -/
theorem IsDSGRun.isDSG1Run_const {f : X × H → EReal} {A : H → H} {σ : H → EReal} {αmax η β s₀ : ℝ}
    (hη : 0 < η) (hηβ : η < β) (hs₀ : s₀ ∈ Icc η β) {x : ℕ → X} {z y : ℕ → H} {c r αseq : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq (fun _ ↦ s₀)) :
    IsDSG1Run f A σ αmax η β x z y c r αseq (fun _ ↦ s₀) :=
  ⟨hη, hηβ, hrun, fun k ↦ ⟨(mem_dsg1StepBounds_of_mem_Icc hη hs₀ A σ (z k)).2.1,
    (mem_dsg1StepBounds_of_mem_Icc hη hs₀ A σ (z k)).2.2⟩⟩

end DSG1StepBounds

/-! ### 2. Weak convergence $z_k \rightharpoonup 0$ and primal convergence of DSG-1 -/

section PrimalConvergenceDSG1

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : X → EReal} {f : X × H → EReal} {A : H → H} {σ : H → EReal}
  {αmax αbar η β : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}

/-- Along an infinite DSG-1 run on a real Hilbert space $H$, if $\{(y_k, c_k)\}$ is norm-bounded,
then $z_k \rightharpoonup 0$ weakly in $H$ (without requiring $\alpha_k \ge \bar\alpha > 0$). -/
theorem tendsto_weak_zero_of_isDSG1Run_of_isBounded (hA0 : IsNormBoundedBy A σ)
    (hσ_lsc : IsWeakLsc σ) (hσ_zero : IsZeroUniqueMinimizer σ) (hprop : HasBoundedVanishingSeq σ)
    (hdsg1 : IsDSG1Run f A σ αmax η β x z y c r αseq s)
    (hbdd : IsBounded (range fun k ↦ (y k, c k))) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H 0)) := by
  rcases isDSG1Run_iff.mp hdsg1 with ⟨hη, _, hrun, hs_bnds⟩
  obtain ⟨_, hσ_top, _⟩ := c_mono_and_pos_of_isDSGRun hσ_zero hrun
  have hprod_lim :=
    ((isBounded_dualSeq_iff_summable hA0 hσ_zero.nonneg hrun).mp hbdd).tendsto_atTop_zero
  have hmin_le_s : ∀ k, min η ‖z k‖ ≤ s k := fun k ↦
    (min_le_min_left η (le_add_of_nonneg_left (norm_nonneg (A (z k))))).trans (hs_bnds k).1
  by_contra hnot; rw [Filter.Tendsto, Filter.le_def] at hnot; push Not at hnot
  obtain ⟨V, hV_nhds, hV_not⟩ := hnot
  obtain ⟨φ_sub, hφ_sub, hφ_notMem⟩ :=
    Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp hV_not)
  obtain ⟨δ, hδ_pos, hball_sub⟩ :=
    Metric.mem_nhds_iff.mp (continuous_toWeakSpace.continuousAt.preimage_mem_nhds hV_nhds)
  have hδ_le : ∀ j, δ ≤ ‖z (φ_sub j)‖ := fun j ↦
    not_lt.mp fun hlt ↦ hφ_notMem j (hball_sub (mem_ball_zero_iff.mpr hlt))
  have hσ_real_lim : Tendsto (fun j ↦ (σ (z (φ_sub j))).toReal) atTop (𝓝 0) := by
    have hdiv_lim : Tendsto (fun j ↦ s (φ_sub j) * (σ (z (φ_sub j))).toReal / min η δ) atTop
        (𝓝 0) := by
      simpa only [Function.comp_def, zero_div] using
        (hprod_lim.comp hφ_sub.tendsto_atTop).div_const (min η δ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv_lim
      (fun _ ↦ EReal.toReal_nonneg (hσ_zero.nonneg _)) fun j ↦ ?_
    rw [le_div_iff₀ (lt_min hη hδ_pos), mul_comm]
    exact mul_le_mul_of_nonneg_right ((min_le_min_left η (hδ_le j)).trans (hmin_le_s (φ_sub j)))
      (EReal.toReal_nonneg (hσ_zero.nonneg _))
  have hcoe : ∀ j, (((σ (z (φ_sub j))).toReal : ℝ) : EReal) = σ (z (φ_sub j)) := fun j ↦
    EReal.coe_toReal (hσ_top (φ_sub j)) (ereal_ne_bot_of_nonneg (hσ_zero.nonneg _))
  have hσ_lim : Tendsto (fun j ↦ σ (z (φ_sub j))) atTop (𝓝 (0 : EReal)) := by
    simpa only [Function.comp_def, hcoe, EReal.coe_zero] using
      continuous_coe_real_ereal.continuousAt.tendsto.comp hσ_real_lim
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    ((tendsto_weak_zero_of_hasBoundedVanishingSeq hσ_lsc hσ_zero hprop hσ_lim).eventually hV_nhds)
  exact hφ_notMem j₀ (hj₀ j₀ le_rfl)

/-- Along any infinite DSG-1 run on a real Hilbert space $H$ with $\alpha_k \ge \bar\alpha > 0$,
$z_k \rightharpoonup 0$ weakly in $H$. -/
theorem tendsto_weak_zero_of_isDSG1Run (hparam : IsDualizingParam φ f) (hφ : IsProper φ)
    (hf_bot : ∀ p, f p ≠ ⊥) (hA0 : IsNormBoundedBy A σ) (hσ_lsc : IsWeakLsc σ)
    (hσ_zero : IsZeroUniqueMinimizer σ) (hprop : HasBoundedVanishingSeq σ) (hαbar : 0 < αbar)
    (hdsg1 : IsDSG1Run f A σ αmax η β x z y c r αseq s) (hα_ge : ∀ k, αbar ≤ αseq k) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H 0)) := by
  by_cases hbdd : IsBounded (range fun k ↦ (y k, c k))
  · exact tendsto_weak_zero_of_isDSG1Run_of_isBounded hA0 hσ_lsc hσ_zero hprop hdsg1 hbdd
  · have hrun := (isDSG1Run_iff.mp hdsg1).2.2.1
    exact tendsto_weak_zero_of_hasBoundedVanishingSeq hσ_lsc hσ_zero hprop
      (tendsto_sigma_zero_of_not_summable hparam hφ hf_bot hA0 hσ_zero hαbar hrun hα_ge
        ((isBounded_dualSeq_iff_summable hA0 hσ_zero.nonneg hrun).not.mp hbdd))

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Primal and optimal-value convergence of Algorithm DSG-1.** Along any infinite DSG-1 run with
$\alpha_k \ge \bar\alpha > 0$, $z_k \rightharpoonup 0$ weakly, $q(y_k, c_k) \to M_P = M_D$ (zero
duality gap is proved in the conclusion rather than assumed), $\{x_k\}$ is norm-bounded with a weak
accumulation point, and all sequential and topological weak accumulation points lie in $S(P)$. -/
theorem dsg1_primalConvergence (hparam : IsDualizingParam φ f) (hH0 : IsProperWeakLsc φ)
    (hH2 : IsProperWeakLevelCompact f) (hA0 : IsNormBoundedBy A σ) (hA1 : IsInnerWeakUsc A)
    (hσ_lsc : IsWeakLsc σ) (hσ_zero : IsZeroUniqueMinimizer σ) (hprop : HasBoundedVanishingSeq σ)
    (hαbar : 0 < αbar) (hα_ge : ∀ k, αbar ≤ αseq k)
    (hdsg1 : IsDSG1Run f A σ αmax η β x z y c r αseq s) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H 0)) ∧
      Tendsto (fun k ↦ dualFun f A σ (y k) (c k)) atTop (𝓝 (primalValue φ)) ∧
      Tendsto (fun k ↦ dualFun f A σ (y k) (c k)) atTop (𝓝 (dualValue (dualFun f A σ))) ∧
      primalValue φ = dualValue (dualFun f A σ) ∧
      IsBounded (range x) ∧ (∃ xbar : X, IsWeakAccumulationPt x xbar) ∧
      (∀ xbar : X, IsWeakAccumulationPt x xbar → xbar ∈ primalSolSet φ) ∧
      ∀ xbar : X, MapClusterPt (toWeakSpace ℝ X xbar) atTop (fun k ↦ toWeakSpace ℝ X (x k)) →
        xbar ∈ primalSolSet φ := by
  have hz_weak := tendsto_weak_zero_of_isDSG1Run hparam (isProperWeakLsc_iff.mp hH0).1
    (isProperWeakLevelCompact_iff.mp hH2).1.ne_bot hA0 hσ_lsc hσ_zero hprop hαbar hdsg1 hα_ge
  rcases primalConvergence_of_tendsto_weak_zero hparam hH0 hH2 hA0 hA1 hσ_zero
    (isDSG1Run_iff.mp hdsg1).2.2.1 hz_weak with ⟨hq_md, hq_mp, hstrong, hx_bdd, hex, hacc, hcl⟩
  exact ⟨hz_weak, hq_mp, hq_md, hstrong, hx_bdd, hex, hacc, hcl⟩

/-- **Primal convergence of Algorithm DSG-1 under conditional coercivity.** -/
theorem dsg1_primalConvergence_of_condCoercive {Kσ : ℝ} (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH2 : IsProperWeakLevelCompact f) (hA0 : IsNormBoundedBy A σ)
    (hA1 : IsInnerWeakUsc A) (hσ : IsAugmentingCondCoercive σ Kσ) (hαbar : 0 < αbar)
    (hα_ge : ∀ k, αbar ≤ αseq k) (hdsg1 : IsDSG1Run f A σ αmax η β x z y c r αseq s) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H 0)) ∧
      Tendsto (fun k ↦ dualFun f A σ (y k) (c k)) atTop (𝓝 (primalValue φ)) ∧
      Tendsto (fun k ↦ dualFun f A σ (y k) (c k)) atTop (𝓝 (dualValue (dualFun f A σ))) ∧
      primalValue φ = dualValue (dualFun f A σ) ∧
      IsBounded (range x) ∧ (∃ xbar : X, IsWeakAccumulationPt x xbar) ∧
      (∀ xbar : X, IsWeakAccumulationPt x xbar → xbar ∈ primalSolSet φ) ∧
      ∀ xbar : X, MapClusterPt (toWeakSpace ℝ X xbar) atTop (fun k ↦ toWeakSpace ℝ X (x k)) →
        xbar ∈ primalSolSet φ :=
  dsg1_primalConvergence hparam hH0 hH2 hA0 hA1 (isAugmentingCondCoercive_iff.mp hσ).2.1
    (isAugmentingCondCoercive_iff.mp hσ).2.2.2.2 hσ.hasBoundedVanishingSeq hαbar hα_ge hdsg1

/-- **Primal convergence of Algorithm DSG-1 under coercivity.** -/
theorem dsg1_primalConvergence_of_coercive (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH2 : IsProperWeakLevelCompact f) (hA0 : IsNormBoundedBy A σ)
    (hA1 : IsInnerWeakUsc A) (hσ : IsAugmentingCoercive σ) (hαbar : 0 < αbar)
    (hα_ge : ∀ k, αbar ≤ αseq k) (hdsg1 : IsDSG1Run f A σ αmax η β x z y c r αseq s) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H 0)) ∧
      Tendsto (fun k ↦ dualFun f A σ (y k) (c k)) atTop (𝓝 (primalValue φ)) ∧
      Tendsto (fun k ↦ dualFun f A σ (y k) (c k)) atTop (𝓝 (dualValue (dualFun f A σ))) ∧
      primalValue φ = dualValue (dualFun f A σ) ∧
      IsBounded (range x) ∧ (∃ xbar : X, IsWeakAccumulationPt x xbar) ∧
      (∀ xbar : X, IsWeakAccumulationPt x xbar → xbar ∈ primalSolSet φ) ∧
      ∀ xbar : X, MapClusterPt (toWeakSpace ℝ X xbar) atTop (fun k ↦ toWeakSpace ℝ X (x k)) →
        xbar ∈ primalSolSet φ :=
  dsg1_primalConvergence_of_condCoercive hparam hH0 hH2 hA0 hA1
    (hσ.isAugmentingCondCoercive zero_lt_one) hαbar hα_ge hdsg1

end PrimalConvergenceDSG1

/-! ### 3. Dual boundedness and strong dual convergence of DSG-1 -/

section BoundedDualAndClusterPts

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : X → EReal} {f : X × H → EReal} {A : H → H} {σ : H → EReal}
  {αmax η β : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}

/-- **Strong dual convergence of Algorithm DSG-1 when the dual sequence is bounded.** Neither
$\alpha_k \ge \bar\alpha > 0$ nor pre-assumed $M_P = M_D$ is needed in the bounded dual case. -/
theorem dsg1_strongDualConvergence_of_isBounded (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH2 : IsProperWeakLevelCompact f) (hA0 : IsNormBoundedBy A σ)
    (hA1 : IsInnerWeakUsc A) (hσ_lsc : IsWeakLsc σ) (hσ_zero : IsZeroUniqueMinimizer σ)
    (hprop : HasBoundedVanishingSeq σ) (hdsg1 : IsDSG1Run f A σ αmax η β x z y c r αseq s)
    (hbdd : IsBounded (range fun k ↦ (y k, c k))) :
    primalValue φ = dualValue (dualFun f A σ) ∧ (dualSolSet (dualFun f A σ)).Nonempty ∧
      ∃ p : H × ℝ, p ∈ dualSolSet (dualFun f A σ) ∧ 0 < p.2 ∧
        Tendsto (fun k ↦ (y k, c k)) atTop (𝓝 p) := by
  have hrun := (isDSG1Run_iff.mp hdsg1).2.2.1
  have hz_weak := tendsto_weak_zero_of_isDSG1Run_of_isBounded hA0 hσ_lsc hσ_zero hprop hdsg1 hbdd
  rcases primalConvergence_of_tendsto_weak_zero hparam hH0 hH2 hA0 hA1 hσ_zero hrun hz_weak with
    ⟨hq_md, _, hstrong, _⟩
  obtain ⟨p, hp_lim⟩ := (isBounded_dualSeq_iff_exists_tendsto hA0 hσ_zero.nonneg hrun).mp hbdd
  obtain ⟨hc_mono, _, hc_pos⟩ := c_mono_and_pos_of_isDSGRun hσ_zero hrun
  have hc_lim : Tendsto c atTop (𝓝 p.2) := by
    simpa only [Function.comp_def] using continuous_snd.continuousAt.tendsto.comp hp_lim
  have hp2_pos : 0 < p.2 := (hc_pos 1 le_rfl).trans_le (isClosed_Ici.mem_of_tendsto hc_lim
    (by filter_upwards [eventually_ge_atTop 1] with k hk; exact hc_mono hk))
  have hp_sol : p ∈ dualSolSet (dualFun f A σ) := by
    refine mem_dualSolSet_iff.mpr ⟨hp2_pos.le, le_antisymm (le_dualValue _ p.1 hp2_pos.le) ?_⟩
    by_contra hlt; push Not at hlt; obtain ⟨b, hqp_lt_b, hb_lt_md⟩ := exists_between hlt
    have husc := upperSemicontinuousAt_dualFun_of_pos
      (isProperWeakLevelCompact_iff.mp hH2).1.ne_bot A hσ_zero.nonneg p.1 hp2_pos
    have hp_weak : Tendsto (fun k ↦ toWeakSpace ℝ (H × ℝ) (y k, c k)) atTop
        (𝓝 (toWeakSpace ℝ (H × ℝ) (p.1, p.2))) := by
      simpa only [Function.comp_def, Prod.mk.eta] using
        continuous_toWeakSpace.continuousAt.tendsto.comp hp_lim
    exact not_le_of_gt hb_lt_md (isClosed_Iic.mem_of_tendsto hq_md (by
      filter_upwards [hp_weak.eventually (husc b (by simpa using hqp_lt_b))] with k hk
      exact (by simpa using hk : dualFun f A σ (y k) (c k) < b).le))
  exact ⟨hstrong, ⟨p, hp_sol⟩, p, hp_sol, hp2_pos, hp_lim⟩

/-- **Dual optimality of topological weak cluster points of DSG-1.** Every weak cluster point
$(\bar y, \bar c)$ of $\{(y_k, c_k)\}$ along an infinite DSG-1 run lies in $S(D)$ with $\bar c > 0$
and is the strong limit of $\{(y_k, c_k)\}$. -/
theorem dsg1_mapClusterPt_mem_dualSolSet (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH2 : IsProperWeakLevelCompact f) (hA0 : IsNormBoundedBy A σ)
    (hA1 : IsInnerWeakUsc A) (hσ_lsc : IsWeakLsc σ) (hσ_zero : IsZeroUniqueMinimizer σ)
    (hprop : HasBoundedVanishingSeq σ) (hdsg1 : IsDSG1Run f A σ αmax η β x z y c r αseq s)
    {ybar : H} {cbar : ℝ} (hcl : MapClusterPt (toWeakSpace ℝ (H × ℝ) (ybar, cbar)) atTop
      (fun k ↦ toWeakSpace ℝ (H × ℝ) (y k, c k))) :
    (ybar, cbar) ∈ dualSolSet (dualFun f A σ) ∧ 0 < cbar ∧
      Tendsto (fun k ↦ (y k, c k)) atTop (𝓝 (ybar, cbar)) := by
  have hrun := (isDSG1Run_iff.mp hdsg1).2.2.1
  obtain ⟨hc_mono, _, _⟩ := c_mono_and_pos_of_isDSGRun hσ_zero hrun
  have hc_le_cbar : ∀ k₀ : ℕ, c k₀ ≤ cbar := fun k₀ ↦ isClosed_Ici.mem_of_mapClusterPt
    (mapClusterPt_eval_strongDual hcl (.snd ℝ H ℝ))
    (by filter_upwards [eventually_ge_atTop k₀] with k hk; exact hc_mono hk)
  have hc_bdd : IsBounded (range c) := isBounded_iff_forall_norm_le.mpr ⟨|cbar|, fun _ ⟨k, hk⟩ ↦ by
    subst hk
    rw [Real.norm_eq_abs, abs_of_nonneg ((isDSGRun_iff.mp hrun).1.trans (hc_mono (Nat.zero_le k)))]
    exact (hc_le_cbar k).trans (le_abs_self cbar)⟩
  obtain ⟨_, _, p, hp_sol, hp2_pos, hp_lim⟩ := dsg1_strongDualConvergence_of_isBounded hparam hH0
    hH2 hA0 hA1 hσ_lsc hσ_zero hprop hdsg1
    ((isBounded_dualSeq_iff_isBounded_c hA0 hσ_zero.nonneg hrun).mpr hc_bdd)
  have heval_eq : ∀ ℓ : StrongDual ℝ (H × ℝ), ℓ (ybar, cbar) = ℓ p := fun ℓ ↦ by
    have hlim : Tendsto (fun k ↦ ℓ (y k, c k)) atTop (𝓝 (ℓ p)) := by
      simpa only [Function.comp_def] using ℓ.continuous.continuousAt.tendsto.comp hp_lim
    exact eq_of_nhds_neBot ((mapClusterPt_def.mp (mapClusterPt_eval_strongDual hcl ℓ)).mono hlim)
  have hc_eq : cbar = p.2 := heval_eq (.snd ℝ H ℝ)
  have hy_eq : ybar = p.1 := by
    have h := heval_eq ((innerSL ℝ (ybar - p.1)).comp (.fst ℝ H ℝ))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      innerSL_apply_apply] at h
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp (by rw [inner_sub_right, h, sub_self]))
  have hpair_eq : (ybar, cbar) = p := Prod.ext hy_eq hc_eq
  exact ⟨hpair_eq ▸ hp_sol, hc_eq ▸ hp2_pos, hpair_eq ▸ hp_lim⟩

/-- **Dual optimality of sequential weak accumulation points of DSG-1.** -/
theorem dsg1_weakAccumulationPt_mem_dualSolSet (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH2 : IsProperWeakLevelCompact f) (hA0 : IsNormBoundedBy A σ)
    (hA1 : IsInnerWeakUsc A) (hσ_lsc : IsWeakLsc σ) (hσ_zero : IsZeroUniqueMinimizer σ)
    (hprop : HasBoundedVanishingSeq σ) (hdsg1 : IsDSG1Run f A σ αmax η β x z y c r αseq s)
    {ybar : H} {cbar : ℝ} (hacc : IsWeakAccumulationPt (fun k ↦ (y k, c k)) (ybar, cbar)) :
    (ybar, cbar) ∈ dualSolSet (dualFun f A σ) ∧ 0 < cbar ∧
      Tendsto (fun k ↦ (y k, c k)) atTop (𝓝 (ybar, cbar)) :=
  dsg1_mapClusterPt_mem_dualSolSet hparam hH0 hH2 hA0 hA1 hσ_lsc hσ_zero hprop hdsg1
    hacc.mapClusterPt

end BoundedDualAndClusterPts

section ErrorControlAndDualBoundedness

/-- Error-rate condition $(\Gamma_0)$: $R > 0$ and $r_k \le R\,\sigma(z_k)$ for all $k$. -/
def IsErrorControlledBySigma {H : Type*} (r : ℕ → ℝ) (σ : H → EReal) (z : ℕ → H) (R : ℝ) : Prop :=
  0 < R ∧ ∀ k, (r k : EReal) ≤ (R : EReal) * σ (z k)

/-- Definitional unfolding of `IsErrorControlledBySigma`. -/
theorem isErrorControlledBySigma_def {H : Type*} (r : ℕ → ℝ) (σ : H → EReal) (z : ℕ → H) (R : ℝ) :
    IsErrorControlledBySigma r σ z R ↔ 0 < R ∧ ∀ k, (r k : EReal) ≤ (R : EReal) * σ (z k) := Iff.rfl

@[simp, grind =] theorem isErrorControlledBySigma_iff {H : Type*} {r : ℕ → ℝ} {σ : H → EReal}
    {z : ℕ → H} {R : ℝ} :
    IsErrorControlledBySigma r σ z R ↔ 0 < R ∧ ∀ k, (r k : EReal) ≤ (R : EReal) * σ (z k) := Iff.rfl

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {φ : X → EReal} {f : X × H → EReal} {A : H → H} {σ : H → EReal}

private lemma dualSol_step_estimates (hparam : IsDualizingParam φ f) (hφ : IsProper φ)
    (hf_bot : ∀ p, f p ≠ ⊥) (hA0 : IsNormBoundedBy A σ) (hσ : IsZeroUniqueMinimizer σ)
    {αmax R : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq s) (hΓ0 : IsErrorControlledBySigma r σ z R)
    {ybar : H} {cbar : ℝ} (hsol : (ybar, cbar) ∈ dualSolSet (dualFun f A σ)) (k : ℕ) :
    0 ≤ c k ∧ c k ≤ cbar + R + ‖y k - ybar‖ ∧ 0 < (σ (z k)).toReal ∧
      ((dualFun f A σ (y k) (c k)).toReal - (dualFun f A σ ybar cbar).toReal + r k) /
        (σ (z k)).toReal ≤ R := by
  rcases mem_dualSolSet_iff.mp hsol with ⟨_, hqbar_eq⟩; dsimp only at hqbar_eq
  obtain ⟨hc_mono, hσ_top, _⟩ := c_mono_and_pos_of_isDSGRun hσ hrun
  obtain ⟨_, hqk_bot⟩ := dualFun_mono_of_isDSGRun hf_bot hA0 hσ hrun
  rcases isDSGRun_iff.mp hrun with ⟨hc0, _, _, _, _, _, hmem, hzne, _, _⟩
  let sz : ℝ := (σ (z k)).toReal; have hck_nn : 0 ≤ c k := hc0.trans (hc_mono (Nat.zero_le k))
  have hσ_coe : (sz : EReal) = σ (z k) :=
    EReal.coe_toReal (hσ_top k) (ereal_ne_bot_of_nonneg (hσ.nonneg (z k)))
  have hsz_pos : 0 < sz :=
    EReal.coe_pos.mp (hσ_coe ▸ (isZeroUniqueMinimizer_iff.mp hσ).2 (z k) (hzne k))
  have hrk_le : r k ≤ R * sz := EReal.coe_le_coe_iff.mp
    (EReal.coe_mul R sz ▸ hσ_coe ▸ (isErrorControlledBySigma_iff.mp hΓ0).2 k)
  have hqbar_top : dualFun f A σ ybar cbar ≠ ⊤ := (lt_of_le_of_lt
    (dualFun_le_primalValue hparam hA0 (isZeroUniqueMinimizer_iff.mp hσ).1 ybar cbar)
    (primalValue_lt_top hφ)).ne
  have hqbar_bot : dualFun f A σ ybar cbar ≠ ⊥ :=
    ((hqk_bot 0).trans_le (hqbar_eq ▸ le_dualValue (dualFun f A σ) (y 0) hc0)).ne'
  have hqk_le_qbar := hqbar_eq ▸ le_dualValue (dualFun f A σ) (y k) hck_nn
  have hqk_top := (lt_of_le_of_lt hqk_le_qbar (lt_top_iff_ne_top.mpr hqbar_top)).ne
  have hqk_real_le : (dualFun f A σ (y k) (c k)).toReal ≤ (dualFun f A σ ybar cbar).toReal :=
    EReal.coe_le_coe_iff.mp
      (by rwa [EReal.coe_toReal hqk_top (hqk_bot k).ne', EReal.coe_toReal hqbar_top hqbar_bot])
  have hsub_real : (dualFun f A σ ybar cbar).toReal ≤ (dualFun f A σ (y k) (c k)).toReal +
      (-inner ℝ (A (z k)) (ybar - y k) + (cbar - c k) * sz) + r k := EReal.coe_le_coe_iff.mp (by
    rw [EReal.coe_toReal hqbar_top hqbar_bot, EReal.coe_add, EReal.coe_add,
      EReal.coe_toReal hqk_top (hqk_bot k).ne']
    exact dualFun_le_add_subgrad (hmem k) (hf_bot (x k, z k)) (hσ.nonneg (z k)) (hσ_top k) ybar
      cbar)
  have hcs : -inner ℝ (A (z k)) (ybar - y k) ≤ sz * ‖y k - ybar‖ := by
    rw [← inner_neg_right, neg_sub]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (EReal.coe_le_coe_iff.mp (hσ_coe ▸ isNormBoundedBy_iff.mp hA0 (z k))) (norm_nonneg _))
  exact ⟨hck_nn, sub_nonneg.mp (nonneg_of_mul_nonneg_left (b := sz) (by linarith) hsz_pos),
    hsz_pos, (div_le_iff₀ hsz_pos).mpr (by linarith)⟩

/-- **Boundedness of $\{c_k\}$ from $\{y_k\}$ along general DSG runs ($s_k > 0$ arbitrary).** -/
theorem isBounded_c_of_isBounded_y (hparam : IsDualizingParam φ f) (hφ : IsProper φ)
    (hf_bot : ∀ p, f p ≠ ⊥) (hA0 : IsNormBoundedBy A σ) (hσ : IsZeroUniqueMinimizer σ)
    {αmax R : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq s) (hΓ0 : IsErrorControlledBySigma r σ z R)
    (hdual : (dualSolSet (dualFun f A σ)).Nonempty) (hy_bdd : IsBounded (range y)) :
    IsBounded (range c) := by
  obtain ⟨⟨ybar, cbar⟩, hsol⟩ := hdual; obtain ⟨My, hMy⟩ := isBounded_iff_forall_norm_le.mp hy_bdd
  refine isBounded_iff_forall_norm_le.mpr ⟨|cbar + R + (My + ‖ybar‖)|, fun _ ⟨k, hk⟩ ↦ ?_⟩
  subst hk; rcases dualSol_step_estimates hparam hφ hf_bot hA0 hσ hrun hΓ0 hsol k with
    ⟨hck_nn, hck_le, _⟩
  rw [Real.norm_eq_abs, abs_of_nonneg hck_nn]
  exact (hck_le.trans (by linarith [norm_sub_le (y k) ybar, hMy (y k) (mem_range_self k)])).trans
    (le_abs_self _)

/-- **Core dual boundedness for DSG-1 when $\{z_k\}$ and $\{\sigma(z_k)\}$ are bounded.** -/
theorem isBounded_dualSeq_of_dualSolSet_nonempty_of_isBounded_z_sigma
    (hparam : IsDualizingParam φ f) (hφ : IsProper φ) (hf_bot : ∀ p, f p ≠ ⊥)
    (hA0 : IsNormBoundedBy A σ) (hσ : IsZeroUniqueMinimizer σ)
    {αmax η β R : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hdsg1 : IsDSG1Run f A σ αmax η β x z y c r αseq s) (hΓ0 : IsErrorControlledBySigma r σ z R)
    (hdual : (dualSolSet (dualFun f A σ)).Nonempty)
    (hbdd_sigma : IsBounded (range fun k ↦ (σ (z k)).toReal)) (hbdd_z : IsBounded (range z)) :
    IsBounded (range fun k ↦ (y k, c k)) := by
  rcases isDSG1Run_iff.mp hdsg1 with ⟨hη, hηβ, hrun, hs_bnds⟩
  obtain ⟨hc_mono, hσ_top, _⟩ := c_mono_and_pos_of_isDSGRun hσ hrun
  rcases isDSGRun_iff.mp hrun with ⟨hc0, _, _, _, _, _, _, _, hs, _⟩
  obtain ⟨B₁, hB₁⟩ := isBounded_iff_forall_norm_le.mp hbdd_sigma
  obtain ⟨B₂, hB₂⟩ := isBounded_iff_forall_norm_le.mp hbdd_z; let B := max β (max 0 B₁ + max 0 B₂)
  have hsum_le_B : ∀ k, (σ (z k)).toReal + ‖z k‖ ≤ B := fun k ↦ by
    have h1 : (σ (z k)).toReal ≤ B₁ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB₁ _ (mem_range_self k))
    exact (by linarith [hB₂ (z k) (mem_range_self k), le_max_right 0 B₁, le_max_right 0 B₂] :
      (σ (z k)).toReal + ‖z k‖ ≤ max 0 B₁ + max 0 B₂).trans (le_max_right β _)
  have hsk_le : ∀ k, s k ≤ B := fun k ↦ EReal.coe_le_coe_iff.mp ((hs_bnds k).2.trans (by
    rw [dsg1Upper_apply, ← EReal.coe_toReal (hσ_top k) (ereal_ne_bot_of_nonneg (hσ.nonneg (z k))),
      ← EReal.coe_add]
    exact max_le (EReal.coe_le_coe_iff.mpr (le_max_left β _))
      (EReal.coe_le_coe_iff.mpr (hsum_le_B k))))
  have hprod_le : ∀ k, s k * (σ (z k)).toReal ≤ B * B := fun k ↦
    mul_le_mul (hsk_le k) (by linarith [hsum_le_B k, norm_nonneg (z k)])
      (EReal.toReal_nonneg (hσ.nonneg (z k))) ((hη.trans hηβ).le.trans (le_max_left β _))
  obtain ⟨⟨ybar, cbar⟩, hsol⟩ := hdual
  have hc_bdd : IsBounded (range c) := by
    by_contra hc_unbdd; obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, B * B / 2 + R + cbar ≤ c k₀ := by
      by_contra hlt; push Not at hlt
      refine hc_unbdd (isBounded_iff_forall_norm_le.mpr
        ⟨max 0 (B * B / 2 + R + cbar), fun _ ⟨k, hk⟩ ↦ ?_⟩)
      subst hk; rw [Real.norm_eq_abs, abs_of_nonneg (hc0.trans (hc_mono (Nat.zero_le k)))]
      exact (hlt k).le.trans (le_max_right 0 _)
    have hsq_step : ∀ k ≥ k₀, ‖y (k + 1) - ybar‖ ^ 2 ≤ ‖y k - ybar‖ ^ 2 := fun k hk ↦ by
      have hest := norm_y_sub_dualSol_sq_le hparam hφ hf_bot hA0 hσ hrun hsol k
      rcases dualSol_step_estimates hparam hφ hf_bot hA0 hσ hrun hΓ0 hsol k with
        ⟨_, _, hsz_pos, hdiv_le⟩
      have hterm : 2 * s k * (σ (z k)).toReal * (s k * (σ (z k)).toReal / 2 +
          ((dualFun f A σ (y k) (c k)).toReal - (dualFun f A σ ybar cbar).toReal + r k) /
            (σ (z k)).toReal + cbar - c k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg zero_le_two (hs k).le) hsz_pos.le)
          (by linarith [hprod_le k, hk₀.trans (hc_mono hk)])
      linarith
    have hsq : ∀ k ≥ k₀, ‖y k - ybar‖ ^ 2 ≤ ‖y k₀ - ybar‖ ^ 2 :=
      Nat.le_induction le_rfl fun k hk ih ↦ (hsq_step k hk).trans ih
    have hy_bdd : IsBounded (range y) := by
      refine (((Finset.finite_toSet (Finset.range k₀)).image y).isBounded.union
        (isBounded_closedBall (x := (0 : H)) (r := ‖ybar‖ + ‖y k₀ - ybar‖))).subset ?_
      rintro _ ⟨k, rfl⟩; by_cases hk : k < k₀
      · exact Or.inl (mem_image_of_mem y (Finset.mem_range.mpr hk))
      · refine Or.inr (mem_closedBall_zero_iff.mpr ?_)
        have hn : ‖y k - ybar‖ ≤ ‖y k₀ - ybar‖ := by
          nlinarith [hsq k (le_of_not_gt hk), norm_nonneg (y k - ybar), norm_nonneg (y k₀ - ybar)]
        rw [← add_sub_cancel ybar (y k)]; exact (norm_add_le _ _).trans (add_le_add le_rfl hn)
    exact hc_unbdd (isBounded_c_of_isBounded_y hparam hφ hf_bot hA0 hσ hrun hΓ0 ⟨_, hsol⟩ hy_bdd)
  exact ((isBounded_y_of_isBounded_c hA0 hσ.nonneg hrun hc_bdd).prod hc_bdd).subset
    fun _ ⟨k, hk⟩ ↦ hk ▸ ⟨mem_range_self k, mem_range_self k⟩

/-- **Dual boundedness of DSG-1 under coercive $\sigma$ when $S(D) \neq \emptyset$.** Boundedness
of $\{r_k\}$ follows automatically from $r_k \to 0$ inside `IsDSGRun`. -/
theorem isBounded_dualSeq_of_dualSolSet_nonempty_coercive (hparam : IsDualizingParam φ f)
    (hφ : IsProper φ) (hf_bot : ∀ p, f p ≠ ⊥) (hA0 : IsNormBoundedBy A σ)
    (hσ : IsAugmentingCoercive σ) {αmax η β R : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hdsg1 : IsDSG1Run f A σ αmax η β x z y c r αseq s) (hΓ0 : IsErrorControlledBySigma r σ z R)
    (hdual : (dualSolSet (dualFun f A σ)).Nonempty) : IsBounded (range fun k ↦ (y k, c k)) := by
  have hrun := (isDSG1Run_iff.mp hdsg1).2.2.1
  obtain ⟨rtilde, hrtilde⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_range_of_tendsto r (isDSGRun_iff.mp hrun).2.2.2.2.2.1)
  obtain ⟨_, hbdd_sigma, hbdd_z⟩ := isBounded_z_and_sigma_of_coercive hparam hφ hf_bot hA0 hσ
    (isDSGTrace_iff.mpr (Or.inl ⟨zero_lt_one, hrun⟩)) fun k ↦ (le_abs_self (r k)).trans
      (by simpa only [Real.norm_eq_abs] using hrtilde (r k) (mem_range_self k))
  exact isBounded_dualSeq_of_dualSolSet_nonempty_of_isBounded_z_sigma hparam hφ hf_bot hA0
    (isAugmentingCoercive_iff.mp hσ).2.2.2 hdsg1 hΓ0 hdual hbdd_sigma hbdd_z

/-- **Dual boundedness of DSG-1 under conditional coercivity when $S(D) \neq \emptyset$.** -/
theorem isBounded_dualSeq_of_dualSolSet_nonempty_condCoercive {Kσ αmax η β R rtilde : ℝ}
    {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ} (hparam : IsDualizingParam φ f)
    (hφ : IsProper φ) (hf_bot : ∀ p, f p ≠ ⊥) (hA0 : IsNormBoundedBy A σ)
    (hσ : IsAugmentingCondCoercive σ Kσ) (hdsg1 : IsDSG1Run f A σ αmax η β x z y c r αseq s)
    (hΓ0 : IsErrorControlledBySigma r σ z R) (hr_le : ∀ k, r k ≤ rtilde) (hK_step :
      ((primalValue φ).toReal - (dualFun f A σ (y 0) (c 0)).toReal + rtilde) /
        (Kσ * (σ (z 0)).toReal) < αseq 0 * s 0)
    (hdual : (dualSolSet (dualFun f A σ)).Nonempty) : IsBounded (range fun k ↦ (y k, c k)) := by
  have hrun := (isDSG1Run_iff.mp hdsg1).2.2.1
  obtain ⟨_, hbdd_sigma, hbdd_z_imp⟩ := isBounded_sigma_and_z_of_condCoercive hparam hφ hf_bot hA0
    hσ (isDSGTrace_iff.mpr (Or.inl ⟨zero_lt_one, hrun⟩)) ((isDSGRun_iff.mp hrun).2.2.2.2.2.2.2.1 0)
    hr_le
  exact isBounded_dualSeq_of_dualSolSet_nonempty_of_isBounded_z_sigma hparam hφ hf_bot hA0
    (isAugmentingCondCoercive_iff.mp hσ).2.2.2.2 hdsg1 hΓ0 hdual hbdd_sigma (hbdd_z_imp hK_step)

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace H]

/-- **Strong dual convergence of DSG-1 under coercive $\sigma$ when $S(D) \neq \emptyset$.** -/
theorem dsg1_strongDualConvergence_of_coercive (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH2 : IsProperWeakLevelCompact f) (hA0 : IsNormBoundedBy A σ)
    (hA1 : IsInnerWeakUsc A) (hσ : IsAugmentingCoercive σ) {αmax η β R : ℝ}
    {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hdsg1 : IsDSG1Run f A σ αmax η β x z y c r αseq s) (hΓ0 : IsErrorControlledBySigma r σ z R)
    (hdual : (dualSolSet (dualFun f A σ)).Nonempty) :
    primalValue φ = dualValue (dualFun f A σ) ∧ IsBounded (range fun k ↦ (y k, c k)) ∧
      ∃ p : H × ℝ, p ∈ dualSolSet (dualFun f A σ) ∧ 0 < p.2 ∧
        Tendsto (fun k ↦ (y k, c k)) atTop (𝓝 p) := by
  have hbdd := isBounded_dualSeq_of_dualSolSet_nonempty_coercive hparam (isProperWeakLsc_iff.mp
    hH0).1 (isProperWeakLevelCompact_iff.mp hH2).1.ne_bot hA0 hσ hdsg1 hΓ0 hdual
  have h := dsg1_strongDualConvergence_of_isBounded hparam hH0 hH2 hA0 hA1
    (isAugmentingCoercive_iff.mp hσ).2.1 (isAugmentingCoercive_iff.mp hσ).2.2.2
    hσ.hasBoundedVanishingSeq hdsg1 hbdd
  exact ⟨h.1, hbdd, h.2.2⟩

/-- **Strong dual convergence of DSG-1 under conditional coercivity ($S(D) \neq \emptyset$).** -/
theorem dsg1_strongDualConvergence_of_condCoercive {Kσ αmax η β R rtilde : ℝ}
    {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ} (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH2 : IsProperWeakLevelCompact f) (hA0 : IsNormBoundedBy A σ)
    (hA1 : IsInnerWeakUsc A) (hσ : IsAugmentingCondCoercive σ Kσ)
    (hdsg1 : IsDSG1Run f A σ αmax η β x z y c r αseq s) (hΓ0 : IsErrorControlledBySigma r σ z R)
    (hr_le : ∀ k, r k ≤ rtilde) (hK_step :
      ((primalValue φ).toReal - (dualFun f A σ (y 0) (c 0)).toReal + rtilde) /
        (Kσ * (σ (z 0)).toReal) < αseq 0 * s 0)
    (hdual : (dualSolSet (dualFun f A σ)).Nonempty) :
    primalValue φ = dualValue (dualFun f A σ) ∧ IsBounded (range fun k ↦ (y k, c k)) ∧
      ∃ p : H × ℝ, p ∈ dualSolSet (dualFun f A σ) ∧ 0 < p.2 ∧
        Tendsto (fun k ↦ (y k, c k)) atTop (𝓝 p) := by
  have hbdd := isBounded_dualSeq_of_dualSolSet_nonempty_condCoercive hparam (isProperWeakLsc_iff.mp
    hH0).1 (isProperWeakLevelCompact_iff.mp hH2).1.ne_bot hA0 hσ hdsg1 hΓ0 hr_le hK_step hdual
  have h := dsg1_strongDualConvergence_of_isBounded hparam hH0 hH2 hA0 hA1
    (isAugmentingCondCoercive_iff.mp hσ).2.1 (isAugmentingCondCoercive_iff.mp hσ).2.2.2.2
    hσ.hasBoundedVanishingSeq hdsg1 hbdd
  exact ⟨h.1, hbdd, h.2.2⟩

/-- **Equivalence of dual boundedness and $S(D) \neq \emptyset$ under coercive $\sigma$.** -/
theorem dsg1_isBounded_dualSeq_iff_dualSolSet_nonempty_coercive (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH2 : IsProperWeakLevelCompact f) (hA0 : IsNormBoundedBy A σ)
    (hA1 : IsInnerWeakUsc A) (hσ : IsAugmentingCoercive σ) {αmax η β R : ℝ}
    {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hdsg1 : IsDSG1Run f A σ αmax η β x z y c r αseq s) (hΓ0 : IsErrorControlledBySigma r σ z R) :
    IsBounded (range fun k ↦ (y k, c k)) ↔ (dualSolSet (dualFun f A σ)).Nonempty :=
  ⟨fun hbdd ↦ (dsg1_strongDualConvergence_of_isBounded hparam hH0 hH2 hA0 hA1
      (isAugmentingCoercive_iff.mp hσ).2.1 (isAugmentingCoercive_iff.mp hσ).2.2.2
      hσ.hasBoundedVanishingSeq hdsg1 hbdd).2.1,
    isBounded_dualSeq_of_dualSolSet_nonempty_coercive hparam (isProperWeakLsc_iff.mp hH0).1
      (isProperWeakLevelCompact_iff.mp hH2).1.ne_bot hA0 hσ hdsg1 hΓ0⟩

/-- **Equivalence of dual boundedness and $S(D) \neq \emptyset$ under conditional coercivity.** -/
theorem dsg1_isBounded_dualSeq_iff_dualSolSet_nonempty_condCoercive {Kσ αmax η β R rtilde : ℝ}
    {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ} (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH2 : IsProperWeakLevelCompact f) (hA0 : IsNormBoundedBy A σ)
    (hA1 : IsInnerWeakUsc A) (hσ : IsAugmentingCondCoercive σ Kσ)
    (hdsg1 : IsDSG1Run f A σ αmax η β x z y c r αseq s) (hΓ0 : IsErrorControlledBySigma r σ z R)
    (hr_le : ∀ k, r k ≤ rtilde) (hK_step :
      ((primalValue φ).toReal - (dualFun f A σ (y 0) (c 0)).toReal + rtilde) /
        (Kσ * (σ (z 0)).toReal) < αseq 0 * s 0) :
    IsBounded (range fun k ↦ (y k, c k)) ↔ (dualSolSet (dualFun f A σ)).Nonempty :=
  ⟨fun hbdd ↦ (dsg1_strongDualConvergence_of_isBounded hparam hH0 hH2 hA0 hA1
      (isAugmentingCondCoercive_iff.mp hσ).2.1 (isAugmentingCondCoercive_iff.mp hσ).2.2.2.2
      hσ.hasBoundedVanishingSeq hdsg1 hbdd).2.1,
    isBounded_dualSeq_of_dualSolSet_nonempty_condCoercive hparam (isProperWeakLsc_iff.mp hH0).1
      (isProperWeakLevelCompact_iff.mp hH2).1.ne_bot hA0 hσ hdsg1 hΓ0 hr_le hK_step⟩

end ErrorControlAndDualBoundedness

/-! ### 4. Infinite-dimensional Hilbert-space witness on $\ell^2(\mathbb{N})$ -/

/-- **Infinite-dimensional non-vacuity witness for Algorithm DSG-1 on $\ell^2(\mathbb{N})$.**
Explicit $\varphi, f, A, \sigma$ and an infinite DSG-1 run jointly satisfy all assumptions. -/
theorem exists_dsg1_witness_lp2 :
    let H : Type := ↥(lp (fun _ : ℕ ↦ ℝ) 2)
    ∃ (φ : H → EReal) (f : H × H → EReal) (A : H → H) (σ : H → EReal)
      (αmax αbar η β R : ℝ) (x z y : ℕ → H) (c r αseq s : ℕ → ℝ),
      IsDualizingParam φ f ∧ IsProperWeakLsc φ ∧ IsLevelWeaklyCompact φ ∧
        IsProperWeakLevelCompact f ∧ IsNormBoundedBy A σ ∧ IsInnerWeakUsc A ∧
        IsAugmentingCoercive σ ∧ 0 < αbar ∧ (∀ k, αbar ≤ αseq k) ∧
        IsDSG1Run f A σ αmax η β x z y c r αseq s ∧ IsErrorControlledBySigma r σ z R ∧
        (primalSolSet φ).Nonempty ∧ (dualSolSet (dualFun f A σ)).Nonempty ∧
        IsBounded (range fun k ↦ (y k, c k)) := by
  intro H; let e₀ : H := lp.single 2 0 (1 : ℝ)
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  have he₀_norm : ‖e₀‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1; rw [lp.norm_single two_pos, norm_one]
  let φ : H → EReal := fun u ↦ (‖u‖ : ℝ); let f : H × H → EReal := fun p ↦ (‖p.1‖ + ‖p.2‖ : ℝ)
  let A : H → H := fun _ ↦ 0; let z : ℕ → H := fun k ↦ ((1 / 2 : ℝ) ^ (k + 2)) • e₀
  let c : ℕ → ℝ := fun k ↦ (3 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ k); let r : ℕ → ℝ := ((1 / 2 : ℝ) ^ ·)
  refine ⟨φ, f, A, φ, 1, 1 / 2, 1 / 2, 2, 4, fun _ ↦ 0, z, fun _ ↦ 0, c, r, fun _ ↦ 1 / 2,
    fun _ ↦ 1, ?_⟩
  have hφ_prop : IsProper φ := isProper_iff.mpr
    ⟨fun _ ↦ EReal.bot_lt_coe _, ⟨0, mem_effectiveDomain_iff.mpr (EReal.coe_lt_top _)⟩⟩
  have hφ_coerc : IsCoercive φ := isCoercive_iff_forall_sublevelSet_isBounded.mpr fun b ↦
    isBounded_iff_forall_norm_le.mpr
      ⟨b, fun _ hu ↦ EReal.coe_le_coe_iff.mp ((mem_sublevelSet_iff (g := φ)).mp hu)⟩
  have hf_lsc : IsWeakLsc f := by
    have hf_eq : f = fun p : H × H ↦ ((‖p.1‖ : ℝ) : EReal) + ((‖p.2‖ : ℝ) : EReal) := by
      ext p; simp [f, ← EReal.coe_add]
    exact hf_eq ▸ (isWeakLsc_coe_norm.comp_isWeakWeakContinuous
      (isWeakWeakContinuous_clm (.fst ℝ H H))).add
      (isWeakLsc_coe_norm.comp_isWeakWeakContinuous (isWeakWeakContinuous_clm (.snd ℝ H H)))
  have hf_wlc : IsWeaklyLevelCompact f := isWeaklyLevelCompact_iff.mpr fun zbar b ↦ by
    refine ⟨univ, closedBall 0 b, ?_, mem_univ zbar,
      isWeaklyCompact_of_isBounded_isClosed_convex hrefl isBounded_closedBall isClosed_closedBall
        (convex_closedBall 0 b), fun w _ u hu ↦ ?_⟩
    · rw [isWeaklyOpen_iff, image_univ_of_surjective (toWeakSpace ℝ H).surjective]
      exact isOpen_univ
    · have hle := EReal.coe_le_coe_iff.mp ((mem_sublevelSet_iff (g := fun u ↦ f (u, w))).mp hu)
      exact mem_closedBall_zero_iff.mpr (by linarith [norm_nonneg w])
  have hq_zero : ∀ (w : H) {t : ℝ}, 0 ≤ t → dualFun f A φ w t = 0 := fun w {t} ht ↦ by
    rw [dualFun_eq_iInf_prod]; refine le_antisymm
      ((iInf_le (fun p : H × H ↦ augLagTerm f A φ p.1 w t p.2) (0, 0)).trans
        (by simp [augLagTerm_apply, f, A, φ])) (le_iInf fun ⟨u, v⟩ ↦ ?_)
    simp only [augLagTerm_apply, f, A, φ, inner_zero_left, EReal.coe_zero, sub_zero,
      ← EReal.coe_mul, ← EReal.coe_add]; exact EReal.coe_nonneg.mpr (by positivity)
  have hz_norm : ∀ k, ‖z k‖ = (1 / 2 : ℝ) ^ (k + 2) := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
  have hp0 : ∀ k, 0 ≤ (1 / 2 : ℝ) ^ k := fun _ ↦ by positivity
  have hc_bounds : ∀ k, 0 ≤ c k ∧ c k ≤ 1 := fun k ↦ by
    have hp1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨by dsimp [c]; nlinarith [hp0 k], by dsimp [c]; nlinarith [hp0 k]⟩
  have hrun : IsDSGRun f A φ 1 (fun _ ↦ 0) z (fun _ ↦ 0) c r (fun _ ↦ 1 / 2) (fun _ ↦ 1) := by
    refine isDSGRun_iff.mpr ⟨by simp [c], by rw [hq_zero 0 (by simp [c])]; exact EReal.bot_lt_coe 0,
      zero_lt_one, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun k ↦ by dsimp [r]; positivity,
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), fun k ↦ ?_, fun k hk ↦ ?_,
      fun _ ↦ zero_lt_one, fun k ↦ ?_⟩
    · rw [mem_approxLagMinimizerSet_iff, hq_zero 0 (hc_bounds k).1, zero_add]
      simp only [augLagTerm_apply, f, A, φ, inner_zero_left, EReal.coe_zero, sub_zero, norm_zero,
        zero_add, hz_norm k, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      dsimp [r]; rw [pow_add]; nlinarith [(hc_bounds k).2, hp0 k]
    · have h0 := hz_norm k; rw [hk, norm_zero] at h0
      linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 2)]
    · refine isDSGStep_iff.mpr ⟨by simp [A], ?_⟩
      simp only [φ, hz_norm k, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      dsimp [c]; rw [pow_succ, pow_add]; ring
  have hmp_zero : primalValue φ = 0 := le_antisymm ((primalValue_le φ 0).trans (by simp [φ]))
    (by rw [primalValue_def]; exact le_iInf fun u ↦ EReal.coe_nonneg.mpr (norm_nonneg u))
  have hmd_zero : dualValue (dualFun f A φ) = 0 := le_antisymm
    (dualValue_le_iff.mpr fun w t ht ↦ (hq_zero w ht).le)
    ((hq_zero 0 le_rfl).symm.trans_le (le_dualValue (dualFun f A φ) 0 le_rfl))
  exact ⟨isDualizingParam_iff.mpr fun u ↦ by simp [f, φ],
    isProperWeakLsc_iff.mpr ⟨hφ_prop, isWeakLsc_coe_norm⟩, isLevelWeaklyCompact_iff.mpr
      ((isCoercive_iff_forall_sublevelSet_isWeaklyCompact hrefl isWeakLsc_coe_norm).mp hφ_coerc),
    isProperWeakLevelCompact_iff.mpr ⟨isProper_iff.mpr ⟨fun _ ↦ EReal.bot_lt_coe _,
      ⟨(0, 0), mem_effectiveDomain_iff.mpr (EReal.coe_lt_top _)⟩⟩, hf_lsc, hf_wlc⟩,
    isNormBoundedBy_iff.mpr fun u ↦ by simp [A, φ, norm_nonneg u],
    isInnerWeakUsc_iff.mpr fun _ ↦ by simpa [A] using isWeakUsc_const (0 : EReal),
    isAugmentingCoercive_iff.mpr ⟨hφ_prop, isWeakLsc_coe_norm, hφ_coerc,
      isZeroUniqueMinimizer_iff.mpr ⟨by simp [φ], fun _ hu ↦ EReal.coe_pos.mpr
        (norm_pos_iff.mpr hu)⟩⟩, by norm_num, fun _ ↦ le_rfl,
    hrun.isDSG1Run_const (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩,
    isErrorControlledBySigma_iff.mpr ⟨by norm_num, fun k ↦ by
      dsimp [φ, r]; rw [hz_norm k, ← EReal.coe_mul, EReal.coe_le_coe_iff, pow_add]; linarith⟩,
    ⟨0, mem_primalSolSet_iff.mpr (by rw [hmp_zero]; simp [φ])⟩,
    ⟨(0, 0), mem_dualSolSet_iff.mpr ⟨le_rfl, (hq_zero 0 le_rfl).trans hmd_zero.symm⟩⟩,
    ((isBounded_singleton (x := (0 : H))).prod (isBounded_Icc (0 : ℝ) 1)).subset fun _ ⟨k, hk⟩ ↦
      hk ▸ ⟨mem_singleton 0, (hc_bounds k).1, (hc_bounds k).2⟩⟩

end Papers.arxiv_2302_02072
