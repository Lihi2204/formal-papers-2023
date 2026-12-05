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

public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
public import Papers.arxiv_2302_02072.CompactLevelSets

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Deflected Subgradient Algorithm and Dual Convergence Characterization

This module formalizes Algorithm 4.1 (Deflected Subgradient Algorithm, DSG), Remarks 4.1–4.4, and
Proposition 4.1 (five-way characterization of dual sequence convergence) from Section 4.1 of
Regina S. Burachik and Xuemei Liu, *"An Inexact Deflected Subgradient Algorithm in Infinite
Dimensional spaces"* (`arXiv:2302.02072v1`), under standard Lean axioms.

## Main declarations

* Algorithm 4.1 (DSG) subproblem, inner contraction loop, Step-2 update, and execution traces:
  `exactLagMinimizerSet`, `exactLagMinimizerSet_eq_approxLagMinimizerSet_zero`,
  `exists_dsg_step1_outcome`, `IsDSGStep`, `isDSGStep_iff_real`,
  `mem_rSuperdiff_and_dsgStep_eq`, `IsDSGStep.eq_of_map_eq_zero`,
  `IsDSGRun`, `IsDSGStopAt`, `isEpsOptimal_of_isDSGStopAt`, `IsDSGTrace`, `IsExactDSGTrace`.
* Telescopic Step-2 identities and five-way characterization of dual convergence (Proposition 4.1):
  `y_sub_eq_neg_sum_of_steps`, `c_sub_eq_sum_of_steps`, `norm_y_sub_le_sum_of_steps`,
  `c_mono_and_pos_of_isDSGRun`, `dualSeq_convergence_tfae`, `isBounded_dualSeq_iff_summable`,
  `isBounded_dualSeq_iff_exists_tendsto`, `isBounded_dualSeq_iff_cauchySeq_c`,
  `isBounded_dualSeq_iff_isBounded_c`, `isBounded_y_of_isBounded_c`.

## Source correspondence

* `main.tex`, `\label{alg:DSG}` (Algorithm 4.1),
  `\label{Rem:sigma coercive}` (Remark 4.2), and `\label{rem:eps-sub}` (Remark 4.3):
  `exactLagMinimizerSet`, `exists_dsg_step1_outcome`, `IsDSGStep`,
  `mem_rSuperdiff_and_dsgStep_eq`, `IsDSGStep.eq_of_map_eq_zero`, `IsDSGRun`, `IsDSGStopAt`,
  `IsDSGTrace`, `IsExactDSGTrace`.
* `main.tex`, `\label{dualSeq}` (Proposition 4.1):
  `dualSeq_convergence_tfae`, `isBounded_dualSeq_iff_summable`,
  `isBounded_dualSeq_iff_exists_tendsto`, `isBounded_dualSeq_iff_cauchySeq_c`,
  `isBounded_dualSeq_iff_isBounded_c`, `isBounded_y_of_isBounded_c`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_02072

open Bornology Filter Function Metric Set Topology
open scoped BigOperators ENNReal InnerProductSpace

private lemma ereal_ne_bot_of_nonneg {x : EReal} (hx : 0 ≤ x) : x ≠ ⊥ :=
  (lt_of_lt_of_le (EReal.bot_lt_coe 0) (by simpa only [EReal.coe_zero] using hx)).ne'

/-! ### 1. Algorithm 4.1: exact minimizers, Step-1 inner loop, Step-2 update, and DSG traces -/

section DSGDefinitions

/-- The exact augmented-Lagrangian minimizer set
$X(y, c) = \{(x, z) \in X \times H : f(x, z) - \langle A(z), y \rangle + c\,\sigma(z) = q(y, c)\}$.
-/
def exactLagMinimizerSet {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) (σ : H → EReal) (y : H) (c : ℝ) : Set (X × H) :=
  {p : X × H | augLagTerm f A σ p.1 y c p.2 = dualFun f A σ y c}

/-- Definitional equality for `exactLagMinimizerSet`. -/
theorem exactLagMinimizerSet_def {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) (σ : H → EReal) (y : H) (c : ℝ) :
    exactLagMinimizerSet f A σ y c =
      {p : X × H | augLagTerm f A σ p.1 y c p.2 = dualFun f A σ y c} := by rfl

@[simp, grind =]
theorem mem_exactLagMinimizerSet_iff {X H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} {A : H → H} {σ : H → EReal} {y : H} {c : ℝ} {p : X × H} :
    p ∈ exactLagMinimizerSet f A σ y c ↔ augLagTerm f A σ p.1 y c p.2 = dualFun f A σ y c :=
  Iff.rfl

/-- Exact augmented-Lagrangian minimizers coincide with $0$-minimizers: $X(y, c) = X_0(y, c)$. -/
theorem exactLagMinimizerSet_eq_approxLagMinimizerSet_zero {X H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) (σ : H → EReal) (y : H) (c : ℝ) :
    exactLagMinimizerSet f A σ y c = approxLagMinimizerSet f A σ 0 y c := by
  ext ⟨x, z⟩
  simp only [mem_exactLagMinimizerSet_iff, mem_approxLagMinimizerSet_iff, EReal.coe_zero, add_zero]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (dualFun_le_augLagTerm f A σ x y c z)⟩

/-- **Finite termination and well-definedness of Step 1 of Algorithm 4.1.** Given
$q(y, c) > -\infty$, prescribed tolerance $\varepsilon > 0$, contraction factor $\delta \in (0, 1)$,
subproblem tolerance $r > 0$, for any subproblem selector choosing $(x^{(j)}, z^{(j)}) \in
X_{\delta^j r}(y, c)$ (which exists by `approxLagMinimizerSet_nonempty`), the Step-1 contraction
loop $r \leftarrow \delta r$ terminates at a first index $m \in \mathbb{N}$ where either
$z^{(m)} = 0$ and $\delta^m r \le \varepsilon$ (stopping at Step 1(b)) or $z^{(m)} \neq 0$
(proceeding to Step 2 via Step 1(d)). -/
theorem exists_dsg_step1_outcome {X H : Type*} [Nonempty X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) (σ : H → EReal)
    {ε δ r : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr : 0 < r)
    {y : H} {c : ℝ} (hq : ⊥ < dualFun f A σ y c) :
    (∀ m : ℕ, (approxLagMinimizerSet f A σ (δ ^ m * r) y c).Nonempty) ∧
      ∀ pick : ℕ → X × H,
        (∀ j : ℕ, pick j ∈ approxLagMinimizerSet f A σ (δ ^ j * r) y c) →
          ∃ m : ℕ, (∀ j < m, (pick j).2 = 0 ∧ ε < δ ^ j * r) ∧
            (((pick m).2 = 0 ∧ δ ^ m * r ≤ ε) ∨ (pick m).2 ≠ 0) := by
  refine ⟨fun m ↦ approxLagMinimizerSet_nonempty f A σ (mul_pos (pow_pos hδ0 m) hr) hq,
    fun pick _ ↦ ?_⟩
  classical
  have hlim : Tendsto (fun j : ℕ ↦ δ ^ j * r) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1).mul_const r
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  have hex : ∃ m : ℕ, ((pick m).2 = 0 ∧ δ ^ m * r ≤ ε) ∨ (pick m).2 ≠ 0 := by
    by_cases hz : (pick M).2 = 0
    · exact ⟨M, Or.inl ⟨hz, (hM M le_rfl).le⟩⟩
    · exact ⟨M, Or.inr hz⟩
  refine ⟨Nat.find hex, fun j hj ↦ ?_, Nat.find_spec hex⟩
  have hnot := Nat.find_min hex hj
  by_cases hzj : (pick j).2 = 0
  · exact ⟨hzj, lt_of_not_ge fun hle ↦ hnot (Or.inl ⟨hzj, hle⟩)⟩
  · exact False.elim (hnot (Or.inr hzj))

/-- Single Step-2 dual update of Algorithm 4.1:
$y_{k+1} = y_k - s_k A(z_k)$ and $c_{k+1} = c_k + (\alpha_k + 1) s_k \sigma(z_k)$. -/
def IsDSGStep {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (A : H → H) (σ : H → EReal) (zk : H) (αk sk : ℝ) (yk : H) (ck : ℝ) (ynext : H) (cnext : ℝ) :
    Prop :=
  ynext = yk - sk • A zk ∧ (cnext : EReal) = (ck : EReal) + (((αk + 1) * sk : ℝ) : EReal) * σ zk

/-- Definitional unfolding of `IsDSGStep`. -/
theorem isDSGStep_def {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (A : H → H) (σ : H → EReal) (zk : H) (αk sk : ℝ) (yk : H) (ck : ℝ) (ynext : H) (cnext : ℝ) :
    IsDSGStep A σ zk αk sk yk ck ynext cnext ↔
      ynext = yk - sk • A zk ∧
        (cnext : EReal) = (ck : EReal) + (((αk + 1) * sk : ℝ) : EReal) * σ zk := Iff.rfl

@[simp, grind =]
theorem isDSGStep_iff {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {A : H → H} {σ : H → EReal} {zk : H} {αk sk : ℝ} {yk : H} {ck : ℝ} {ynext : H} {cnext : ℝ} :
    IsDSGStep A σ zk αk sk yk ck ynext cnext ↔
      ynext = yk - sk • A zk ∧
        (cnext : EReal) = (ck : EReal) + (((αk + 1) * sk : ℝ) : EReal) * σ zk := Iff.rfl

/-- Real-arithmetic characterization of `IsDSGStep` when $\alpha_k + 1 > 0$, $s_k > 0$, and
$\sigma(z_k) \ge 0$: the `EReal` update automatically forces $\sigma(z_k) < +\infty$. -/
theorem isDSGStep_iff_real {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {A : H → H} {σ : H → EReal} {zk : H} {αk sk : ℝ}
    (hα : 0 < αk + 1) (hs : 0 < sk) (hσ_nn : 0 ≤ σ zk)
    {yk : H} {ck : ℝ} {ynext : H} {cnext : ℝ} :
    IsDSGStep A σ zk αk sk yk ck ynext cnext ↔
      σ zk ≠ ⊤ ∧ ynext = yk - sk • A zk ∧ cnext = ck + (αk + 1) * sk * (σ zk).toReal := by
  have hbot : σ zk ≠ ⊥ := ereal_ne_bot_of_nonneg hσ_nn
  refine ⟨fun ⟨hy, hc⟩ ↦ ?_, fun ⟨htop, hy, hc⟩ ↦ ⟨hy, ?_⟩⟩
  · have htop : σ zk ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.coe_mul_top_of_pos (mul_pos hα hs), EReal.coe_add_top] at hc
      exact EReal.coe_ne_top cnext hc
    refine ⟨htop, hy, EReal.coe_eq_coe_iff.mp ?_⟩
    rwa [← EReal.coe_toReal htop hbot, ← EReal.coe_mul, ← EReal.coe_add] at hc
  · rw [hc, EReal.coe_add, EReal.coe_mul, EReal.coe_toReal htop hbot]

/-- Deflected approximate-supergradient form of Step 2: when $(x_k, z_k) \in X_{r_k}(y_k, c_k)$ and
`IsDSGStep` holds with $\alpha_k + 1 > 0$ and $s_k > 0$, $(-A(z_k), \sigma(z_k)) \in
\partial_{r_k} q(y_k, c_k)$ and $(y_{k+1}, c_{k+1}) = (y_k, c_k) + s_k(-A(z_k), (\alpha_k + 1)
\sigma(z_k))$. -/
theorem mem_rSuperdiff_and_dsgStep_eq {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} {A : H → H} {σ : H → EReal} {rk αk sk : ℝ}
    {xk : X} {zk yk ynext : H} {ck cnext : ℝ}
    (hmem : (xk, zk) ∈ approxLagMinimizerSet f A σ rk yk ck)
    (hf_bot : f (xk, zk) ≠ ⊥) (hσ_nn : 0 ≤ σ zk)
    (hα : 0 < αk + 1) (hs : 0 < sk) (hstep : IsDSGStep A σ zk αk sk yk ck ynext cnext) :
    WithLp.toLp 2 (-A zk, (σ zk).toReal) ∈
      rSuperdiff (fun p : WithLp 2 (H × ℝ) ↦ dualFun f A σ p.ofLp.1 p.ofLp.2) rk
        (WithLp.toLp 2 (yk, ck)) ∧
      ynext = yk + sk • (-A zk) ∧ cnext = ck + sk * ((αk + 1) * (σ zk).toReal) := by
  rcases (isDSGStep_iff_real hα hs hσ_nn).mp hstep with ⟨htop, hy, hc⟩
  exact ⟨mem_rSuperdiff_dualFun_of_mem_approxLagMinimizerSet hmem hf_bot hσ_nn htop,
    by rw [hy, smul_neg, sub_eq_add_neg], by rw [hc]; ring⟩

/-- Kernel property of Step 2: if $A(z_k) = 0$ and $z_k \neq 0$, then $y_{k+1} = y_k$ while
$c_{k+1} > c_k$. -/
theorem IsDSGStep.eq_of_map_eq_zero {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {A : H → H} {σ : H → EReal} (hσ : IsZeroUniqueMinimizer σ)
    {zk : H} (hzk : zk ≠ 0) (hAzk : A zk = 0) {αk sk : ℝ} (hα : 0 < αk) (hs : 0 < sk)
    {yk ynext : H} {ck cnext : ℝ} (hstep : IsDSGStep A σ zk αk sk yk ck ynext cnext) :
    ynext = yk ∧ ck < cnext := by
  rcases (isDSGStep_iff_real (by linarith) hs (hσ.nonneg zk)).mp hstep with ⟨htop, hy, hc⟩
  have hpos : 0 < (σ zk).toReal := EReal.coe_pos.mp (by
    rw [EReal.coe_toReal htop (ereal_ne_bot_of_nonneg (hσ.nonneg zk))]
    exact (isZeroUniqueMinimizer_iff.mp hσ).2 zk hzk)
  refine ⟨by rw [hy, hAzk, smul_zero, sub_zero], ?_⟩
  rw [hc]; exact lt_add_of_pos_right ck (mul_pos (mul_pos (by linarith) hs) hpos)

variable {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An infinite (non-stopping) execution of Algorithm 4.1 (DSG) with exogenous deflection bound
$\alpha_{\max} > 0$: $(y_0, c_0) \in H \times \mathbb{R}_+$ with $q(y_0, c_0) > -\infty$,
$\alpha_k \in (0, \alpha_{\max})$, $r_k \ge 0$ with $r_k \to 0$, $(x_k, z_k) \in X_{r_k}(y_k, c_k)$
with $z_k \neq 0$, $s_k > 0$, and Step-2 updates at every $k \in \mathbb{N}$. -/
def IsDSGRun (f : X × H → EReal) (A : H → H) (σ : H → EReal) (αmax : ℝ)
    (x : ℕ → X) (z y : ℕ → H) (c r αseq s : ℕ → ℝ) : Prop :=
  0 ≤ c 0 ∧ ⊥ < dualFun f A σ (y 0) (c 0) ∧ 0 < αmax ∧ (∀ k, αseq k ∈ Ioo 0 αmax) ∧
    (∀ k, 0 ≤ r k) ∧ Tendsto r atTop (𝓝 0) ∧
    (∀ k, (x k, z k) ∈ approxLagMinimizerSet f A σ (r k) (y k) (c k)) ∧
    (∀ k, z k ≠ 0) ∧ (∀ k, 0 < s k) ∧
    (∀ k, IsDSGStep A σ (z k) (αseq k) (s k) (y k) (c k) (y (k + 1)) (c (k + 1)))

/-- Definitional unfolding of `IsDSGRun`. -/
theorem isDSGRun_def (f : X × H → EReal) (A : H → H) (σ : H → EReal) (αmax : ℝ)
    (x : ℕ → X) (z y : ℕ → H) (c r αseq s : ℕ → ℝ) :
    IsDSGRun f A σ αmax x z y c r αseq s ↔
      0 ≤ c 0 ∧ ⊥ < dualFun f A σ (y 0) (c 0) ∧ 0 < αmax ∧ (∀ k, αseq k ∈ Ioo 0 αmax) ∧
        (∀ k, 0 ≤ r k) ∧ Tendsto r atTop (𝓝 0) ∧
        (∀ k, (x k, z k) ∈ approxLagMinimizerSet f A σ (r k) (y k) (c k)) ∧
        (∀ k, z k ≠ 0) ∧ (∀ k, 0 < s k) ∧
        (∀ k, IsDSGStep A σ (z k) (αseq k) (s k) (y k) (c k) (y (k + 1)) (c (k + 1))) := Iff.rfl

@[simp, grind =]
theorem isDSGRun_iff {f : X × H → EReal} {A : H → H} {σ : H → EReal} {αmax : ℝ}
    {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ} :
    IsDSGRun f A σ αmax x z y c r αseq s ↔
      0 ≤ c 0 ∧ ⊥ < dualFun f A σ (y 0) (c 0) ∧ 0 < αmax ∧ (∀ k, αseq k ∈ Ioo 0 αmax) ∧
        (∀ k, 0 ≤ r k) ∧ Tendsto r atTop (𝓝 0) ∧
        (∀ k, (x k, z k) ∈ approxLagMinimizerSet f A σ (r k) (y k) (c k)) ∧
        (∀ k, z k ≠ 0) ∧ (∀ k, 0 < s k) ∧
        (∀ k, IsDSGStep A σ (z k) (αseq k) (s k) (y k) (c k) (y (k + 1)) (c (k + 1))) := Iff.rfl

/-- A finite execution of Algorithm 4.1 stopping at Step 1(b) at outer iteration $\bar k \in
\mathbb{N}$ with prescribed tolerance $\varepsilon > 0$ (held stationary after $\bar k$). -/
def IsDSGStopAt (f : X × H → EReal) (A : H → H) (σ : H → EReal) (ε αmax : ℝ) (kbar : ℕ)
    (x : ℕ → X) (z y : ℕ → H) (c r αseq s : ℕ → ℝ) : Prop :=
  0 < ε ∧ 0 ≤ c 0 ∧ ⊥ < dualFun f A σ (y 0) (c 0) ∧ 0 < αmax ∧ (∀ k, αseq k ∈ Ioo 0 αmax) ∧
    (∀ k, 0 ≤ r k) ∧ Tendsto r atTop (𝓝 0) ∧
    (∀ k ≤ kbar, (x k, z k) ∈ approxLagMinimizerSet f A σ (r k) (y k) (c k)) ∧
    (∀ k < kbar, z k ≠ 0 ∧ 0 < s k ∧
      IsDSGStep A σ (z k) (αseq k) (s k) (y k) (c k) (y (k + 1)) (c (k + 1))) ∧
    z kbar = 0 ∧ r kbar ≤ ε ∧ (∀ k ≥ kbar, x k = x kbar ∧ z k = 0 ∧ y k = y kbar ∧ c k = c kbar)

/-- Definitional unfolding of `IsDSGStopAt`. -/
theorem isDSGStopAt_def (f : X × H → EReal) (A : H → H) (σ : H → EReal) (ε αmax : ℝ) (kbar : ℕ)
    (x : ℕ → X) (z y : ℕ → H) (c r αseq s : ℕ → ℝ) :
    IsDSGStopAt f A σ ε αmax kbar x z y c r αseq s ↔
      0 < ε ∧ 0 ≤ c 0 ∧ ⊥ < dualFun f A σ (y 0) (c 0) ∧ 0 < αmax ∧ (∀ k, αseq k ∈ Ioo 0 αmax) ∧
        (∀ k, 0 ≤ r k) ∧ Tendsto r atTop (𝓝 0) ∧
        (∀ k ≤ kbar, (x k, z k) ∈ approxLagMinimizerSet f A σ (r k) (y k) (c k)) ∧
        (∀ k < kbar, z k ≠ 0 ∧ 0 < s k ∧
          IsDSGStep A σ (z k) (αseq k) (s k) (y k) (c k) (y (k + 1)) (c (k + 1))) ∧
        z kbar = 0 ∧ r kbar ≤ ε ∧
        (∀ k ≥ kbar, x k = x kbar ∧ z k = 0 ∧ y k = y kbar ∧ c k = c kbar) := Iff.rfl

@[simp, grind =]
theorem isDSGStopAt_iff {f : X × H → EReal} {A : H → H} {σ : H → EReal} {ε αmax : ℝ} {kbar : ℕ}
    {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ} :
    IsDSGStopAt f A σ ε αmax kbar x z y c r αseq s ↔
      0 < ε ∧ 0 ≤ c 0 ∧ ⊥ < dualFun f A σ (y 0) (c 0) ∧ 0 < αmax ∧ (∀ k, αseq k ∈ Ioo 0 αmax) ∧
        (∀ k, 0 ≤ r k) ∧ Tendsto r atTop (𝓝 0) ∧
        (∀ k ≤ kbar, (x k, z k) ∈ approxLagMinimizerSet f A σ (r k) (y k) (c k)) ∧
        (∀ k < kbar, z k ≠ 0 ∧ 0 < s k ∧
          IsDSGStep A σ (z k) (αseq k) (s k) (y k) (c k) (y (k + 1)) (c (k + 1))) ∧
        z kbar = 0 ∧ r kbar ≤ ε ∧
        (∀ k ≥ kbar, x k = x kbar ∧ z k = 0 ∧ y k = y kbar ∧ c k = c kbar) := Iff.rfl

/-- General (either infinite or finitely stopping) execution trace of Algorithm 4.1 (DSG). -/
def IsDSGTrace (f : X × H → EReal) (A : H → H) (σ : H → EReal) (ε αmax : ℝ)
    (x : ℕ → X) (z y : ℕ → H) (c r αseq s : ℕ → ℝ) : Prop :=
  (0 < ε ∧ IsDSGRun f A σ αmax x z y c r αseq s) ∨
    ∃ kbar : ℕ, IsDSGStopAt f A σ ε αmax kbar x z y c r αseq s

/-- Definitional unfolding of `IsDSGTrace`. -/
theorem isDSGTrace_def (f : X × H → EReal) (A : H → H) (σ : H → EReal) (ε αmax : ℝ)
    (x : ℕ → X) (z y : ℕ → H) (c r αseq s : ℕ → ℝ) :
    IsDSGTrace f A σ ε αmax x z y c r αseq s ↔
      (0 < ε ∧ IsDSGRun f A σ αmax x z y c r αseq s) ∨
        ∃ kbar : ℕ, IsDSGStopAt f A σ ε αmax kbar x z y c r αseq s := Iff.rfl

@[simp, grind =]
theorem isDSGTrace_iff {f : X × H → EReal} {A : H → H} {σ : H → EReal} {ε αmax : ℝ}
    {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ} :
    IsDSGTrace f A σ ε αmax x z y c r αseq s ↔
      (0 < ε ∧ IsDSGRun f A σ αmax x z y c r αseq s) ∨
        ∃ kbar : ℕ, IsDSGStopAt f A σ ε αmax kbar x z y c r αseq s := Iff.rfl

/-- Execution trace of the exact version of DSG ($r_k = 0$ for all $k$), which stops at the first
iteration $\bar k$ where $z_{\bar k} = 0$ (if any) and otherwise visits Step 2 for all $k$. -/
def IsExactDSGTrace (f : X × H → EReal) (A : H → H) (σ : H → EReal) (αmax : ℝ)
    (x : ℕ → X) (z y : ℕ → H) (c αseq s : ℕ → ℝ) : Prop :=
  0 ≤ c 0 ∧ ⊥ < dualFun f A σ (y 0) (c 0) ∧ 0 < αmax ∧ (∀ k, αseq k ∈ Ioo 0 αmax) ∧
    (∀ k, (x k, z k) ∈ exactLagMinimizerSet f A σ (y k) (c k)) ∧
    ((∀ k, z k ≠ 0 ∧ 0 < s k ∧
        IsDSGStep A σ (z k) (αseq k) (s k) (y k) (c k) (y (k + 1)) (c (k + 1))) ∨
      ∃ kbar : ℕ, (∀ k < kbar, z k ≠ 0 ∧ 0 < s k ∧
          IsDSGStep A σ (z k) (αseq k) (s k) (y k) (c k) (y (k + 1)) (c (k + 1))) ∧
        z kbar = 0 ∧ (∀ k ≥ kbar, x k = x kbar ∧ z k = 0 ∧ y k = y kbar ∧ c k = c kbar))

/-- Definitional unfolding of `IsExactDSGTrace`. -/
theorem isExactDSGTrace_def (f : X × H → EReal) (A : H → H) (σ : H → EReal) (αmax : ℝ)
    (x : ℕ → X) (z y : ℕ → H) (c αseq s : ℕ → ℝ) :
    IsExactDSGTrace f A σ αmax x z y c αseq s ↔
      0 ≤ c 0 ∧ ⊥ < dualFun f A σ (y 0) (c 0) ∧ 0 < αmax ∧ (∀ k, αseq k ∈ Ioo 0 αmax) ∧
        (∀ k, (x k, z k) ∈ exactLagMinimizerSet f A σ (y k) (c k)) ∧
        ((∀ k, z k ≠ 0 ∧ 0 < s k ∧
            IsDSGStep A σ (z k) (αseq k) (s k) (y k) (c k) (y (k + 1)) (c (k + 1))) ∨
          ∃ kbar : ℕ, (∀ k < kbar, z k ≠ 0 ∧ 0 < s k ∧
              IsDSGStep A σ (z k) (αseq k) (s k) (y k) (c k) (y (k + 1)) (c (k + 1))) ∧
            z kbar = 0 ∧
            (∀ k ≥ kbar, x k = x kbar ∧ z k = 0 ∧ y k = y kbar ∧ c k = c kbar)) := Iff.rfl

@[simp, grind =]
theorem isExactDSGTrace_iff {f : X × H → EReal} {A : H → H} {σ : H → EReal} {αmax : ℝ}
    {x : ℕ → X} {z y : ℕ → H} {c αseq s : ℕ → ℝ} :
    IsExactDSGTrace f A σ αmax x z y c αseq s ↔
      0 ≤ c 0 ∧ ⊥ < dualFun f A σ (y 0) (c 0) ∧ 0 < αmax ∧ (∀ k, αseq k ∈ Ioo 0 αmax) ∧
        (∀ k, (x k, z k) ∈ exactLagMinimizerSet f A σ (y k) (c k)) ∧
        ((∀ k, z k ≠ 0 ∧ 0 < s k ∧
            IsDSGStep A σ (z k) (αseq k) (s k) (y k) (c k) (y (k + 1)) (c (k + 1))) ∨
          ∃ kbar : ℕ, (∀ k < kbar, z k ≠ 0 ∧ 0 < s k ∧
              IsDSGStep A σ (z k) (αseq k) (s k) (y k) (c k) (y (k + 1)) (c (k + 1))) ∧
            z kbar = 0 ∧
            (∀ k ≥ kbar, x k = x kbar ∧ z k = 0 ∧ y k = y kbar ∧ c k = c kbar)) := Iff.rfl

end DSGDefinitions

/-! ### 2. Telescopic Step-2 estimates and Proposition 4.1 (characterization of dual convergence) -/

section DualSeqCharacterization

/-- Telescopic identity $y_{m + n} - y_m = -\sum_{j = 0}^{n - 1} s_{m + j} A(z_{m + j})$ along
Step-2 transitions. -/
theorem y_sub_eq_neg_sum_of_steps {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {A : H → H} {σ : H → EReal} {z y : ℕ → H} {c αseq s : ℕ → ℝ} (m n : ℕ)
    (hsteps : ∀ j < n, IsDSGStep A σ (z (m + j)) (αseq (m + j)) (s (m + j))
      (y (m + j)) (c (m + j)) (y (m + j + 1)) (c (m + j + 1))) :
    y (m + n) - y m = -∑ j ∈ Finset.range n, s (m + j) • A (z (m + j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih fun j hj ↦ hsteps j (Nat.lt_succ_of_lt hj)
    rw [← Nat.add_assoc, (hsteps n (Nat.lt_succ_self n)).1, Finset.sum_range_succ, neg_add]
    calc y (m + n) - s (m + n) • A (z (m + n)) - y m
        = (y (m + n) - y m) + -(s (m + n) • A (z (m + n))) := by abel
      _ = -∑ j ∈ Finset.range n, s (m + j) • A (z (m + j)) + -(s (m + n) • A (z (m + n))) := by
          rw [hprev]

/-- Telescopic identity
$c_{m + n} - c_m = \sum_{j = 0}^{n - 1} (\alpha_{m + j} + 1) s_{m + j} \sigma(z_{m + j})$ along
Step-2 transitions. -/
theorem c_sub_eq_sum_of_steps {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {A : H → H} {σ : H → EReal} (hσ_nn : ∀ w, 0 ≤ σ w) {z y : ℕ → H} {c αseq s : ℕ → ℝ} (m n : ℕ)
    (hsteps : ∀ j < n, 0 < αseq (m + j) + 1 ∧ 0 < s (m + j) ∧
      IsDSGStep A σ (z (m + j)) (αseq (m + j)) (s (m + j))
        (y (m + j)) (c (m + j)) (y (m + j + 1)) (c (m + j + 1))) :
    c (m + n) - c m =
      ∑ j ∈ Finset.range n, (αseq (m + j) + 1) * s (m + j) * (σ (z (m + j))).toReal := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih fun j hj ↦ hsteps j (Nat.lt_succ_of_lt hj)
    rcases hsteps n (Nat.lt_succ_self n) with ⟨hαn, hsn, hstepn⟩
    rcases (isDSGStep_iff_real hαn hsn (hσ_nn _)).mp hstepn with ⟨_, _, hcn⟩
    rw [← Nat.add_assoc, hcn, Finset.sum_range_succ]; linarith

/-- Telescopic norm estimate $\|y_{m + n} - y_m\| \le \sum_{j = 0}^{n - 1} s_{m + j}
\sigma(z_{m + j})$ under `IsNormBoundedBy A σ`. -/
theorem norm_y_sub_le_sum_of_steps {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ) (hσ_nn : ∀ w, 0 ≤ σ w)
    {z y : ℕ → H} {c αseq s : ℕ → ℝ} (m n : ℕ)
    (hsteps : ∀ j < n, 0 < αseq (m + j) + 1 ∧ 0 < s (m + j) ∧
      IsDSGStep A σ (z (m + j)) (αseq (m + j)) (s (m + j))
        (y (m + j)) (c (m + j)) (y (m + j + 1)) (c (m + j + 1))) :
    ‖y (m + n) - y m‖ ≤ ∑ j ∈ Finset.range n, s (m + j) * (σ (z (m + j))).toReal := by
  rw [y_sub_eq_neg_sum_of_steps m n fun j hj ↦ (hsteps j hj).2.2, norm_neg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  rcases hsteps j (Finset.mem_range.mp hj) with ⟨hαj, hsj, hstepj⟩
  rcases (isDSGStep_iff_real hαj hsj (hσ_nn _)).mp hstepj with ⟨htop, _, _⟩
  rw [norm_smul, Real.norm_of_nonneg hsj.le]
  refine mul_le_mul_of_nonneg_left ?_ hsj.le
  exact EReal.coe_le_coe_iff.mp (by
    rw [EReal.coe_toReal htop (ereal_ne_bot_of_nonneg (hσ_nn _))]
    exact isNormBoundedBy_iff.mp hA0 (z (m + j)))

/-- Along a stopping DSG run `IsDSGStopAt`, the stopping iterate $(x_{\bar k}, y_{\bar k},
c_{\bar k})$ is $\varepsilon$-optimal primal and dual, and the dual sequence is norm-bounded. -/
theorem isEpsOptimal_of_isDSGStopAt {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ) (hσ0 : σ 0 = 0) (hσ_nn : ∀ w, 0 ≤ σ w)
    {ε αmax : ℝ} {kbar : ℕ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hstop : IsDSGStopAt f A σ ε αmax kbar x z y c r αseq s) :
    IsEpsOptimalPrimal φ ε (x kbar) ∧ IsEpsOptimalDual (dualFun f A σ) ε (y kbar) (c kbar) ∧
      IsBounded (range fun k ↦ (y k, c k)) := by
  rcases isDSGStopAt_iff.mp hstop with
    ⟨_, hc0, _, _, hα, _, _, hmem, hpre, hzkbar, hrkbar, htail⟩
  have hckbar_ge : c 0 ≤ c kbar := by
    have hdiff := c_sub_eq_sum_of_steps (A := A) hσ_nn (y := y) 0 kbar fun j hj ↦ by
      simpa only [zero_add] using ⟨by linarith [(hα j).1], (hpre j hj).2.1, (hpre j hj).2.2⟩
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range kbar,
        (αseq (0 + j) + 1) * s (0 + j) * (σ (z (0 + j))).toReal :=
      Finset.sum_nonneg fun j hj ↦ mul_nonneg (mul_nonneg (by linarith [(hα (0 + j)).1])
        (hpre (0 + j) (by simpa using Finset.mem_range.mp hj)).2.1.le)
        (EReal.toReal_nonneg (hσ_nn (z (0 + j))))
    rw [zero_add] at hdiff
    exact sub_nonneg.mp (hdiff ▸ hsum_nn)
  have hmem0 : (x kbar, (0 : H)) ∈ approxLagMinimizerSet f A σ (r kbar) (y kbar) (c kbar) :=
    hzkbar ▸ hmem kbar le_rfl
  rcases isEpsOptimal_of_mem_approxLagMinimizerSet_zero_of_le hparam hA0 hσ0 hrkbar
    (hc0.trans hckbar_ge) hmem0 with ⟨hp, hd⟩
  have hsub : range (fun k ↦ (y k, c k)) ⊆
      image (fun k ↦ (y k, c k)) (Finset.range (kbar + 1)) := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ kbar
    · exact mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    · rcases htail k (le_of_not_ge hk) with ⟨_, _, hyk, hck⟩
      refine ⟨kbar, Finset.mem_range.mpr (Nat.lt_succ_self kbar), ?_⟩
      dsimp only; rw [hyk, hck]
  exact ⟨hp, hd, ((Finset.finite_toSet _).image _).isBounded.subset hsub⟩

/-- Monotonicity of the dual penalty sequence $(c_k)_{k \in \mathbb{N}}$ along an infinite DSG run,
together with finiteness $\sigma(z_k) < +\infty$ and strict positivity $c_k > 0$ for $k \ge 1$. -/
theorem c_mono_and_pos_of_isDSGRun {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} {A : H → H} {σ : H → EReal} (hσ : IsZeroUniqueMinimizer σ)
    {αmax : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq s) :
    Monotone c ∧ (∀ k, σ (z k) ≠ ⊤) ∧ ∀ k ≥ 1, 0 < c k := by
  rcases isDSGRun_iff.mp hrun with ⟨hc0, _, _, hα, _, _, _, hzne, hs, hsteps⟩
  have hσ_nn : ∀ w, 0 ≤ σ w := hσ.nonneg
  have hstep_real : ∀ k, σ (z k) ≠ ⊤ ∧
      c (k + 1) = c k + (αseq k + 1) * s k * (σ (z k)).toReal := fun k ↦ by
    rcases (isDSGStep_iff_real (by linarith [(hα k).1]) (hs k) (hσ_nn _)).mp (hsteps k) with
      ⟨htop, _, hc⟩
    exact ⟨htop, hc⟩
  have hmono : Monotone c := monotone_nat_of_le_succ fun k ↦ by
    rw [(hstep_real k).2]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by linarith [(hα k).1]) (hs k).le)
      (EReal.toReal_nonneg (hσ_nn _)))
  have hc1_pos : 0 < c 1 := by
    have hsz0 : 0 < (σ (z 0)).toReal := EReal.coe_pos.mp (by
      rw [EReal.coe_toReal (hstep_real 0).1 (ereal_ne_bot_of_nonneg (hσ_nn _))]
      exact (isZeroUniqueMinimizer_iff.mp hσ).2 (z 0) (hzne 0))
    rw [(hstep_real 0).2]
    exact add_pos_of_nonneg_of_pos hc0 (mul_pos (mul_pos (by linarith [(hα 0).1]) (hs 0)) hsz0)
  exact ⟨hmono, fun k ↦ (hstep_real k).1, fun k hk ↦ hc1_pos.trans_le (hmono hk)⟩

/-- If $(c_k)$ is norm-bounded along an infinite DSG run under `IsNormBoundedBy A σ`, then $(y_k)$
is also norm-bounded. -/
theorem isBounded_y_of_isBounded_c {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ)
    (hσ_nn : ∀ w, 0 ≤ σ w) {αmax : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq s) (hc_bdd : IsBounded (range c)) :
    IsBounded (range y) := by
  rcases isDSGRun_iff.mp hrun with ⟨_, _, _, hα, _, _, _, _, hs, hsteps⟩
  obtain ⟨Mc, hMc⟩ := isBounded_iff_forall_norm_le.mp hc_bdd
  refine isBounded_iff_forall_norm_le.mpr ⟨‖y 0‖ + (Mc + |c 0|), fun w hw ↦ ?_⟩
  rcases hw with ⟨k, rfl⟩
  have hstep_pack : ∀ j < k, 0 < αseq (0 + j) + 1 ∧ 0 < s (0 + j) ∧
      IsDSGStep A σ (z (0 + j)) (αseq (0 + j)) (s (0 + j))
        (y (0 + j)) (c (0 + j)) (y (0 + j + 1)) (c (0 + j + 1)) := fun j _ ↦
    ⟨by linarith [(hα (0 + j)).1], hs (0 + j), hsteps (0 + j)⟩
  have hy_le := norm_y_sub_le_sum_of_steps hA0 hσ_nn 0 k hstep_pack
  have hc_eq := c_sub_eq_sum_of_steps (A := A) hσ_nn (y := y) 0 k hstep_pack
  rw [zero_add] at hy_le hc_eq
  have hsum_le : ∑ j ∈ Finset.range k, s (0 + j) * (σ (z (0 + j))).toReal ≤
      ∑ j ∈ Finset.range k, (αseq (0 + j) + 1) * s (0 + j) * (σ (z (0 + j))).toReal :=
    Finset.sum_le_sum fun j _ ↦ by
      have hnn : 0 ≤ s (0 + j) * (σ (z (0 + j))).toReal :=
        mul_nonneg (hs (0 + j)).le (EReal.toReal_nonneg (hσ_nn (z (0 + j))))
      nlinarith [(hα (0 + j)).1]
  have hck_norm : |c k| ≤ Mc := by simpa only [Real.norm_eq_abs] using hMc (c k) (mem_range_self k)
  have hdiff_le : c k - c 0 ≤ Mc + |c 0| := by linarith [le_abs_self (c k), neg_abs_le (c 0)]
  have hnorm_sub : ‖y k - y 0‖ ≤ Mc + |c 0| :=
    hy_le.trans (hsum_le.trans (hc_eq.symm.trans_le hdiff_le))
  calc ‖y k‖ = ‖y 0 + (y k - y 0)‖ := by abel_nf
    _ ≤ ‖y 0‖ + ‖y k - y 0‖ := norm_add_le _ _
    _ ≤ ‖y 0‖ + (Mc + |c 0|) := by linarith

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Five-way characterization of dual sequence convergence for DSG.** Let $\{(x_k, z_k)\}$ and
$\{(y_k, c_k)\}$ be generated by an infinite DSG run in a Hilbert space $H$, assuming
`IsNormBoundedBy A σ` and $\sigma \ge 0$. Then the following five statements are equivalent:
1. `IsBounded (range fun k ↦ (y k, c k))`,
2. `Summable (fun k ↦ s k * (σ (z k)).toReal)`,
3. `∃ p : H × ℝ, Tendsto (fun k ↦ (y k, c k)) atTop (𝓝 p)`,
4. `CauchySeq c`,
5. `IsBounded (range c)`. -/
theorem dualSeq_convergence_tfae {f : X × H → EReal} {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hσ_nn : ∀ w, 0 ≤ σ w)
    {αmax : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq s) :
    List.TFAE [
      IsBounded (range fun k ↦ (y k, c k)),
      Summable (fun k ↦ s k * (σ (z k)).toReal),
      ∃ p : H × ℝ, Tendsto (fun k ↦ (y k, c k)) atTop (𝓝 p),
      CauchySeq c,
      IsBounded (range c)] := by
  rcases isDSGRun_iff.mp hrun with ⟨_, _, _, hα, _, _, _, _, hs, hsteps⟩
  have hterm_nn : ∀ k, 0 ≤ s k * (σ (z k)).toReal :=
    fun k ↦ mul_nonneg (hs k).le (EReal.toReal_nonneg (hσ_nn _))
  have hstep_pack : ∀ m n j, j < n → 0 < αseq (m + j) + 1 ∧ 0 < s (m + j) ∧
      IsDSGStep A σ (z (m + j)) (αseq (m + j)) (s (m + j))
        (y (m + j)) (c (m + j)) (y (m + j + 1)) (c (m + j + 1)) := fun m _ j _ ↦
    ⟨by linarith [(hα (m + j)).1], hs (m + j), hsteps (m + j)⟩
  have h12 : IsBounded (range fun k ↦ (y k, c k)) →
      Summable (fun k ↦ s k * (σ (z k)).toReal) := fun hbdd ↦ by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
    refine summable_of_sum_range_le (c := M - c 0) hterm_nn fun n ↦ ?_
    have hc_eq := c_sub_eq_sum_of_steps (A := A) hσ_nn (y := y) 0 n (hstep_pack 0 n)
    simp only [zero_add] at hc_eq
    have hle_sum : ∑ j ∈ Finset.range n, s j * (σ (z j)).toReal ≤ c n - c 0 :=
      (Finset.sum_le_sum fun j _ ↦ by
        have hnn := hterm_nn j; nlinarith [(hα j).1]).trans_eq hc_eq.symm
    have hcn : |c n| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact (norm_snd_le (y n, c n)).trans (hM (y n, c n) (mem_range_self n))
    linarith [le_abs_self (c n)]
  have h25 : Summable (fun k ↦ s k * (σ (z k)).toReal) → IsBounded (range c) := fun hsum ↦ by
    let S : ℝ := ∑' k, s k * (σ (z k)).toReal
    refine isBounded_iff_forall_norm_le.mpr ⟨|c 0| + (αmax + 1) * S, fun v hv ↦ ?_⟩
    rcases hv with ⟨k, rfl⟩
    have hc_eq := c_sub_eq_sum_of_steps (A := A) hσ_nn (y := y) 0 k (hstep_pack 0 k)
    have hc_eq' : c k - c 0 = ∑ j ∈ Finset.range k, (αseq j + 1) * s j * (σ (z j)).toReal := by
      simpa only [zero_add] using hc_eq
    have h0_le : c 0 ≤ c k := sub_nonneg.mp (hc_eq' ▸ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (by linarith [(hα j).1]) (hs j).le) (EReal.toReal_nonneg (hσ_nn _)))
    have h1 : ∑ j ∈ Finset.range k, (αseq j + 1) * s j * (σ (z j)).toReal ≤
        (αmax + 1) * ∑ j ∈ Finset.range k, s j * (σ (z j)).toReal := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ by have hnn := hterm_nn j; nlinarith [(hα j).2]
    have h2 : ∑ j ∈ Finset.range k, s j * (σ (z j)).toReal ≤ S :=
      hsum.sum_le_tsum (Finset.range k) fun j _ ↦ hterm_nn j
    have hck_le : c k - c 0 ≤ (αmax + 1) * S := hc_eq'.trans_le
      (h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith [(hα 0).1, (hα 0).2])))
    have hmul_nn : 0 ≤ (αmax + 1) * S :=
      mul_nonneg (by linarith [(hα 0).1, (hα 0).2]) (tsum_nonneg hterm_nn)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le (c 0), le_abs_self (c 0)]
  have h54 : IsBounded (range c) → CauchySeq c := fun hc_bdd ↦ by
    have hmono : Monotone c := monotone_nat_of_le_succ fun k ↦ by
      rcases (isDSGStep_iff_real (by linarith [(hα k).1]) (hs k) (hσ_nn _)).mp (hsteps k) with
        ⟨_, _, hck⟩
      rw [hck]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by linarith [(hα k).1]) (hs k).le)
        (EReal.toReal_nonneg (hσ_nn _)))
    exact (tendsto_atTop_ciSup hmono hc_bdd.bddAbove).cauchySeq
  have h43 : CauchySeq c → ∃ p : H × ℝ, Tendsto (fun k ↦ (y k, c k)) atTop (𝓝 p) := fun hc_cau ↦ by
    have hy_cau : CauchySeq y := by
      rw [Metric.cauchySeq_iff] at hc_cau ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hc_cau ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hbound : ∀ a b : ℕ, a ≤ b → dist (y b) (y a) ≤ dist (c b) (c a) := fun a b hab ↦ by
        let d := b - a
        have hb : b = a + d := (Nat.add_sub_of_le hab).symm
        rw [hb, dist_eq_norm, Real.dist_eq]
        have hy_le := norm_y_sub_le_sum_of_steps hA0 hσ_nn a d (hstep_pack a d)
        have hc_eq := c_sub_eq_sum_of_steps (A := A) hσ_nn (y := y) a d (hstep_pack a d)
        have hsum_le : ∑ j ∈ Finset.range d, s (a + j) * (σ (z (a + j))).toReal ≤
            ∑ j ∈ Finset.range d, (αseq (a + j) + 1) * s (a + j) * (σ (z (a + j))).toReal :=
          Finset.sum_le_sum fun j _ ↦ by have hnn := hterm_nn (a + j); nlinarith [(hα (a + j)).1]
        have hdiff_nn : 0 ≤ c (a + d) - c a :=
          hc_eq ▸ (Finset.sum_nonneg fun j _ ↦ hterm_nn (a + j)).trans hsum_le
        rw [abs_of_nonneg hdiff_nn]
        exact hy_le.trans (hsum_le.trans_eq hc_eq.symm)
      rcases le_total m n with hmn | hnm
      · rw [dist_comm]; exact (hbound m n hmn).trans_lt (by rw [dist_comm]; exact hN m hm n hn)
      · exact (hbound n m hnm).trans_lt (hN m hm n hn)
    obtain ⟨ybar, hybar⟩ := cauchySeq_tendsto_of_complete hy_cau
    obtain ⟨cbar, hcbar⟩ := cauchySeq_tendsto_of_complete hc_cau
    exact ⟨(ybar, cbar), hybar.prodMk_nhds hcbar⟩
  have h31 : (∃ p : H × ℝ, Tendsto (fun k ↦ (y k, c k)) atTop (𝓝 p)) →
      IsBounded (range fun k ↦ (y k, c k)) := by
    rintro ⟨p, hp⟩; exact isBounded_range_of_tendsto _ hp
  tfae_have 1 → 2 := h12
  tfae_have 2 → 5 := h25
  tfae_have 5 → 4 := h54
  tfae_have 4 → 3 := h43
  tfae_have 3 → 1 := h31
  tfae_finish

/-- Equivalence (a) $\leftrightarrow$ (b) of Proposition 4.1: the dual sequence is bounded iff
$\sum_k s_k \sigma(z_k) < +\infty$. -/
theorem isBounded_dualSeq_iff_summable {f : X × H → EReal} {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hσ_nn : ∀ w, 0 ≤ σ w)
    {αmax : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq s) :
    IsBounded (range fun k ↦ (y k, c k)) ↔ Summable (fun k ↦ s k * (σ (z k)).toReal) :=
  (dualSeq_convergence_tfae hA0 hσ_nn hrun).out 1 2

/-- Equivalence (a) $\leftrightarrow$ (c) of Proposition 4.1: the dual sequence is bounded iff it
converges strongly in $H \times \mathbb{R}$. -/
theorem isBounded_dualSeq_iff_exists_tendsto {f : X × H → EReal} {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hσ_nn : ∀ w, 0 ≤ σ w)
    {αmax : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq s) :
    IsBounded (range fun k ↦ (y k, c k)) ↔
      ∃ p : H × ℝ, Tendsto (fun k ↦ (y k, c k)) atTop (𝓝 p) :=
  (dualSeq_convergence_tfae hA0 hσ_nn hrun).out 1 3

/-- Equivalence (a) $\leftrightarrow$ (d) of Proposition 4.1: the dual sequence is bounded iff
$(c_k)$ is Cauchy. -/
theorem isBounded_dualSeq_iff_cauchySeq_c {f : X × H → EReal} {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hσ_nn : ∀ w, 0 ≤ σ w)
    {αmax : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq s) :
    IsBounded (range fun k ↦ (y k, c k)) ↔ CauchySeq c :=
  (dualSeq_convergence_tfae hA0 hσ_nn hrun).out 1 4

/-- Equivalence (a) $\leftrightarrow$ (e) of Proposition 4.1: the dual sequence is bounded iff
$(c_k)$ is bounded. -/
theorem isBounded_dualSeq_iff_isBounded_c {f : X × H → EReal} {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hσ_nn : ∀ w, 0 ≤ σ w)
    {αmax : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq s) :
    IsBounded (range fun k ↦ (y k, c k)) ↔ IsBounded (range c) :=
  (dualSeq_convergence_tfae hA0 hσ_nn hrun).out 1 5

end DualSeqCharacterization

end Papers.arxiv_2302_02072
