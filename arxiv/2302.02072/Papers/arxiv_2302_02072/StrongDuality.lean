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

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2302_02072.DualProperties

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.EReal.Operations
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Strong Duality and Approximate Superdifferentials

This module formalizes Lemma 3.1, Theorem 3.1, Definitions 3.6–3.7, Remark 3.4, and Proposition 3.3
from Section 3.2 of Regina S. Burachik and Xuemei Liu, *"An Inexact Deflected Subgradient Algorithm
in Infinite Dimensional spaces"* (`arXiv:2302.02072v1`), under standard Lean axioms, together with
an $\ell^2(\mathbb{N})$ counterexample clarifying the $c = 0$ boundary behavior in
Proposition 3.3(i) when $\sigma$ takes $+\infty$.

## Main declarations

* Sequential Lagrangian approximations and strong duality: `lagrangianApprox`,
  `exists_minimizer_seq_lagrangianApprox`, `strongDuality`.
* Approximate optimality, $r$-superdifferentials, and $r$-minimizers: `rSuperdiff`,
  `IsEpsOptimalPrimal`, `IsEpsOptimalDual`, `isEpsOptimalDual_iff_add`, `approxLagMinimizerSet`,
  `augLagPhi`, `approxLagMinimizerSet_nonempty`,
  `sigma_ne_top_of_mem_approxLagMinimizerSet_of_pos`, `dualFun_le_add_subgrad`,
  `mem_rSuperdiff_dualFun_of_mem_approxLagMinimizerSet`, `mem_rSuperdiff_dualFun_of_pos`,
  `exists_mem_approxLagMinimizerSet_sigma_eq_top_lp2`,
  `isEpsOptimal_of_mem_approxLagMinimizerSet_zero`,
  `isEpsOptimal_of_mem_approxLagMinimizerSet_zero_of_le`.

## Source correspondence

* `main.tex`, `\label{lem:seq_Lagrn}` (Lemma 3.1) and
  `\label{th:StrongDual}` (Theorem 3.1): `lagrangianApprox`,
  `exists_minimizer_seq_lagrangianApprox`, `strongDuality`.
* `main.tex`, `\label{rSupDiff}` (Definition 3.6),
  `\label{def:aprrox_Lagn}` (Definition 3.7), `\label{step1a}` (Remark 3.4), and `\label{gradz0}`
  (Proposition 3.3): `rSuperdiff`, `IsEpsOptimalPrimal`, `IsEpsOptimalDual`,
  `approxLagMinimizerSet`, `augLagPhi`, `approxLagMinimizerSet_nonempty`,
  `sigma_ne_top_of_mem_approxLagMinimizerSet_of_pos`, `dualFun_le_add_subgrad`,
  `mem_rSuperdiff_dualFun_of_mem_approxLagMinimizerSet`, `mem_rSuperdiff_dualFun_of_pos`,
  `isEpsOptimal_of_mem_approxLagMinimizerSet_zero`,
  `isEpsOptimal_of_mem_approxLagMinimizerSet_zero_of_le`.

## Formalization Notes

* In `arXiv:2302.02072v1`, Proposition 3.3(i) asserts that for every
  $(\hat x, \hat z) \in X_r(\hat y, \hat c)$ and $r \ge 0$,
  $(-A(\hat z), \sigma(\hat z)) \in \partial_r q(\hat y, \hat c) \subseteq H \times \mathbb{R}$.
  When $\hat c = 0$ and $\sigma$ takes $+\infty$ (e.g. $\sigma = \delta_{\{0\}}$),
  $0 \cdot (+\infty) = 0$ allows $(0, e_0) \in X_0(0, 0)$ on $X = H = \ell^2(\mathbb{N})$ under all
  standing assumptions, while $\sigma(e_0) = +\infty$ and $\partial_0 q(0, 0) = \emptyset$
  (`exists_mem_approxLagMinimizerSet_sigma_eq_top_lp2`). The inclusion holds whenever
  $\sigma(\hat z) < +\infty$ (`mem_rSuperdiff_dualFun_of_mem_approxLagMinimizerSet`) and
  automatically whenever $\hat c > 0$ and $q(\hat y, \hat c) < +\infty$
  (`sigma_ne_top_of_mem_approxLagMinimizerSet_of_pos`, `mem_rSuperdiff_dualFun_of_pos`), covering
  all iterates of Algorithm 4.1. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_02072

open Bornology Filter Function Metric Set Topology
open scoped ENNReal InnerProductSpace

private lemma ereal_ne_bot_of_nonneg {x : EReal} (hx : 0 ≤ x) : x ≠ ⊥ :=
  (lt_of_lt_of_le (EReal.bot_lt_coe 0) (by simpa only [EReal.coe_zero] using hx)).ne'

private lemma ereal_sub_coe_add_mul_ne_top {a d : EReal} {m c : ℝ}
    (ha : a ≠ ⊥) (hd : 0 ≤ d) (hc : 0 < c) (htop : a - (m : EReal) + (c : EReal) * d ≠ ⊤) :
    d ≠ ⊤ ∧ d ≠ ⊥ ∧ a ≠ ⊤ := by
  have hd_bot : d ≠ ⊥ := ereal_ne_bot_of_nonneg hd
  refine ⟨fun hs ↦ htop ?_, hd_bot, fun hf ↦ htop ?_⟩
  · rw [hs, EReal.coe_mul_top_of_pos hc, sub_eq_add_neg, ← EReal.coe_neg]
    exact EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨ha, EReal.coe_ne_bot _⟩)
  · rw [hf, EReal.top_sub_coe, EReal.top_add_of_ne_bot
      (ereal_ne_bot_of_nonneg (EReal.mul_nonneg (EReal.coe_nonneg.mpr hc.le) hd))]

/-! ### 1. Sequential Lagrangian approximations and strong duality -/

section LagApproxDef

variable {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The $n$-th Lagrangian approximation $\gamma_n(z) = \beta(z) - \langle A(z), \bar y \rangle
+ n\,\sigma(z)$ associated with $\bar y \in H$ and $n \in \mathbb{N}$. -/
noncomputable def lagrangianApprox (f : X × H → EReal) (A : H → H) (σ : H → EReal)
    (ybar : H) (n : ℕ) (z : H) : EReal :=
  perturbationFun f z - ((inner ℝ (A z) ybar : ℝ) : EReal) + (n : EReal) * σ z

/-- Definitional equality for `lagrangianApprox`. -/
theorem lagrangianApprox_def (f : X × H → EReal) (A : H → H) (σ : H → EReal)
    (ybar : H) (n : ℕ) (z : H) : lagrangianApprox f A σ ybar n z =
      perturbationFun f z - ((inner ℝ (A z) ybar : ℝ) : EReal) + (n : EReal) * σ z := by rfl

@[simp, grind =]
theorem lagrangianApprox_apply (f : X × H → EReal) (A : H → H) (σ : H → EReal)
    (ybar : H) (n : ℕ) (z : H) : lagrangianApprox f A σ ybar n z =
      perturbationFun f z - ((inner ℝ (A z) ybar : ℝ) : EReal) + (n : EReal) * σ z := by rfl

end LagApproxDef

section StrongDuality

private lemma tendsto_const_div_sub_atTop {C : ℝ} (hC : 0 ≤ C) {nbar : ℕ}
    {μ : ℕ → ℕ} (hμ : StrictMono μ) :
    Tendsto (fun j : ℕ ↦ C / ((μ j - nbar : ℕ) : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
  refine ⟨nbar + M + 1, fun j hj ↦ ?_⟩
  have hj_μ : nbar + M + 1 ≤ μ j := hj.trans (hμ.id_le j)
  have hden_pos : (0 : ℝ) < ((μ j - nbar : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC hden_pos.le)]
  have hlt : C / ε < ((μ j - nbar : ℕ) : ℝ) :=
    hM.trans_le (by exact_mod_cast (Nat.le_succ M).trans (by omega : M + 1 ≤ μ j - nbar))
  exact (div_lt_iff₀ hden_pos).mpr (((div_lt_iff₀ hε).mp hlt).trans_eq (mul_comm _ _))

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma iInf_lagrangianApprox_eq_dualFun {f : X × H → EReal}
    (hf : IsProperWeakLevelCompact f) (A : H → H) (σ : H → EReal) (ybar : H) (n : ℕ) :
    (⨅ z : H, lagrangianApprox f A σ ybar n z) = dualFun f A σ ybar (n : ℝ) := by
  rw [dualFun_eq_iInf_perturbationFun hf A σ ybar (n : ℝ), EReal.coe_natCast]; rfl

private lemma isSeqWeakLsc_lagrangianApprox {f : X × H → EReal} (hf : IsProperWeakLevelCompact f)
    {A : H → H} (hA1 : IsInnerWeakUsc A) {σ : H → EReal} (hσ_lsc : IsWeakLsc σ)
    (ybar : H) (n : ℕ) : IsSeqWeakLsc (lagrangianApprox f A σ ybar n) := by
  rcases isProperWeakLevelCompact_iff.mp hf with ⟨_, hf_lsc, hf_wlc⟩
  have h3 : IsSeqWeakLsc (fun z : H ↦ (n : EReal) * σ z) := by
    simpa only [EReal.coe_natCast] using
      hσ_lsc.isSeqWeakLsc.const_mul_of_nonneg (Nat.cast_nonneg (α := ℝ) n)
  have heq : lagrangianApprox f A σ ybar n =
      fun z ↦ (perturbationFun f z + -((inner ℝ (A z) ybar : ℝ) : EReal)) + (n : EReal) * σ z := by
    ext z; simp [sub_eq_add_neg]
  rw [heq]
  exact ((seqWeakLsc_perturbationFun hf_lsc hf_wlc).add
    (hA1.isWeakLsc_neg_inner ybar).isSeqWeakLsc).add h3

private lemma sigma_bound_of_lagrangianApprox_le {f : X × H → EReal}
    (hf : IsProperWeakLevelCompact f) (A : H → H) {σ : H → EReal} (hσ_nn : ∀ z, 0 ≤ σ z)
    (ybar : H) {nbar n : ℕ} (hnbar_pos : 1 ≤ nbar) (hnn : nbar < n) {snbar b : ℝ}
    (hsnbar : (snbar : EReal) ≤ ⨅ z : H, lagrangianApprox f A σ ybar nbar z)
    {z : H} (hz : lagrangianApprox f A σ ybar n z ≤ (b : EReal)) :
    σ z ≠ ⊤ ∧ σ z ≠ ⊥ ∧ (σ z).toReal ≤ (b - snbar) / ((n - nbar : ℕ) : ℝ) := by
  rcases isProperWeakLevelCompact_iff.mp hf with ⟨hf_prop, hf_lsc, hf_wlc⟩
  have hβ_bot : perturbationFun f z ≠ ⊥ := (bot_lt_perturbationFun hf_prop hf_lsc hf_wlc z).ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hnbar_pos.trans hnn.le))
  have hne_top : perturbationFun f z - ((inner ℝ (A z) ybar : ℝ) : EReal) +
      ((n : ℝ) : EReal) * σ z ≠ ⊤ := by
    rw [EReal.coe_natCast, ← lagrangianApprox_apply]
    exact (lt_of_le_of_lt hz (EReal.coe_lt_top b)).ne
  rcases ereal_sub_coe_add_mul_ne_top hβ_bot (hσ_nn z) hn_pos hne_top with
    ⟨hσ_top, hσ_bot, hβ_top⟩
  lift perturbationFun f z to ℝ using ⟨hβ_top, hβ_bot⟩ with βz hβz
  let sz : ℝ := (σ z).toReal
  have hσ_coe : (sz : EReal) = σ z := EReal.coe_toReal hσ_top hσ_bot
  have hle_n : βz - inner ℝ (A z) ybar + (n : ℝ) * sz ≤ b := by
    have hz' := hz
    rwa [lagrangianApprox_apply, ← hβz, ← hσ_coe, ← EReal.coe_natCast, ← EReal.coe_mul,
      ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hz'
  have hle_nbar : snbar ≤ βz - inner ℝ (A z) ybar + (nbar : ℝ) * sz := by
    have h := hsnbar.trans (iInf_le (lagrangianApprox f A σ ybar nbar) z)
    rwa [lagrangianApprox_apply, ← hβz, ← hσ_coe, ← EReal.coe_natCast, ← EReal.coe_mul,
      ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  refine ⟨hσ_top, hσ_bot, (le_div_iff₀ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnn))).mpr ?_⟩
  rw [Nat.cast_sub hnn.le]; linarith

variable [CompleteSpace H]

/-- **Existence and weak convergence of sequential Lagrangian minimizers.** Under `(H0)`, `(H2)`,
`(A_0)`–`(A_1)`, `IsAugmentingCondCoercive σ Kσ`, and $q(\bar y, \bar c) > -\infty$
($\bar c \ge 0$), there exist a norm-bounded sequence $(v_n)$ in $H$ and $n_0 \in \mathbb{N}$ such
that $v_n$ minimizes $\gamma_n$ for all $n \ge n_0$ and $v_n \rightharpoonup 0$ weakly in $H$. -/
theorem exists_minimizer_seq_lagrangianApprox {φ : X → EReal} {f : X × H → EReal}
    (hparam : IsDualizingParam φ f) (hH0 : IsProperWeakLsc φ) (hH2 : IsProperWeakLevelCompact f)
    {A : H → H} {σ : H → EReal} {Kσ : ℝ} (hA0 : IsNormBoundedBy A σ) (hA1 : IsInnerWeakUsc A)
    (hσ : IsAugmentingCondCoercive σ Kσ) {ybar : H} {cbar : ℝ} (hcbar : 0 ≤ cbar)
    (hqbar : ⊥ < dualFun f A σ ybar cbar) :
    ∃ (v : ℕ → H) (n₀ : ℕ),
      (∀ n ≥ n₀, lagrangianApprox f A σ ybar n (v n) = ⨅ z : H, lagrangianApprox f A σ ybar n z) ∧
        IsBounded (range v) ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H (v n)) atTop (𝓝 (toWeakSpace ℝ H 0)) := by
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  rcases isAugmentingCondCoercive_iff.mp hσ with ⟨_, hσ_lsc, hKσ, hσ_bdd, hσ_zero⟩
  have hσ0 : σ 0 = 0 := (isZeroUniqueMinimizer_iff.mp hσ_zero).1
  have hσ_nn : ∀ z, 0 ≤ σ z := hσ_zero.nonneg
  let nbar : ℕ := Nat.floor cbar + 1
  have hnbar_pos : 1 ≤ nbar := Nat.succ_pos _
  have hcbar_le : cbar ≤ (nbar : ℝ) := ((Nat.floor_lt hcbar).mp (Nat.lt_succ_self _)).le
  let s : ℕ → EReal := fun n ↦ ⨅ z : H, lagrangianApprox f A σ ybar n z
  have hs_eq : ∀ n, s n = dualFun f A σ ybar (n : ℝ) :=
    iInf_lagrangianApprox_eq_dualFun hH2 A σ ybar
  have hsnbar_gt_bot : ⊥ < s nbar :=
    hqbar.trans_le ((dualFun_mono_right f A hσ_nn ybar hcbar_le).trans_eq (hs_eq nbar).symm)
  have hmp_lt_top : primalValue φ < ⊤ := primalValue_lt_top (isProperWeakLsc_iff.mp hH0).1
  have hs_le_mp : ∀ n, s n ≤ primalValue φ := fun n ↦
    (hs_eq n).trans_le (dualFun_le_primalValue hparam hA0 hσ0 ybar (n : ℝ))
  let sbar : ℝ := (primalValue φ).toReal
  have hsbar_coe : (sbar : EReal) = primalValue φ :=
    EReal.coe_toReal hmp_lt_top.ne (hsnbar_gt_bot.trans_le (hs_le_mp nbar)).ne'
  let snbar : ℝ := (s nbar).toReal
  have hsnbar_coe : (snbar : EReal) = s nbar :=
    EReal.coe_toReal (lt_of_le_of_lt (hs_le_mp nbar) hmp_lt_top).ne hsnbar_gt_bot.ne'
  have hsnbar_le_sbar : snbar ≤ sbar :=
    EReal.coe_le_coe_iff.mp (by rw [hsnbar_coe, hsbar_coe]; exact hs_le_mp nbar)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((sbar - snbar + 1) / Kσ)
  have hm₀_pos : 1 ≤ m₀ :=
    Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_trans (div_pos (by linarith) hKσ) hm₀))
  let n₀ : ℕ := nbar + m₀
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hσ_bdd
  let B₀ : Set H := Metric.closedBall 0 (max R 0)
  have hB₀_seq : IsWeaklySeqCompact B₀ := isWeaklyCompact_iff_isWeaklySeqCompact.mp
    (isWeaklyCompact_of_isBounded_isClosed_convex hrefl isBounded_closedBall isClosed_closedBall
      (convex_closedBall 0 (max R 0)))
  have hex_vn : ∀ n : ℕ, ∃ vn ∈ B₀, n₀ ≤ n → lagrangianApprox f A σ ybar n vn = s n := fun n ↦ by
    by_cases hn : n₀ ≤ n
    · have hnn : nbar < n := by omega
      have hsn_ge : s nbar ≤ s n := by
        rw [hs_eq nbar, hs_eq n]; exact dualFun_mono_right f A hσ_nn ybar (Nat.cast_le.mpr hnn.le)
      let sn : ℝ := (s n).toReal
      have hsn_coe : (sn : EReal) = s n := EReal.coe_toReal
        (lt_of_le_of_lt (hs_le_mp n) hmp_lt_top).ne (hsnbar_gt_bot.trans_le hsn_ge).ne'
      have hsn_le_sbar : sn ≤ sbar :=
        EReal.coe_le_coe_iff.mp (by rw [hsn_coe, hsbar_coe]; exact hs_le_mp n)
      have hex_w : ∀ k : ℕ, ∃ z : H,
          lagrangianApprox f A σ ybar n z < ((sn + 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal) :=
        fun k ↦ iInf_lt_iff.mp (by
          change s n < ((sn + 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal)
          rw [← hsn_coe, EReal.coe_lt_coe_iff]
          linarith [one_div_pos.mpr (Nat.cast_pos (α := ℝ).mpr (Nat.succ_pos k))])
      choose w hw using hex_w
      have hw_B₀ : ∀ k : ℕ, w k ∈ B₀ := fun k ↦ by
        have hk1 : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_left 1 k) (by positivity)
        have hwk_le : lagrangianApprox f A σ ybar n (w k) ≤ ((sbar + 1 : ℝ) : EReal) :=
          (hw k).le.trans (EReal.coe_le_coe_iff.mpr (by linarith))
        have hbnd := sigma_bound_of_lagrangianApprox_le hH2 A hσ_nn ybar hnbar_pos hnn
          hsnbar_coe.le hwk_le
        have hm₀_r : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_pos
        have h1 : (sbar + 1 - snbar) / ((n - nbar : ℕ) : ℝ) ≤ (sbar - snbar + 1) / (m₀ : ℝ) := by
          rw [show sbar + 1 - snbar = sbar - snbar + 1 by ring]
          exact div_le_div_of_nonneg_left (by linarith) hm₀_r (by exact_mod_cast (by omega))
        have hdiv_lt : (sbar + 1 - snbar) / ((n - nbar : ℕ) : ℝ) < Kσ :=
          h1.trans_lt ((div_lt_iff₀ hm₀_r).mpr (((div_lt_iff₀ hKσ).mp hm₀).trans_eq (mul_comm _ _)))
        have hw_sub : w k ∈ sublevelSet σ Kσ := mem_sublevelSet_iff.mpr (by
          rw [← EReal.coe_toReal hbnd.1 hbnd.2.1]
          exact EReal.coe_le_coe_iff.mpr (hbnd.2.2.trans hdiv_lt.le))
        exact mem_closedBall_zero_iff.mpr ((hR (w k) hw_sub).trans (le_max_left R 0))
      obtain ⟨vn, hvn_B₀, ρ, hρ, hw_lim⟩ := isWeaklySeqCompact_iff_subseq.mp hB₀_seq w hw_B₀
      refine ⟨vn, hvn_B₀, fun _ ↦ le_antisymm ?_ (iInf_le _ vn)⟩
      have hlsc := isSeqWeakLsc_iff.mp (isSeqWeakLsc_lagrangianApprox hH2 hA1 hσ_lsc ybar n) hw_lim
      have hinv : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((ρ j + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        simpa only [Nat.sub_zero] using
          tendsto_const_div_sub_atTop zero_le_one (nbar := 0) (μ := fun j ↦ ρ j + 1)
            (fun i j hij ↦ Nat.add_lt_add_right (hρ hij) 1)
      have hrhs_lim :
          Tendsto (fun j : ℕ ↦ ((sn + 1 / ((ρ j + 1 : ℕ) : ℝ) : ℝ) : EReal)) atTop (𝓝 (s n)) := by
        rw [← hsn_coe]
        exact continuous_coe_real_ereal.continuousAt.tendsto.comp
          (by simpa only [add_zero] using tendsto_const_nhds.add hinv)
      exact hlsc.trans ((liminf_le_liminf (Eventually.of_forall fun j ↦ (hw (ρ j)).le)).trans_eq
        hrhs_lim.liminf_eq)
    · exact ⟨0, mem_closedBall_zero_iff.mpr (by simp), fun h ↦ absurd h hn⟩
  choose v hv_B₀ hv_min using hex_vn
  have hv_bdd : IsBounded (range v) := isBounded_closedBall.subset (range_subset_iff.mpr hv_B₀)
  refine ⟨v, n₀, hv_min, hv_bdd, ?_⟩
  by_contra hnot
  rw [Filter.Tendsto, Filter.le_def] at hnot; push Not at hnot
  obtain ⟨V, hV_nhds, hV_not⟩ := hnot
  obtain ⟨φ_sub, hφ_sub, hφ_notMem⟩ :=
    Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp hV_not)
  obtain ⟨vlim, ψ_sub, hψ_sub, hvlim⟩ := exists_weakly_convergent_subseq_of_isBounded hrefl
    (hv_bdd.subset (range_comp_subset_range φ_sub v))
  let μ : ℕ → ℕ := fun j ↦ φ_sub (ψ_sub j)
  have hμ : StrictMono μ := hφ_sub.comp hψ_sub
  have hσ_ev : ∀ᶠ j in atTop,
      σ (v (μ j)) ≤ (((sbar - snbar) / ((μ j - nbar : ℕ) : ℝ) : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop n₀] with j hj
    have hj_μ : n₀ ≤ μ j := hj.trans (hμ.id_le j)
    have hle_sbar : lagrangianApprox f A σ ybar (μ j) (v (μ j)) ≤ (sbar : EReal) := by
      rw [hv_min (μ j) hj_μ, hsbar_coe]; exact hs_le_mp (μ j)
    have hbnd := sigma_bound_of_lagrangianApprox_le hH2 A hσ_nn ybar hnbar_pos (by omega)
      hsnbar_coe.le hle_sbar
    rw [← EReal.coe_toReal hbnd.1 hbnd.2.1]; exact EReal.coe_le_coe_iff.mpr hbnd.2.2
  have hlim_zero : Tendsto (fun j : ℕ ↦ (((sbar - snbar) / ((μ j - nbar : ℕ) : ℝ) : ℝ) : EReal))
      atTop (𝓝 (0 : EReal)) := by
    rw [← EReal.coe_zero]
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp
      (tendsto_const_div_sub_atTop (sub_nonneg.mpr hsnbar_le_sbar) hμ)
  have hvlim_eq : vlim = 0 := hσ_zero.eq_zero_of_le_zero
    ((hσ_lsc.le_liminf_of_tendsto hvlim).trans
      ((liminf_le_liminf hσ_ev).trans_eq hlim_zero.liminf_eq))
  rw [hvlim_eq] at hvlim
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hvlim.eventually hV_nhds)
  exact hφ_notMem (ψ_sub j₀) (hj₀ j₀ le_rfl)

/-- **Strong duality (zero duality gap) for the general augmented Lagrangian framework.** Under
`IsDualizingParam φ f`, `IsProperWeakLsc φ`, `IsProperWeakLevelCompact f`, `IsNormBoundedBy A σ`,
`IsInnerWeakUsc A`, `IsAugmentingCondCoercive σ Kσ`, and $q(\bar y, \bar c) > -\infty$
($\bar c \ge 0$), the primal and dual optimal values coincide: $M_P = M_D$. -/
theorem strongDuality {φ : X → EReal} {f : X × H → EReal}
    (hparam : IsDualizingParam φ f) (hH0 : IsProperWeakLsc φ) (hH2 : IsProperWeakLevelCompact f)
    {A : H → H} {σ : H → EReal} {Kσ : ℝ} (hA0 : IsNormBoundedBy A σ) (hA1 : IsInnerWeakUsc A)
    (hσ : IsAugmentingCondCoercive σ Kσ) {ybar : H} {cbar : ℝ} (hcbar : 0 ≤ cbar)
    (hqbar : ⊥ < dualFun f A σ ybar cbar) :
    primalValue φ = dualValue (dualFun f A σ) := by
  rcases isAugmentingCondCoercive_iff.mp hσ with ⟨_, _, _, _, hσ_zero⟩
  have hσ0 : σ 0 = 0 := (isZeroUniqueMinimizer_iff.mp hσ_zero).1
  refine le_antisymm ?_ (weakDuality hparam hA0 hσ0)
  obtain ⟨v, n₀, hv_min, _, hv_weak⟩ :=
    exists_minimizer_seq_lagrangianApprox hparam hH0 hH2 hA0 hA1 hσ hcbar hqbar
  rcases isProperWeakLevelCompact_iff.mp hH2 with ⟨_, hf_lsc, hf_wlc⟩
  have hβ_liminf : perturbationFun f 0 ≤ liminf (fun n ↦ perturbationFun f (v n)) atTop :=
    isSeqWeakLsc_iff.mp (seqWeakLsc_perturbationFun hf_lsc hf_wlc) hv_weak
  have hA_liminf :
      (0 : EReal) ≤ liminf (fun n ↦ -((inner ℝ (A (v n)) ybar : ℝ) : EReal)) atTop := by
    have h0 : -((inner ℝ (A 0) ybar : ℝ) : EReal) = 0 := by
      rw [hA0.map_zero hσ0, inner_zero_left, EReal.coe_zero, neg_zero]
    exact h0 ▸ (hA1.isWeakLsc_neg_inner ybar).le_liminf_of_tendsto hv_weak
  have hev_le : ∀ᶠ n in atTop,
      perturbationFun f (v n) + -((inner ℝ (A (v n)) ybar : ℝ) : EReal) ≤
        dualValue (dualFun f A σ) := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hmul_nn : (0 : EReal) ≤ (n : EReal) * σ (v n) :=
      EReal.mul_nonneg (Nat.cast_nonneg' n) (hσ_zero.nonneg (v n))
    have hle_γ : perturbationFun f (v n) + -((inner ℝ (A (v n)) ybar : ℝ) : EReal) ≤
        lagrangianApprox f A σ ybar n (v n) := by
      rw [lagrangianApprox_apply, sub_eq_add_neg]
      simpa only [add_zero] using add_le_add_right hmul_nn _
    exact hle_γ.trans ((hv_min n hn).trans_le
      ((iInf_lagrangianApprox_eq_dualFun hH2 A σ ybar n).trans_le
        (le_dualValue (dualFun f A σ) ybar (Nat.cast_nonneg n))))
  calc primalValue φ
      = perturbationFun f 0 + 0 := by rw [add_zero, primalValue_eq_perturbationFun_zero hparam]
    _ ≤ liminf (fun n ↦ perturbationFun f (v n)) atTop +
          liminf (fun n ↦ -((inner ℝ (A (v n)) ybar : ℝ) : EReal)) atTop :=
        add_le_add hβ_liminf hA_liminf
    _ ≤ liminf (fun n ↦ perturbationFun f (v n) +
          -((inner ℝ (A (v n)) ybar : ℝ) : EReal)) atTop := EReal.le_liminf_add
    _ ≤ dualValue (dualFun f A σ) :=
        (liminf_le_liminf hev_le).trans_eq (liminf_const (dualValue (dualFun f A σ)))

end StrongDuality

/-! ### 2. Approximate superdifferentials and $r$-minimizers of the augmented Lagrangian -/

section ApproxSuperdifferentialDefs

/-- The $r$-superdifferential $\partial_r g(w_0) = \{v \in E : \forall w \in E,\; g(w) \le g(w_0)
+ \langle v, w - w_0 \rangle + r\}$ of $g : E \to \overline{\mathbb{R}}$ at $w_0 \in E$. -/
def rSuperdiff {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → EReal) (r : ℝ) (w₀ : E) : Set E :=
  {v : E | ∀ w : E, g w ≤ g w₀ + ((inner ℝ v (w - w₀) : ℝ) : EReal) + (r : EReal)}

/-- Definitional equality for `rSuperdiff`. -/
theorem rSuperdiff_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → EReal) (r : ℝ) (w₀ : E) : rSuperdiff g r w₀ =
      {v : E | ∀ w : E, g w ≤ g w₀ + ((inner ℝ v (w - w₀) : ℝ) : EReal) + (r : EReal)} := by rfl

@[simp, grind =]
theorem mem_rSuperdiff_iff {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → EReal} {r : ℝ} {w₀ v : E} : v ∈ rSuperdiff g r w₀ ↔
      ∀ w : E, g w ≤ g w₀ + ((inner ℝ v (w - w₀) : ℝ) : EReal) + (r : EReal) := Iff.rfl

/-- Primal $\varepsilon$-optimality $\varphi(x) \le M_P + \varepsilon$. -/
def IsEpsOptimalPrimal {X : Type*} (φ : X → EReal) (ε : ℝ) (x : X) : Prop :=
  φ x ≤ primalValue φ + (ε : EReal)

/-- Definitional unfolding of `IsEpsOptimalPrimal`. -/
theorem isEpsOptimalPrimal_def {X : Type*} (φ : X → EReal) (ε : ℝ) (x : X) :
    IsEpsOptimalPrimal φ ε x ↔ φ x ≤ primalValue φ + (ε : EReal) := Iff.rfl

@[simp, grind =]
theorem isEpsOptimalPrimal_iff {X : Type*} {φ : X → EReal} {ε : ℝ} {x : X} :
    IsEpsOptimalPrimal φ ε x ↔ φ x ≤ primalValue φ + (ε : EReal) := Iff.rfl

/-- Dual $\varepsilon$-optimality $0 \le c$ and $M_D - \varepsilon \le q(y, c)$. -/
def IsEpsOptimalDual {H : Type*} (q : H → ℝ → EReal) (ε : ℝ) (y : H) (c : ℝ) : Prop :=
  0 ≤ c ∧ dualValue q - (ε : EReal) ≤ q y c

/-- Definitional unfolding of `IsEpsOptimalDual`. -/
theorem isEpsOptimalDual_def {H : Type*} (q : H → ℝ → EReal) (ε : ℝ) (y : H) (c : ℝ) :
    IsEpsOptimalDual q ε y c ↔ 0 ≤ c ∧ dualValue q - (ε : EReal) ≤ q y c := Iff.rfl

@[simp, grind =]
theorem isEpsOptimalDual_iff {H : Type*} {q : H → ℝ → EReal} {ε : ℝ} {y : H} {c : ℝ} :
    IsEpsOptimalDual q ε y c ↔ 0 ≤ c ∧ dualValue q - (ε : EReal) ≤ q y c := Iff.rfl

/-- Additive characterization $M_D \le q(y, c) + \varepsilon$ of `IsEpsOptimalDual`. -/
theorem isEpsOptimalDual_iff_add {H : Type*} {q : H → ℝ → EReal} {ε : ℝ} {y : H} {c : ℝ} :
    IsEpsOptimalDual q ε y c ↔ 0 ≤ c ∧ dualValue q ≤ q y c + (ε : EReal) := by
  have h {a b : EReal} : a - (ε : EReal) ≤ b ↔ a ≤ b + (ε : EReal) := by
    induction a <;> induction b <;> simp [← EReal.coe_sub, ← EReal.coe_add]
  rw [isEpsOptimalDual_iff, h]

end ApproxSuperdifferentialDefs

section ApproxMinimizers

variable {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The set $X_r(y, c)$ of $r$-minimizers of the augmented Lagrangian at $(y, c)$. -/
def approxLagMinimizerSet (f : X × H → EReal) (A : H → H) (σ : H → EReal)
    (r : ℝ) (y : H) (c : ℝ) : Set (X × H) :=
  {p : X × H | augLagTerm f A σ p.1 y c p.2 ≤ dualFun f A σ y c + (r : EReal)}

/-- Definitional equality for `approxLagMinimizerSet`. -/
theorem approxLagMinimizerSet_def (f : X × H → EReal) (A : H → H) (σ : H → EReal)
    (r : ℝ) (y : H) (c : ℝ) : approxLagMinimizerSet f A σ r y c =
      {p : X × H | augLagTerm f A σ p.1 y c p.2 ≤ dualFun f A σ y c + (r : EReal)} := by rfl

@[simp, grind =]
theorem mem_approxLagMinimizerSet_iff {f : X × H → EReal} {A : H → H} {σ : H → EReal}
    {r : ℝ} {y : H} {c : ℝ} {p : X × H} : p ∈ approxLagMinimizerSet f A σ r y c ↔
      augLagTerm f A σ p.1 y c p.2 ≤ dualFun f A σ y c + (r : EReal) := Iff.rfl

/-- The unminimized augmented Lagrangian functional $\Phi_{(w, c)}(x, z) = f(x, z)
- \langle A(z), w \rangle + c\,\sigma(z)$ on $X \times H$. -/
noncomputable def augLagPhi (f : X × H → EReal) (A : H → H) (σ : H → EReal)
    (w : H) (c : ℝ) (p : X × H) : EReal := augLagTerm f A σ p.1 w c p.2

/-- Definitional equality for `augLagPhi`. -/
theorem augLagPhi_def (f : X × H → EReal) (A : H → H) (σ : H → EReal)
    (w : H) (c : ℝ) (p : X × H) : augLagPhi f A σ w c p = augLagTerm f A σ p.1 w c p.2 := by rfl

@[simp, grind =]
theorem augLagPhi_apply (f : X × H → EReal) (A : H → H) (σ : H → EReal)
    (w : H) (c : ℝ) (p : X × H) : augLagPhi f A σ w c p = augLagTerm f A σ p.1 w c p.2 := by rfl

/-- Nonemptiness of $X_r(y, c)$ when $X$ is nonempty, $r > 0$, and $q(y, c) > -\infty$. -/
theorem approxLagMinimizerSet_nonempty [Nonempty X] (f : X × H → EReal) (A : H → H)
    (σ : H → EReal) {r : ℝ} (hr : 0 < r) {y : H} {c : ℝ} (hq : ⊥ < dualFun f A σ y c) :
    (approxLagMinimizerSet f A σ r y c).Nonempty := by
  by_cases htop : dualFun f A σ y c = ⊤
  · exact ⟨(Classical.arbitrary X, 0), by
      rw [mem_approxLagMinimizerSet_iff, htop, EReal.top_add_coe]; exact le_top⟩
  · lift dualFun f A σ y c to ℝ using ⟨htop, hq.ne'⟩ with q₀ hq₀
    have hlt : (⨅ p : X × H, augLagTerm f A σ p.1 y c p.2) < ((q₀ + r : ℝ) : EReal) := by
      rw [← dualFun_eq_iInf_prod, ← hq₀, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨p, hp⟩ := iInf_lt_iff.mp hlt
    exact ⟨p, mem_approxLagMinimizerSet_iff.mpr (by rw [← hq₀, ← EReal.coe_add]; exact hp.le)⟩

/-- For $\hat c > 0$ and $q(\hat y, \hat c) < +\infty$, every $(\hat x, \hat z) \in
X_r(\hat y, \hat c)$ with $f(\hat x, \hat z) \neq \bot$ and $0 \le \sigma(\hat z)$ satisfies
$\sigma(\hat z) < +\infty$ and $f(\hat x, \hat z) < +\infty$. -/
theorem sigma_ne_top_of_mem_approxLagMinimizerSet_of_pos {f : X × H → EReal} {A : H → H}
    {σ : H → EReal} {r : ℝ} {yhat : H} {chat : ℝ} {xhat : X} {zhat : H}
    (hmem : (xhat, zhat) ∈ approxLagMinimizerSet f A σ r yhat chat)
    (hf_bot : f (xhat, zhat) ≠ ⊥) (hσ_nn : 0 ≤ σ zhat)
    (hchat : 0 < chat) (hq_top : dualFun f A σ yhat chat ≠ ⊤) :
    σ zhat ≠ ⊤ ∧ f (xhat, zhat) ≠ ⊤ := by
  have hne := ereal_sub_coe_add_mul_ne_top hf_bot hσ_nn hchat fun ht ↦
    EReal.add_ne_top hq_top (EReal.coe_ne_top r)
      (top_le_iff.mp (ht ▸ augLagTerm_apply f A σ xhat yhat chat zhat ▸
        mem_approxLagMinimizerSet_iff.mp hmem))
  exact ⟨hne.1, hne.2.2⟩

/-- Pointwise approximate supergradient inequality for `dualFun` at $(\hat y, \hat c)$ associated
with $(\hat x, \hat z) \in X_r(\hat y, \hat c)$ when $\sigma(\hat z) < +\infty$. -/
theorem dualFun_le_add_subgrad {f : X × H → EReal} {A : H → H} {σ : H → EReal}
    {r : ℝ} {yhat : H} {chat : ℝ} {xhat : X} {zhat : H}
    (hmem : (xhat, zhat) ∈ approxLagMinimizerSet f A σ r yhat chat)
    (hf_bot : f (xhat, zhat) ≠ ⊥) (hσ_nn : 0 ≤ σ zhat) (hσ_top : σ zhat ≠ ⊤) (w : H) (c : ℝ) :
    dualFun f A σ w c ≤ dualFun f A σ yhat chat +
      ((-inner ℝ (A zhat) (w - yhat) + (c - chat) * (σ zhat).toReal : ℝ) : EReal) +
        (r : EReal) := by
  by_cases hq_top : dualFun f A σ yhat chat = ⊤
  · rw [hq_top, EReal.top_add_coe, EReal.top_add_coe]; exact le_top
  let sz : ℝ := (σ zhat).toReal
  have hσ_coe : (sz : EReal) = σ zhat := EReal.coe_toReal hσ_top (ereal_ne_bot_of_nonneg hσ_nn)
  have hfx_top : f (xhat, zhat) ≠ ⊤ := fun hf ↦
    EReal.add_ne_top hq_top (EReal.coe_ne_top r) (top_le_iff.mp (by
      have h := mem_approxLagMinimizerSet_iff.mp hmem
      rwa [augLagTerm_apply, hf, ← hσ_coe, ← EReal.coe_mul, EReal.top_sub_coe,
        EReal.top_add_coe] at h))
  lift f (xhat, zhat) to ℝ using ⟨hfx_top, hf_bot⟩ with fx hfx
  have hq_bot : dualFun f A σ yhat chat ≠ ⊥ := fun hb ↦ by
    have h := mem_approxLagMinimizerSet_iff.mp hmem
    rw [hb, EReal.bot_add, augLagTerm_apply, ← hfx, ← hσ_coe, ← EReal.coe_mul, ← EReal.coe_sub,
      ← EReal.coe_add] at h
    exact not_le_of_gt (EReal.bot_lt_coe _) h
  lift dualFun f A σ yhat chat to ℝ using ⟨hq_top, hq_bot⟩ with q₀ hq₀
  have hmem_real : fx - inner ℝ (A zhat) yhat + chat * sz ≤ q₀ + r := by
    have h := mem_approxLagMinimizerSet_iff.mp hmem
    rwa [augLagTerm_apply, ← hfx, ← hσ_coe, ← hq₀, ← EReal.coe_mul, ← EReal.coe_sub,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  refine (dualFun_le_augLagTerm f A σ xhat w c zhat).trans ?_
  change augLagTerm f A σ xhat w c zhat ≤
    (q₀ : EReal) + ((-inner ℝ (A zhat) (w - yhat) + (c - chat) * sz : ℝ) : EReal) + (r : EReal)
  rw [augLagTerm_apply, ← hfx, ← hσ_coe, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_add,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, inner_sub_right]
  linarith

end ApproxMinimizers

section ApproxMinimizersNormed

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Approximate supergradient property of $r$-minimizers.** If $(\hat x, \hat z) \in
X_r(\hat y, \hat c)$ with $f(\hat x, \hat z) \neq \bot$ and $0 \le \sigma(\hat z) < +\infty$, then
$(-A(\hat z), \sigma(\hat z)) \in \partial_r q(\hat y, \hat c)$ on `WithLp 2 (H × ℝ)`. -/
theorem mem_rSuperdiff_dualFun_of_mem_approxLagMinimizerSet {f : X × H → EReal} {A : H → H}
    {σ : H → EReal} {r : ℝ} {yhat : H} {chat : ℝ} {xhat : X} {zhat : H}
    (hmem : (xhat, zhat) ∈ approxLagMinimizerSet f A σ r yhat chat)
    (hf_bot : f (xhat, zhat) ≠ ⊥) (hσ_nn : 0 ≤ σ zhat) (hσ_top : σ zhat ≠ ⊤) :
    WithLp.toLp 2 (-A zhat, (σ zhat).toReal) ∈
      rSuperdiff (fun p : WithLp 2 (H × ℝ) ↦ dualFun f A σ p.ofLp.1 p.ofLp.2) r
        (WithLp.toLp 2 (yhat, chat)) := by
  rw [mem_rSuperdiff_iff]
  intro p
  have hinner :
      inner ℝ (WithLp.toLp 2 (-A zhat, (σ zhat).toReal)) (p - WithLp.toLp 2 (yhat, chat)) =
        -inner ℝ (A zhat) (p.ofLp.1 - yhat) + (p.ofLp.2 - chat) * (σ zhat).toReal := by
    rw [WithLp.prod_inner_apply]; simp [inner_neg_left, mul_comm]
  rw [hinner]
  exact dualFun_le_add_subgrad hmem hf_bot hσ_nn hσ_top p.ofLp.1 p.ofLp.2

/-- When $\hat c > 0$ and $q(\hat y, \hat c) < +\infty$, every $(\hat x, \hat z) \in
X_r(\hat y, \hat c)$ with $f(\hat x, \hat z) \neq \bot$ and $0 \le \sigma(\hat z)$ yields
$(-A(\hat z), \sigma(\hat z)) \in \partial_r q(\hat y, \hat c)$ without assuming
$\sigma(\hat z) < +\infty$. -/
theorem mem_rSuperdiff_dualFun_of_pos {f : X × H → EReal} {A : H → H} {σ : H → EReal}
    {r : ℝ} {yhat : H} {chat : ℝ} {xhat : X} {zhat : H}
    (hmem : (xhat, zhat) ∈ approxLagMinimizerSet f A σ r yhat chat)
    (hf_bot : f (xhat, zhat) ≠ ⊥) (hσ_nn : 0 ≤ σ zhat)
    (hchat : 0 < chat) (hq_top : dualFun f A σ yhat chat ≠ ⊤) :
    WithLp.toLp 2 (-A zhat, (σ zhat).toReal) ∈
      rSuperdiff (fun p : WithLp 2 (H × ℝ) ↦ dualFun f A σ p.ofLp.1 p.ofLp.2) r
        (WithLp.toLp 2 (yhat, chat)) :=
  mem_rSuperdiff_dualFun_of_mem_approxLagMinimizerSet hmem hf_bot hσ_nn
    (sigma_ne_top_of_mem_approxLagMinimizerSet_of_pos hmem hf_bot hσ_nn hchat hq_top).1

/-- **Counterexample on $\ell^2(\mathbb{N})$ at $\hat c = 0$ when $\sigma$ takes $+\infty$.** Under
all standing assumptions with $\sigma = \delta_{\{0\}}$, $(0, e_0) \in X_0(0, 0)$ while
$\sigma(e_0) = +\infty$ and $\partial_0 q(0, 0) = \emptyset$. -/
theorem exists_mem_approxLagMinimizerSet_sigma_eq_top_lp2 :
    let H : Type := ↥(lp (fun _ : ℕ ↦ ℝ) 2)
    let e₀ : H := lp.single 2 0 (1 : ℝ)
    let φ : H → EReal := fun x ↦ ((‖x‖ + 1 : ℝ) : EReal)
    let f : H × H → EReal := fun p ↦ ((‖p.1‖ + max 0 (1 - inner ℝ p.2 e₀) : ℝ) : EReal)
    let A : H → H := fun _ ↦ 0
    let σ : H → EReal := erealIndicator ({0} : Set H)
    IsDualizingParam φ f ∧ IsProperWeakLsc φ ∧ IsLevelWeaklyCompact φ ∧
      IsProperWeakLevelCompact f ∧ IsNormBoundedBy A σ ∧ IsInnerWeakUsc A ∧
      IsAugmentingCoercive σ ∧ ((0 : H), e₀) ∈ approxLagMinimizerSet f A σ 0 0 0 ∧
      σ e₀ = ⊤ ∧ rSuperdiff (fun p : WithLp 2 (H × ℝ) ↦ dualFun f A σ p.ofLp.1 p.ofLp.2) 0
        (WithLp.toLp 2 (0, 0)) = ∅ := by
  intro H e₀ φ f A σ
  rcases exists_not_upperSemicontinuousOn_dualFun_at_zero_lp2 with
    ⟨hparam, hH0, hH1, hH2, hA0, hA1, hσ_aug, hq00, hq0c, _⟩
  have he₀_norm : ‖e₀‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1; rw [lp.norm_single two_pos, norm_one]
  have he₀_inner : inner ℝ e₀ e₀ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hmem : ((0 : H), e₀) ∈ approxLagMinimizerSet f A σ 0 0 0 := by
    rw [mem_approxLagMinimizerSet_iff, hq00, augLagTerm_apply]
    change ((‖(0 : H)‖ + max 0 (1 - inner ℝ e₀ e₀) : ℝ) : EReal) -
      ((inner ℝ (0 : H) (0 : H) : ℝ) : EReal) + (0 : EReal) * σ e₀ ≤ 0 + (0 : EReal)
    rw [he₀_inner]; simp
  refine ⟨hparam, hH0, hH1, hH2, hA0, hA1, hσ_aug, hmem,
    erealIndicator_of_notMem (mem_singleton_iff.not.mpr he₀_ne),
    eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_⟩
  let v₂ : ℝ := v.ofLp.2
  let c : ℝ := 1 / (max v₂ 0 + 1)
  have hden_pos : 0 < max v₂ 0 + 1 := by linarith [le_max_right v₂ 0]
  have hc_pos : 0 < c := one_div_pos.mpr hden_pos
  have hspec := (mem_rSuperdiff_iff.mp hv) (WithLp.toLp 2 (0, c))
  change dualFun f A σ 0 c ≤ dualFun f A σ 0 0 +
    ((inner ℝ v (WithLp.toLp 2 (0, c) - WithLp.toLp 2 (0, 0)) : ℝ) : EReal) + (0 : EReal) at hspec
  rw [hq0c c hc_pos, hq00, WithLp.prod_inner_apply] at hspec
  have hinner_eq : inner ℝ v.ofLp.1 (WithLp.toLp 2 ((0 : H), c) - WithLp.toLp 2 (0, 0)).ofLp.1 +
      inner ℝ v.ofLp.2 (WithLp.toLp 2 ((0 : H), c) - WithLp.toLp 2 (0, 0)).ofLp.2 = c * v₂ := by
    simp [v₂]
  rw [hinner_eq, zero_add, add_zero] at hspec
  have hreal : (1 : ℝ) ≤ c * v₂ :=
    EReal.coe_le_coe_iff.mp (by simpa only [EReal.coe_one] using hspec)
  have hlt : c * v₂ < 1 := by
    change (1 / (max v₂ 0 + 1)) * v₂ < 1
    rw [one_div_mul_eq_div, div_lt_one hden_pos]; linarith [le_max_left v₂ 0]
  linarith

/-- **Primal and dual $r$-optimality when $\hat z = 0$.** If $(\hat x, 0) \in X_r(\hat y, \hat c)$
with $\hat c \ge 0$, `IsDualizingParam φ f`, `IsNormBoundedBy A σ`, and $\sigma(0) = 0$, then
$\hat x$ is $r$-optimal for $(P)$ and $(\hat y, \hat c)$ is $r$-optimal for $(D)$. -/
theorem isEpsOptimal_of_mem_approxLagMinimizerSet_zero {φ : X → EReal} {f : X × H → EReal}
    (hparam : IsDualizingParam φ f) {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ)
    (hσ0 : σ 0 = 0) {r : ℝ} {yhat : H} {chat : ℝ} (hchat : 0 ≤ chat) {xhat : X}
    (hmem : (xhat, (0 : H)) ∈ approxLagMinimizerSet f A σ r yhat chat) :
    IsEpsOptimalPrimal φ r xhat ∧ IsEpsOptimalDual (dualFun f A σ) r yhat chat := by
  have hwd : dualValue (dualFun f A σ) ≤ primalValue φ := weakDuality hparam hA0 hσ0
  have hφ_le : φ xhat ≤ dualFun f A σ yhat chat + (r : EReal) := by
    have h := mem_approxLagMinimizerSet_iff.mp hmem
    rwa [augLagTerm_apply, hparam.apply_zero xhat, hA0.map_zero hσ0, inner_zero_left,
      EReal.coe_zero, sub_zero, hσ0, mul_zero, add_zero] at h
  exact ⟨isEpsOptimalPrimal_iff.mpr (hφ_le.trans (add_le_add_left
      ((le_dualValue _ yhat hchat).trans hwd) _)),
    isEpsOptimalDual_iff_add.mpr ⟨hchat, hwd.trans ((primalValue_le φ xhat).trans hφ_le)⟩⟩

/-- Monotonicity corollary: if $(\hat x, 0) \in X_r(\hat y, \hat c)$ and $r \le \varepsilon$, then
$\hat x$ is $\varepsilon$-optimal for $(P)$ and $(\hat y, \hat c)$ is $\varepsilon$-optimal for
$(D)$. -/
theorem isEpsOptimal_of_mem_approxLagMinimizerSet_zero_of_le {φ : X → EReal} {f : X × H → EReal}
    (hparam : IsDualizingParam φ f) {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ)
    (hσ0 : σ 0 = 0) {r ε : ℝ} (hrε : r ≤ ε) {yhat : H} {chat : ℝ} (hchat : 0 ≤ chat) {xhat : X}
    (hmem : (xhat, (0 : H)) ∈ approxLagMinimizerSet f A σ r yhat chat) :
    IsEpsOptimalPrimal φ ε xhat ∧ IsEpsOptimalDual (dualFun f A σ) ε yhat chat := by
  rcases isEpsOptimal_of_mem_approxLagMinimizerSet_zero hparam hA0 hσ0 hchat hmem with ⟨hp, hd⟩
  rcases isEpsOptimalDual_iff_add.mp hd with ⟨_, hd_le⟩
  exact ⟨isEpsOptimalPrimal_iff.mpr ((isEpsOptimalPrimal_iff.mp hp).trans
      (add_le_add_right (EReal.coe_le_coe_iff.mpr hrε) _)),
    isEpsOptimalDual_iff_add.mpr ⟨hchat, hd_le.trans
      (add_le_add_right (EReal.coe_le_coe_iff.mpr hrε) _)⟩⟩

end ApproxMinimizersNormed

end Papers.arxiv_2302_02072
