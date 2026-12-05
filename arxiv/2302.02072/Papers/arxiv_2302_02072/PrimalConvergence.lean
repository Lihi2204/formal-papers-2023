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

public import Mathlib.Topology.ClusterPt
public import Papers.arxiv_2302_02072.SubgradientEstimates

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Technical Step-2 Estimates and Primal Convergence of DSG

This module formalizes Lemmas 4.1 and 4.2 from Section 4.1 of Regina S. Burachik and Xuemei Liu,
*"An Inexact Deflected Subgradient Algorithm in Infinite Dimensional spaces"*
(`arXiv:2302.02072v1`), together with the bounded-vanishing-sequence property `\eqref{prop}` shared
by Algorithms DSG-1 and DSG-2, under standard Lean axioms.

## Main declarations

* Technical Step-2 estimates along infinite DSG runs (Lemma 4.1):
  `estimate_f_sub_inner_and_sum_le`, `estimate_sigma_mul_sum_le_toReal`, `norm_y_sub_dualSol_sq_le`.
* Weak accumulation points and primal convergence when $z_k \rightharpoonup 0$ (Lemma 4.2):
  `IsWeakAccumulationPt`, `IsWeakAccumulationPt.mapClusterPt`,
  `primalConvergence_of_tendsto_weak_zero`.
* Boundedness under vanishing augmenting values (`\eqref{prop}`):
  `HasBoundedVanishingSeq`, `hasBoundedVanishingSeq_iff_forall_tendsto`,
  `IsCondCoercive.hasBoundedVanishingSeq`, `IsAugmentingCondCoercive.hasBoundedVanishingSeq`,
  `IsAugmentingCoercive.hasBoundedVanishingSeq`, `tendsto_weak_zero_of_hasBoundedVanishingSeq`,
  `tendsto_sigma_zero_of_not_summable`.

## Source correspondence

* `main.tex`, `\label{estimate}` (Lemma 4.1):
  `estimate_f_sub_inner_and_sum_le`, `estimate_sigma_mul_sum_le_toReal`, `norm_y_sub_dualSol_sq_le`.
* `main.tex`, `\label{zPrimalCvg}` (Lemma 4.2):
  `IsWeakAccumulationPt`, `IsWeakAccumulationPt.mapClusterPt`,
  `primalConvergence_of_tendsto_weak_zero`.
* `main.tex`, `\label{prop}` (Section 4.2, eq. (18)):
  `HasBoundedVanishingSeq`, `hasBoundedVanishingSeq_iff_forall_tendsto`,
  `tendsto_weak_zero_of_hasBoundedVanishingSeq`, `tendsto_sigma_zero_of_not_summable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_02072

open Bornology Filter Function Metric Set Topology
open scoped BigOperators ENNReal InnerProductSpace

private lemma ereal_ne_bot_of_nonneg {x : EReal} (hx : 0 ≤ x) : x ≠ ⊥ :=
  (lt_of_lt_of_le (EReal.bot_lt_coe 0) (by simpa only [EReal.coe_zero] using hx)).ne'

section TechnicalEstimatesAndPrimalConvergence

/-- **Lemma 4.1(a) estimates (`\eqref{lemequat1}` and `\eqref{lemequat2}`).** Along any infinite
DSG run under `(A_0)`, for every $k \in \mathbb{N}$,
$f(x_k, z_k) - \langle A(z_k), y_0 \rangle \le q_k + r_k$ and
$q_0 + \sigma(z_k) \sum_{j=0}^{k-1} \alpha_j s_j \sigma(z_j) \le q_k + r_k$. -/
theorem estimate_f_sub_inner_and_sum_le {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} (hf_bot : ∀ p, f p ≠ ⊥) {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hσ : IsZeroUniqueMinimizer σ)
    {αmax : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq s) (k : ℕ) :
    f (x k, z k) - ((inner ℝ (A (z k)) (y 0) : ℝ) : EReal) ≤
      dualFun f A σ (y k) (c k) + (r k : EReal) ∧
    dualFun f A σ (y 0) (c 0) +
      (((σ (z k)).toReal * ∑ j ∈ Finset.range k, αseq j * s j * (σ (z j)).toReal : ℝ) : EReal) ≤
        dualFun f A σ (y k) (c k) + (r k : EReal) := by
  have hσ_nn : ∀ w, 0 ≤ σ w := hσ.nonneg
  obtain ⟨_, hσ_top, _⟩ := c_mono_and_pos_of_isDSGRun hσ hrun
  rcases isDSGRun_iff.mp hrun with ⟨hc0, _, _, hα, _, _, hmem, _, hs, hsteps⟩
  by_cases hqk_top : dualFun f A σ (y k) (c k) = ⊤
  · rw [hqk_top, EReal.top_add_coe]; exact ⟨le_top, le_top⟩
  have hpack : ∀ j < k, 0 < αseq (0 + j) + 1 ∧ 0 < s (0 + j) ∧
      IsDSGStep A σ (z (0 + j)) (αseq (0 + j)) (s (0 + j))
        (y (0 + j)) (c (0 + j)) (y (0 + j + 1)) (c (0 + j + 1)) := fun j _ ↦
    ⟨by linarith [(hα (0 + j)).1], hs (0 + j), hsteps (0 + j)⟩
  have hy_eq := y_sub_eq_neg_sum_of_steps (A := A) (σ := σ) (c := c) (αseq := αseq) 0 k
    fun j hj ↦ (hpack j hj).2.2
  have hc_eq := c_sub_eq_sum_of_steps (A := A) hσ_nn (y := y) 0 k hpack
  simp only [zero_add] at hy_eq hc_eq
  let sz_k : ℝ := (σ (z k)).toReal
  have hσk_coe : (sz_k : EReal) = σ (z k) :=
    EReal.coe_toReal (hσ_top k) (ereal_ne_bot_of_nonneg (hσ_nn (z k)))
  have hfx_top : f (x k, z k) ≠ ⊤ := fun hf ↦
    EReal.add_ne_top hqk_top (EReal.coe_ne_top (r k)) (top_le_iff.mp (by
      have h := mem_approxLagMinimizerSet_iff.mp (hmem k)
      rwa [augLagTerm_apply, hf, ← hσk_coe, ← EReal.coe_mul, EReal.top_sub_coe,
        EReal.top_add_coe] at h))
  lift f (x k, z k) to ℝ using ⟨hfx_top, hf_bot (x k, z k)⟩ with fx hfx
  obtain ⟨_, hqk_bot⟩ := dualFun_mono_of_isDSGRun hf_bot hA0 hσ hrun
  lift dualFun f A σ (y k) (c k) to ℝ using ⟨hqk_top, (hqk_bot k).ne'⟩ with qk hqk
  have hmem_real : fx - inner ℝ (A (z k)) (y k) + c k * sz_k ≤ qk + r k := by
    have h := mem_approxLagMinimizerSet_iff.mp (hmem k)
    rwa [augLagTerm_apply, ← hfx, ← hσk_coe, ← hqk, ← EReal.coe_mul, ← EReal.coe_sub,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  have hyk_expr : y k = y 0 - ∑ j ∈ Finset.range k, s j • A (z j) := by
    rw [sub_eq_iff_eq_add] at hy_eq; rw [hy_eq]; abel
  have hinner_le : inner ℝ (A (z k)) (y k) ≤
      inner ℝ (A (z k)) (y 0) + sz_k * ∑ j ∈ Finset.range k, s j * (σ (z j)).toReal := by
    rw [hyk_expr, inner_sub_right, sub_eq_add_neg, ← inner_neg_right, ← Finset.sum_neg_distrib,
      inner_sum, Finset.mul_sum]
    refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) _
    rw [← smul_neg, inner_smul_right]
    have hAz_k : ‖A (z k)‖ ≤ sz_k := EReal.coe_le_coe_iff.mp
      (hσk_coe ▸ isNormBoundedBy_iff.mp hA0 (z k))
    have hAz_j : ‖A (z j)‖ ≤ (σ (z j)).toReal := EReal.coe_le_coe_iff.mp (by
      rw [EReal.coe_toReal (hσ_top j) (ereal_ne_bot_of_nonneg (hσ_nn (z j)))]
      exact isNormBoundedBy_iff.mp hA0 (z j))
    have hcs : inner ℝ (A (z k)) (-A (z j)) ≤ sz_k * (σ (z j)).toReal :=
      (real_inner_le_norm _ _).trans (by
        rw [norm_neg]
        exact mul_le_mul hAz_k hAz_j (norm_nonneg _) (EReal.toReal_nonneg (hσ_nn (z k))))
    calc s j * inner ℝ (A (z k)) (-A (z j))
        ≤ s j * (sz_k * (σ (z j)).toReal) := mul_le_mul_of_nonneg_left hcs (hs j).le
      _ = sz_k * (s j * (σ (z j)).toReal) := by ring
  have hc_ident : c k * sz_k - sz_k * ∑ j ∈ Finset.range k, s j * (σ (z j)).toReal =
      c 0 * sz_k + sz_k * ∑ j ∈ Finset.range k, αseq j * s j * (σ (z j)).toReal := by
    have hck : c k = c 0 + ∑ j ∈ Finset.range k, (αseq j + 1) * s j * (σ (z j)).toReal := by
      linarith [hc_eq]
    have hsum_split : ∑ j ∈ Finset.range k, (αseq j + 1) * s j * (σ (z j)).toReal =
        ∑ j ∈ Finset.range k, s j * (σ (z j)).toReal +
          ∑ j ∈ Finset.range k, αseq j * s j * (σ (z j)).toReal := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hck, hsum_split]; ring
  have hmid_real : fx - inner ℝ (A (z k)) (y 0) + c 0 * sz_k +
      sz_k * ∑ j ∈ Finset.range k, αseq j * s j * (σ (z j)).toReal ≤ qk + r k := by linarith
  have hc0_sz : 0 ≤ c 0 * sz_k := mul_nonneg hc0 (EReal.toReal_nonneg (hσ_nn (z k)))
  have hsum_nn : 0 ≤ sz_k * ∑ j ∈ Finset.range k, αseq j * s j * (σ (z j)).toReal :=
    mul_nonneg (EReal.toReal_nonneg (hσ_nn (z k))) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hα j).1.le (hs j).le) (EReal.toReal_nonneg (hσ_nn (z j))))
  constructor
  · rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  · refine (add_le_add_left (dualFun_le_augLagTerm f A σ (x k) (y 0) (c 0) (z k)) _).trans ?_
    have haug_eq : augLagTerm f A σ (x k) (y 0) (c 0) (z k) =
        ((fx - inner ℝ (A (z k)) (y 0) + c 0 * sz_k : ℝ) : EReal) := by
      rw [augLagTerm_apply, ← hfx]
      conv_rhs => rw [EReal.coe_add, EReal.coe_sub, EReal.coe_mul, hσk_coe]
    rw [haug_eq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; exact hmid_real

/-- Real-valued form of `\eqref{lemequat2}` in Lemma 4.1(a) when $\varphi$ is proper:
$\sigma(z_k) \sum_{j=0}^{k-1} \alpha_j s_j \sigma(z_j) \le q_k - q_0 + r_k$. -/
theorem estimate_sigma_mul_sum_le_toReal {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f) (hφ : IsProper φ)
    (hf_bot : ∀ p, f p ≠ ⊥) {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hσ : IsZeroUniqueMinimizer σ)
    {αmax : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq s) (k : ℕ) :
    (σ (z k)).toReal * ∑ j ∈ Finset.range k, αseq j * s j * (σ (z j)).toReal ≤
      (dualFun f A σ (y k) (c k)).toReal - (dualFun f A σ (y 0) (c 0)).toReal + r k := by
  have hσ0 : σ 0 = 0 := (isZeroUniqueMinimizer_iff.mp hσ).1
  obtain ⟨_, hqk_bot⟩ := dualFun_mono_of_isDSGRun hf_bot hA0 hσ hrun
  have htop : ∀ m, dualFun f A σ (y m) (c m) ≠ ⊤ := fun m ↦
    (lt_of_le_of_lt (dualFun_le_primalValue hparam hA0 hσ0 (y m) (c m)) (primalValue_lt_top hφ)).ne
  have h2 := (estimate_f_sub_inner_and_sum_le hf_bot hA0 hσ hrun k).2
  rw [← EReal.coe_toReal (htop 0) (hqk_bot 0).ne', ← EReal.coe_toReal (htop k) (hqk_bot k).ne',
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
  linarith

/-- **Lemma 4.1(b) squared-distance inequality (`\eqref{lemequat3}`).** For every dual solution
$(\bar y, \bar c) \in S(D)$ and every iteration $k$ of an infinite DSG run,
$\|y_{k+1} - \bar y\|^2 \le \|y_k - \bar y\|^2 + 2 s_k \sigma(z_k) \left[ \frac{s_k \sigma(z_k)}{2}
+ \frac{q_k - \bar q + r_k}{\sigma(z_k)} + \bar c - c_k \right]$. -/
theorem norm_y_sub_dualSol_sq_le {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f) (hφ : IsProper φ)
    (hf_bot : ∀ p, f p ≠ ⊥) {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hσ : IsZeroUniqueMinimizer σ)
    {αmax : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq s)
    {ybar : H} {cbar : ℝ} (hsol : (ybar, cbar) ∈ dualSolSet (dualFun f A σ)) (k : ℕ) :
    ‖y (k + 1) - ybar‖ ^ 2 ≤ ‖y k - ybar‖ ^ 2 +
      2 * s k * (σ (z k)).toReal *
        (s k * (σ (z k)).toReal / 2 +
          ((dualFun f A σ (y k) (c k)).toReal - (dualFun f A σ ybar cbar).toReal + r k) /
            (σ (z k)).toReal + cbar - c k) := by
  have hσ0 : σ 0 = 0 := (isZeroUniqueMinimizer_iff.mp hσ).1
  have hσ_nn : ∀ w, 0 ≤ σ w := hσ.nonneg
  obtain ⟨_, hσ_top, _⟩ := c_mono_and_pos_of_isDSGRun hσ hrun
  obtain ⟨_, hqk_bot⟩ := dualFun_mono_of_isDSGRun hf_bot hA0 hσ hrun
  rcases isDSGRun_iff.mp hrun with ⟨_, _, _, hα, _, _, hmem, hzne, hs, hsteps⟩
  rcases (isDSGStep_iff_real (by linarith [(hα k).1]) (hs k) (hσ_nn _)).mp (hsteps k) with
    ⟨_, hy, _⟩
  let sz : ℝ := (σ (z k)).toReal
  have hsz_pos : 0 < sz := EReal.coe_pos.mp (by
    rw [EReal.coe_toReal (hσ_top k) (ereal_ne_bot_of_nonneg (hσ_nn _))]
    exact (isZeroUniqueMinimizer_iff.mp hσ).2 (z k) (hzne k))
  have hqk_top : dualFun f A σ (y k) (c k) ≠ ⊤ :=
    (lt_of_le_of_lt (dualFun_le_primalValue hparam hA0 hσ0 (y k) (c k)) (primalValue_lt_top hφ)).ne
  have hqbar_top : dualFun f A σ ybar cbar ≠ ⊤ :=
    (lt_of_le_of_lt (dualFun_le_primalValue hparam hA0 hσ0 ybar cbar) (primalValue_lt_top hφ)).ne
  rcases mem_dualSolSet_iff.mp hsol with ⟨_, hqbar_eq⟩
  dsimp only at hqbar_eq
  rcases isDSGRun_iff.mp hrun with ⟨hc0, _, _⟩
  have hqbar_bot : dualFun f A σ ybar cbar ≠ ⊥ :=
    ((hqk_bot 0).trans_le (hqbar_eq ▸ le_dualValue (dualFun f A σ) (y 0) hc0)).ne'
  have hsub := dualFun_le_add_subgrad (hmem k) (hf_bot (x k, z k)) (hσ_nn (z k)) (hσ_top k)
    ybar cbar
  have hsub_real : (dualFun f A σ ybar cbar).toReal ≤ (dualFun f A σ (y k) (c k)).toReal +
      (-inner ℝ (A (z k)) (ybar - y k) + (cbar - c k) * sz) + r k := by
    refine EReal.coe_le_coe_iff.mp ?_
    rwa [EReal.coe_toReal hqbar_top hqbar_bot, EReal.coe_add, EReal.coe_add,
      EReal.coe_toReal hqk_top (hqk_bot k).ne']
  have hAz : ‖A (z k)‖ ≤ sz := EReal.coe_le_coe_iff.mp (by
    rw [EReal.coe_toReal (hσ_top k) (ereal_ne_bot_of_nonneg (hσ_nn _))]
    exact isNormBoundedBy_iff.mp hA0 (z k))
  have hinner_eq : inner ℝ (y k - ybar) (A (z k)) = -inner ℝ (A (z k)) (ybar - y k) := by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  have hsq : ‖y (k + 1) - ybar‖ ^ 2 =
      ‖y k - ybar‖ ^ 2 + s k ^ 2 * ‖A (z k)‖ ^ 2 + 2 * s k * inner ℝ (A (z k)) (ybar - y k) := by
    rw [hy, show y k - s k • A (z k) - ybar = (y k - ybar) - s k • A (z k) by abel,
      norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (hs k).le, mul_pow, inner_smul_right,
      hinner_eq]
    ring
  have hnorm_sq : s k ^ 2 * ‖A (z k)‖ ^ 2 ≤ s k ^ 2 * sz ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hAz 2) (sq_nonneg _)
  have hinner_bound : 2 * s k * inner ℝ (A (z k)) (ybar - y k) ≤
      2 * s k * ((dualFun f A σ (y k) (c k)).toReal - (dualFun f A σ ybar cbar).toReal + r k +
        (cbar - c k) * sz) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_pos two_pos (hs k)).le
  have hfactor : s k ^ 2 * sz ^ 2 +
      2 * s k * ((dualFun f A σ (y k) (c k)).toReal - (dualFun f A σ ybar cbar).toReal + r k +
        (cbar - c k) * sz) =
      2 * s k * sz * (s k * sz / 2 +
        ((dualFun f A σ (y k) (c k)).toReal - (dualFun f A σ ybar cbar).toReal + r k) / sz +
          cbar - c k) := by
    have hne : sz ≠ 0 := hsz_pos.ne'
    field_simp [hne]; ring
  linarith

/-- Sequential weak accumulation point of a sequence $u : \mathbb{N} \to E$: there exists a
strictly increasing subsequence $u \circ \varphi$ converging weakly to $\bar x$. -/
def IsWeakAccumulationPt {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E) (xbar : E) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun j ↦ toWeakSpace ℝ E (u (φ j))) atTop (𝓝 (toWeakSpace ℝ E xbar))

/-- Definitional unfolding of `IsWeakAccumulationPt`. -/
theorem isWeakAccumulationPt_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E) (xbar : E) :
    IsWeakAccumulationPt u xbar ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j ↦ toWeakSpace ℝ E (u (φ j))) atTop (𝓝 (toWeakSpace ℝ E xbar)) := Iff.rfl

@[simp, grind =]
theorem isWeakAccumulationPt_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {xbar : E} :
    IsWeakAccumulationPt u xbar ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j ↦ toWeakSpace ℝ E (u (φ j))) atTop (𝓝 (toWeakSpace ℝ E xbar)) := Iff.rfl

/-- Every sequential weak accumulation point is a topological weak cluster point (`MapClusterPt`).
-/
theorem IsWeakAccumulationPt.mapClusterPt {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {xbar : E} (h : IsWeakAccumulationPt u xbar) :
    MapClusterPt (toWeakSpace ℝ E xbar) atTop (fun k ↦ toWeakSpace ℝ E (u k)) := by
  obtain ⟨φ, hφ, hlim⟩ := h
  rw [MapClusterPt, clusterPt_iff_nonempty]
  intro U hU V hV
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim.eventually hU)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (mem_map.mp hV)
  let j := max N₁ N₂
  exact ⟨toWeakSpace ℝ E (u (φ j)), hN₁ j (le_max_left _ _),
    hN₂ (φ j) ((le_max_right _ _).trans (hφ.id_le j))⟩

/-- **Primal and dual-value convergence when $z_k \rightharpoonup 0$ (Lemma 4.2).** Along any
infinite DSG run under `(H0)`, `(H2)`, `(A_0)`, `(A_1)`, and
`IsZeroUniqueMinimizer σ`, if $z_k \rightharpoonup 0$ weakly in $H$, then:
1. $q(y_k, c_k) \to M_D$ and $q(y_k, c_k) \to M_P$ (with $M_P = M_D$),
2. the primal sequence $\{x_k\}$ is norm-bounded,
3. $\{x_k\}$ admits at least one weak accumulation point, and
4. every weak accumulation point (both sequential `IsWeakAccumulationPt` and topological
   `MapClusterPt`) belongs to the primal solution set $S(P)$. -/
theorem primalConvergence_of_tendsto_weak_zero {X H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH2 : IsProperWeakLevelCompact f)
    {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ) (hA1 : IsInnerWeakUsc A)
    (hσ : IsZeroUniqueMinimizer σ)
    {αmax : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq s)
    (hz_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H 0))) :
    Tendsto (fun k ↦ dualFun f A σ (y k) (c k)) atTop (𝓝 (dualValue (dualFun f A σ))) ∧
      Tendsto (fun k ↦ dualFun f A σ (y k) (c k)) atTop (𝓝 (primalValue φ)) ∧
      primalValue φ = dualValue (dualFun f A σ) ∧
      IsBounded (range x) ∧
      (∃ xbar : X, IsWeakAccumulationPt x xbar) ∧
      (∀ xbar : X, IsWeakAccumulationPt x xbar → xbar ∈ primalSolSet φ) ∧
      (∀ xbar : X, MapClusterPt (toWeakSpace ℝ X xbar) atTop (fun k ↦ toWeakSpace ℝ X (x k)) →
        xbar ∈ primalSolSet φ) := by
  rcases isProperWeakLsc_iff.mp hH0 with ⟨hφ_prop, _⟩
  rcases isProperWeakLevelCompact_iff.mp hH2 with ⟨hf_prop, hf_lsc, hf_wlc⟩
  have hf_bot : ∀ p, f p ≠ ⊥ := hf_prop.ne_bot
  have hσ0 : σ 0 = 0 := (isZeroUniqueMinimizer_iff.mp hσ).1
  have hA_zero : A 0 = 0 := hA0.map_zero hσ0
  obtain ⟨hq_mono, hq_bot⟩ := dualFun_mono_of_isDSGRun hf_bot hA0 hσ hrun
  have hmp_lt_top : primalValue φ < ⊤ := primalValue_lt_top hφ_prop
  have hqk_le_mp : ∀ k, dualFun f A σ (y k) (c k) ≤ primalValue φ :=
    fun k ↦ dualFun_le_primalValue hparam hA0 hσ0 (y k) (c k)
  have hmp_ne_bot : primalValue φ ≠ ⊥ := ((hq_bot 0).trans_le (hqk_le_mp 0)).ne'
  have hqk_top : ∀ k, dualFun f A σ (y k) (c k) ≠ ⊤ :=
    fun k ↦ (lt_of_le_of_lt (hqk_le_mp k) hmp_lt_top).ne
  let qreal : ℕ → ℝ := fun k ↦ (dualFun f A σ (y k) (c k)).toReal
  have hqreal_coe : ∀ k, (qreal k : EReal) = dualFun f A σ (y k) (c k) :=
    fun k ↦ EReal.coe_toReal (hqk_top k) (hq_bot k).ne'
  have hqreal_mono : Monotone qreal := fun a b hab ↦
    EReal.coe_le_coe_iff.mp ((hqreal_coe a).trans_le ((hq_mono hab).trans_eq (hqreal_coe b).symm))
  have hqreal_bdd : BddAbove (range qreal) := ⟨(primalValue φ).toReal, by
    rintro _ ⟨k, rfl⟩
    exact EReal.coe_le_coe_iff.mp
      ((hqreal_coe k).trans_le ((hqk_le_mp k).trans_eq
        (EReal.coe_toReal hmp_lt_top.ne hmp_ne_bot).symm))⟩
  let qlim : ℝ := ⨆ k, qreal k
  have hqreal_lim : Tendsto qreal atTop (𝓝 qlim) := tendsto_atTop_ciSup hqreal_mono hqreal_bdd
  have hq_lim : Tendsto (fun k ↦ dualFun f A σ (y k) (c k)) atTop (𝓝 (qlim : EReal)) := by
    simpa only [Function.comp_def, hqreal_coe] using
      (continuous_coe_real_ereal.continuousAt.tendsto.comp hqreal_lim)
  have hqlim_le_md : (qlim : EReal) ≤ dualValue (dualFun f A σ) := by
    obtain ⟨hc_mono, _, _⟩ := c_mono_and_pos_of_isDSGRun hσ hrun
    rcases isDSGRun_iff.mp hrun with ⟨hc0, _⟩
    exact isClosed_Iic.mem_of_tendsto hq_lim (Eventually.of_forall fun k ↦
      le_dualValue (dualFun f A σ) (y k) (hc0.trans (hc_mono (Nat.zero_le k))))
  have hmd_le_mp : dualValue (dualFun f A σ) ≤ primalValue φ :=
    weakDuality hparam hA0 hσ0
  rcases isDSGRun_iff.mp hrun with ⟨_, _, _, _, _, hr_lim, _⟩
  have hinner_usc : UpperSemicontinuous
      (fun w : WeakSpace ℝ H ↦ ((inner ℝ (A ((toWeakSpace ℝ H).symm w)) (y 0) : ℝ) : EReal)) :=
    isWeakUsc_iff.mp (isInnerWeakUsc_iff.mp hA1 (y 0))
  have h0_lt1 : ((inner ℝ (A ((toWeakSpace ℝ H).symm (toWeakSpace ℝ H 0))) (y 0) : ℝ) : EReal) <
      ((1 : ℝ) : EReal) := by
    simp [hA_zero]
  have hev_inner : ∀ᶠ k in atTop, inner ℝ (A (z k)) (y 0) < 1 := by
    filter_upwards [hz_weak.eventually (hinner_usc (toWeakSpace ℝ H 0) ((1 : ℝ) : EReal) h0_lt1)]
      with k hk
    exact EReal.coe_lt_coe_iff.mp (by simpa using hk)
  have hev_r1 : ∀ᶠ k in atTop, r k < 1 := hr_lim.eventually (gt_mem_nhds zero_lt_one)
  let b_lvl : ℝ := qlim + 2
  obtain ⟨U, B, hU_open, h0_U, hB_wc, hUB⟩ := isWeaklyLevelCompact_iff.mp hf_wlc 0 b_lvl
  have hev_zU : ∀ᶠ k in atTop, z k ∈ U := by
    have hopen_w : IsOpen (toWeakSpace ℝ H '' U) := isWeaklyOpen_iff.mp hU_open
    filter_upwards [hz_weak.eventually (hopen_w.mem_nhds (mem_image_of_mem _ h0_U))] with k hk
    rcases hk with ⟨w, hwU, hwz⟩
    exact (toWeakSpace ℝ H).injective hwz ▸ hwU
  have hev_xB : ∀ᶠ k in atTop, x k ∈ B := by
    filter_upwards [hev_inner, hev_r1, hev_zU] with k hinn hr1 hzU
    have hest := (estimate_f_sub_inner_and_sum_le hf_bot hA0 hσ hrun k).1
    have hq_le : dualFun f A σ (y k) (c k) ≤ (qlim : EReal) := by
      rw [← hqreal_coe k, EReal.coe_le_coe_iff]; exact le_ciSup hqreal_bdd k
    have hf_le : f (x k, z k) ≤ (b_lvl : EReal) := by
      by_cases hft : f (x k, z k) = ⊤
      · rw [hft, EReal.top_sub_coe] at hest
        exact False.elim (not_le_of_gt (EReal.coe_lt_top (qlim + 1)) (hest.trans
          (by rw [EReal.coe_add]; exact add_le_add hq_le (EReal.coe_le_coe_iff.mpr hr1.le))))
      lift f (x k, z k) to ℝ using ⟨hft, hf_bot (x k, z k)⟩ with fx hfx
      have hreal : fx - inner ℝ (A (z k)) (y 0) ≤ qlim + r k := EReal.coe_le_coe_iff.mp (by
        rw [EReal.coe_sub, EReal.coe_add]
        exact hest.trans (add_le_add_left hq_le _))
      rw [EReal.coe_le_coe_iff]
      change fx ≤ qlim + 2; linarith
    exact hUB (z k) hzU (mem_sublevelSet_iff.mpr hf_le)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_xB
  have hB_bdd : IsBounded B := hB_wc.isClosed_and_isBounded.2
  have hx_bdd : IsBounded (range x) := by
    have hcov : range x ⊆ image x (Finset.range K₀) ∪ B := by
      rintro _ ⟨k, rfl⟩
      by_cases hk : k < K₀
      · exact Or.inl (mem_image_of_mem x (Finset.mem_range.mpr hk))
      · exact Or.inr (hK₀ k (le_of_not_gt hk))
    exact (((Finset.finite_toSet _).image x).isBounded.union hB_bdd).subset hcov
  have hB_seq : IsWeaklySeqCompact B := isWeaklyCompact_iff_isWeaklySeqCompact.mp hB_wc
  obtain ⟨x₀, _, ψ, hψ, hlim_ψ⟩ := isWeaklySeqCompact_iff_subseq.mp hB_seq
    (fun j ↦ x (K₀ + j)) fun j ↦ hK₀ _ (Nat.le_add_right _ _)
  have hex_acc : ∃ xbar : X, IsWeakAccumulationPt x xbar :=
    ⟨x₀, fun j ↦ K₀ + ψ j, fun a b hab ↦ Nat.add_lt_add_left (hψ hab) K₀, hlim_ψ⟩
  let g : X × H → EReal := fun p ↦ f p - ((inner ℝ (A p.2) (y 0) : ℝ) : EReal)
  have hg_lsc : LowerSemicontinuous (fun w : WeakSpace ℝ (X × H) ↦
      g ((toWeakSpace ℝ (X × H)).symm w)) := by
    have hneg_w : IsWeakLsc (fun p : X × H ↦ -((inner ℝ (A p.2) (y 0) : ℝ) : EReal)) := by
      rw [isWeakLsc_iff]
      have h1 : LowerSemicontinuous (fun v : WeakSpace ℝ H ↦
          -((inner ℝ (A ((toWeakSpace ℝ H).symm v)) (y 0) : ℝ) : EReal)) :=
        isWeakLsc_iff.mp (hA1.isWeakLsc_neg_inner (y 0))
      have hcont : Continuous (fun w : WeakSpace ℝ (X × H) ↦ (weakSpaceProdHomeomorph X H w).2) :=
        continuous_snd.comp (weakSpaceProdHomeomorph X H).continuous
      simpa only [Function.comp_def, weakSpaceProdHomeomorph_apply, LinearEquiv.symm_apply_apply]
        using h1.comp hcont
    have hg_eq : g = fun p ↦ f p + -((inner ℝ (A p.2) (y 0) : ℝ) : EReal) := by
      ext p; simp [g, sub_eq_add_neg]
    exact isWeakLsc_iff.mp (hg_eq ▸ hf_lsc.add hneg_w)
  have hcluster_le : ∀ xbar : X,
      MapClusterPt (toWeakSpace ℝ X xbar) atTop (fun k ↦ toWeakSpace ℝ X (x k)) →
        φ xbar ≤ (qlim : EReal) := fun xbar hcl ↦ by
    have hforall_eps : ∀ ε : ℝ, 0 < ε → φ xbar ≤ ((qlim + ε : ℝ) : EReal) := fun ε hε ↦ by
      let Sε : Set (WeakSpace ℝ (X × H)) :=
        {w | g ((toWeakSpace ℝ (X × H)).symm w) ≤ ((qlim + ε : ℝ) : EReal)}
      have hSε_closed : IsClosed Sε := hg_lsc.isClosed_preimage ((qlim + ε : ℝ) : EReal)
      have hev_Sε : ∀ᶠ k in atTop, toWeakSpace ℝ (X × H) (x k, z k) ∈ Sε := by
        filter_upwards [hr_lim.eventually (gt_mem_nhds hε)] with k hrk
        change g (x k, z k) ≤ ((qlim + ε : ℝ) : EReal)
        have hest := (estimate_f_sub_inner_and_sum_le hf_bot hA0 hσ hrun k).1
        have hq_le : dualFun f A σ (y k) (c k) ≤ (qlim : EReal) := by
          rw [← hqreal_coe k, EReal.coe_le_coe_iff]; exact le_ciSup hqreal_bdd k
        exact hest.trans (by
          rw [EReal.coe_add]; exact add_le_add hq_le (EReal.coe_le_coe_iff.mpr hrk.le))
      have hpair_cl : MapClusterPt (toWeakSpace ℝ (X × H) (xbar, 0)) atTop
          (fun k ↦ toWeakSpace ℝ (X × H) (x k, z k)) := by
        rw [MapClusterPt, clusterPt_iff_nonempty]
        intro U hU V hV
        have himg_nhds : (weakSpaceProdHomeomorph X H).symm ⁻¹' U ∈
            𝓝 (toWeakSpace ℝ X xbar, toWeakSpace ℝ H 0) := by
          refine (weakSpaceProdHomeomorph X H).symm.continuous.continuousAt.preimage_mem_nhds ?_
          simpa using hU
        rw [nhds_prod_eq] at himg_nhds
        rcases mem_prod_iff.mp himg_nhds with ⟨U₁, hU₁, U₂, hU₂, hprod_sub⟩
        rcases mem_map.mp hV with hV_ev
        have hev_both : ∀ᶠ k in atTop, toWeakSpace ℝ H (z k) ∈ U₂ ∧ k ∈ (fun k ↦
            toWeakSpace ℝ (X × H) (x k, z k)) ⁻¹' V :=
          (hz_weak.eventually hU₂).and hV_ev
        have hfreq_x : ∃ᶠ k in atTop, toWeakSpace ℝ X (x k) ∈ U₁ :=
          hcl.frequently hU₁
        obtain ⟨k, hxk, hzk, hkV⟩ := (hfreq_x.and_eventually hev_both).exists
        refine ⟨toWeakSpace ℝ (X × H) (x k, z k), ?_, hkV⟩
        have hmem_pre : (toWeakSpace ℝ X (x k), toWeakSpace ℝ H (z k)) ∈
            (weakSpaceProdHomeomorph X H).symm ⁻¹' U := hprod_sub ⟨hxk, hzk⟩
        simpa using hmem_pre
      have hmem_Sε : toWeakSpace ℝ (X × H) (xbar, 0) ∈ Sε :=
        hSε_closed.mem_of_mapClusterPt hpair_cl hev_Sε
      have hg0 : g (xbar, 0) = φ xbar := by
        simp [g, hA_zero, hparam.apply_zero]
      have hmem_g : g (xbar, 0) ≤ ((qlim + ε : ℝ) : EReal) := by
        simpa only [Sε, mem_ofPred_eq, LinearEquiv.symm_apply_apply] using hmem_Sε
      rwa [hg0] at hmem_g
    have hφ_top : φ xbar ≠ ⊤ :=
      (lt_of_le_of_lt (hforall_eps 1 zero_lt_one) (EReal.coe_lt_top _)).ne
    lift φ xbar to ℝ using ⟨hφ_top, hφ_prop.ne_bot xbar⟩ with v hv
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (hv ▸ hforall_eps ε hε)
  have hx₀_le : φ x₀ ≤ (qlim : EReal) :=
    hcluster_le x₀ (IsWeakAccumulationPt.mapClusterPt ⟨_,
      fun a b hab ↦ Nat.add_lt_add_left (hψ hab) K₀, hlim_ψ⟩)
  have hmp_eq_qlim : primalValue φ = (qlim : EReal) :=
    le_antisymm ((primalValue_le φ x₀).trans hx₀_le) (hqlim_le_md.trans hmd_le_mp)
  have hstrong : primalValue φ = dualValue (dualFun f A σ) :=
    le_antisymm (hmp_eq_qlim.trans_le hqlim_le_md) hmd_le_mp
  have hsol_of_cl : ∀ xbar : X,
      MapClusterPt (toWeakSpace ℝ X xbar) atTop (fun k ↦ toWeakSpace ℝ X (x k)) →
        xbar ∈ primalSolSet φ := fun xbar hcl ↦
    mem_primalSolSet_iff.mpr
      (le_antisymm (hmp_eq_qlim ▸ hcluster_le xbar hcl) (primalValue_le φ xbar))
  exact ⟨hstrong ▸ hmp_eq_qlim ▸ hq_lim, hmp_eq_qlim ▸ hq_lim, hstrong, hx_bdd, hex_acc,
    fun xbar hacc ↦ hsol_of_cl xbar hacc.mapClusterPt, hsol_of_cl⟩

end TechnicalEstimatesAndPrimalConvergence

section BoundedVanishingSeq

/-- **Condition `(prop)` (`\eqref{prop}`).** An augmenting function $\sigma : H \to
\overline{\mathbb{R}}$ maps every sequence $(w_k)$ along which $\sigma(w_k) \downarrow 0$
(antitone and tending to $0$) to a norm-bounded sequence. -/
def HasBoundedVanishingSeq {H : Type*} [SeminormedAddCommGroup H] (σ : H → EReal) : Prop :=
  ∀ w : ℕ → H, Antitone (fun k ↦ σ (w k)) →
    Tendsto (fun k ↦ σ (w k)) atTop (𝓝 (0 : EReal)) → IsBounded (range w)

/-- Definitional unfolding of `HasBoundedVanishingSeq`. -/
theorem hasBoundedVanishingSeq_def {H : Type*} [SeminormedAddCommGroup H] (σ : H → EReal) :
    HasBoundedVanishingSeq σ ↔ ∀ w : ℕ → H, Antitone (fun k ↦ σ (w k)) →
      Tendsto (fun k ↦ σ (w k)) atTop (𝓝 (0 : EReal)) → IsBounded (range w) := Iff.rfl

@[simp, grind =]
theorem hasBoundedVanishingSeq_iff {H : Type*} [SeminormedAddCommGroup H] {σ : H → EReal} :
    HasBoundedVanishingSeq σ ↔ ∀ w : ℕ → H, Antitone (fun k ↦ σ (w k)) →
      Tendsto (fun k ↦ σ (w k)) atTop (𝓝 (0 : EReal)) → IsBounded (range w) := Iff.rfl

/-- Under `IsZeroUniqueMinimizer σ`, condition `\eqref{prop}` (`HasBoundedVanishingSeq σ`,
requiring monotonicity $\sigma(w_k) \downarrow 0$) is equivalent to boundedness of $\{w_k\}$ for
every sequence with $\sigma(w_k) \to 0$. -/
theorem hasBoundedVanishingSeq_iff_forall_tendsto {H : Type*} [NormedAddCommGroup H]
    {σ : H → EReal} (hσ : IsZeroUniqueMinimizer σ) :
    HasBoundedVanishingSeq σ ↔
      ∀ w : ℕ → H, Tendsto (fun k ↦ σ (w k)) atTop (𝓝 (0 : EReal)) → IsBounded (range w) := by
  refine ⟨fun hprop w hw_lim ↦ ?_, fun hall w _ hw_lim ↦ hall w hw_lim⟩
  by_contra hunbdd
  have hunbdd_tail : ∀ (N : ℕ) (R : ℝ), ∃ k ≥ N, R < ‖w k‖ := fun N R ↦ by
    obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp
      ((Finset.finite_toSet (Finset.range N)).image w).isBounded
    have hex : ∃ k : ℕ, max R M₀ < ‖w k‖ := by
      by_contra hle; push Not at hle
      exact hunbdd (isBounded_iff_forall_norm_le.mpr ⟨max R M₀, by rintro _ ⟨k, rfl⟩; exact hle k⟩)
    obtain ⟨k, hk⟩ := hex
    refine ⟨k, ?_, lt_of_le_of_lt (le_max_left R M₀) hk⟩
    by_contra hkN
    exact not_lt_of_ge
      (hM₀ (w k) (mem_image_of_mem w (Finset.mem_range.mpr (lt_of_not_ge hkN))))
      (lt_of_le_of_lt (le_max_right R M₀) hk)
  have hnext : ∀ (j : ℕ) (p : {k : ℕ // (j : ℝ) < ‖w k‖}),
      ∃ k : ℕ, p.1 < k ∧ ((j + 1 : ℕ) : ℝ) < ‖w k‖ ∧ σ (w k) ≤ σ (w p.1) := fun j p ↦ by
    have hwp_ne : w p.1 ≠ 0 := fun h0 ↦
      not_lt_of_ge (by simp [h0]) (lt_of_le_of_lt (Nat.cast_nonneg j) p.2)
    have hσp_pos : (0 : EReal) < σ (w p.1) := (isZeroUniqueMinimizer_iff.mp hσ).2 (w p.1) hwp_ne
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hw_lim.eventually (Iio_mem_nhds hσp_pos))
    obtain ⟨k, hk_ge, hk_norm⟩ := hunbdd_tail (max (p.1 + 1) N₁) ((j + 1 : ℕ) : ℝ)
    exact ⟨k, lt_of_lt_of_le (Nat.lt_succ_self p.1) ((le_max_left _ _).trans hk_ge), hk_norm,
      (hN₁ k ((le_max_right _ _).trans hk_ge)).le⟩
  obtain ⟨k₀, _, hk₀⟩ := hunbdd_tail 0 ((0 : ℕ) : ℝ)
  let pack : ∀ j : ℕ, {k : ℕ // (j : ℝ) < ‖w k‖} :=
    Nat.rec ⟨k₀, hk₀⟩ fun j p ↦
      ⟨Classical.choose (hnext j p), (Classical.choose_spec (hnext j p)).2.1⟩
  let φ : ℕ → ℕ := fun j ↦ (pack j).1
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun j ↦ (Classical.choose_spec (hnext j (pack j))).1
  have hφ_anti : Antitone (fun j ↦ σ (w (φ j))) :=
    antitone_nat_of_succ_le fun j ↦ (Classical.choose_spec (hnext j (pack j))).2.2
  have hbdd_sub : IsBounded (range fun j ↦ w (φ j)) :=
    hprop (fun j ↦ w (φ j)) hφ_anti (hw_lim.comp hφ_strict.tendsto_atTop)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hbdd_sub
  obtain ⟨J, hJ⟩ := exists_nat_gt B
  exact not_lt_of_ge (hB (w (φ J)) (mem_range_self J)) (hJ.trans (pack J).2)

/-- Every conditionally coercive function satisfies `HasBoundedVanishingSeq` (`\eqref{prop}`). -/
theorem IsCondCoercive.hasBoundedVanishingSeq {H : Type*} [SeminormedAddCommGroup H]
    {σ : H → EReal} (h : IsCondCoercive σ) : HasBoundedVanishingSeq σ := by
  obtain ⟨Kσ, hKσ, hbdd⟩ := isCondCoercive_iff.mp h
  intro w _ hw_lim
  have hpos : (0 : EReal) < (Kσ : EReal) := EReal.coe_pos.mpr hKσ
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hw_lim.eventually (Iio_mem_nhds hpos))
  have hcov : range w ⊆ image w (Finset.range K₀) ∪ sublevelSet σ Kσ := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < K₀
    · exact Or.inl (mem_image_of_mem w (Finset.mem_range.mpr hk))
    · exact Or.inr (mem_sublevelSet_iff.mpr (hK₀ k (le_of_not_gt hk)).le)
  exact (((Finset.finite_toSet _).image w).isBounded.union hbdd).subset hcov

/-- Every conditionally coercive augmenting function (`IsAugmentingCondCoercive`) satisfies
`HasBoundedVanishingSeq` (`\eqref{prop}`). -/
theorem IsAugmentingCondCoercive.hasBoundedVanishingSeq {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {σ : H → EReal} {Kσ : ℝ} (h : IsAugmentingCondCoercive σ Kσ) :
    HasBoundedVanishingSeq σ :=
  h.isCondCoercive.hasBoundedVanishingSeq

/-- Every coercive augmenting function (`IsAugmentingCoercive`) satisfies
`HasBoundedVanishingSeq` (`\eqref{prop}`). -/
theorem IsAugmentingCoercive.hasBoundedVanishingSeq {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {σ : H → EReal} (h : IsAugmentingCoercive σ) :
    HasBoundedVanishingSeq σ :=
  (h.isAugmentingCondCoercive zero_lt_one).hasBoundedVanishingSeq

/-- On a real Hilbert space $H$, if $\sigma$ is weakly lower semicontinuous, has $0$ as its unique
minimizer, and satisfies `HasBoundedVanishingSeq σ`, then $\sigma(z_k) \to 0$ implies weak
convergence $z_k \rightharpoonup 0$ in $H$. -/
theorem tendsto_weak_zero_of_hasBoundedVanishingSeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {σ : H → EReal}
    (hσ_lsc : IsWeakLsc σ) (hσ_zero : IsZeroUniqueMinimizer σ) (hprop : HasBoundedVanishingSeq σ)
    {z : ℕ → H} (hlim : Tendsto (fun k ↦ σ (z k)) atTop (𝓝 (0 : EReal))) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H 0)) := by
  have hz_bdd : IsBounded (range z) :=
    (hasBoundedVanishingSeq_iff_forall_tendsto hσ_zero).mp hprop z hlim
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  by_contra hnot
  rw [Filter.Tendsto, Filter.le_def] at hnot; push Not at hnot
  obtain ⟨V, hV_nhds, hV_not⟩ := hnot
  obtain ⟨φ_sub, hφ_sub, hφ_notMem⟩ :=
    Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp hV_not)
  obtain ⟨ztilde, ψ_sub, hψ_sub, hztilde⟩ := exists_weakly_convergent_subseq_of_isBounded hrefl
    (hz_bdd.subset (range_comp_subset_range φ_sub z))
  let μ : ℕ → ℕ := fun j ↦ φ_sub (ψ_sub j)
  have hμ : StrictMono μ := hφ_sub.comp hψ_sub
  have hlim_sub : Tendsto (fun j ↦ σ (z (μ j))) atTop (𝓝 (0 : EReal)) :=
    hlim.comp hμ.tendsto_atTop
  have hztilde_eq : ztilde = 0 := hσ_zero.eq_zero_of_le_zero
    ((hσ_lsc.le_liminf_of_tendsto hztilde).trans_eq hlim_sub.liminf_eq)
  rw [hztilde_eq] at hztilde
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hztilde.eventually hV_nhds)
  exact hφ_notMem (ψ_sub j₀) (hj₀ j₀ le_rfl)

/-- Along an infinite DSG run with $\alpha_k \ge \bar\alpha > 0$ and
$\sum_{k=0}^\infty s_k \sigma(z_k) = +\infty$, Lemma 4.1(a) forces $\sigma(z_k) \to 0$. -/
theorem tendsto_sigma_zero_of_not_summable {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f) (hφ : IsProper φ)
    (hf_bot : ∀ p, f p ≠ ⊥) {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hσ : IsZeroUniqueMinimizer σ)
    {αmax αbar : ℝ} (hαbar : 0 < αbar)
    {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq s) (hα_ge : ∀ k, αbar ≤ αseq k)
    (hnot_sum : ¬ Summable (fun k ↦ s k * (σ (z k)).toReal)) :
    Tendsto (fun k ↦ σ (z k)) atTop (𝓝 (0 : EReal)) := by
  have hσ_nn : ∀ w, 0 ≤ σ w := hσ.nonneg
  have hσ0 : σ 0 = 0 := (isZeroUniqueMinimizer_iff.mp hσ).1
  obtain ⟨_, hσ_top, _⟩ := c_mono_and_pos_of_isDSGRun hσ hrun
  obtain ⟨_, hqk_bot⟩ := dualFun_mono_of_isDSGRun hf_bot hA0 hσ hrun
  rcases isDSGRun_iff.mp hrun with ⟨_, _, _, _, _, hr_lim, _, _, hs, _⟩
  let g : ℕ → ℝ := fun j ↦ s j * (σ (z j)).toReal
  have hg_nn : ∀ j, 0 ≤ g j := fun j ↦ mul_nonneg (hs j).le (EReal.toReal_nonneg (hσ_nn _))
  have hS_top : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, g j) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hg_nn).mp hnot_sum
  have hmp_top : primalValue φ ≠ ⊤ := (primalValue_lt_top hφ).ne
  have hqk_le_mp : ∀ m, dualFun f A σ (y m) (c m) ≤ primalValue φ :=
    fun m ↦ dualFun_le_primalValue hparam hA0 hσ0 (y m) (c m)
  have hmp_bot : primalValue φ ≠ ⊥ := ((hqk_bot 0).trans_le (hqk_le_mp 0)).ne'
  have hqk_real_le : ∀ k, (dualFun f A σ (y k) (c k)).toReal ≤ (primalValue φ).toReal :=
    fun k ↦ EReal.coe_le_coe_iff.mp (by
      rw [EReal.coe_toReal (lt_of_le_of_lt (hqk_le_mp k) (lt_top_iff_ne_top.mpr hmp_top)).ne
        (hqk_bot k).ne', EReal.coe_toReal hmp_top hmp_bot]
      exact hqk_le_mp k)
  let M : ℝ := max 1 ((primalValue φ).toReal - (dualFun f A σ (y 0) (c 0)).toReal + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hreal_lim : Tendsto (fun k ↦ (σ (z k)).toReal) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev_r : ∀ᶠ k in atTop, r k < 1 := hr_lim.eventually (gt_mem_nhds zero_lt_one)
    have hev_S : ∀ᶠ k in atTop, M / (αbar * ε) < ∑ j ∈ Finset.range k, g j :=
      hS_top.eventually (Filter.eventually_gt_atTop (M / (αbar * ε)))
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hev_r.and hev_S)
    refine ⟨K, fun k hk ↦ ?_⟩
    rcases hK k hk with ⟨hr1, hSk⟩
    have hSk_pos : 0 < ∑ j ∈ Finset.range k, g j :=
      lt_trans (div_pos hM_pos (mul_pos hαbar hε)) hSk
    have hest := estimate_sigma_mul_sum_le_toReal hparam hφ hf_bot hA0 hσ hrun k
    have hsum_ge : αbar * ∑ j ∈ Finset.range k, g j ≤
        ∑ j ∈ Finset.range k, αseq j * s j * (σ (z j)).toReal := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ by
        rw [mul_assoc (αseq j)]; exact mul_le_mul_of_nonneg_right (hα_ge j) (hg_nn j)
    have hprod_le : (σ (z k)).toReal * (αbar * ∑ j ∈ Finset.range k, g j) ≤ M := by
      have h1 := mul_le_mul_of_nonneg_left hsum_ge (EReal.toReal_nonneg (hσ_nn (z k)))
      have h2 : (dualFun f A σ (y k) (c k)).toReal - (dualFun f A σ (y 0) (c 0)).toReal + r k ≤
          M := (by linarith [hqk_real_le k] :
            _ ≤ (primalValue φ).toReal - (dualFun f A σ (y 0) (c 0)).toReal + 1).trans
              (le_max_right _ _)
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (EReal.toReal_nonneg (hσ_nn (z k)))]
    have hlt_M : M < ε * (αbar * ∑ j ∈ Finset.range k, g j) := by
      have hdiv := (div_lt_iff₀ (mul_pos hαbar hε)).mp hSk
      linarith [show (∑ j ∈ Finset.range k, g j) * (αbar * ε) =
        ε * (αbar * ∑ j ∈ Finset.range k, g j) by ring]
    exact lt_of_mul_lt_mul_right (hprod_le.trans_lt hlt_M) (mul_pos hαbar hSk_pos).le
  have hcoe : ∀ k, (((σ (z k)).toReal : ℝ) : EReal) = σ (z k) :=
    fun k ↦ EReal.coe_toReal (hσ_top k) (ereal_ne_bot_of_nonneg (hσ_nn (z k)))
  simpa only [Function.comp_def, hcoe, EReal.coe_zero] using
    continuous_coe_real_ereal.continuousAt.tendsto.comp hreal_lim

end BoundedVanishingSeq

end Papers.arxiv_2302_02072
