module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Shixiang Chen, Liang
   Ding, Dacheng Tao, "Dynamic Regularized Sharpness Aware Minimization in Federated Learning:
   Approaching Global Consistency and Smooth Landscape", arXiv:2305.11584 (v2),
   https://arxiv.org/abs/2305.11584. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2305_11584.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

/-!
# Federated Dynamic Regularized SAM: Convergence Preliminary Lemmas and Drift Bounds

This module formalizes Appendix C.1 (Preliminary Lemmas 1–3) and the virtual primal-dual
one-round lemmas (Lemma C.4, the squared global step bound, Lemma C.5, and Lemma C.6) of
`arXiv:2305.11584v2` under standard Lean axioms:

1. **Preliminary norm and inner-product inequalities** (`text/appendix.tex:268-305`):
   - Deterministic and `L²`-expectation Cauchy-Schwarz / Jensen sum-of-squares bounds
     `norm_sum_sq_le_card_mul_sum_norm_sq` and `integral_norm_sum_sq_le`.
   - Young's squared triangle inequality `norm_add_sq_le_young` and its `L²`-expectation form
     `integral_norm_add_sq_le_young`.
   - Exact polarization identity `inner_eq_half_norm_sq_sub` and counterexample
     `not_prelim_lemma3_literal` resolving the missing `(1 / 2) * ‖y‖ ^ 2` term in Appendix C.1
     Lemma 3.
2. **Uniform active-subset sampling and virtual primal-dual dynamics**
   (`text/appendix.tex:311-350`):
   - Uniform `n`-subset averaging identities `subsetCard_sum_avg_eq` and
     `uniformSubset_sum_expectation` via `ProbabilityTheory.IsUniformFintype`.
   - Deterministic one-round primal-dual difference `fedSMOO_primal_dual_step_diff`, expected
     update identity `lemma_l1_expectation` (`\label{l1}`), and squared step bound
     `bound_of_overline_w` (`\label{bound_of_overline_w}`).
3. **Local update drift and client-drift recursions** (`text/appendix.tex:352-406`):
   - Local update bound `lemma_l2` (`\label{l2}`).
   - Client-drift recursion `lemma_l3_general` (covering v2's `c = n / (2m - n)`), contractive
     repaired recursion `lemma_l3_repaired` (`c = (2m - n) / n`), full-participation
     specialization `lemma_l3_full_participation`, and counterexample
     `not_lemma_l3_partial_literal` refuting the v1 partial-participation formula of
     Lemma C.6 (`\label{l3}`).

## Main declarations

* `Papers.«arxiv-2305.11584».norm_sum_sq_le_card_mul_sum_norm_sq`
* `Papers.«arxiv-2305.11584».norm_add_sq_le_young`
* `Papers.«arxiv-2305.11584».inner_eq_half_norm_sq_sub`,
  `Papers.«arxiv-2305.11584».not_prelim_lemma3_literal`
* `Papers.«arxiv-2305.11584».subsetCard_sum_avg_eq`,
  `Papers.«arxiv-2305.11584».uniformSubset_sum_expectation`
* `Papers.«arxiv-2305.11584».fedSMOO_primal_dual_step_diff`,
  `Papers.«arxiv-2305.11584».lemma_l1_expectation`,
  `Papers.«arxiv-2305.11584».bound_of_overline_w`
* `Papers.«arxiv-2305.11584».lemma_l2`
* `Papers.«arxiv-2305.11584».lemma_l3_general`,
  `Papers.«arxiv-2305.11584».lemma_l3_repaired`,
  `Papers.«arxiv-2305.11584».lemma_l3_full_participation`,
  `Papers.«arxiv-2305.11584».not_lemma_l3_partial_literal`

## Source correspondence

* `text/appendix.tex`:
  - Appendix C.1 Preliminary Lemma 1 (lines 268–276):
    `norm_sum_sq_le_card_mul_sum_norm_sq`, `integral_norm_sum_sq_le`.
  - Appendix C.1 Preliminary Lemma 2 (lines 278–287):
    `norm_add_sq_le_young`, `integral_norm_add_sq_le_young`.
  - Appendix C.1 Preliminary Lemma 3 (lines 289–305):
    `inner_eq_half_norm_sq_sub`, `neg_inner_eq_half_norm_sq_sub`, `not_prelim_lemma3_literal`.
  - Virtual primal-dual dynamics & Lemma C.4 `\label{l1}` (lines 311–343):
    `subsetCard_sum_avg_eq`, `uniformSubset_sum_expectation`,
    `fedSMOO_primal_dual_step_diff`, `lemma_l1_finite_sum`, `lemma_l1_expectation`.
  - Squared global step bound `\label{bound_of_overline_w}` (lines 345–349):
    `norm_fedSMOOServerAvg_sub_sq_le`, `bound_of_overline_w_finite_sum`, `bound_of_overline_w`.
  - Lemma C.5 `\label{l2}` (lines 352–384): `lemma_l2`.
  - Lemma C.6 `\label{l3}` (lines 386–406): `lemma_l3_general`, `lemma_l3_repaired`,
    `lemma_l3_full_participation`, `lemma_l3_repaired_integral`, `not_lemma_l3_partial_literal`.

## Formalization notes

1. **Appendix C.1 Preliminary Lemma 3 (`text/appendix.tex:292, 302`)**: The source drops the
   nonnegative term `(1 / 2) * ‖y‖ ^ 2` when bounding `⟪x, y⟫ = (1 / 2) * ‖x‖ ^ 2 +
   (1 / 2) * ‖y‖ ^ 2 - (1 / 2) * ‖x - y‖ ^ 2` above by `(1 / 2) * ‖x‖ ^ 2 - (1 / 2) * ‖x - y‖ ^ 2`,
   which fails for `x = 0, y = 1` on `ℝ` (`not_prelim_lemma3_literal`). Subsequent smoothness
   steps in the paper apply the exact polarization identity `inner_eq_half_norm_sq_sub` (with
   both squared norms retained).
2. **Appendix C.1 Lemma C.6 (`text/appendix.tex:391, 401-405`)**: In `arXiv:2305.11584v2`,
   Lemma C.6 states `δ^t ≤ ((2m - 2n) / n) * δ^{t-1} + ((6m - 2n) / (2m - n)) * υ^t` (valid via
   `lemma_l3_general` with `c = n / (2m - n)`), which however has contraction factor
   `(2m - 2n) / n ≥ 1` whenever `3n ≤ 2m`. The earlier v1 preprint instead wrote
   `((2m - 2n) / (2m - n)) * δ^{t-1} + ((6m - 2n) / (2m - n)) * υ^t`, which is refuted at
   `m = 10, n = 1` (`162 / 125 > 508 / 475`) by `not_lemma_l3_partial_literal`. Choosing
   `c = (2m - n) / n` in `lemma_l3_repaired` yields the strictly contractive bound
   `((2m - 2n) / (2m - n)) * δ^{t-1} + (2n / (2m - n) + 2m / n) * υ^t` for all `0 < n ≤ m`.
-/

public section

namespace Papers.arxiv_2305_11584

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

/-! ### 1. Preliminary Inequalities (Appendix C.1, Lemmas 1–3) -/

section PreliminaryLemmas

/-- **Appendix C.1, Lemma 1 (deterministic form)**: for any `K` vectors `x k` in a seminormed
additive commutative group `E`, `‖∑ k : Fin K, x k‖ ^ 2 ≤ K * ∑ k : Fin K, ‖x k‖ ^ 2`. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    {K : ℕ} (x : Fin K → E) :
    ‖∑ k : Fin K, x k‖ ^ 2 ≤ (K : ℝ) * ∑ k : Fin K, ‖x k‖ ^ 2 := by
  have htri : ‖∑ k : Fin K, x k‖ ≤ ∑ k : Fin K, ‖x k‖ := norm_sum_le _ _
  have hsq : ‖∑ k : Fin K, x k‖ ^ 2 ≤ (∑ k : Fin K, ‖x k‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ k : Fin K, (1 : ℝ) * ‖x k‖) ^ 2 ≤
      (∑ _k : Fin K, (1 : ℝ) ^ 2) * ∑ k : Fin K, ‖x k‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin K ↦ (1 : ℝ)) (fun k ↦ ‖x k‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  exact hsq.trans hcs

private theorem memLp_fin_sum {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {K : ℕ} {x : Fin K → Ω → E}
    (hx : ∀ k : Fin K, MemLp (x k) 2 μ) :
    MemLp (fun ω ↦ ∑ k : Fin K, x k ω) 2 μ := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    have hcast : (fun ω ↦ ∑ k : Fin (K + 1), x k ω) =
        (fun ω ↦ ∑ k : Fin K, x k.castSucc ω) + x (Fin.last K) := by
      ext ω
      simp [Fin.sum_univ_castSucc]
    rw [hcast]
    exact (ih fun k ↦ hx k.castSucc).add (hx (Fin.last K))

private theorem integrable_fin_sum_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : ℕ} {f : Fin K → Ω → ℝ} (hf : ∀ k : Fin K, Integrable (f k) μ) :
    Integrable (fun ω ↦ ∑ k : Fin K, f k ω) μ := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    have hcast : (fun ω ↦ ∑ k : Fin (K + 1), f k ω) =
        (fun ω ↦ ∑ k : Fin K, f k.castSucc ω) + f (Fin.last K) := by
      ext ω
      simp [Fin.sum_univ_castSucc]
    rw [hcast]
    exact (ih fun k ↦ hf k.castSucc).add (hf (Fin.last K))

private theorem integral_fin_sum_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : ℕ} {f : Fin K → Ω → ℝ} (hf : ∀ k : Fin K, Integrable (f k) μ) :
    ∫ ω, ∑ k : Fin K, f k ω ∂μ = ∑ k : Fin K, ∫ ω, f k ω ∂μ := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    simp_rw [Fin.sum_univ_castSucc]
    rw [integral_add (integrable_fin_sum_real fun k ↦ hf k.castSucc) (hf (Fin.last K)),
      ih fun k ↦ hf k.castSucc]

/-- **Appendix C.1, Lemma 1 (`L²` expectation form)**: for `K` square-integrable random vectors
`x k : Ω → E`, `𝔼[‖∑ k, x k‖ ^ 2] ≤ K * ∑ k, 𝔼[‖x k‖ ^ 2]`. -/
theorem integral_norm_sum_sq_le {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup E] {K : ℕ} {x : Fin K → Ω → E}
    (hx : ∀ k : Fin K, MemLp (x k) 2 μ) :
    ∫ ω, ‖∑ k : Fin K, x k ω‖ ^ 2 ∂μ ≤ (K : ℝ) * ∑ k : Fin K, ∫ ω, ‖x k ω‖ ^ 2 ∂μ := by
  have hsum_mem : MemLp (fun ω ↦ ∑ k : Fin K, x k ω) 2 μ := memLp_fin_sum hx
  have hint_lhs : Integrable (fun ω ↦ ‖∑ k : Fin K, x k ω‖ ^ 2) μ := by
    simpa using hsum_mem.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hint_each : ∀ k : Fin K, Integrable (fun ω ↦ ‖x k ω‖ ^ 2) μ := fun k ↦ by
    simpa using (hx k).integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hint_rhs : Integrable (fun ω ↦ (K : ℝ) * ∑ k : Fin K, ‖x k ω‖ ^ 2) μ :=
    (integrable_fin_sum_real hint_each).const_mul (K : ℝ)
  calc ∫ ω, ‖∑ k : Fin K, x k ω‖ ^ 2 ∂μ
      ≤ ∫ ω, (K : ℝ) * ∑ k : Fin K, ‖x k ω‖ ^ 2 ∂μ :=
        integral_mono hint_lhs hint_rhs fun ω ↦ norm_sum_sq_le_card_mul_sum_norm_sq (fun k ↦ x k ω)
    _ = (K : ℝ) * ∑ k : Fin K, ∫ ω, ‖x k ω‖ ^ 2 ∂μ := by
        rw [integral_const_mul, integral_fin_sum_real hint_each]

/-- **Appendix C.1, Lemma 2 (Young's squared triangle inequality)**: for `0 < c` and any `x, y` in
a real inner product space `E`, `‖x + y‖ ^ 2 ≤ (1 + c⁻¹) * ‖x‖ ^ 2 + (1 + c) * ‖y‖ ^ 2`. -/
theorem norm_add_sq_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {c : ℝ} (hc : 0 < c) :
    ‖x + y‖ ^ 2 ≤ (1 + c⁻¹) * ‖x‖ ^ 2 + (1 + c) * ‖y‖ ^ 2 := by
  have hsq_nonneg : 0 ≤ (‖x‖ - c * ‖y‖) ^ 2 := sq_nonneg _
  have hinner : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hyoung : 2 * ⟪x, y⟫ ≤ c⁻¹ * ‖x‖ ^ 2 + c * ‖y‖ ^ 2 := by
    have hmul : 2 * c * (‖x‖ * ‖y‖) ≤ ‖x‖ ^ 2 + c ^ 2 * ‖y‖ ^ 2 := by nlinarith
    have hdiv : (2 * c * (‖x‖ * ‖y‖)) / c ≤ (‖x‖ ^ 2 + c ^ 2 * ‖y‖ ^ 2) / c :=
      div_le_div_of_nonneg_right hmul hc.le
    have hleft : (2 * c * (‖x‖ * ‖y‖)) / c = 2 * (‖x‖ * ‖y‖) := by field_simp [hc.ne']
    have hright : (‖x‖ ^ 2 + c ^ 2 * ‖y‖ ^ 2) / c = c⁻¹ * ‖x‖ ^ 2 + c * ‖y‖ ^ 2 := by
      field_simp [hc.ne']
    linarith
  rw [norm_add_sq_real]
  linarith

/-- **Appendix C.1, Lemma 2 (`L²` expectation form)**: for `0 < c` and square-integrable
`x, y : Ω → E`, `𝔼[‖x + y‖ ^ 2] ≤ (1 + c⁻¹) * 𝔼[‖x‖ ^ 2] + (1 + c) * 𝔼[‖y‖ ^ 2]`. -/
theorem integral_norm_add_sq_le_young {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : Ω → E} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) {c : ℝ} (hc : 0 < c) :
    ∫ ω, ‖x ω + y ω‖ ^ 2 ∂μ ≤
      (1 + c⁻¹) * ∫ ω, ‖x ω‖ ^ 2 ∂μ + (1 + c) * ∫ ω, ‖y ω‖ ^ 2 ∂μ := by
  have hint_xy : Integrable (fun ω ↦ ‖x ω + y ω‖ ^ 2) μ := by
    simpa using (hx.add hy).integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hint_x : Integrable (fun ω ↦ ‖x ω‖ ^ 2) μ := by
    simpa using hx.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hint_y : Integrable (fun ω ↦ ‖y ω‖ ^ 2) μ := by
    simpa using hy.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hint_rhs : Integrable (fun ω ↦ (1 + c⁻¹) * ‖x ω‖ ^ 2 + (1 + c) * ‖y ω‖ ^ 2) μ :=
    (hint_x.const_mul (1 + c⁻¹)).add (hint_y.const_mul (1 + c))
  calc ∫ ω, ‖x ω + y ω‖ ^ 2 ∂μ
      ≤ ∫ ω, ((1 + c⁻¹) * ‖x ω‖ ^ 2 + (1 + c) * ‖y ω‖ ^ 2) ∂μ :=
        integral_mono hint_xy hint_rhs fun ω ↦ norm_add_sq_le_young (x ω) (y ω) hc
    _ = (1 + c⁻¹) * ∫ ω, ‖x ω‖ ^ 2 ∂μ + (1 + c) * ∫ ω, ‖y ω‖ ^ 2 ∂μ := by
        rw [integral_add (hint_x.const_mul _) (hint_y.const_mul _),
          integral_const_mul, integral_const_mul]

/-- **Appendix C.1, Lemma 3 (exact polarization identity)**: in any real inner product space `E`,
`⟪x, y⟫ = (1 / 2) * ‖x‖ ^ 2 + (1 / 2) * ‖y‖ ^ 2 - (1 / 2) * ‖x - y‖ ^ 2`. -/
theorem inner_eq_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) :
    ⟪x, y⟫ = (1 / 2) * ‖x‖ ^ 2 + (1 / 2) * ‖y‖ ^ 2 - (1 / 2) * ‖x - y‖ ^ 2 := by
  rw [norm_sub_sq_real]
  ring

/-- Negated polarization identity `-⟪x, y⟫ = (1 / 2) * ‖x - y‖ ^ 2 - (1 / 2) * ‖x‖ ^ 2 -
(1 / 2) * ‖y‖ ^ 2`. -/
theorem neg_inner_eq_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) :
    -⟪x, y⟫ = (1 / 2) * ‖x - y‖ ^ 2 - (1 / 2) * ‖x‖ ^ 2 - (1 / 2) * ‖y‖ ^ 2 := by
  rw [inner_eq_half_norm_sq_sub]
  ring

/-- **Erratum 1 counterexample (Appendix C.1, Lemma 3)**: the source's simplified inequality
`⟪x, y⟫ ≤ (1 / 2) * ‖x‖ ^ 2 - (1 / 2) * ‖x - y‖ ^ 2` (which drops `(1 / 2) * ‖y‖ ^ 2`) is false on
`ℝ`, as witnessed by `x = 0, y = 1`. -/
theorem not_prelim_lemma3_literal :
    ∃ x y : ℝ, ¬ (⟪x, y⟫ ≤ (1 / 2) * ‖x‖ ^ 2 - (1 / 2) * ‖x - y‖ ^ 2) := by
  refine ⟨0, 1, ?_⟩
  norm_num

end PreliminaryLemmas

/-! ### 2. Uniform Active-Subset Averaging and Lemma C.4 -/

section ActiveSubsetAndLemmaL1

/-- Double-counting symmetry over `n`-element subsets of `Fin m`: for `0 < n ≤ m`, the uniform
average over all `S : {S : Finset (Fin m) // S.card = n}` of `(1 / n) • ∑ i ∈ S.1, v i` equals the
full-client average `(1 / m) • ∑ i : Fin m, v i`. -/
theorem subsetCard_sum_avg_eq {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (v : Fin m → E) :
    (Fintype.card {S : Finset (Fin m) // S.card = n} : ℝ)⁻¹ •
        ∑ S : {S : Finset (Fin m) // S.card = n}, (n : ℝ)⁻¹ • ∑ i ∈ S.1, v i =
      (m : ℝ)⁻¹ • ∑ i : Fin m, v i := by
  classical
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  let α := {S : Finset (Fin m) // S.card = n}
  let deg : Fin m → ℕ := fun i ↦ (Finset.univ.filter (fun S : α ↦ i ∈ S.1)).card
  have hdeg_const : ∀ i j : Fin m, deg i = deg j := by
    intro i j
    let swapS : α ≃ α :=
      { toFun := fun S ↦
          ⟨S.1.map (Equiv.swap i j).toEmbedding, by simp [S.2]⟩
        invFun := fun S ↦
          ⟨S.1.map (Equiv.swap i j).toEmbedding, by simp [S.2]⟩
        left_inv := fun S ↦ by
          ext x
          simp
        right_inv := fun S ↦ by
          ext x
          simp }
    refine Finset.card_bij (fun S _ ↦ swapS S) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact Finset.mem_map.mpr ⟨i, hS, by simp⟩
    · intro S₁ _ S₂ _ h
      exact swapS.injective h
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨swapS.symm S, ?_, swapS.apply_symm_apply S⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapS, Equiv.coe_fn_symm_mk]
      exact Finset.mem_map.mpr ⟨j, hS, by simp⟩
  let i₀ : Fin m := ⟨0, hm⟩
  let c : ℕ := deg i₀
  have hdeg_eq : ∀ i : Fin m, deg i = c := fun i ↦ hdeg_const i i₀
  have hcount : Fintype.card α * n = m * c := by
    have hsum_card : ∑ S : α, S.1.card = Fintype.card α * n := by
      simp_rw [fun S : α ↦ S.2]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hswap : ∑ S : α, S.1.card = ∑ i : Fin m, deg i := by
      have hcard_eq : ∀ S : α, S.1.card = ∑ i : Fin m, if i ∈ S.1 then 1 else 0 := by
        intro S
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul, mul_one]
      simp_rw [hcard_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum_card] at hswap
    simp_rw [hdeg_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hswap
    exact hswap
  have hne_alpha : Nonempty α := by
    refine ⟨⟨Finset.univ.filter (fun i : Fin m ↦ i.1 < n), ?_⟩⟩
    have hbij : Finset.univ.filter (fun i : Fin m ↦ i.1 < n) =
        (Finset.range n).attachFin (fun k hk ↦ lt_of_lt_of_le (Finset.mem_range.mp hk) hnm) := by
      ext i
      simp
    rw [hbij, Finset.card_attachFin, Finset.card_range]
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hc_pos : (0 : ℝ) < c := by
    have hmc : 0 < m * c := hcount ▸ Nat.mul_pos Fintype.card_pos hn
    exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hmc)
  have hsum_double : ∑ S : α, ∑ i ∈ S.1, v i = (c : ℝ) • ∑ i : Fin m, v i := by
    have hinner_ite : ∀ S : α, ∑ i ∈ S.1, v i = ∑ i : Fin m, if i ∈ S.1 then v i else 0 := by
      intro S
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hinner_ite]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    change (deg i : ℝ) • v i = (c : ℝ) • v i
    rw [hdeg_eq i]
  change (Fintype.card α : ℝ)⁻¹ • ∑ S : α, (n : ℝ)⁻¹ • ∑ i ∈ S.1, v i = (m : ℝ)⁻¹ • ∑ i : Fin m, v i
  rw [← Finset.smul_sum, hsum_double, smul_smul, smul_smul]
  congr 1
  have hcount_real : (Fintype.card α : ℝ) * (n : ℝ) = (m : ℝ) * (c : ℝ) := by
    exact_mod_cast hcount
  calc (Fintype.card α : ℝ)⁻¹ * (n : ℝ)⁻¹ * (c : ℝ)
      = ((Fintype.card α : ℝ) * (n : ℝ))⁻¹ * (c : ℝ) := by rw [mul_inv]
    _ = ((m : ℝ) * (c : ℝ))⁻¹ * (c : ℝ) := by rw [hcount_real]
    _ = (m : ℝ)⁻¹ := by field_simp [hm_pos.ne', hc_pos.ne']

/-- **Uniform active-subset expectation**: under `ProbabilityTheory.IsUniformFintype S μ` over
`{S : Finset (Fin m) // S.card = n}` (`0 < n ≤ m`), the Bochner expectation of the active-client
average `(1 / n) • ∑ i ∈ (S ω).1, v i` equals the full-client average `(1 / m) • ∑ i, v i`. -/
theorem uniformSubset_sum_expectation {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {S : Ω → {S : Finset (Fin m) // S.card = n}}
    (hS : ProbabilityTheory.IsUniformFintype S μ) (v : Fin m → E) :
    ∫ ω, (n : ℝ)⁻¹ • ∑ i ∈ (S ω).1, v i ∂μ = (m : ℝ)⁻¹ • ∑ i : Fin m, v i := by
  rw [hS.integral_comp (fun T : {S : Finset (Fin m) // S.card = n} ↦ (n : ℝ)⁻¹ • ∑ i ∈ T.1, v i)]
  exact subsetCard_sum_avg_eq hn hnm v

/-- Real-valued scalar specialization of `uniformSubset_sum_expectation`. -/
private lemma uniformSubset_real_sum_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {S : Ω → {S : Finset (Fin m) // S.card = n}}
    (hS : ProbabilityTheory.IsUniformFintype S μ) (φ : Fin m → ℝ) :
    ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ (S ω).1, φ i ∂μ = (m : ℝ)⁻¹ * ∑ i : Fin m, φ i := by
  simpa [smul_eq_mul] using uniformSubset_sum_expectation hn hnm hS φ

/-- **Exact deterministic one-round primal-dual difference**: under the virtual first-order
optimality condition `β • (gradF i - lam i) + (wTilde i - wGlobal) = 0`, global virtual iterate
`wBar = wGlobal + β • lamGlobal`, and partial-participation update
`wNext i = if i ∈ S then wTilde i else wPrev i` with `S.card = n` (`0 < n`), the active average
shift satisfies `fedSMOOServerAvg S wNext - wBar = (1 / n) • ∑ i ∈ S, β • (lam i - lamGlobal -
gradF i)`. -/
theorem fedSMOO_primal_dual_step_diff {m n : ℕ} (hn : 0 < n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℝ} (S : Finset (Fin m)) (hScard : S.card = n)
    (wGlobal lamGlobal wBar : E) (wPrev wTilde lam gradF : Fin m → E)
    (hopt : ∀ i : Fin m, β • (gradF i - lam i) + (wTilde i - wGlobal) = 0)
    (hwBar : wBar = wGlobal + β • lamGlobal) :
    let wNext : Fin m → E := fun i ↦ if i ∈ S then wTilde i else wPrev i
    fedSMOOServerAvg S wNext - wBar =
      (n : ℝ)⁻¹ • ∑ i ∈ S, (β • (lam i - lamGlobal - gradF i)) := by
  intro wNext
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hwBar_avg : (n : ℝ)⁻¹ • ∑ _i ∈ S, wBar = wBar := by
    rw [Finset.sum_const, hScard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hn_pos.ne', one_smul]
  have havg_eq : fedSMOOServerAvg S wNext = (n : ℝ)⁻¹ • ∑ i ∈ S, wTilde i := by
    rw [fedSMOOServerAvg_apply, hScard]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
  calc fedSMOOServerAvg S wNext - wBar
      = (n : ℝ)⁻¹ • ∑ i ∈ S, wTilde i - (n : ℝ)⁻¹ • ∑ _i ∈ S, wBar := by
        rw [havg_eq, hwBar_avg]
    _ = (n : ℝ)⁻¹ • ∑ i ∈ S, (wTilde i - wBar) := by
        rw [← smul_sub, ← Finset.sum_sub_distrib]
    _ = (n : ℝ)⁻¹ • ∑ i ∈ S, (β • (lam i - lamGlobal - gradF i)) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hw_sub : wTilde i - wGlobal = β • (lam i - gradF i) := by
          have h0 := hopt i
          calc wTilde i - wGlobal
              = -(β • (gradF i - lam i)) := eq_neg_of_add_eq_zero_right h0
            _ = β • (lam i - gradF i) := by rw [← smul_neg, neg_sub]
        calc wTilde i - wBar
            = (wTilde i - wGlobal) - β • lamGlobal := by rw [hwBar]; abel
          _ = β • (lam i - gradF i) - β • lamGlobal := by rw [hw_sub]
          _ = β • (lam i - lamGlobal - gradF i) := by
              rw [← smul_sub]
              congr 1
              abel

/-- **Lemma C.4 (`\label{l1}`, finite-sum uniform average form)**: averaging `w̄^{t+1} - w̄^t`
uniformly over all `n`-element active subsets `S` yields `-(β / m) • ∑ i, ∇ℱ_i(w̃_i^t)`. -/
theorem lemma_l1_finite_sum {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℝ} (wGlobal lamGlobal wBar : E) (wPrev wTilde lam gradF : Fin m → E)
    (hopt : ∀ i : Fin m, β • (gradF i - lam i) + (wTilde i - wGlobal) = 0)
    (hlamGlobal : lamGlobal = (m : ℝ)⁻¹ • ∑ i : Fin m, lam i)
    (hwBar : wBar = wGlobal + β • lamGlobal) :
    (Fintype.card {S : Finset (Fin m) // S.card = n} : ℝ)⁻¹ •
        ∑ S : {S : Finset (Fin m) // S.card = n},
          (fedSMOOServerAvg S.1 (fun i ↦ if i ∈ S.1 then wTilde i else wPrev i) - wBar) =
      -((β / (m : ℝ)) • ∑ i : Fin m, gradF i) := by
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hstep : ∀ S : {S : Finset (Fin m) // S.card = n},
      fedSMOOServerAvg S.1 (fun i ↦ if i ∈ S.1 then wTilde i else wPrev i) - wBar =
        (n : ℝ)⁻¹ • ∑ i ∈ S.1, (β • (lam i - lamGlobal - gradF i)) := fun S ↦
    fedSMOO_primal_dual_step_diff hn S.1 S.2 wGlobal lamGlobal wBar wPrev wTilde lam gradF
      hopt hwBar
  simp_rw [hstep]
  rw [subsetCard_sum_avg_eq hn hnm (fun i ↦ β • (lam i - lamGlobal - gradF i))]
  have hsum_lam : ∑ i : Fin m, (lam i - lamGlobal) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, hlamGlobal, smul_smul, mul_inv_cancel₀ hm_pos.ne',
      one_smul, sub_self]
  have hsum_all : ∑ i : Fin m, (β • (lam i - lamGlobal - gradF i)) =
      -(β • ∑ i : Fin m, gradF i) := by
    have hsplit : ∀ i : Fin m,
        β • (lam i - lamGlobal - gradF i) = β • (lam i - lamGlobal) - β • gradF i :=
      fun i ↦ smul_sub β (lam i - lamGlobal) (gradF i)
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hsum_lam, smul_zero, zero_sub,
      ← Finset.smul_sum]
  rw [hsum_all, smul_neg, smul_smul, div_eq_inv_mul]

/-- **Lemma C.4 (`\label{l1}`, Bochner expectation form)**: under uniform `n`-subset selection
`IsUniformFintype S μ`, `𝔼_S[w̄^{t+1} - w̄^t] = -(β / m) • ∑ i, ∇ℱ_i(w̃_i^t)`. -/
theorem lemma_l1_expectation {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {S : Ω → {S : Finset (Fin m) // S.card = n}}
    (hS : ProbabilityTheory.IsUniformFintype S μ)
    {β : ℝ} (wGlobal lamGlobal wBar : E) (wPrev wTilde lam gradF : Fin m → E)
    (hopt : ∀ i : Fin m, β • (gradF i - lam i) + (wTilde i - wGlobal) = 0)
    (hlamGlobal : lamGlobal = (m : ℝ)⁻¹ • ∑ i : Fin m, lam i)
    (hwBar : wBar = wGlobal + β • lamGlobal) :
    ∫ ω, (fedSMOOServerAvg (S ω).1
      (fun i ↦ if i ∈ (S ω).1 then wTilde i else wPrev i) - wBar) ∂μ =
      -((β / (m : ℝ)) • ∑ i : Fin m, gradF i) := by
  rw [hS.integral_comp (fun T : {S : Finset (Fin m) // S.card = n} ↦
    fedSMOOServerAvg T.1 (fun i ↦ if i ∈ T.1 then wTilde i else wPrev i) - wBar)]
  exact lemma_l1_finite_sum hn hnm wGlobal lamGlobal wBar wPrev wTilde lam gradF hopt
    hlamGlobal hwBar

/-- **Deterministic per-subset bound (`\label{bound_of_overline_w}` step 1)**: for every active
subset `S` of size `n > 0`, `‖w̄^{t+1}(S) - w̄^t‖ ^ 2 ≤ (1 / n) * ∑ i ∈ S, ‖w̃_i^t - w̄^t‖ ^ 2`. -/
theorem norm_fedSMOOServerAvg_sub_sq_le {m n : ℕ} (hn : 0 < n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset (Fin m)) (hScard : S.card = n) (wBar : E) (wPrev wTilde : Fin m → E) :
    ‖fedSMOOServerAvg S (fun i ↦ if i ∈ S then wTilde i else wPrev i) - wBar‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i ∈ S, ‖wTilde i - wBar‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hwBar_avg : (n : ℝ)⁻¹ • ∑ _i ∈ S, wBar = wBar := by
    rw [Finset.sum_const, hScard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hn_pos.ne', one_smul]
  have hdiff : fedSMOOServerAvg S (fun i ↦ if i ∈ S then wTilde i else wPrev i) - wBar =
      (n : ℝ)⁻¹ • ∑ i ∈ S, (wTilde i - wBar) := by
    calc fedSMOOServerAvg S (fun i ↦ if i ∈ S then wTilde i else wPrev i) - wBar
        = (n : ℝ)⁻¹ • ∑ i ∈ S, (if i ∈ S then wTilde i else wPrev i) -
            (n : ℝ)⁻¹ • ∑ _i ∈ S, wBar := by
          rw [fedSMOOServerAvg_apply, hScard, hwBar_avg]
      _ = (n : ℝ)⁻¹ • ∑ i ∈ S, ((if i ∈ S then wTilde i else wPrev i) - wBar) := by
          rw [← smul_sub, ← Finset.sum_sub_distrib]
      _ = (n : ℝ)⁻¹ • ∑ i ∈ S, (wTilde i - wBar) := by
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow]
  have htri : ‖∑ i ∈ S, (wTilde i - wBar)‖ ≤ ∑ i ∈ S, ‖wTilde i - wBar‖ := norm_sum_le _ _
  have hsq : ‖∑ i ∈ S, (wTilde i - wBar)‖ ^ 2 ≤ (∑ i ∈ S, ‖wTilde i - wBar‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ i ∈ S, (1 : ℝ) * ‖wTilde i - wBar‖) ^ 2 ≤
      (∑ _i ∈ S, (1 : ℝ) ^ 2) * ∑ i ∈ S, ‖wTilde i - wBar‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖wTilde i - wBar‖)
  simp only [one_mul, one_pow, Finset.sum_const, hScard, nsmul_eq_mul, mul_one] at hcs
  have hnorm_cs : ‖∑ i ∈ S, (wTilde i - wBar)‖ ^ 2 ≤ (n : ℝ) * ∑ i ∈ S, ‖wTilde i - wBar‖ ^ 2 :=
    hsq.trans hcs
  calc ((n : ℝ)⁻¹) ^ 2 * ‖∑ i ∈ S, (wTilde i - wBar)‖ ^ 2
      ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i ∈ S, ‖wTilde i - wBar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_cs (sq_nonneg _)
    _ = (n : ℝ)⁻¹ * ∑ i ∈ S, ‖wTilde i - wBar‖ ^ 2 := by
        field_simp [hn_pos.ne']

/-- **Squared global step bound (`\label{bound_of_overline_w}`, finite-sum form)**: averaging over
all `n`-element active subsets yields `𝔼_S[‖w̄^{t+1} - w̄^t‖ ^ 2] ≤ υ^t`. -/
theorem bound_of_overline_w_finite_sum {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (wBar : E) (wPrev wTilde : Fin m → E) :
    (Fintype.card {S : Finset (Fin m) // S.card = n} : ℝ)⁻¹ *
        ∑ S : {S : Finset (Fin m) // S.card = n},
          ‖fedSMOOServerAvg S.1 (fun i ↦ if i ∈ S.1 then wTilde i else wPrev i) - wBar‖ ^ 2 ≤
      (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wTilde i - wBar‖ ^ 2 := by
  let α := {S : Finset (Fin m) // S.card = n}
  have havg := subsetCard_sum_avg_eq hn hnm (fun i : Fin m ↦ ‖wTilde i - wBar‖ ^ 2)
  simp only [smul_eq_mul] at havg
  calc (Fintype.card α : ℝ)⁻¹ *
        ∑ S : α,
          ‖fedSMOOServerAvg S.1 (fun i ↦ if i ∈ S.1 then wTilde i else wPrev i) - wBar‖ ^ 2
      ≤ (Fintype.card α : ℝ)⁻¹ *
          ∑ S : α, ((n : ℝ)⁻¹ * ∑ i ∈ S.1, ‖wTilde i - wBar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun S _ ↦ norm_fedSMOOServerAvg_sub_sq_le hn S.1 S.2 wBar wPrev wTilde)
          (Nat.cast_nonneg _ |> inv_nonneg.mpr)
    _ = (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wTilde i - wBar‖ ^ 2 := havg

/-- **Squared global step bound (`\label{bound_of_overline_w}`, Bochner expectation form)**:
under uniform `n`-subset selection `IsUniformFintype S μ`, `𝔼_S[‖w̄^{t+1} - w̄^t‖ ^ 2] ≤ υ^t`. -/
theorem bound_of_overline_w {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {S : Ω → {S : Finset (Fin m) // S.card = n}}
    (hS : ProbabilityTheory.IsUniformFintype S μ)
    (wBar : E) (wPrev wTilde : Fin m → E) :
    ∫ ω, ‖fedSMOOServerAvg (S ω).1
      (fun i ↦ if i ∈ (S ω).1 then wTilde i else wPrev i) - wBar‖ ^ 2 ∂μ ≤
      (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wTilde i - wBar‖ ^ 2 := by
  rw [hS.integral_comp (fun T : {S : Finset (Fin m) // S.card = n} ↦
    ‖fedSMOOServerAvg T.1 (fun i ↦ if i ∈ T.1 then wTilde i else wPrev i) - wBar‖ ^ 2)]
  simpa [smul_eq_mul] using bound_of_overline_w_finite_sum hn hnm wBar wPrev wTilde

end ActiveSubsetAndLemmaL1

/-! ### 3. Local Update Bound (Lemma C.5) and Client-Drift Recursion (Lemma C.6) -/

section LemmasL2AndL3

private theorem norm_add_two_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hy := norm_add_sq_le_young a b zero_lt_one
  linarith

private theorem norm_add_three_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have hy1 := norm_add_sq_le_young (a + b) c (by norm_num : (0 : ℝ) < 2)
  have hy2 := norm_add_two_sq_le a b
  linarith

private theorem norm_add_four_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c d : E) : ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have hy1 := norm_add_two_sq_le (a + b) (c + d)
  have hy2 := norm_add_two_sq_le a b
  have hy3 := norm_add_two_sq_le c d
  have hassoc : a + b + c + d = (a + b) + (c + d) := by abel
  rw [hassoc]
  linarith

/-- **Lemma C.5 (`\label{l2}`)**: under `AllClientsLSmooth L f grad_f`, bounded perturbation norms
`‖ŝ_i^{t-1}‖ ≤ r` and `‖ŝ_i^t‖ ≤ r`, virtual optimality `w̃_i^t - w^t = β • (λ_i^t - ∇ℱ_i(w̃_i^t))`,
and `w̄^t = w^t + β • λ^t`, the virtual update dispersion `υ^t = (1 / m) * ∑ i, ‖w̃_i^t - w̄^t‖ ^ 2`
satisfies
`(1 - 12 * β ^ 2 * L ^ 2) * υ^t ≤ 30 * β ^ 2 * L ^ 2 * r ^ 2 + 36 * β ^ 2 * L ^ 2 * δ^{t-1} +
12 * β ^ 2 * ‖∇f(w̄^t)‖ ^ 2`. -/
theorem lemma_l2 {m : ℕ} (hm : 0 < m)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L β r : ℝ}
    {f : Fin m → E → ℝ} {grad_f : Fin m → E → E} (hL : AllClientsLSmooth L f grad_f)
    (wGlobal wBar lamGlobal : E) (wPrev wTilde sHatPrev sHatCurr lam gradF : Fin m → E)
    (hsPrev : ∀ i : Fin m, ‖sHatPrev i‖ ≤ r)
    (hsCurr : ∀ i : Fin m, ‖sHatCurr i‖ ≤ r)
    (hlam_i : ∀ i : Fin m, lam i = grad_f i (wPrev i + sHatPrev i))
    (hgradF_i : ∀ i : Fin m, gradF i = grad_f i (wTilde i + sHatCurr i))
    (hopt : ∀ i : Fin m, wTilde i - wGlobal = β • (lam i - gradF i))
    (hlamGlobal : lamGlobal = (m : ℝ)⁻¹ • ∑ i : Fin m, lam i)
    (hwBar : wBar = wGlobal + β • lamGlobal) :
    let υ := (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wTilde i - wBar‖ ^ 2
    let δPrev := (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wPrev i - wBar‖ ^ 2
    (1 - 12 * β ^ 2 * L ^ 2) * υ ≤
      30 * β ^ 2 * L ^ 2 * r ^ 2 + 36 * β ^ 2 * L ^ 2 * δPrev +
        12 * β ^ 2 * ‖fedGrad grad_f wBar‖ ^ 2 := by
  intro υ δPrev
  have hL' := allClientsLSmooth_iff.mp hL
  let i₀ : Fin m := ⟨0, hm⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hL_nn : 0 ≤ L := (hL' i₀).nonneg
  have hr_nn : 0 ≤ r := (norm_nonneg (sHatPrev i₀)).trans (hsPrev i₀)
  have h_lam_diff : ‖fedGrad grad_f wBar - lamGlobal‖ ^ 2 ≤
      2 * L ^ 2 * δPrev + 2 * L ^ 2 * r ^ 2 := by
    have hvec : fedGrad grad_f wBar - lamGlobal =
        (m : ℝ)⁻¹ • ∑ j : Fin m, (grad_f j wBar - lam j) := by
      rw [fedGrad_apply, hlamGlobal, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), mul_pow]
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (fun j : Fin m ↦ grad_f j wBar - lam j)
    have hpt : ∀ j : Fin m,
        ‖grad_f j wBar - lam j‖ ^ 2 ≤ 2 * L ^ 2 * ‖wPrev j - wBar‖ ^ 2 + 2 * L ^ 2 * r ^ 2 := by
      intro j
      have hdecomp : grad_f j wBar - lam j =
          (grad_f j wBar - grad_f j (wPrev j)) +
            (grad_f j (wPrev j) - grad_f j (wPrev j + sHatPrev j)) := by
        rw [hlam_i j]
        abel
      have h2 := norm_add_two_sq_le (grad_f j wBar - grad_f j (wPrev j))
        (grad_f j (wPrev j) - grad_f j (wPrev j + sHatPrev j))
      rw [← hdecomp] at h2
      have hlip1 : ‖grad_f j wBar - grad_f j (wPrev j)‖ ^ 2 ≤ L ^ 2 * ‖wPrev j - wBar‖ ^ 2 := by
        have hl := (hL' j).lipschitz wBar (wPrev j)
        rw [norm_sub_rev wBar (wPrev j)] at hl
        calc ‖grad_f j wBar - grad_f j (wPrev j)‖ ^ 2
            ≤ (L * ‖wPrev j - wBar‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hl 2
          _ = L ^ 2 * ‖wPrev j - wBar‖ ^ 2 := by ring
      have hlip2 : ‖grad_f j (wPrev j) - grad_f j (wPrev j + sHatPrev j)‖ ^ 2 ≤ L ^ 2 * r ^ 2 := by
        have hl := (hL' j).lipschitz (wPrev j) (wPrev j + sHatPrev j)
        have hsub : wPrev j - (wPrev j + sHatPrev j) = -sHatPrev j := by abel
        rw [hsub, norm_neg] at hl
        have hlr : L * ‖sHatPrev j‖ ≤ L * r := mul_le_mul_of_nonneg_left (hsPrev j) hL_nn
        calc ‖grad_f j (wPrev j) - grad_f j (wPrev j + sHatPrev j)‖ ^ 2
            ≤ (L * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hl.trans hlr) 2
          _ = L ^ 2 * r ^ 2 := by ring
      nlinarith
    have hsum_j : ∑ j : Fin m, ‖grad_f j wBar - lam j‖ ^ 2 ≤
        2 * L ^ 2 * ∑ j : Fin m, ‖wPrev j - wBar‖ ^ 2 + (m : ℝ) * (2 * L ^ 2 * r ^ 2) := by
      calc ∑ j : Fin m, ‖grad_f j wBar - lam j‖ ^ 2
          ≤ ∑ j : Fin m, (2 * L ^ 2 * ‖wPrev j - wBar‖ ^ 2 + 2 * L ^ 2 * r ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ hpt j
        _ = 2 * L ^ 2 * ∑ j : Fin m, ‖wPrev j - wBar‖ ^ 2 + (m : ℝ) * (2 * L ^ 2 * r ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
    calc ((m : ℝ)⁻¹) ^ 2 * ‖∑ j : Fin m, (grad_f j wBar - lam j)‖ ^ 2
        ≤ ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) * ∑ j : Fin m, ‖grad_f j wBar - lam j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) *
            (2 * L ^ 2 * ∑ j : Fin m, ‖wPrev j - wBar‖ ^ 2 + (m : ℝ) * (2 * L ^ 2 * r ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_j hm_pos.le) (sq_nonneg _)
      _ = 2 * L ^ 2 * δPrev + 2 * L ^ 2 * r ^ 2 := by
          dsimp only [δPrev]
          field_simp [hm_pos.ne']
  have hi_bound : ∀ i : Fin m,
      ‖wTilde i - wBar‖ ^ 2 ≤
        β ^ 2 * (6 * L ^ 2 * r ^ 2 + 12 * L ^ 2 * ‖wPrev i - wBar‖ ^ 2 +
          12 * L ^ 2 * ‖wTilde i - wBar‖ ^ 2 + 12 * ‖fedGrad grad_f wBar‖ ^ 2 +
          12 * ‖fedGrad grad_f wBar - lamGlobal‖ ^ 2) := by
    intro i
    have hw_eq : wTilde i - wBar = β • (lam i - gradF i - lamGlobal) := by
      calc wTilde i - wBar
          = (wTilde i - wGlobal) - β • lamGlobal := by rw [hwBar]; abel
        _ = β • (lam i - gradF i) - β • lamGlobal := by rw [hopt i]
        _ = β • (lam i - gradF i - lamGlobal) := by rw [← smul_sub]
    rw [hw_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
    have hu_sum : lam i - gradF i - lamGlobal =
        (grad_f i (wPrev i + sHatPrev i) - grad_f i (wPrev i)) +
          (grad_f i (wTilde i) - grad_f i (wTilde i + sHatCurr i)) +
          (grad_f i (wPrev i) - grad_f i (wTilde i) - lamGlobal) := by
      rw [hlam_i i, hgradF_i i]
      abel
    have h3 := norm_add_three_sq_le
      (grad_f i (wPrev i + sHatPrev i) - grad_f i (wPrev i))
      (grad_f i (wTilde i) - grad_f i (wTilde i + sHatCurr i))
      (grad_f i (wPrev i) - grad_f i (wTilde i) - lamGlobal)
    rw [← hu_sum] at h3
    have hs1 : ‖grad_f i (wPrev i + sHatPrev i) - grad_f i (wPrev i)‖ ^ 2 ≤ L ^ 2 * r ^ 2 := by
      have hl := (hL' i).lipschitz (wPrev i + sHatPrev i) (wPrev i)
      have hsub : wPrev i + sHatPrev i - wPrev i = sHatPrev i := by abel
      rw [hsub] at hl
      have hlr : L * ‖sHatPrev i‖ ≤ L * r := mul_le_mul_of_nonneg_left (hsPrev i) hL_nn
      calc ‖grad_f i (wPrev i + sHatPrev i) - grad_f i (wPrev i)‖ ^ 2
          ≤ (L * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hl.trans hlr) 2
        _ = L ^ 2 * r ^ 2 := by ring
    have hs2 : ‖grad_f i (wTilde i) - grad_f i (wTilde i + sHatCurr i)‖ ^ 2 ≤ L ^ 2 * r ^ 2 := by
      have hl := (hL' i).lipschitz (wTilde i) (wTilde i + sHatCurr i)
      have hsub : wTilde i - (wTilde i + sHatCurr i) = -sHatCurr i := by abel
      rw [hsub, norm_neg] at hl
      have hlr : L * ‖sHatCurr i‖ ≤ L * r := mul_le_mul_of_nonneg_left (hsCurr i) hL_nn
      calc ‖grad_f i (wTilde i) - grad_f i (wTilde i + sHatCurr i)‖ ^ 2
          ≤ (L * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hl.trans hlr) 2
        _ = L ^ 2 * r ^ 2 := by ring
    have hv4_sum : grad_f i (wPrev i) - grad_f i (wTilde i) - lamGlobal =
        (grad_f i (wPrev i) - grad_f i wBar) +
          (grad_f i wBar - grad_f i (wTilde i)) +
          (-fedGrad grad_f wBar) +
          (fedGrad grad_f wBar - lamGlobal) := by
      abel
    have h4 := norm_add_four_sq_le
      (grad_f i (wPrev i) - grad_f i wBar)
      (grad_f i wBar - grad_f i (wTilde i))
      (-fedGrad grad_f wBar)
      (fedGrad grad_f wBar - lamGlobal)
    rw [← hv4_sum, norm_neg] at h4
    have hlip_prev : ‖grad_f i (wPrev i) - grad_f i wBar‖ ^ 2 ≤ L ^ 2 * ‖wPrev i - wBar‖ ^ 2 := by
      have hl := (hL' i).lipschitz (wPrev i) wBar
      calc ‖grad_f i (wPrev i) - grad_f i wBar‖ ^ 2
          ≤ (L * ‖wPrev i - wBar‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hl 2
        _ = L ^ 2 * ‖wPrev i - wBar‖ ^ 2 := by ring
    have hwt_sq : ‖wTilde i - wBar‖ ^ 2 = β ^ 2 * ‖lam i - gradF i - lamGlobal‖ ^ 2 := by
      rw [hw_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hlip_tilde : ‖grad_f i wBar - grad_f i (wTilde i)‖ ^ 2 ≤
        L ^ 2 * (β ^ 2 * ‖lam i - gradF i - lamGlobal‖ ^ 2) := by
      have hl := (hL' i).lipschitz wBar (wTilde i)
      rw [norm_sub_rev wBar (wTilde i)] at hl
      calc ‖grad_f i wBar - grad_f i (wTilde i)‖ ^ 2
          ≤ (L * ‖wTilde i - wBar‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hl 2
        _ = L ^ 2 * ‖wTilde i - wBar‖ ^ 2 := by ring
        _ = L ^ 2 * (β ^ 2 * ‖lam i - gradF i - lamGlobal‖ ^ 2) := by rw [hwt_sq]
    have hinner : ‖lam i - gradF i - lamGlobal‖ ^ 2 ≤
        3 * (L ^ 2 * r ^ 2 + L ^ 2 * r ^ 2 +
          4 * (L ^ 2 * ‖wPrev i - wBar‖ ^ 2 + L ^ 2 * (β ^ 2 * ‖lam i - gradF i - lamGlobal‖ ^ 2) +
            ‖fedGrad grad_f wBar‖ ^ 2 + ‖fedGrad grad_f wBar - lamGlobal‖ ^ 2)) := by
      linarith
    exact hinner.trans_eq (by ring)
  have hsum_i : υ ≤
      β ^ 2 * (6 * L ^ 2 * r ^ 2 + 12 * L ^ 2 * δPrev + 12 * L ^ 2 * υ +
        12 * ‖fedGrad grad_f wBar‖ ^ 2 + 12 * ‖fedGrad grad_f wBar - lamGlobal‖ ^ 2) := by
    dsimp only [υ, δPrev]
    have hsum_le : ∑ i : Fin m, ‖wTilde i - wBar‖ ^ 2 ≤
        ∑ i : Fin m, β ^ 2 * (6 * L ^ 2 * r ^ 2 + 12 * L ^ 2 * ‖wPrev i - wBar‖ ^ 2 +
          12 * L ^ 2 * ‖wTilde i - wBar‖ ^ 2 + 12 * ‖fedGrad grad_f wBar‖ ^ 2 +
          12 * ‖fedGrad grad_f wBar - lamGlobal‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ hi_bound i
    have hmul_le := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hm_pos.le)
    refine hmul_le.trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    field_simp [hm_pos.ne']
  have h_tot : υ ≤
      30 * β ^ 2 * L ^ 2 * r ^ 2 + 36 * β ^ 2 * L ^ 2 * δPrev + 12 * β ^ 2 * L ^ 2 * υ +
        12 * β ^ 2 * ‖fedGrad grad_f wBar‖ ^ 2 := by
    have hβ_nn : 0 ≤ β ^ 2 := sq_nonneg β
    nlinarith [mul_le_mul_of_nonneg_left h_lam_diff hβ_nn]
  linarith

/-- **Lemma C.6 (`\label{l3}`, general Young parameter `c > 0`, finite-sum uniform average form)**:
for `0 < n ≤ m` and `0 < c`, the expected client drift
`δ^t = 𝔼_S[(1 / m) * ∑ i, ‖w_i^t - w̄^{t+1}‖ ^ 2]` satisfies
`δ^t ≤ ((m - n) / m) * (1 + c⁻¹) * δ^{t-1} + ((n / m) * (1 + c⁻¹) + (1 + c)) * υ^t`. -/
theorem lemma_l3_general {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (wBar : E) (wPrev wTilde : Fin m → E) {c : ℝ} (hc : 0 < c) :
    let α := {S : Finset (Fin m) // S.card = n}
    let wNext : Finset (Fin m) → Fin m → E := fun S i ↦ if i ∈ S then wTilde i else wPrev i
    let δNext := (Fintype.card α : ℝ)⁻¹ *
      ∑ S : α, ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖wNext S.1 i - fedSMOOServerAvg S.1 (wNext S.1)‖ ^ 2)
    let δPrev := (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wPrev i - wBar‖ ^ 2
    let υ := (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wTilde i - wBar‖ ^ 2
    δNext ≤ ((m - n : ℝ) / m) * (1 + c⁻¹) * δPrev +
      (((n : ℝ) / m) * (1 + c⁻¹) + (1 + c)) * υ := by
  classical
  intro α wNext δNext δPrev υ
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card α : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have h1c_nn : 0 ≤ 1 + c⁻¹ := by positivity
  have h1c2_nn : 0 ≤ 1 + c := by positivity
  have hS_bound : ∀ S : α,
      (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wNext S.1 i - fedSMOOServerAvg S.1 (wNext S.1)‖ ^ 2 ≤
        (1 + c⁻¹) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖wNext S.1 i - wBar‖ ^ 2) +
          (1 + c) * ‖fedSMOOServerAvg S.1 (wNext S.1) - wBar‖ ^ 2 := by
    intro S
    have hpt : ∀ i : Fin m,
        ‖wNext S.1 i - fedSMOOServerAvg S.1 (wNext S.1)‖ ^ 2 ≤
          (1 + c⁻¹) * ‖wNext S.1 i - wBar‖ ^ 2 +
            (1 + c) * ‖fedSMOOServerAvg S.1 (wNext S.1) - wBar‖ ^ 2 := by
      intro i
      have hrew : wNext S.1 i - fedSMOOServerAvg S.1 (wNext S.1) =
          (wNext S.1 i - wBar) + (wBar - fedSMOOServerAvg S.1 (wNext S.1)) := by abel
      rw [hrew]
      have hy := norm_add_sq_le_young (wNext S.1 i - wBar)
        (wBar - fedSMOOServerAvg S.1 (wNext S.1)) hc
      rwa [norm_sub_rev wBar (fedSMOOServerAvg S.1 (wNext S.1))] at hy
    calc (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wNext S.1 i - fedSMOOServerAvg S.1 (wNext S.1)‖ ^ 2
        ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ((1 + c⁻¹) * ‖wNext S.1 i - wBar‖ ^ 2 +
            (1 + c) * ‖fedSMOOServerAvg S.1 (wNext S.1) - wBar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) (inv_nonneg.mpr hm_pos.le)
      _ = (1 + c⁻¹) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖wNext S.1 i - wBar‖ ^ 2) +
            (1 + c) * ‖fedSMOOServerAvg S.1 (wNext S.1) - wBar‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
  have hsplit_S : ∀ S : α,
      ∑ i : Fin m, ‖wNext S.1 i - wBar‖ ^ 2 =
        ∑ i ∈ S.1, ‖wTilde i - wBar‖ ^ 2 +
          (∑ i : Fin m, ‖wPrev i - wBar‖ ^ 2 - ∑ i ∈ S.1, ‖wPrev i - wBar‖ ^ 2) := by
    intro S
    have hite : ∀ i : Fin m,
        ‖wNext S.1 i - wBar‖ ^ 2 =
          (if i ∈ S.1 then ‖wTilde i - wBar‖ ^ 2 else 0) +
            (‖wPrev i - wBar‖ ^ 2 - if i ∈ S.1 then ‖wPrev i - wBar‖ ^ 2 else 0) := by
      intro i
      by_cases hi : i ∈ S.1 <;> simp [wNext, hi]
    simp_rw [hite]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp [Finset.sum_ite_mem]
  have havg_tilde : (Fintype.card α : ℝ)⁻¹ *
      ∑ S : α, ((m : ℝ)⁻¹ * ∑ i ∈ S.1, ‖wTilde i - wBar‖ ^ 2) = ((n : ℝ) / m) * υ := by
    have h := subsetCard_sum_avg_eq hn hnm (fun i : Fin m ↦ ‖wTilde i - wBar‖ ^ 2)
    simp only [smul_eq_mul] at h
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc (Fintype.card α : ℝ)⁻¹ * ∑ S : α, ((m : ℝ)⁻¹ * ∑ i ∈ S.1, ‖wTilde i - wBar‖ ^ 2)
        = (n : ℝ) * (m : ℝ)⁻¹ * ((Fintype.card α : ℝ)⁻¹ *
            ∑ S : α, ((n : ℝ)⁻¹ * ∑ i ∈ S.1, ‖wTilde i - wBar‖ ^ 2)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          field_simp [hn_pos.ne', hm_pos.ne']
      _ = (n : ℝ) * (m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖wTilde i - wBar‖ ^ 2) := by rw [h]
      _ = ((n : ℝ) / m) * υ := by dsimp only [υ]; ring
  have havg_prev : (Fintype.card α : ℝ)⁻¹ *
      ∑ S : α, ((m : ℝ)⁻¹ *
        (∑ i : Fin m, ‖wPrev i - wBar‖ ^ 2 - ∑ i ∈ S.1, ‖wPrev i - wBar‖ ^ 2)) =
      ((m - n : ℝ) / m) * δPrev := by
    have h := subsetCard_sum_avg_eq hn hnm (fun i : Fin m ↦ ‖wPrev i - wBar‖ ^ 2)
    simp only [smul_eq_mul] at h
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hne_alpha : Nonempty α := by
      refine ⟨⟨Finset.univ.filter (fun i : Fin m ↦ i.1 < n), ?_⟩⟩
      have hbij : Finset.univ.filter (fun i : Fin m ↦ i.1 < n) =
          (Finset.range n).attachFin (fun k hk ↦ lt_of_lt_of_le (Finset.mem_range.mp hk) hnm) := by
        ext i; simp
      rw [hbij, Finset.card_attachFin, Finset.card_range]
    have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    have hsub_sum : (Fintype.card α : ℝ)⁻¹ *
        ∑ S : α, ((m : ℝ)⁻¹ * ∑ i ∈ S.1, ‖wPrev i - wBar‖ ^ 2) = ((n : ℝ) / m) * δPrev := by
      calc (Fintype.card α : ℝ)⁻¹ * ∑ S : α, ((m : ℝ)⁻¹ * ∑ i ∈ S.1, ‖wPrev i - wBar‖ ^ 2)
          = (n : ℝ) * (m : ℝ)⁻¹ * ((Fintype.card α : ℝ)⁻¹ *
              ∑ S : α, ((n : ℝ)⁻¹ * ∑ i ∈ S.1, ‖wPrev i - wBar‖ ^ 2)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            field_simp [hn_pos.ne', hm_pos.ne']
        _ = (n : ℝ) * (m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖wPrev i - wBar‖ ^ 2) := by rw [h]
        _ = ((n : ℝ) / m) * δPrev := by dsimp only [δPrev]; ring
    have hconst_sum : (Fintype.card α : ℝ)⁻¹ *
        ∑ _S : α, ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖wPrev i - wBar‖ ^ 2) = δPrev := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [δPrev]
      field_simp [hcard_pos.ne']
    have hsplit_sum :
        (Fintype.card α : ℝ)⁻¹ *
          ∑ S : α, ((m : ℝ)⁻¹ *
            (∑ i : Fin m, ‖wPrev i - wBar‖ ^ 2 - ∑ i ∈ S.1, ‖wPrev i - wBar‖ ^ 2)) =
        ((Fintype.card α : ℝ)⁻¹ *
          ∑ _S : α, ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖wPrev i - wBar‖ ^ 2)) -
        ((Fintype.card α : ℝ)⁻¹ *
          ∑ S : α, ((m : ℝ)⁻¹ * ∑ i ∈ S.1, ‖wPrev i - wBar‖ ^ 2)) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, mul_sub]
    rw [hsplit_sum, hconst_sum, hsub_sum]
    field_simp [hm_pos.ne']
  have hstep_bound : (Fintype.card α : ℝ)⁻¹ *
      ∑ S : α, ‖fedSMOOServerAvg S.1 (wNext S.1) - wBar‖ ^ 2 ≤ υ := by
    simpa [α, wNext, υ] using bound_of_overline_w_finite_sum hn hnm wBar wPrev wTilde
  have havg_next : (Fintype.card α : ℝ)⁻¹ *
      ∑ S : α, ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖wNext S.1 i - wBar‖ ^ 2) =
      ((n : ℝ) / m) * υ + ((m - n : ℝ) / m) * δPrev := by
    simp_rw [hsplit_S, mul_add]
    rw [Finset.sum_add_distrib, mul_add, havg_tilde, havg_prev]
  calc δNext
      ≤ (Fintype.card α : ℝ)⁻¹ *
          ∑ S : α, ((1 + c⁻¹) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖wNext S.1 i - wBar‖ ^ 2) +
            (1 + c) * ‖fedSMOOServerAvg S.1 (wNext S.1) - wBar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ ↦ hS_bound S) hcard_nn
    _ = (1 + c⁻¹) * ((Fintype.card α : ℝ)⁻¹ *
          ∑ S : α, ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖wNext S.1 i - wBar‖ ^ 2)) +
        (1 + c) * ((Fintype.card α : ℝ)⁻¹ *
          ∑ S : α, ‖fedSMOOServerAvg S.1 (wNext S.1) - wBar‖ ^ 2) := by
        rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
        congr 1
        · ring
        · rw [← Finset.mul_sum]
          ring
    _ ≤ (1 + c⁻¹) * (((n : ℝ) / m) * υ + ((m - n : ℝ) / m) * δPrev) + (1 + c) * υ := by
        rw [havg_next]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hstep_bound h1c2_nn) _
    _ = ((m - n : ℝ) / m) * (1 + c⁻¹) * δPrev +
          (((n : ℝ) / m) * (1 + c⁻¹) + (1 + c)) * υ := by ring

/-- **Lemma C.6 (`\label{l3}`, repaired partial-participation bound)**: specializing
`c = (2 * m - n : ℝ) / n` in `lemma_l3_general` yields the exact valid client-drift recursion
`δ^t ≤ ((2 * m - 2 * n) / (2 * m - n)) * δ^{t-1} + ((2 * n) / (2 * m - n) + (2 * m) / n) * υ^t`. -/
theorem lemma_l3_repaired {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (wBar : E) (wPrev wTilde : Fin m → E) :
    let α := {S : Finset (Fin m) // S.card = n}
    let wNext : Finset (Fin m) → Fin m → E := fun S i ↦ if i ∈ S then wTilde i else wPrev i
    let δNext := (Fintype.card α : ℝ)⁻¹ *
      ∑ S : α, ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖wNext S.1 i - fedSMOOServerAvg S.1 (wNext S.1)‖ ^ 2)
    let δPrev := (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wPrev i - wBar‖ ^ 2
    let υ := (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wTilde i - wBar‖ ^ 2
    δNext ≤ ((2 * m - 2 * n : ℝ) / (2 * m - n)) * δPrev +
      ((2 * n : ℝ) / (2 * m - n) + (2 * m : ℝ) / n) * υ := by
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnm_real : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
  have h2mn_pos : (0 : ℝ) < 2 * m - n := by linarith
  have hc_pos : 0 < (2 * m - n : ℝ) / n := div_pos h2mn_pos hn_pos
  have hgen := lemma_l3_general hn hnm wBar wPrev wTilde hc_pos
  have h1c_inv : 1 + ((2 * m - n : ℝ) / n)⁻¹ = (2 * m : ℝ) / (2 * m - n) := by
    field_simp [h2mn_pos.ne', hn_pos.ne']
    ring
  have h1c : 1 + (2 * m - n : ℝ) / n = (2 * m : ℝ) / n := by
    field_simp [hn_pos.ne']
    ring
  have hcoef1 : ((m - n : ℝ) / m) * (1 + ((2 * m - n : ℝ) / n)⁻¹) =
      (2 * m - 2 * n : ℝ) / (2 * m - n) := by
    rw [h1c_inv]
    field_simp [hm_pos.ne', h2mn_pos.ne']
  have hcoef2 : ((n : ℝ) / m) * (1 + ((2 * m - n : ℝ) / n)⁻¹) + (1 + (2 * m - n : ℝ) / n) =
      (2 * n : ℝ) / (2 * m - n) + (2 * m : ℝ) / n := by
    rw [h1c_inv, h1c]
    field_simp [hm_pos.ne', hn_pos.ne', h2mn_pos.ne']
  simpa only [hcoef1, hcoef2] using hgen

/-- **Lemma C.6 (`\label{l3}`, full-participation case `n = m`)**: at full participation `n = m`,
`δ^t ≤ 4 * υ^t` holds identically (matching the source's formula at `n = m`). -/
theorem lemma_l3_full_participation {m : ℕ} (hm : 0 < m)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (wBar : E) (wPrev wTilde : Fin m → E) :
    let α := {S : Finset (Fin m) // S.card = m}
    let wNext : Finset (Fin m) → Fin m → E := fun S i ↦ if i ∈ S then wTilde i else wPrev i
    let δNext := (Fintype.card α : ℝ)⁻¹ *
      ∑ S : α, ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖wNext S.1 i - fedSMOOServerAvg S.1 (wNext S.1)‖ ^ 2)
    let υ := (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wTilde i - wBar‖ ^ 2
    δNext ≤ 4 * υ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrep := lemma_l3_repaired hm (le_refl m) wBar wPrev wTilde
  have hc1 : (2 * (m : ℝ) - 2 * (m : ℝ)) / (2 * (m : ℝ) - (m : ℝ)) = 0 := by
    have hnum : 2 * (m : ℝ) - 2 * (m : ℝ) = 0 := sub_self _
    rw [hnum, zero_div]
  have hc2 : (2 * (m : ℝ)) / (2 * (m : ℝ) - (m : ℝ)) + (2 * (m : ℝ)) / (m : ℝ) = 4 := by
    have hden : 2 * (m : ℝ) - (m : ℝ) = m := by ring
    rw [hden]
    field_simp [hm_pos.ne']
    ring
  simpa only [hc1, zero_mul, zero_add, hc2] using hrep

/-- **Lemma C.6 (`\label{l3}`, Bochner expectation form)**: under `IsUniformFintype S μ`, the
Bochner expectation of the client drift satisfies the repaired bound `lemma_l3_repaired`. -/
theorem lemma_l3_repaired_integral {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {S : Ω → {S : Finset (Fin m) // S.card = n}}
    (hS : ProbabilityTheory.IsUniformFintype S μ)
    (wBar : E) (wPrev wTilde : Fin m → E) :
    let wNext : Finset (Fin m) → Fin m → E := fun T i ↦ if i ∈ T then wTilde i else wPrev i
    let δPrev := (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wPrev i - wBar‖ ^ 2
    let υ := (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wTilde i - wBar‖ ^ 2
    ∫ ω, ((m : ℝ)⁻¹ * ∑ i : Fin m,
      ‖wNext (S ω).1 i - fedSMOOServerAvg (S ω).1 (wNext (S ω).1)‖ ^ 2) ∂μ ≤
      ((2 * m - 2 * n : ℝ) / (2 * m - n)) * δPrev +
        ((2 * n : ℝ) / (2 * m - n) + (2 * m : ℝ) / n) * υ := by
  dsimp only
  rw [hS.integral_comp (fun T : {S : Finset (Fin m) // S.card = n} ↦
    (m : ℝ)⁻¹ * ∑ i : Fin m,
      ‖(if i ∈ T.1 then wTilde i else wPrev i) -
        fedSMOOServerAvg T.1 (fun j ↦ if j ∈ T.1 then wTilde j else wPrev j)‖ ^ 2)]
  simpa [smul_eq_mul] using lemma_l3_repaired hn hnm wBar wPrev wTilde

/-- **Erratum 2 counterexample (Lemma C.6, `text/appendix.tex:401`)**: for partial participation
`m = 10, n = 1` on `ℝ` with `wPrev i = 1`, `wTilde i = -1 / 5`, and `wBar = 0`, the true client
drift `δ^t` equals `162 / 125 = 1.296`, strictly exceeding the source's literal right-hand side
`((2m - 2n) / (2m - n)) * δ^{t-1} + ((6m - 2n) / (2m - n)) * υ^t = 508 / 475 ≈ 1.0695`. -/
theorem not_lemma_l3_partial_literal :
    let m := 10
    let n := 1
    let α := {S : Finset (Fin m) // S.card = n}
    let wBar : ℝ := 0
    let wPrev : Fin m → ℝ := fun _ ↦ 1
    let wTilde : Fin m → ℝ := fun _ ↦ -1 / 5
    let wNext : Finset (Fin m) → Fin m → ℝ := fun S i ↦ if i ∈ S then wTilde i else wPrev i
    let δNext := (Fintype.card α : ℝ)⁻¹ *
      ∑ S : α, ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖wNext S.1 i - fedSMOOServerAvg S.1 (wNext S.1)‖ ^ 2)
    let δPrev := (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wPrev i - wBar‖ ^ 2
    let υ := (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wTilde i - wBar‖ ^ 2
    ¬ (δNext ≤ ((2 * m - 2 * n : ℝ) / (2 * m - n)) * δPrev +
      ((6 * m - 2 * n : ℝ) / (2 * m - n)) * υ) := by
  intro m n α wBar wPrev wTilde wNext δNext δPrev υ
  have hδPrev : δPrev = 1 := by
    simp [δPrev, wPrev, wBar, m]
  have hυ : υ = 1 / 25 := by
    simp only [υ, wTilde, wBar, sub_zero, Real.norm_eq_abs, sq_abs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, m]
    norm_num
  have hS_val : ∀ S : α,
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        ‖wNext S.1 i - fedSMOOServerAvg S.1 (wNext S.1)‖ ^ 2 = 162 / 125 := by
    intro S
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp S.2
    have havg : fedSMOOServerAvg S.1 (wNext S.1) = -1 / 5 := by
      simp [fedSMOOServerAvg_apply, hi₀, wNext, wTilde]
    rw [havg]
    have hsplit : ∑ i : Fin m, ‖wNext S.1 i - (-1 / 5 : ℝ)‖ ^ 2 =
        ‖wNext S.1 i₀ - (-1 / 5 : ℝ)‖ ^ 2 +
          ∑ i ∈ Finset.univ.erase i₀, ‖wNext S.1 i - (-1 / 5 : ℝ)‖ ^ 2 :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
    have hi₀_term : ‖wNext S.1 i₀ - (-1 / 5 : ℝ)‖ ^ 2 = 0 := by
      simp [hi₀, wNext, wTilde]
    have hother_term : ∀ i ∈ Finset.univ.erase i₀,
        ‖wNext S.1 i - (-1 / 5 : ℝ)‖ ^ 2 = 36 / 25 := by
      intro i hi
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      have hnot : i ∉ S.1 := by simp [hi₀, hne]
      have hval : wNext S.1 i = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      simp only [hval, Real.norm_eq_abs, sq_abs]
      norm_num
    rw [hsplit, hi₀_term, Finset.sum_congr rfl hother_term, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [m]
    norm_num
  have hne_alpha : Nonempty α :=
    ⟨⟨{⟨0, by decide⟩}, Finset.card_singleton _⟩⟩
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hδNext : δNext = 162 / 125 := by
    dsimp only [δNext]
    simp_rw [hS_val]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_pos.ne']
  rw [hδNext, hδPrev, hυ]
  simp only [m, n]
  norm_num

end LemmasL2AndL3

end Papers.arxiv_2305_11584
