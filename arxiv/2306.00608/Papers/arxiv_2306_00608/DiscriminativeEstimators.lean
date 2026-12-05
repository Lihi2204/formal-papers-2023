module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Federici, David Ruhe, Patrick Forré,
   "On the Effectiveness of Hybrid Mutual Information Estimation", arXiv:2306.00608 (v1),
   https://arxiv.org/abs/2306.00608v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00608.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Discriminative Mutual Information Batch Estimators

Formalization of the discriminative mutual information batch estimators and critic objectives in
Appendix B (`appendix/discriminative.tex`, `app:discriminative_estimators`) of Federici, Ruhe, and
Forré (`arXiv:2306.00608v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_00608.nwjBatchEstimate`, `Papers.arxiv_2306_00608.mineBatchEstimate`,
  `Papers.arxiv_2306_00608.infoNCEBatchEstimate`, `Papers.arxiv_2306_00608.softplus`,
  `Papers.arxiv_2306_00608.jsBatchObjective`, `Papers.arxiv_2306_00608.nwjInfoNCEBaseline`,
  `Papers.arxiv_2306_00608.nwjInfoNCEBatchEstimate`, `Papers.arxiv_2306_00608.clipCrit`,
  `Papers.arxiv_2306_00608.smileBatchEstimate`: empirical batch objectives of Appendix B.
* `Papers.arxiv_2306_00608.nwjBatchEstimate_eq`,
  `Papers.arxiv_2306_00608.nwjBatchEstimate_le_mineBatchEstimate`,
  `Papers.arxiv_2306_00608.mineBatchEstimate_le_infoNCEBatchEstimate`,
  `Papers.arxiv_2306_00608.infoNCEBatchEstimate_le_log`,
  `Papers.arxiv_2306_00608.nwjInfoNCEBatchEstimate_one`,
  `Papers.arxiv_2306_00608.nwjInfoNCEBatchEstimate_zero`,
  `Papers.arxiv_2306_00608.clipCrit_mem_Icc`,
  `Papers.arxiv_2306_00608.smileBatchEstimate_eq_mineBatchEstimate`: analytical ordering
  ($\mathrm{NWJ} \le \mathrm{MINE} \le \mathrm{InfoNCE} \le \log K$), endpoint interpolations, and
  clipping consistency.
* `Papers.arxiv_2306_00608.empiricalBatchJoint`,
  `Papers.arxiv_2306_00608.empiricalBatchProposal`,
  `Papers.arxiv_2306_00608.mineBatchEstimate_eq_unnormKL`,
  `Papers.arxiv_2306_00608.nwjBatchEstimate_add_one_eq_fenchelDualKL`: exact identification of
  MINE and (unit-shifted) NWJ with `unnormKL` and `fenchelDualKL` on empirical batch measures.
* `Papers.arxiv_2306_00608.nwjBatchEstimate_const_zero_eq_neg_one`,
  `Papers.arxiv_2306_00608.clipCrit_ne_upper_clip_of_lt`: formal witnesses documenting the
  Appendix B typographical omission of `+ 1` in NWJ and the minus sign in SMILE's clip interval.

## Source correspondence

* `appendix/discriminative.tex` (`app:discriminative_estimators`, Eqs. 18–24): all batch
  estimator definitions, ordering inequalities, and endpoint identities.

## Formalization Notes

* `appendix/discriminative.tex` (NWJ bullet, line 7): literally writes
  $\frac{1}{B}\sum g - \frac{1}{eBK}\sum\sum e^{g+1} =
  \frac{1}{B}\sum g - \frac{1}{BK}\sum\sum e^g$,
  omitting the `+ 1` offset present in `fenchelDualKL` and `nwjInfoNCEBatchEstimate 1` (so at
  $g = 0$ the literal formula evaluates to `-1` rather than `0`; see
  `nwjBatchEstimate_const_zero_eq_neg_one`).
* `appendix/discriminative.tex` (SMILE bullet, line 38): literally writes `CLIP(g, τ, τ)` instead
  of `CLIP(g, -τ, τ)`; `clipCrit` implements the symmetric interval `[-τ, τ]` matching Song and
  Ermon (2020) (see `clipCrit_ne_upper_clip_of_lt`).
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2306_00608

section BatchEstimators

variable {α β : Type*}

/-- The **NWJ** empirical batch mutual information estimator
(`appendix/discriminative.tex`, line 7). -/
noncomputable def nwjBatchEstimate {B K : ℕ} (g : α → β → ℝ)
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) : ℝ :=
  (1 / (B : ℝ)) * ∑ i : Fin B, g (pos i).1 (pos i).2 -
    (1 / (Real.exp 1 * (B : ℝ) * (K : ℝ))) *
      ∑ i : Fin B, ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j) + 1)

/-- Definitional unfolding of `nwjBatchEstimate`. -/
theorem nwjBatchEstimate_def {B K : ℕ} (g : α → β → ℝ)
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) :
    nwjBatchEstimate g pos neg =
      (1 / (B : ℝ)) * ∑ i : Fin B, g (pos i).1 (pos i).2 -
        (1 / (Real.exp 1 * (B : ℝ) * (K : ℝ))) *
          ∑ i : Fin B, ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j) + 1) := by
  rw [nwjBatchEstimate]

/-- Simplification of the $e^{-1} e^{g + 1}$ factor in `nwjBatchEstimate`. -/
theorem nwjBatchEstimate_eq {B K : ℕ} (g : α → β → ℝ)
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) :
    nwjBatchEstimate g pos neg =
      (1 / (B : ℝ)) * ∑ i : Fin B, g (pos i).1 (pos i).2 -
        (1 / ((B : ℝ) * (K : ℝ))) *
          ∑ i : Fin B, ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j)) := by
  rw [nwjBatchEstimate_def]
  have hsum : (∑ i : Fin B, ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j) + 1)) =
      Real.exp 1 * ∑ i : Fin B, ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j)) := by
    simp_rw [Real.exp_add, mul_comm _ (Real.exp 1), ← Finset.mul_sum]
  rw [hsum]
  have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  field_simp [hexp]

/-- The **MINE** empirical batch mutual information estimator
(`appendix/discriminative.tex`, line 11). -/
noncomputable def mineBatchEstimate {B K : ℕ} (g : α → β → ℝ)
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) : ℝ :=
  (1 / (B : ℝ)) * ∑ i : Fin B, g (pos i).1 (pos i).2 -
    Real.log ((1 / ((B : ℝ) * (K : ℝ))) *
      ∑ i : Fin B, ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j)))

/-- Definitional unfolding of `mineBatchEstimate`. -/
theorem mineBatchEstimate_def {B K : ℕ} (g : α → β → ℝ)
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) :
    mineBatchEstimate g pos neg =
      (1 / (B : ℝ)) * ∑ i : Fin B, g (pos i).1 (pos i).2 -
        Real.log ((1 / ((B : ℝ) * (K : ℝ))) *
          ∑ i : Fin B, ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j))) := by
  rw [mineBatchEstimate]

/-- For non-empty batches ($0 < B$ and $0 < K$), the **NWJ** batch estimator is always bounded
above by the **MINE** batch estimator (since $\log u \le u - 1$ for $u > 0$). -/
theorem nwjBatchEstimate_le_mineBatchEstimate {B K : ℕ} (hB : 0 < B) (hK : 0 < K)
    (g : α → β → ℝ) (pos : Fin B → α × β) (neg : Fin B → Fin K → β) :
    nwjBatchEstimate g pos neg ≤ mineBatchEstimate g pos neg := by
  rw [nwjBatchEstimate_eq, mineBatchEstimate_def]
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hsum_pos : 0 < ∑ i : Fin B, ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j)) :=
    Finset.sum_pos (fun _ _ ↦ Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
      Finset.univ_nonempty
  have hBK_pos : (0 : ℝ) < (B : ℝ) * (K : ℝ) := by positivity
  have hu_pos : 0 < (1 / ((B : ℝ) * (K : ℝ))) *
      ∑ i : Fin B, ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j)) := by positivity
  linarith [Real.log_le_sub_one_of_pos hu_pos]

/-- The **InfoNCE** empirical batch mutual information estimator
(`appendix/discriminative.tex`, line 16). -/
noncomputable def infoNCEBatchEstimate {B K : ℕ} (g : α → β → ℝ)
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) : ℝ :=
  (1 / (B : ℝ)) * ∑ i : Fin B, g (pos i).1 (pos i).2 -
    (1 / (B : ℝ)) * ∑ i : Fin B,
      Real.log ((1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j)))

/-- Definitional unfolding of `infoNCEBatchEstimate`. -/
theorem infoNCEBatchEstimate_def {B K : ℕ} (g : α → β → ℝ)
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) :
    infoNCEBatchEstimate g pos neg =
      (1 / (B : ℝ)) * ∑ i : Fin B, g (pos i).1 (pos i).2 -
        (1 / (B : ℝ)) * ∑ i : Fin B,
          Real.log ((1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j))) := by
  rw [infoNCEBatchEstimate]

/-- By Jensen's inequality for the concave function $\log$ across the $B$ positive examples, the
**MINE** batch estimator is bounded above by the **InfoNCE** batch estimator
($\mathrm{NWJ} \le \mathrm{MINE} \le \mathrm{InfoNCE}$). -/
theorem mineBatchEstimate_le_infoNCEBatchEstimate {B K : ℕ} (hB : 0 < B) (hK : 0 < K)
    (g : α → β → ℝ) (pos : Fin B → α × β) (neg : Fin B → Fin K → β) :
    mineBatchEstimate g pos neg ≤ infoNCEBatchEstimate g pos neg := by
  rw [mineBatchEstimate_def, infoNCEBatchEstimate_def]
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let m : Fin B → ℝ := fun i ↦ (1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j))
  have hm_pos : ∀ i : Fin B, 0 < m i := by
    intro i
    dsimp only [m]
    have hs : 0 < ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j)) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    positivity
  have hsum_m_pos : 0 < ∑ i : Fin B, m i :=
    Finset.sum_pos (fun i _ ↦ hm_pos i) Finset.univ_nonempty
  let M : ℝ := (1 / (B : ℝ)) * ∑ i : Fin B, m i
  have hM_pos : 0 < M := by
    dsimp only [M]
    positivity
  have hterm : ∀ i : Fin B, Real.log (m i) - Real.log M ≤ m i / M - 1 := by
    intro i
    rw [← Real.log_div (hm_pos i).ne' hM_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hm_pos i) hM_pos)
  have hsum : ∑ i : Fin B, (Real.log (m i) - Real.log M) ≤ ∑ i : Fin B, (m i / M - 1) :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.sum_div] at hsum
  have hM_eq : (∑ i : Fin B, m i) / M = (B : ℝ) := by
    dsimp only [M]
    rw [one_div, inv_mul_eq_div, div_div_eq_mul_div, mul_comm,
      mul_div_cancel_right₀ _ hsum_m_pos.ne']
  rw [hM_eq, sub_self] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 1 / (B : ℝ) by positivity)
  have hM_avg : M = (1 / ((B : ℝ) * (K : ℝ))) *
      ∑ i : Fin B, ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j)) := by
    dsimp only [M, m]
    rw [← Finset.mul_sum]
    ring
  have hcancel : (1 / (B : ℝ)) * ((B : ℝ) * Real.log M) = Real.log M := by
    field_simp [hB_pos.ne']
  rw [mul_sub, hcancel, mul_zero, sub_nonpos] at hmul
  rw [← hM_avg]
  dsimp only [m] at hmul
  linarith

/-- **Finite-sample ceiling of InfoNCE**: when each positive sample $y_i$ appears among the $K$
proposals $(y'_{i,j})_{j=1}^K$ (as in standard in-batch negative sampling $y'_{i,j} = y_j$ with
$B = K$), the InfoNCE estimator cannot exceed $\log K$. -/
theorem infoNCEBatchEstimate_le_log {B K : ℕ} (hB : 0 < B) (hK : 0 < K)
    (g : α → β → ℝ) (pos : Fin B → α × β) (neg : Fin B → Fin K → β)
    (hmem : ∀ i : Fin B, ∃ j : Fin K, neg i j = (pos i).2) :
    infoNCEBatchEstimate g pos neg ≤ Real.log K := by
  rw [infoNCEBatchEstimate_def]
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hterm : ∀ i : Fin B,
      g (pos i).1 (pos i).2 - Real.log ((1 / (K : ℝ)) *
        ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j))) ≤ Real.log K := by
    intro i
    obtain ⟨j₀, hj₀⟩ := hmem i
    have hle_sum : Real.exp (g (pos i).1 (pos i).2) ≤
        ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j)) := by
      rw [← hj₀]
      exact Finset.single_le_sum (f := fun j : Fin K ↦ Real.exp (g (pos i).1 (neg i j)))
        (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)
    have hlog := Real.log_le_log (Real.exp_pos _) hle_sum
    rw [Real.log_exp] at hlog
    have hsum_pos : 0 < ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j)) :=
      lt_of_lt_of_le (Real.exp_pos _) hle_sum
    rw [one_div, Real.log_mul (inv_ne_zero hK_pos.ne') hsum_pos.ne', Real.log_inv]
    linarith
  have hsum_le : ∑ i : Fin B, (g (pos i).1 (pos i).2 -
      Real.log ((1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j)))) ≤
      ∑ _i : Fin B, Real.log K :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / (B : ℝ) by positivity)
  have hcancel : (1 / (B : ℝ)) * ((B : ℝ) * Real.log K) = Real.log K := by
    field_simp [hB_pos.ne']
  linarith

/-- The **softplus** activation $s^+(t) = \log(1 + e^t)$
(`appendix/discriminative.tex`, line 24). -/
noncomputable def softplus (t : ℝ) : ℝ :=
  Real.log (1 + Real.exp t)

/-- Definitional unfolding of `softplus`. -/
theorem softplus_def (t : ℝ) : softplus t = Real.log (1 + Real.exp t) := by
  rw [softplus]

/-- `softplus t` is strictly positive for all $t \in \mathbb{R}$. -/
theorem softplus_pos (t : ℝ) : 0 < softplus t := by
  rw [softplus_def]
  exact Real.log_pos (by linarith [Real.exp_pos t])

/-- The **Jensen–Shannon (JS)** empirical critic training objective
(`appendix/discriminative.tex`, line 22). -/
noncomputable def jsBatchObjective {B K : ℕ} (g : α → β → ℝ)
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) : ℝ :=
  (1 / (B : ℝ)) * ∑ i : Fin B, (-softplus (-g (pos i).1 (pos i).2)) -
    (1 / ((B : ℝ) * (K : ℝ))) *
      ∑ i : Fin B, ∑ j : Fin K, (-softplus (g (pos i).1 (neg i j)))

/-- Definitional unfolding of `jsBatchObjective`. -/
theorem jsBatchObjective_def {B K : ℕ} (g : α → β → ℝ)
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) :
    jsBatchObjective g pos neg =
      (1 / (B : ℝ)) * ∑ i : Fin B, (-softplus (-g (pos i).1 (pos i).2)) -
        (1 / ((B : ℝ) * (K : ℝ))) *
          ∑ i : Fin B, ∑ j : Fin K, (-softplus (g (pos i).1 (neg i j))) := by
  rw [jsBatchObjective]

/-- The **NWJ+InfoNCE** baseline
$B_\alpha(x_i) = \alpha + (1 - \alpha)\frac{1}{K}\sum_{j=1}^K e^{g(x_i, y'_{i,j})}$
(`appendix/discriminative.tex`, line 32). -/
noncomputable def nwjInfoNCEBaseline {K : ℕ} (αParam : ℝ) (g : α → β → ℝ)
    (x : α) (negRow : Fin K → β) : ℝ :=
  αParam + (1 - αParam) * ((1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g x (negRow j)))

/-- Definitional unfolding of `nwjInfoNCEBaseline`. -/
theorem nwjInfoNCEBaseline_def {K : ℕ} (αParam : ℝ) (g : α → β → ℝ)
    (x : α) (negRow : Fin K → β) :
    nwjInfoNCEBaseline αParam g x negRow =
      αParam + (1 - αParam) * ((1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g x (negRow j))) := by
  rw [nwjInfoNCEBaseline]

/-- The **NWJ+InfoNCE** interpolated batch mutual information estimator
(`appendix/discriminative.tex`, lines 28–30). -/
noncomputable def nwjInfoNCEBatchEstimate {B K : ℕ} (αParam : ℝ) (g : α → β → ℝ)
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) : ℝ :=
  (1 / (B : ℝ)) *
      ∑ i : Fin B,
        (g (pos i).1 (pos i).2 - Real.log (nwjInfoNCEBaseline αParam g (pos i).1 (neg i))) -
    (1 / ((B : ℝ) * (K : ℝ))) *
      ∑ i : Fin B, ∑ j : Fin K,
        Real.exp (g (pos i).1 (neg i j)) / nwjInfoNCEBaseline αParam g (pos i).1 (neg i) + 1

/-- Definitional unfolding of `nwjInfoNCEBatchEstimate`. -/
theorem nwjInfoNCEBatchEstimate_def {B K : ℕ} (αParam : ℝ) (g : α → β → ℝ)
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) :
    nwjInfoNCEBatchEstimate αParam g pos neg =
      (1 / (B : ℝ)) *
          ∑ i : Fin B,
            (g (pos i).1 (pos i).2 -
              Real.log (nwjInfoNCEBaseline αParam g (pos i).1 (neg i))) -
        (1 / ((B : ℝ) * (K : ℝ))) *
          ∑ i : Fin B, ∑ j : Fin K,
            Real.exp (g (pos i).1 (neg i j)) /
              nwjInfoNCEBaseline αParam g (pos i).1 (neg i) + 1 := by
  rw [nwjInfoNCEBatchEstimate]

/-- At $\alpha = 1$, `nwjInfoNCEBatchEstimate` reduces to `nwjBatchEstimate` shifted by $+1$
(`appendix/discriminative.tex`, lines 7 and 28–33). -/
theorem nwjInfoNCEBatchEstimate_one {B K : ℕ} (g : α → β → ℝ)
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) :
    nwjInfoNCEBatchEstimate 1 g pos neg = nwjBatchEstimate g pos neg + 1 := by
  rw [nwjInfoNCEBatchEstimate_def, nwjBatchEstimate_eq]
  have hb : ∀ i : Fin B, nwjInfoNCEBaseline 1 g (pos i).1 (neg i) = 1 := by
    intro i
    rw [nwjInfoNCEBaseline_def]
    ring
  simp_rw [hb, Real.log_one, sub_zero, div_one]

/-- At $\alpha = 0$ (for $0 < B$ and $0 < K$), `nwjInfoNCEBatchEstimate` reduces identically to
`infoNCEBatchEstimate`. -/
theorem nwjInfoNCEBatchEstimate_zero {B K : ℕ} (hB : 0 < B) (hK : 0 < K) (g : α → β → ℝ)
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) :
    nwjInfoNCEBatchEstimate 0 g pos neg = infoNCEBatchEstimate g pos neg := by
  rw [nwjInfoNCEBatchEstimate_def, infoNCEBatchEstimate_def]
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hb : ∀ i : Fin B, nwjInfoNCEBaseline 0 g (pos i).1 (neg i) =
      (1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g (pos i).1 (neg i j)) := by
    intro i
    rw [nwjInfoNCEBaseline_def]
    ring
  simp_rw [hb]
  have hrow : ∀ i : Fin B,
      ∑ j : Fin K,
        Real.exp (g (pos i).1 (neg i j)) /
          ((1 / (K : ℝ)) * ∑ l : Fin K, Real.exp (g (pos i).1 (neg i l))) = (K : ℝ) := by
    intro i
    have hs : 0 < ∑ l : Fin K, Real.exp (g (pos i).1 (neg i l)) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    rw [← Finset.sum_div]
    field_simp [hs.ne', hK_pos.ne']
  have hsum_rows : (∑ i : Fin B, ∑ j : Fin K,
      Real.exp (g (pos i).1 (neg i j)) /
        ((1 / (K : ℝ)) * ∑ l : Fin K, Real.exp (g (pos i).1 (neg i l)))) =
      (B : ℝ) * (K : ℝ) := by
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_rows, Finset.sum_sub_distrib]
  have hcancel : (1 / ((B : ℝ) * (K : ℝ))) * ((B : ℝ) * (K : ℝ)) = 1 := by
    field_simp [hB_pos.ne', hK_pos.ne']
  rw [hcancel]
  ring

/-- Symmetric value clipping $\mathrm{clip}(t, -\tau, \tau) = \max(-\tau, \min(\tau, t))$ used in
SMILE (`appendix/discriminative.tex`, line 38). -/
def clipCrit (t τ : ℝ) : ℝ :=
  max (-τ) (min τ t)

/-- Definitional unfolding of `clipCrit`. -/
theorem clipCrit_def (t τ : ℝ) : clipCrit t τ = max (-τ) (min τ t) := by
  rw [clipCrit]

/-- For $\tau \ge 0$, `clipCrit t τ` lies in $[-\tau, \tau]$. -/
theorem clipCrit_mem_Icc {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) :
    clipCrit t τ ∈ Set.Icc (-τ) τ := by
  rw [clipCrit_def]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- The **SMILE** clipped-critic empirical batch mutual information estimator
(`appendix/discriminative.tex`, line 38). -/
noncomputable def smileBatchEstimate {B K : ℕ} (τ : ℝ) (g : α → β → ℝ)
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) : ℝ :=
  (1 / (B : ℝ)) * ∑ i : Fin B, g (pos i).1 (pos i).2 -
    Real.log ((1 / ((B : ℝ) * (K : ℝ))) *
      ∑ i : Fin B, ∑ j : Fin K, Real.exp (clipCrit (g (pos i).1 (neg i j)) τ))

/-- Definitional unfolding of `smileBatchEstimate`. -/
theorem smileBatchEstimate_def {B K : ℕ} (τ : ℝ) (g : α → β → ℝ)
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) :
    smileBatchEstimate τ g pos neg =
      (1 / (B : ℝ)) * ∑ i : Fin B, g (pos i).1 (pos i).2 -
        Real.log ((1 / ((B : ℝ) * (K : ℝ))) *
          ∑ i : Fin B, ∑ j : Fin K, Real.exp (clipCrit (g (pos i).1 (neg i j)) τ)) := by
  rw [smileBatchEstimate]

/-- When every negative critic evaluation satisfies $|g(x_i, y'_{i,j})| \le \tau$, the SMILE
estimator coincides identically with MINE. -/
theorem smileBatchEstimate_eq_mineBatchEstimate {B K : ℕ} {τ : ℝ} (g : α → β → ℝ)
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β)
    (hbdd : ∀ i j, |g (pos i).1 (neg i j)| ≤ τ) :
    smileBatchEstimate τ g pos neg = mineBatchEstimate g pos neg := by
  rw [smileBatchEstimate_def, mineBatchEstimate_def]
  have hclip : ∀ i j, clipCrit (g (pos i).1 (neg i j)) τ = g (pos i).1 (neg i j) := by
    intro i j
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hbdd i j)
    rw [clipCrit_def, min_eq_right hhi, max_eq_right hlo]
  simp_rw [hclip]

end BatchEstimators

section EmpiricalMeasureBridge

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The empirical joint measure of positive batch samples `(pos i)_{i=1}^B`. -/
noncomputable def empiricalBatchJoint {B : ℕ} (pos : Fin B → α × β) : Measure (α × β) :=
  (B : ℝ≥0)⁻¹ • ∑ i : Fin B, Measure.dirac (pos i)

/-- Definitional unfolding of `empiricalBatchJoint`. -/
theorem empiricalBatchJoint_def {B : ℕ} (pos : Fin B → α × β) :
    empiricalBatchJoint pos = (B : ℝ≥0)⁻¹ • ∑ i : Fin B, Measure.dirac (pos i) := by
  rw [empiricalBatchJoint]

/-- The empirical proposal measure of negative batch pairs `((pos i).1, neg i j)` across $B$
positive anchors and $K$ negative samples per anchor. -/
noncomputable def empiricalBatchProposal {B K : ℕ}
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) : Measure (α × β) :=
  ((B * K : ℕ) : ℝ≥0)⁻¹ • ∑ i : Fin B, ∑ j : Fin K, Measure.dirac ((pos i).1, neg i j)

/-- Definitional unfolding of `empiricalBatchProposal`. -/
theorem empiricalBatchProposal_def {B K : ℕ} (pos : Fin B → α × β) (neg : Fin B → Fin K → β) :
    empiricalBatchProposal pos neg =
      ((B * K : ℕ) : ℝ≥0)⁻¹ • ∑ i : Fin B, ∑ j : Fin K, Measure.dirac ((pos i).1, neg i j) := by
  rw [empiricalBatchProposal]

/-- For `0 < B`, `empiricalBatchJoint pos` is a probability measure. -/
theorem isProbabilityMeasure_empiricalBatchJoint {B : ℕ} (hB : 0 < B) (pos : Fin B → α × β) :
    IsProbabilityMeasure (empiricalBatchJoint pos) := by
  refine ⟨?_⟩
  rw [empiricalBatchJoint_def, Measure.coe_nnreal_smul_apply, sum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [← ENNReal.coe_natCast, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hB.ne')]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hB.ne') (ENNReal.natCast_ne_top B)

/-- For `0 < B` and `0 < K`, `empiricalBatchProposal pos neg` is a probability measure. -/
theorem isProbabilityMeasure_empiricalBatchProposal {B K : ℕ} (hB : 0 < B) (hK : 0 < K)
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) :
    IsProbabilityMeasure (empiricalBatchProposal pos neg) := by
  refine ⟨?_⟩
  rw [empiricalBatchProposal_def, Measure.coe_nnreal_smul_apply, sum_apply]
  simp only [sum_apply, measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hBK : (B * K : ℕ) ≠ 0 := Nat.mul_ne_zero hB.ne' hK.ne'
  rw [← Nat.cast_mul, ← ENNReal.coe_natCast, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hBK)]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hBK) (ENNReal.natCast_ne_top (B * K))

private lemma integral_empiricalBatchJoint {B : ℕ} (pos : Fin B → α × β)
    {h : α × β → ℝ} (hh : StronglyMeasurable h) :
    ∫ z, h z ∂(empiricalBatchJoint pos) = (1 / (B : ℝ)) * ∑ i : Fin B, h (pos i) := by
  rw [empiricalBatchJoint_def, integral_smul_nnreal_measure,
    integral_finsetSum_measure fun i _ ↦ integrable_dirac' hh (by simp),
    NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_natCast, one_div]
  simp only [integral_dirac' _ _ hh]

private lemma integral_empiricalBatchProposal {B K : ℕ} (pos : Fin B → α × β)
    (neg : Fin B → Fin K → β) {h : α × β → ℝ} (hh : StronglyMeasurable h) :
    ∫ z, h z ∂(empiricalBatchProposal pos neg) =
      (1 / ((B : ℝ) * (K : ℝ))) * ∑ i : Fin B, ∑ j : Fin K, h ((pos i).1, neg i j) := by
  rw [empiricalBatchProposal_def, integral_smul_nnreal_measure,
    integral_finsetSum_measure fun i _ ↦
      integrable_finsetSum_measure.mpr fun j _ ↦ integrable_dirac' hh (by simp),
    NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_natCast, Nat.cast_mul, one_div]
  have hinner : ∀ i : Fin B,
      ∫ z, h z ∂(∑ j : Fin K, Measure.dirac ((pos i).1, neg i j)) =
        ∑ j : Fin K, h ((pos i).1, neg i j) := fun i ↦ by
    rw [integral_finsetSum_measure fun j _ ↦ integrable_dirac' hh (by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ integral_dirac' h ((pos i).1, neg i j) hh
  simp_rw [hinner]

/-- Exact identification of `mineBatchEstimate` with `unnormKL` evaluated on the empirical joint
and proposal batch measures. -/
theorem mineBatchEstimate_eq_unnormKL {B K : ℕ} (g : α → β → ℝ)
    (hg : StronglyMeasurable (Function.uncurry g))
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) :
    mineBatchEstimate g pos neg =
      unnormKL (empiricalBatchJoint pos) (empiricalBatchProposal pos neg) (Function.uncurry g) := by
  rw [mineBatchEstimate_def, unnormKL_def, criticPartition_def,
    integral_empiricalBatchJoint pos hg,
    integral_empiricalBatchProposal pos neg (Real.continuous_exp.comp_stronglyMeasurable hg)]
  rfl

/-- Exact identification of `nwjBatchEstimate g pos neg + 1` (and hence
`nwjInfoNCEBatchEstimate 1 g pos neg`) with `fenchelDualKL` evaluated on the empirical batch
measures. -/
theorem nwjBatchEstimate_add_one_eq_fenchelDualKL {B K : ℕ} (g : α → β → ℝ)
    (hg : StronglyMeasurable (Function.uncurry g))
    (pos : Fin B → α × β) (neg : Fin B → Fin K → β) :
    nwjBatchEstimate g pos neg + 1 =
      fenchelDualKL (empiricalBatchJoint pos) (empiricalBatchProposal pos neg)
        (Function.uncurry g) := by
  rw [nwjBatchEstimate_eq, fenchelDualKL_def, criticPartition_def,
    integral_empiricalBatchJoint pos hg,
    integral_empiricalBatchProposal pos neg (Real.continuous_exp.comp_stronglyMeasurable hg)]
  rfl

end EmpiricalMeasureBridge

section AppendixBDiscrepancyWitnesses

/-- At the zero critic $g \equiv 0$ on any non-empty batch ($0 < B, 0 < K$), the literal NWJ
formula in `appendix/discriminative.tex` (line 7) evaluates to `-1`, whereas
`nwjInfoNCEBatchEstimate 1` and `fenchelDualKL` evaluate to `0`. -/
theorem nwjBatchEstimate_const_zero_eq_neg_one {B K : ℕ} (hB : 0 < B) (hK : 0 < K)
    {α β : Type*} (pos : Fin B → α × β) (neg : Fin B → Fin K → β) :
    nwjBatchEstimate (fun _ _ ↦ (0 : ℝ)) pos neg = -1 ∧
      nwjInfoNCEBatchEstimate 1 (fun _ _ ↦ (0 : ℝ)) pos neg = 0 := by
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hnwj : nwjBatchEstimate (fun _ _ ↦ (0 : ℝ)) pos neg = -1 := by
    rw [nwjBatchEstimate_eq]
    simp only [Finset.sum_const_zero, mul_zero, zero_sub, Real.exp_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hB_ne, hK_ne]
  refine ⟨hnwj, ?_⟩
  rw [nwjInfoNCEBatchEstimate_one, hnwj]
  norm_num

/-- Any `t < τ` with `0 < τ` separates symmetric clipping `clipCrit t τ` on `[-\tau, \tau]` from
the degenerate interval `[\tau, \tau]` written literally in `appendix/discriminative.tex`
(line 38). -/
theorem clipCrit_ne_upper_clip_of_lt {t τ : ℝ} (hτ : 0 < τ) (ht : t < τ) :
    clipCrit t τ ≠ max τ (min τ t) := by
  rw [clipCrit_def]
  have h1 : max (-τ) (min τ t) < τ := by
    refine max_lt (by linarith) ?_
    exact (min_le_right τ t).trans_lt ht
  have h2 : τ ≤ max τ (min τ t) := le_max_left τ _
  linarith

end AppendixBDiscrepancyWitnesses

end Papers.arxiv_2306_00608
