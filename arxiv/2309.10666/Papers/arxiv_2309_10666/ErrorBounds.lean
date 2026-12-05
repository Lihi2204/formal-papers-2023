module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotaro Takazawa, "Precomputable Trade-off
   Between Error and Breakpoints in Piecewise Linearization for First-Order Loss Functions",
   arXiv:2309.10666, https://arxiv.org/abs/2309.10666. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10666.GeneralLoss

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Exact Error Formulas, Quarter-Width Bounds, and Interval Monotonicity

Formalization of Sections 3.2–3.3 and Lemma `\label{lemma:lower_delta}` of Takazawa (2023),
`arXiv:2309.10666`:
* Exact representation of $f_{\tilde{X}}(s) - f_X(s)$ on each inner interval $I_k$ (`main.tex:410`)
  and equivalence between `partitionCellError` and `intervalError`.
* Single-breakpoint maximum error attainment at $s = \mathbb{E}[Y]$ (Lemma 3.6) and
  quarter-width upper bound $\frac{b - a}{4}$ (Theorem 3.7).
* Conditional single-breakpoint identity (Lemma 3.3), cell error
  formula and upper bound (Theorem 3.4), and global uniform error bound
  (Corollary 3.5).
* Barnett–Dragomir midpoint expectation inequality for Lipschitz densities (Remark 3.8) and
  monotonicity of $\Delta_X(I)$ under interval inclusion
  (Appendix A).

## Main declarations

* `prob_mul_min_cellMean_sub_setIntegral_min_eq_min`: symmetric tail-excess identity for
  $\mu(I)\min(s, \mu_I) - \int_I \min(s, x)\,\mathrm{d}\mu$.
* `expectedMin_inducedMeasure_sub_expectedMin_on_innerInterval`,
  `partitionCellError_eq_intervalError`, `partitionCellError_eq_prob_mul_oneBreakMax`:
  Lemma 3.2.
* `oneBreakError_max_eq`, `oneBreakError_le_quarter`: Lemma 3.6 and
  Theorem 3.7.
* `intervalError_eq_and_le_quarter`, `oneBreak_cond_max_le_quarter`: Theorem 3.4 and Lemma 3.3.
* `approxError_eq_max_intervalError`, `approxError_le_max_quarter`: Corollary 3.5.
* `barnett_dragomir_mean_midpoint_bound`, `intervalError_mono`: Remark 3.8 and Lemma A.2.

## Source correspondence

Compiled source `main.tex` (`arXiv:2309.10666`):
* Section 3.2, Lemma `\label{lemma:delta}` (`main.tex:414`), Lemma `\label{lemma:one-break}`
  (`main.tex:432`), Theorem `\label{theorem:delta}` (`main.tex:441`), Corollary
  `\label{theorem:approx}` (`main.tex:470`).
* Section 3.3, Lemma `\label{lemma:delta_max}` (`main.tex:493`), Theorem
  `\label{theorem:one-point}` (`main.tex:533`), Remark `\label{remark:uniform}`
  (`main.tex:566`).
* Appendix A, Lemma `\label{lemma:lower_delta}` (`main.tex:1183`).

## Formalization Notes

None for the statements in this module. In Appendix A, Lemma `\label{lemma:lower_delta}`
(`main.tex:1195-1202`), the informal proof swaps the order of $\mu_L$ and $\mu_I$, though the
lemma statement $\Delta_X(I') \ge \Delta_X(I)$ is completely valid and proved here directly.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2309_10666

section Helpers

private lemma mul_sSup_image_of_nonneg {α : Type*} {s : Set α} (hs : s.Nonempty)
    {f : α → ℝ} (hbdd : BddAbove (f '' s)) {c : ℝ} (hc : 0 ≤ c) :
    c * sSup (f '' s) = sSup ((fun x ↦ c * f x) '' s) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [hs]
  · refine le_antisymm ?_ ?_
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le (hs.image f) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [le_div_iff₀' hc_pos]
      obtain ⟨M, hM⟩ := hbdd
      refine le_csSup ⟨c * M, ?_⟩ (mem_image_of_mem _ hx)
      rintro _ ⟨y, hy, rfl⟩
      exact mul_le_mul_of_nonneg_left (hM (mem_image_of_mem f hy)) hc
    · refine csSup_le (hs.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd (mem_image_of_mem f hx)) hc

private lemma bddAbove_intervalError_image {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) (a b : ℝ) :
    BddAbove ((fun s ↦ μ.real (Set.Ioc a b) * min s (cellMean μ (Set.Ioc a b)) -
      ∫ x in Set.Ioc a b, min s x ∂μ) '' Set.Ioc a b) := by
  refine ⟨μ.real (Set.Ioc a b) * (|b| + |cellMean μ (Set.Ioc a b)|) +
    ∫ x in Set.Ioc a b, (|a| + |b| + |x|) ∂μ, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have h1 : μ.real (Set.Ioc a b) * min s (cellMean μ (Set.Ioc a b)) ≤
      μ.real (Set.Ioc a b) * (|b| + |cellMean μ (Set.Ioc a b)|) := by
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    exact (min_le_right _ _).trans (le_add_of_nonneg_of_le (abs_nonneg _) (le_abs_self _))
  have h2 : -(∫ x in Set.Ioc a b, min s x ∂μ) ≤ ∫ x in Set.Ioc a b, (|a| + |b| + |x|) ∂μ := by
    rw [← integral_neg]
    refine setIntegral_mono_on (integrable_min_const hμ s).neg.integrableOn
      ((integrable_const (|a| + |b|)).add hμ.abs).integrableOn measurableSet_Ioc (fun x _ ↦ ?_)
    have hmin_ge : -(|a| + |b| + |x|) ≤ min s x := le_min
      (by linarith [neg_abs_le a, hs.1, abs_nonneg b, abs_nonneg x])
      (by linarith [neg_abs_le x, abs_nonneg a, abs_nonneg b])
    linarith
  linarith

private lemma measureReal_eq_one_of_compl_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S : Set ℝ} (hS : MeasurableSet S) (hc : ν Sᶜ = 0) :
    ν.real S = 1 := by
  have hcompl : ν S + ν Sᶜ = ν Set.univ := measure_add_measure_compl (μ := ν) (s := S) hS
  rw [hc, add_zero, measure_univ] at hcompl
  rw [measureReal_def, hcompl, ENNReal.toReal_one]

private lemma integral_eq_setIntegral_of_compl_zero {ν : Measure ℝ}
    {S : Set ℝ} (hS : MeasurableSet S) (hc : ν Sᶜ = 0) {g : ℝ → ℝ} (hg : Integrable g ν) :
    ∫ x, g x ∂ν = ∫ x in S, g x ∂ν := by
  rw [← integral_add_compl hS hg, setIntegral_measure_zero _ hc, add_zero]

end Helpers

/-! ### Exact cell error and single-breakpoint analysis (Sections 3.2 & 3.3) -/

section ErrorAnalysis

/-- Key algebraic identity for any set `I` under `[IsFiniteMeasure μ]` and `Integrable id μ`:
$\mu(I) \min(s, \mu_I) - \int_I \min(s, x)\,\mathrm{d}\mu =
\min\left(\int_I \max(x - s, 0)\,\mathrm{d}\mu,\ \int_I \max(s - x, 0)\,\mathrm{d}\mu\right)$. -/
theorem prob_mul_min_cellMean_sub_setIntegral_min_eq_min {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) (I : Set ℝ) (s : ℝ) :
    μ.real I * min s (cellMean μ I) - ∫ x in I, min s x ∂μ =
      min (∫ x in I, max (x - s) 0 ∂μ) (∫ x in I, max (s - x) 0 ∂μ) := by
  have hint_id : Integrable (fun x : ℝ ↦ x) μ := hμ
  have hfin : μ I ≠ ⊤ := measure_ne_top μ I
  have hint_s : IntegrableOn (fun _ : ℝ ↦ s) I μ := integrableOn_const (hs := hfin)
  have hint_pos : IntegrableOn (fun x : ℝ ↦ max (x - s) 0) I μ :=
    ((hint_id.sub (integrable_const s)).sup (integrable_zero _ _ _)).integrableOn
  have hint_neg : IntegrableOn (fun x : ℝ ↦ max (s - x) 0) I μ :=
    (((integrable_const s).sub hint_id).sup (integrable_zero _ _ _)).integrableOn
  have hdiff_split : ∫ x in I, (s - x) ∂μ =
      (∫ x in I, max (s - x) 0 ∂μ) - (∫ x in I, max (x - s) 0 ∂μ) := by
    rw [← integral_sub hint_neg hint_pos]
    congr 1 with x
    rcases le_total s x with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  have hmin_int : ∫ x in I, min s x ∂μ =
      μ.real I * s - ∫ x in I, max (s - x) 0 ∂μ := by
    have hpt : ∀ x : ℝ, min s x = s - max (s - x) 0 := by
      intro x
      rcases le_total s x with h | h
      · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
    simp_rw [hpt]
    rw [integral_sub hint_s hint_neg, setIntegral_const, smul_eq_mul]
  have hmean_term : μ.real I * min s (cellMean μ I) =
      μ.real I * s - max (∫ x in I, (s - x) ∂μ) 0 := by
    by_cases hp : μ.real I = 0
    · have hI0 : μ I = 0 := by
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hp
        exact hp.resolve_right hfin
      simp [hp, setIntegral_measure_zero _ hI0]
    · rw [cellMean_def, mul_min_of_nonneg _ _ measureReal_nonneg, mul_inv_cancel_left₀ hp]
      have hsub : μ.real I * s - ∫ x in I, x ∂μ = ∫ x in I, (s - x) ∂μ := by
        rw [integral_sub hint_s hint_id.integrableOn, setIntegral_const, smul_eq_mul]
      rcases le_total (μ.real I * s) (∫ x in I, x ∂μ) with h | h
      · have h' : ∫ x in I, (s - x) ∂μ ≤ 0 := by linarith
        rw [min_eq_left h, max_eq_right h']; linarith [hsub]
      · have h' : 0 ≤ ∫ x in I, (s - x) ∂μ := by linarith
        rw [min_eq_right h, max_eq_left h']; linarith [hsub]
  rw [hmean_term, hmin_int, hdiff_split]
  rcases le_total (∫ x in I, max (x - s) 0 ∂μ) (∫ x in I, max (s - x) 0 ∂μ) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring

/-- Nonnegativity of the pointwise discrepancy on any measurable cell `I`. -/
theorem zero_le_prob_mul_min_cellMean_sub_setIntegral_min {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) {I : Set ℝ} (hI : MeasurableSet I) (s : ℝ) :
    0 ≤ μ.real I * min s (cellMean μ I) - ∫ x in I, min s x ∂μ := by
  rw [prob_mul_min_cellMean_sub_setIntegral_min_eq_min hμ I s]
  exact le_min (setIntegral_nonneg hI fun _ _ ↦ le_max_right _ _)
    (setIntegral_nonneg hI fun _ _ ↦ le_max_right _ _)

/-- Decomposition of $f_X(s)$ across the $n + 2$ partition cells:
$f_X(s) = \sum_{j=0}^{n+1} \int_{I_j} \min(s, x)\,\mathrm{d}\mu(x)$. -/
theorem expectedMin_eq_sum_setIntegral_fullInterval {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n) (s : ℝ) :
    expectedMin μ s = ∑ j : Fin (n + 2), ∫ x in P.fullInterval j, min s x ∂μ := by
  rw [expectedMin_def, ← setIntegral_univ, ← iUnion_fullInterval P,
    integral_iUnion (measurableSet_fullInterval P) (pairwiseDisjoint_fullInterval P)
      (integrable_min_const hμ s).integrableOn,
    tsum_fintype]

/-- For $s \in I_k$ ($k : \mathrm{Fin}\ n$), every cell $j \neq k + 1$ has identical contribution
in $f_{\tilde{X}}(s)$ and $f_X(s)$, yielding Eq. (`main.tex:410`):
$f_{\tilde{X}}(s) - f_X(s) = P(X \in I_k) \min(s, \mu_k) - \int_{I_k} \min(s, x)\,\mathrm{d}\mu$. -/
theorem expectedMin_inducedMeasure_sub_expectedMin_on_innerInterval {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {a b : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) (k : Fin n) {s : ℝ}
    (hs : s ∈ P.innerInterval k) :
    expectedMin (inducedMeasure μ P) s - expectedMin μ s =
      μ.real (P.innerInterval k) * min s (cellMean μ (P.innerInterval k)) -
        ∫ x in P.innerInterval k, min s x ∂μ := by
  rw [expectedMin_inducedMeasure, expectedMin_eq_sum_setIntegral_fullInterval hμ P s,
    ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k.succ.castSucc)]
  have hzero : ∑ j ∈ Finset.univ.erase k.succ.castSucc,
      (μ.real (P.fullInterval j) * min s (cellMean μ (P.fullInterval j)) -
        ∫ x in P.fullInterval j, min s x ∂μ) = 0 := by
    refine Finset.sum_eq_zero (fun j hj ↦ ?_)
    have hne : j ≠ k.succ.castSucc := (Finset.mem_erase.mp hj).1
    have hfin : μ (P.fullInterval j) ≠ ⊤ := measure_ne_top μ _
    by_cases hpj : 0 < μ.real (P.fullInterval j)
    · rw [P.innerInterval_def, P.leftEnd_def, P.rightEnd_def] at hs
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle_a : ∀ x ∈ P.fullInterval j, x ≤ P.breakpoints k.castSucc := by
          intro x hx
          rw [P.fullInterval_def] at hx
          split_ifs at hx with hj0 hjn
          · exact hx.trans (P.left_eq.symm.trans_le (P.strictMono.monotone (Fin.zero_le _)))
          · rw [IntervalPartition.innerInterval_def, IntervalPartition.rightEnd_def] at hx
            let kj : Fin n := ⟨j.1 - 1, by omega⟩
            have hkj_lt : kj < k := by
              rw [Fin.lt_def]
              have : j.1 < k.1 + 1 := hlt
              dsimp [kj]; omega
            exact hx.2.trans (P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hkj_lt))
          · exfalso
            have : j.1 < k.1 + 1 := hlt
            omega
        have hμj_le : cellMean μ (P.fullInterval j) ≤ s := by
          have h1 : cellMean μ (P.fullInterval j) ≤ P.breakpoints k.castSucc := by
            rw [cellMean_def, inv_mul_le_iff₀ hpj]
            calc
              ∫ x in P.fullInterval j, x ∂μ ≤
                  ∫ _ in P.fullInterval j, P.breakpoints k.castSucc ∂μ :=
                setIntegral_mono_on hμ.integrableOn (integrableOn_const (hs := hfin))
                  (measurableSet_fullInterval P j) hle_a
              _ = μ.real (P.fullInterval j) * P.breakpoints k.castSucc := by
                rw [setIntegral_const, smul_eq_mul]
          exact h1.trans hs.1.le
        rw [min_eq_right hμj_le, cellMean_def, mul_inv_cancel_left₀ (ne_of_gt hpj)]
        have hint_eq : ∫ x in P.fullInterval j, min s x ∂μ = ∫ x in P.fullInterval j, x ∂μ :=
          setIntegral_congr_fun (measurableSet_fullInterval P j)
            (fun x hx ↦ min_eq_right ((hle_a x hx).trans hs.1.le))
        rw [hint_eq, sub_self]
      · have hge_b : ∀ x ∈ P.fullInterval j, P.breakpoints k.succ ≤ x := by
          intro x hx
          rw [P.fullInterval_def] at hx
          split_ifs at hx with hj0 hjn
          · exfalso
            have : k.1 + 1 < j.1 := hgt
            omega
          · rw [IntervalPartition.innerInterval_def, IntervalPartition.leftEnd_def] at hx
            let kj : Fin n := ⟨j.1 - 1, by omega⟩
            have hk_lt : k < kj := by
              rw [Fin.lt_def]
              have : k.1 + 1 < j.1 := hgt
              dsimp [kj]; omega
            exact (P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hk_lt)).trans hx.1.le
          · exact ((P.strictMono.monotone (Fin.le_last _)).trans_eq P.right_eq).trans hx.le
        have hs_le_μj : s ≤ cellMean μ (P.fullInterval j) := by
          have h1 : P.breakpoints k.succ ≤ cellMean μ (P.fullInterval j) := by
            rw [cellMean_def, le_inv_mul_iff₀ hpj]
            calc
              μ.real (P.fullInterval j) * P.breakpoints k.succ =
                  ∫ _ in P.fullInterval j, P.breakpoints k.succ ∂μ := by
                rw [setIntegral_const, smul_eq_mul]
              _ ≤ ∫ x in P.fullInterval j, x ∂μ :=
                setIntegral_mono_on (integrableOn_const (hs := hfin)) hμ.integrableOn
                  (measurableSet_fullInterval P j) hge_b
          exact hs.2.trans h1
        rw [min_eq_left hs_le_μj]
        have hint_eq : ∫ x in P.fullInterval j, min s x ∂μ = s * μ.real (P.fullInterval j) := by
          rw [setIntegral_congr_fun (measurableSet_fullInterval P j)
            (fun x hx ↦ min_eq_left (hs.2.trans (hge_b x hx))),
            setIntegral_const, smul_eq_mul, mul_comm]
        rw [hint_eq, mul_comm, sub_self]
    · have hp0 : μ.real (P.fullInterval j) = 0 := le_antisymm (not_lt.mp hpj) measureReal_nonneg
      have hm0 : μ (P.fullInterval j) = 0 := by
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hp0
        exact hp0.resolve_right hfin
      simp [hp0, setIntegral_measure_zero _ hm0]
  rw [hzero, add_zero, P.fullInterval_succ_castSucc]

/-- Cell error `partitionCellError μ P k` equals `intervalError μ (P.leftEnd k) (P.rightEnd k)`. -/
theorem partitionCellError_eq_intervalError {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n)
    (k : Fin n) :
    partitionCellError μ P k = intervalError μ (P.leftEnd k) (P.rightEnd k) := by
  rw [partitionCellError_def, intervalError_def, ← P.innerInterval_def]
  congr 1
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s, hs, ?_⟩
    rw [expectedMin_inducedMeasure_sub_expectedMin_on_innerInterval hμ P k hs, abs_of_nonneg]
    rw [P.innerInterval_def]
    exact zero_le_prob_mul_min_cellMean_sub_setIntegral_min hμ measurableSet_Ioc s
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s, hs, ?_⟩
    rw [expectedMin_inducedMeasure_sub_expectedMin_on_innerInterval hμ P k hs, abs_of_nonneg]
    rw [P.innerInterval_def]
    exact zero_le_prob_mul_min_cellMean_sub_setIntegral_min hμ measurableSet_Ioc s

/-- Lemma 3.2 (`\label{lemma:delta}`, `main.tex:414`):
$\Delta_X(I_j) = P(X \in I_j) \cdot
\sup_{s \in I_j} (\min(s, \mu_j) - \mathbb{E}[\min(s, X_{I_j})])$. -/
theorem partitionCellError_eq_prob_mul_oneBreakMax {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n)
    (hpos : HasPosCellProb μ P) (k : Fin n) :
    partitionCellError μ P k =
      μ.real (P.innerInterval k) *
        sSup ((fun s ↦ min s (cellMean μ (P.innerInterval k)) -
          expectedMin (condIntervalMeasure μ (P.innerInterval k)) s) '' P.innerInterval k) := by
  have hpos' := (hasPosCellProb_iff μ P).mp hpos
  have hkpos : 0 < μ.real (P.innerInterval k) := by
    rw [← P.fullInterval_succ_castSucc]; exact hpos' k.succ.castSucc
  rw [partitionCellError_eq_intervalError hμ P k, intervalError_def, ← P.innerInterval_def]
  have hcond_eq : ∀ s : ℝ, μ.real (P.innerInterval k) *
      (min s (cellMean μ (P.innerInterval k)) -
        expectedMin (condIntervalMeasure μ (P.innerInterval k)) s) =
      μ.real (P.innerInterval k) * min s (cellMean μ (P.innerInterval k)) -
        ∫ x in P.innerInterval k, min s x ∂μ := by
    intro s
    rw [expectedMin_def, condIntervalMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
      ← measureReal_def, smul_eq_mul, mul_sub, mul_inv_cancel_left₀ (ne_of_gt hkpos)]
  have hbdd : BddAbove ((fun s ↦ min s (cellMean μ (P.innerInterval k)) -
      expectedMin (condIntervalMeasure μ (P.innerInterval k)) s) '' P.innerInterval k) := by
    obtain ⟨M, hM⟩ := bddAbove_intervalError_image hμ (P.leftEnd k) (P.rightEnd k)
    refine ⟨(μ.real (P.innerInterval k))⁻¹ * M, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [le_inv_mul_iff₀ hkpos, hcond_eq s, P.innerInterval_def]
    exact hM (mem_image_of_mem _ (P.innerInterval_def k ▸ hs))
  rw [mul_sSup_image_of_nonneg (P.nonempty_innerInterval k) hbdd hkpos.le]
  congr 1
  ext y
  simp only [mem_image]
  exact ⟨fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, (hcond_eq s).trans hy⟩,
    fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, (hcond_eq s).symm.trans hy⟩⟩

/-- Lemma 3.6 (`\label{lemma:delta_max}`, `main.tex:493`): for a probability law `ν` supported
on `(u, v]` (`u < v`) with mean $m = \mathbb{E}[Y]$,
$\sup_{s \in (u, v]} \delta_Y(s) = \delta_Y(m) = \mathbb{E}_{u, m}[m - Y]$. -/
theorem oneBreakError_max_eq {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : Integrable id ν)
    {u v : ℝ} (huv : u < v) (hsupp : ν (Set.Ioc u v)ᶜ = 0) :
    let m := ∫ x, x ∂ν
    sSup (oneBreakError ν '' Set.Ioc u v) = oneBreakError ν m ∧
      oneBreakError ν m = partExpectation ν (Set.Ioc u m) (fun x ↦ m - x) := by
  intro m
  have hint_id : Integrable (fun x : ℝ ↦ x) ν := hν
  have hIoc_one : ν.real (Set.Ioc u v) = 1 :=
    measureReal_eq_one_of_compl_zero measurableSet_Ioc hsupp
  have hm_eq_cellMean : m = cellMean ν (Set.Ioc u v) := by
    rw [cellMean_def, hIoc_one, inv_one, one_mul,
      ← integral_eq_setIntegral_of_compl_zero measurableSet_Ioc hsupp hint_id]
  have hm_mem : m ∈ Set.Ioc u v := by
    rw [hm_eq_cellMean]
    exact lt_cellMean_Ioc_and_le hν (by linarith)
  have hdelta_eq : ∀ s : ℝ, oneBreakError ν s =
      min (∫ x in Set.Ioc u v, max (x - s) 0 ∂ν) (∫ x in Set.Ioc u v, max (s - x) 0 ∂ν) := by
    intro s
    have hmin_eq : expectedMin ν s = ∫ x in Set.Ioc u v, min s x ∂ν := by
      rw [expectedMin_def,
        integral_eq_setIntegral_of_compl_zero measurableSet_Ioc hsupp (integrable_min_const hν s)]
    rw [oneBreakError_def, hmin_eq]
    have h1 : min s m - ∫ x in Set.Ioc u v, min s x ∂ν =
        min (∫ x in Set.Ioc u v, max (x - s) 0 ∂ν) (∫ x in Set.Ioc u v, max (s - x) 0 ∂ν) := by
      have h2 := prob_mul_min_cellMean_sub_setIntegral_min_eq_min hν (Set.Ioc u v) s
      rwa [hIoc_one, one_mul, ← hm_eq_cellMean] at h2
    rw [h1, abs_of_nonneg]
    exact le_min (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ le_max_right _ _)
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ le_max_right _ _)
  have hbal : ∫ x in Set.Ioc u m, (m - x) ∂ν = ∫ x in Set.Ioc m v, (x - m) ∂ν := by
    have hsplit := (Set.Ioc_union_Ioc_eq_Ioc hm_mem.1.le hm_mem.2).symm
    have hsub_int : Integrable (fun x : ℝ ↦ m - x) ν := (integrable_const m).sub hint_id
    have htot : ∫ x in Set.Ioc u v, (m - x) ∂ν = 0 := by
      rw [← integral_eq_setIntegral_of_compl_zero measurableSet_Ioc hsupp hsub_int,
        integral_sub (integrable_const m) hint_id, integral_const, probReal_univ, one_smul]
      dsimp [m]
      ring
    rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hsub_int.integrableOn hsub_int.integrableOn] at htot
    have hneg_side : ∫ x in Set.Ioc m v, (m - x) ∂ν = -∫ x in Set.Ioc m v, (x - m) ∂ν := by
      rw [← integral_neg]; congr 1 with x; ring
    linarith
  have hdelta_m : oneBreakError ν m = partExpectation ν (Set.Ioc u m) (fun x ↦ m - x) := by
    have hsplit := (Set.Ioc_union_Ioc_eq_Ioc hm_mem.1.le hm_mem.2).symm
    have hdisj : Disjoint (Set.Ioc u m) (Set.Ioc m v) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hpos_int : IntegrableOn (fun x ↦ max (x - m) 0) (Set.Ioc u v) ν :=
      ((hint_id.sub (integrable_const m)).sup (integrable_zero _ _ _)).integrableOn
    have hneg_int : IntegrableOn (fun x ↦ max (m - x) 0) (Set.Ioc u v) ν :=
      (((integrable_const m).sub hint_id).sup (integrable_zero _ _ _)).integrableOn
    have hpos_eq : ∫ x in Set.Ioc u v, max (x - m) 0 ∂ν = ∫ x in Set.Ioc m v, (x - m) ∂ν := by
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
        (hpos_int.mono_set (Set.Ioc_subset_Ioc_right hm_mem.2))
        (hpos_int.mono_set (Set.Ioc_subset_Ioc_left hm_mem.1.le)),
        setIntegral_eq_zero_of_forall_eq_zero
          (fun x (hx : x ∈ Set.Ioc u m) ↦ max_eq_right (sub_nonpos.mpr hx.2)),
        zero_add]
      exact setIntegral_congr_fun measurableSet_Ioc
        (fun x (hx : x ∈ Set.Ioc m v) ↦ max_eq_left (sub_nonneg.mpr hx.1.le))
    have hneg_eq : ∫ x in Set.Ioc u v, max (m - x) 0 ∂ν = ∫ x in Set.Ioc u m, (m - x) ∂ν := by
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
        (hneg_int.mono_set (Set.Ioc_subset_Ioc_right hm_mem.2))
        (hneg_int.mono_set (Set.Ioc_subset_Ioc_left hm_mem.1.le)),
        setIntegral_eq_zero_of_forall_eq_zero
          (fun x (hx : x ∈ Set.Ioc m v) ↦ max_eq_right (sub_nonpos.mpr hx.1.le)),
        add_zero]
      exact setIntegral_congr_fun measurableSet_Ioc
        (fun x (hx : x ∈ Set.Ioc u m) ↦ max_eq_left (sub_nonneg.mpr hx.2))
    rw [hdelta_eq m, hpos_eq, hneg_eq, ← hbal, min_self, partExpectation_def]
  have hle_m : ∀ s ∈ Set.Ioc u v, oneBreakError ν s ≤ oneBreakError ν m := by
    intro s hs
    rw [hdelta_eq s, hdelta_m, partExpectation_def]
    rcases le_total s m with hsm | hms
    · refine (min_le_right _ _).trans ?_
      have hsub : Set.Ioc u s ⊆ Set.Ioc u m := Set.Ioc_subset_Ioc_right hsm
      have hsplit := (Set.Ioc_union_Ioc_eq_Ioc hs.1.le hs.2).symm
      have hneg_int : IntegrableOn (fun x ↦ max (s - x) 0) (Set.Ioc u v) ν :=
        (((integrable_const s).sub hint_id).sup (integrable_zero _ _ _)).integrableOn
      have h1 : ∫ x in Set.Ioc u v, max (s - x) 0 ∂ν = ∫ x in Set.Ioc u s, (s - x) ∂ν := by
        rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hneg_int.mono_set (Set.Ioc_subset_Ioc_right hs.2))
          (hneg_int.mono_set (Set.Ioc_subset_Ioc_left hs.1.le)),
          setIntegral_eq_zero_of_forall_eq_zero
            (fun x (hx : x ∈ Set.Ioc s v) ↦ max_eq_right (sub_nonpos.mpr hx.1.le)),
          add_zero]
        exact setIntegral_congr_fun measurableSet_Ioc
          (fun x (hx : x ∈ Set.Ioc u s) ↦ max_eq_left (sub_nonneg.mpr hx.2))
      rw [h1]
      calc
        ∫ x in Set.Ioc u s, (s - x) ∂ν ≤ ∫ x in Set.Ioc u s, (m - x) ∂ν :=
          setIntegral_mono_on (((integrable_const s).sub hint_id).integrableOn)
            (((integrable_const m).sub hint_id).integrableOn) measurableSet_Ioc
            (fun x _ ↦ by linarith)
        _ ≤ ∫ x in Set.Ioc u m, (m - x) ∂ν :=
          setIntegral_mono_set (((integrable_const m).sub hint_id).integrableOn)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ sub_nonneg.mpr hx.2)
            (Eventually.of_forall hsub)
    · refine (min_le_left _ _).trans ?_
      have hsub : Set.Ioc s v ⊆ Set.Ioc m v := Set.Ioc_subset_Ioc_left hms
      have hsplit := (Set.Ioc_union_Ioc_eq_Ioc hs.1.le hs.2).symm
      have hpos_int : IntegrableOn (fun x ↦ max (x - s) 0) (Set.Ioc u v) ν :=
        ((hint_id.sub (integrable_const s)).sup (integrable_zero _ _ _)).integrableOn
      have h1 : ∫ x in Set.Ioc u v, max (x - s) 0 ∂ν = ∫ x in Set.Ioc s v, (x - s) ∂ν := by
        rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hpos_int.mono_set (Set.Ioc_subset_Ioc_right hs.2))
          (hpos_int.mono_set (Set.Ioc_subset_Ioc_left hs.1.le)),
          setIntegral_eq_zero_of_forall_eq_zero
            (fun x (hx : x ∈ Set.Ioc u s) ↦ max_eq_right (sub_nonpos.mpr hx.2)),
          zero_add]
        exact setIntegral_congr_fun measurableSet_Ioc
          (fun x (hx : x ∈ Set.Ioc s v) ↦ max_eq_left (sub_nonneg.mpr hx.1.le))
      rw [h1, hbal]
      calc
        ∫ x in Set.Ioc s v, (x - s) ∂ν ≤ ∫ x in Set.Ioc s v, (x - m) ∂ν :=
          setIntegral_mono_on ((hint_id.sub (integrable_const s)).integrableOn)
            ((hint_id.sub (integrable_const m)).integrableOn) measurableSet_Ioc
            (fun x _ ↦ by linarith)
        _ ≤ ∫ x in Set.Ioc m v, (x - m) ∂ν :=
          setIntegral_mono_set ((hint_id.sub (integrable_const m)).integrableOn)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ sub_nonneg.mpr hx.1.le)
            (Eventually.of_forall hsub)
  refine ⟨le_antisymm ?_ ?_, hdelta_m⟩
  · refine csSup_le ((Set.nonempty_Ioc.mpr huv).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hle_m s hs
  · exact le_csSup ⟨oneBreakError ν m, by rintro _ ⟨s, hs, rfl⟩; exact hle_m s hs⟩
      (mem_image_of_mem _ hm_mem)

/-- Theorem 3.7 (`\label{theorem:one-point}`, `main.tex:533`):
for any probability law `ν` supported on `(u, v]` (`u < v`),
$\sup_{s \in (u, v]} \delta_Y(s) \le \frac{v - u}{4}$. -/
theorem oneBreakError_le_quarter {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : Integrable id ν)
    {u v : ℝ} (huv : u < v) (hsupp : ν (Set.Ioc u v)ᶜ = 0) :
    sSup (oneBreakError ν '' Set.Ioc u v) ≤ (v - u) / 4 := by
  have hint_id : Integrable (fun x : ℝ ↦ x) ν := hν
  obtain ⟨hmax, hval⟩ := oneBreakError_max_eq hν huv hsupp
  set m := ∫ x, x ∂ν
  rw [hmax, hval, partExpectation_def]
  have hIoc_one : ν.real (Set.Ioc u v) = 1 :=
    measureReal_eq_one_of_compl_zero measurableSet_Ioc hsupp
  have hm_eq : m = cellMean ν (Set.Ioc u v) := by
    rw [cellMean_def, hIoc_one, inv_one, one_mul,
      ← integral_eq_setIntegral_of_compl_zero measurableSet_Ioc hsupp hint_id]
  have hm_mem : m ∈ Set.Ioc u v := by
    rw [hm_eq]; exact lt_cellMean_Ioc_and_le hν (by linarith)
  set pA := ν.real (Set.Ioc u m)
  set pB := ν.real (Set.Ioc m v)
  have hp_sum : pA + pB = 1 := by
    rw [← hIoc_one, (Set.Ioc_union_Ioc_eq_Ioc hm_mem.1.le hm_mem.2).symm,
      measureReal_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  have hint_sum : (∫ x in Set.Ioc u m, x ∂ν) + (∫ x in Set.Ioc m v, x ∂ν) = m := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hint_id.integrableOn hint_id.integrableOn,
      Set.Ioc_union_Ioc_eq_Ioc hm_mem.1.le hm_mem.2,
      ← integral_eq_setIntegral_of_compl_zero measurableSet_Ioc hsupp hint_id]
  by_cases hpB : pB = 0
  · have hpA : pA = 1 := by linarith
    have hintB : ∫ x in Set.Ioc m v, x ∂ν = 0 := by
      have hm0 : ν (Set.Ioc m v) = 0 := by
        have h1 : ν.real (Set.Ioc m v) = 0 := hpB
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h1
        exact h1.resolve_right (measure_ne_top ν _)
      exact setIntegral_measure_zero _ hm0
    rw [integral_sub (f := fun _ : ℝ ↦ m) (g := fun x : ℝ ↦ x)
      (integrableOn_const (hs := measure_ne_top ν _)) hint_id.integrableOn,
      setIntegral_const, smul_eq_mul]
    have h1m : ν.real (Set.Ioc u m) * m = m := by change pA * m = m; rw [hpA, one_mul]
    have h2m : ∫ x in Set.Ioc u m, x ∂ν = m := by linarith [hint_sum, hintB]
    linarith
  · have hpB_pos : 0 < pB := lt_of_le_of_ne measureReal_nonneg (Ne.symm hpB)
    have hμB_gt : m < cellMean ν (Set.Ioc m v) := (lt_cellMean_Ioc_and_le hν hpB_pos).1
    have hμB_le : cellMean ν (Set.Ioc m v) ≤ v := (lt_cellMean_Ioc_and_le hν hpB_pos).2
    have hpA_pos : 0 < pA := by
      by_contra hle
      have hpA0 : pA = 0 := le_antisymm (not_lt.mp hle) measureReal_nonneg
      have hpB1 : pB = 1 := by linarith
      have hintA : ∫ x in Set.Ioc u m, x ∂ν = 0 := by
        have hm0 : ν (Set.Ioc u m) = 0 := by
          have h1 : ν.real (Set.Ioc u m) = 0 := hpA0
          rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h1
          exact h1.resolve_right (measure_ne_top ν _)
        exact setIntegral_measure_zero _ hm0
      have hμB_eq : cellMean ν (Set.Ioc m v) = m := by
        rw [cellMean_def]; change pB⁻¹ * _ = m; rw [hpB1]; linarith
      linarith
    have hu_lt_μA : u < cellMean ν (Set.Ioc u m) := (lt_cellMean_Ioc_and_le hν hpA_pos).1
    have hμA_le_m : cellMean ν (Set.Ioc u m) ≤ m := (lt_cellMean_Ioc_and_le hν hpA_pos).2
    set μA := cellMean ν (Set.Ioc u m)
    set μB := cellMean ν (Set.Ioc m v)
    have hbal : pA * (m - μA) = pB * (μB - m) := by
      have h1 : pA * μA = ∫ x in Set.Ioc u m, x ∂ν := by
        dsimp [μA]; rw [cellMean_def]; change pA * (pA⁻¹ * _) = _
        rw [mul_inv_cancel_left₀ (ne_of_gt hpA_pos)]
      have h2 : pB * μB = ∫ x in Set.Ioc m v, x ∂ν := by
        dsimp [μB]; rw [cellMean_def]; change pB * (pB⁻¹ * _) = _
        rw [mul_inv_cancel_left₀ (ne_of_gt hpB_pos)]
      calc
        pA * (m - μA) = pA * m - pA * μA := by ring
        _ = (pA + pB) * m - ((∫ x in Set.Ioc u m, x ∂ν) + (∫ x in Set.Ioc m v, x ∂ν)) +
              pB * μB - pB * m := by linarith
        _ = pB * (μB - m) := by rw [hp_sum, hint_sum]; ring
    have hobj : ∫ x in Set.Ioc u m, (m - x) ∂ν = pA * (m - μA) := by
      rw [integral_sub (f := fun _ : ℝ ↦ m) (g := fun x : ℝ ↦ x)
        (integrableOn_const (hs := measure_ne_top ν _)) hint_id.integrableOn,
        setIntegral_const, smul_eq_mul]
      have h1 : pA * μA = ∫ x in Set.Ioc u m, x ∂ν := by
        dsimp [μA]; rw [cellMean_def]; change pA * (pA⁻¹ * _) = _
        rw [mul_inv_cancel_left₀ (ne_of_gt hpA_pos)]
      change pA * m - ∫ x in Set.Ioc u m, x ∂ν = _
      linarith
    have hdiff_pos : 0 < μB - μA := by linarith
    have hpA_eq : pA = (μB - m) / (μB - μA) := by
      rw [eq_div_iff (ne_of_gt hdiff_pos)]
      calc
        pA * (μB - μA) = pA * (m - μA) + pA * (μB - m) := by ring
        _ = pB * (μB - m) + pA * (μB - m) := by rw [hbal]
        _ = (pA + pB) * (μB - m) := by ring
        _ = μB - m := by rw [hp_sum, one_mul]
    have hamgm : 4 * ((m - μA) * (μB - m)) ≤ (μB - μA) ^ 2 := by
      nlinarith [sq_nonneg ((m - μA) - (μB - m))]
    rw [hobj, hpA_eq, div_mul_eq_mul_div, mul_comm (μB - m) (m - μA), div_le_iff₀ hdiff_pos]
    calc
      (m - μA) * (μB - m) ≤ (μB - μA) ^ 2 / 4 := by linarith
      _ = ((μB - μA) / 4) * (μB - μA) := by ring
      _ ≤ ((v - u) / 4) * (μB - μA) :=
          mul_le_mul_of_nonneg_right (by linarith) hdiff_pos.le

/-- Conditional law `condIntervalMeasure μ (Set.Ioc u v)` is a probability measure supported on
`(u, v]` whenever `0 < μ.real (Set.Ioc u v)`. -/
theorem isProbabilityMeasure_condIntervalMeasure_Ioc {μ : Measure ℝ} [IsFiniteMeasure μ]
    {u v : ℝ} (hpos : 0 < μ.real (Set.Ioc u v)) :
    IsProbabilityMeasure (condIntervalMeasure μ (Set.Ioc u v)) := by
  have hfin : μ (Set.Ioc u v) ≠ ⊤ := measure_ne_top μ _
  have hne0 : μ (Set.Ioc u v) ≠ 0 := by
    intro h0
    simp [measureReal_def, h0] at hpos
  refine ⟨?_⟩
  rw [condIntervalMeasure_def, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hne0 hfin]

/-- Theorem 3.4 (`\label{theorem:delta}`, `main.tex:441`): for any `u < v` with
`0 < μ.real (Set.Ioc u v)`,
$\Delta_X((u, v]) = \mathbb{E}_{u, \mu_{(u, v]}}[\mu_{(u, v]} - X] \le
P(X \in (u, v]) \frac{v - u}{4}$. -/
theorem intervalError_eq_and_le_quarter {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) {u v : ℝ} (huv : u < v) (hpos : 0 < μ.real (Set.Ioc u v)) :
    let m := cellMean μ (Set.Ioc u v)
    intervalError μ u v = partExpectation μ (Set.Ioc u m) (fun x ↦ m - x) ∧
      intervalError μ u v ≤ μ.real (Set.Ioc u v) * ((v - u) / 4) := by
  intro m
  let ν := condIntervalMeasure μ (Set.Ioc u v)
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_condIntervalMeasure_Ioc hpos
  have hne0 : μ (Set.Ioc u v) ≠ 0 := by
    intro h0; simp [measureReal_def, h0] at hpos
  have hν_int : Integrable id ν := by
    dsimp [ν]
    rw [condIntervalMeasure_def]
    exact hμ.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hne0)
  have hν_supp : ν (Set.Ioc u v)ᶜ = 0 := by
    dsimp [ν]
    rw [condIntervalMeasure_def, smul_apply,
      Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty,
      smul_zero]
  have hν_mean : ∫ x, x ∂ν = m := by
    dsimp [ν, m]
    rw [condIntervalMeasure_def, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
      cellMean_def, smul_eq_mul]
  have hcond_eq : ∀ s : ℝ, μ.real (Set.Ioc u v) * oneBreakError ν s =
      μ.real (Set.Ioc u v) * min s (cellMean μ (Set.Ioc u v)) -
        ∫ x in Set.Ioc u v, min s x ∂μ := by
    intro s
    rw [oneBreakError_def, hν_mean, abs_of_nonneg, expectedMin_def]
    · dsimp [ν, m]
      rw [condIntervalMeasure_def, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
        smul_eq_mul, mul_sub, mul_inv_cancel_left₀ (ne_of_gt hpos)]
    · dsimp [ν, m]
      rw [expectedMin_def, condIntervalMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
        ← measureReal_def, smul_eq_mul]
      have h0 := zero_le_prob_mul_min_cellMean_sub_setIntegral_min hμ
        (I := Set.Ioc u v) measurableSet_Ioc s
      have hmul : μ.real (Set.Ioc u v) *
          (min s (cellMean μ (Set.Ioc u v)) -
            (μ.real (Set.Ioc u v))⁻¹ * ∫ x in Set.Ioc u v, min s x ∂μ) =
          μ.real (Set.Ioc u v) * min s (cellMean μ (Set.Ioc u v)) -
            ∫ x in Set.Ioc u v, min s x ∂μ := by
        rw [mul_sub, mul_inv_cancel_left₀ (ne_of_gt hpos)]
      exact nonneg_of_mul_nonneg_right (hmul.symm ▸ h0) hpos
  have hbdd : BddAbove (oneBreakError ν '' Set.Ioc u v) := by
    obtain ⟨M, hM⟩ := bddAbove_intervalError_image hμ u v
    refine ⟨(μ.real (Set.Ioc u v))⁻¹ * M, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [le_inv_mul_iff₀ hpos, hcond_eq s]
    exact hM (mem_image_of_mem _ hs)
  have hrescale : intervalError μ u v =
      μ.real (Set.Ioc u v) * sSup (oneBreakError ν '' Set.Ioc u v) := by
    rw [intervalError_def, mul_sSup_image_of_nonneg (Set.nonempty_Ioc.mpr huv) hbdd hpos.le]
    congr 1
    ext y
    simp only [mem_image]
    exact ⟨fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, (hcond_eq s).trans hy⟩,
      fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, (hcond_eq s).symm.trans hy⟩⟩
  obtain ⟨hmax, hval⟩ := oneBreakError_max_eq hν_int huv hν_supp
  rw [hν_mean] at hmax hval
  refine ⟨?_, ?_⟩
  · rw [hrescale, hmax, hval, partExpectation_def, partExpectation_def]
    dsimp [ν]
    rw [condIntervalMeasure_def, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_inv,
      ← measureReal_def, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right (lt_cellMean_Ioc_and_le hμ hpos).2),
      smul_eq_mul, mul_inv_cancel_left₀ (ne_of_gt hpos)]
  · rw [hrescale]
    exact mul_le_mul_of_nonneg_left (oneBreakError_le_quarter hν_int huv hν_supp) hpos.le

/-- Lemma 3.3 (`\label{lemma:one-break}`, `main.tex:432`): for an inner partition interval
$I_k = (a_k, b_k]$,
$\sup_{s \in I_k} (\min(s, \mu_k) - \mathbb{E}[\min(s, X_{I_k})]) =
\mathbb{E}_{a_k, \mu_k}[\mu_k - X_{I_k}] \le \frac{b_k - a_k}{4}$. -/
theorem oneBreak_cond_max_le_quarter {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n)
    (hpos : HasPosCellProb μ P) (k : Fin n) :
    let m := cellMean μ (P.innerInterval k)
    let ν := condIntervalMeasure μ (P.innerInterval k)
    sSup ((fun s ↦ min s m - expectedMin ν s) '' P.innerInterval k) =
      partExpectation ν (Set.Ioc (P.leftEnd k) m) (fun x ↦ m - x) ∧
    sSup ((fun s ↦ min s m - expectedMin ν s) '' P.innerInterval k) ≤
      (P.rightEnd k - P.leftEnd k) / 4 := by
  intro m ν
  have hpos' := (hasPosCellProb_iff μ P).mp hpos
  have hkpos : 0 < μ.real (P.innerInterval k) := by
    rw [← P.fullInterval_succ_castSucc]; exact hpos' k.succ.castSucc
  have hcell := partitionCellError_eq_prob_mul_oneBreakMax hμ P hpos k
  rw [partitionCellError_eq_intervalError hμ P k] at hcell
  obtain ⟨heq, hle⟩ := intervalError_eq_and_le_quarter hμ (P.leftEnd_lt_rightEnd k)
    (P.innerInterval_def k ▸ hkpos)
  have hsup_eq : sSup ((fun s ↦ min s m - expectedMin ν s) '' P.innerInterval k) =
      (μ.real (P.innerInterval k))⁻¹ * intervalError μ (P.leftEnd k) (P.rightEnd k) := by
    rw [hcell, inv_mul_cancel_left₀ (ne_of_gt hkpos)]
  refine ⟨?_, ?_⟩
  · rw [hsup_eq, heq, partExpectation_def, partExpectation_def]
    dsimp [ν, m]
    rw [condIntervalMeasure_def, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_inv,
      ← measureReal_def, smul_eq_mul, P.innerInterval_def,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right
        (lt_cellMean_Ioc_and_le hμ (P.innerInterval_def k ▸ hkpos)).2)]
  · rw [hsup_eq, inv_mul_le_iff₀ hkpos, P.innerInterval_def]
    exact hle

/-- Corollary 3.5 (`\label{theorem:approx}`, `main.tex:470`): global uniform error equals
the maximum of exact cell errors. -/
theorem approxError_eq_max_intervalError {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n) :
    approxError μ P =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr
        ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one P.one_le⟩⟩)
        (fun k : Fin n ↦ intervalError μ (P.leftEnd k) (P.rightEnd k)) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one P.one_le⟩⟩
  have hcover : Set.Ioc a b = ⋃ k : Fin n, P.innerInterval k := by
    ext x
    simp only [mem_Ioc, mem_iUnion]
    constructor
    · rintro ⟨hxa, hxb⟩
      have hx_univ : x ∈ ⋃ j : Fin (n + 2), P.fullInterval j := by
        rw [iUnion_fullInterval]; trivial
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx_univ
      rw [P.fullInterval_def] at hj
      split_ifs at hj with hj0 hjn
      · linarith [show x ≤ a from hj]
      · exact ⟨⟨j.1 - 1, by omega⟩, hj⟩
      · linarith [show b < x from hj]
    · rintro ⟨k, hk⟩
      exact P.innerInterval_subset_Ioc k hk
  have hub_global : ∀ y ∈
      ((fun s ↦ |expectedMin (inducedMeasure μ P) s - expectedMin μ s|) '' Set.Ioc a b),
      y ≤ Finset.univ.sup' hne
        (fun k : Fin n ↦ intervalError μ (P.leftEnd k) (P.rightEnd k)) := by
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [hcover, mem_iUnion] at hs
    obtain ⟨k, hk⟩ := hs
    have hbdd_k : BddAbove
        ((fun t ↦ |expectedMin (inducedMeasure μ P) t - expectedMin μ t|) ''
          P.innerInterval k) := by
      obtain ⟨M, hM⟩ := bddAbove_intervalError_image hμ (P.leftEnd k) (P.rightEnd k)
      refine ⟨M, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [expectedMin_inducedMeasure_sub_expectedMin_on_innerInterval hμ P k ht,
        abs_of_nonneg (P.innerInterval_def k ▸
          zero_le_prob_mul_min_cellMean_sub_setIntegral_min hμ measurableSet_Ioc t),
        P.innerInterval_def]
      exact hM ⟨t, P.innerInterval_def k ▸ ht, rfl⟩
    calc
      |expectedMin (inducedMeasure μ P) s - expectedMin μ s|
          ≤ partitionCellError μ P k := by
            rw [partitionCellError_def]
            exact le_csSup hbdd_k ⟨s, hk, rfl⟩
      _ = intervalError μ (P.leftEnd k) (P.rightEnd k) :=
            partitionCellError_eq_intervalError hμ P k
      _ ≤ Finset.univ.sup' hne
            (fun j : Fin n ↦ intervalError μ (P.leftEnd j) (P.rightEnd j)) :=
            Finset.le_sup' (fun j : Fin n ↦ intervalError μ (P.leftEnd j) (P.rightEnd j))
              (Finset.mem_univ k)
  rw [approxError_def]
  refine le_antisymm ?_ ?_
  · exact csSup_le ((Set.nonempty_Ioc.mpr P.left_lt_right).image _) hub_global
  · rw [Finset.sup'_le_iff]
    intro k _
    rw [← partitionCellError_eq_intervalError hμ P k, partitionCellError_def]
    refine csSup_le ((P.nonempty_innerInterval k).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact le_csSup ⟨_, hub_global⟩ ⟨s, P.innerInterval_subset_Ioc k hs, rfl⟩

/-- Corollary 3.5 upper bound (`\label{theorem:approx}`, `main.tex:473`):
$e_{X, \tilde{X}} \le \max_{k} \left(P(X \in I_k) \cdot \frac{b_k - a_k}{4}\right)$. -/
theorem approxError_le_max_quarter {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n)
    (hpos : HasPosCellProb μ P) :
    approxError μ P ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr
        ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one P.one_le⟩⟩)
        (fun k : Fin n ↦ boundQuarter μ (P.leftEnd k) (P.rightEnd k)) := by
  have hpos' := (hasPosCellProb_iff μ P).mp hpos
  rw [approxError_eq_max_intervalError hμ P, Finset.sup'_le_iff]
  intro k _
  have hkpos : 0 < μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) := by
    rw [← P.innerInterval_def, ← P.fullInterval_succ_castSucc]; exact hpos' k.succ.castSucc
  calc
    intervalError μ (P.leftEnd k) (P.rightEnd k)
        ≤ μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) * ((P.rightEnd k - P.leftEnd k) / 4) :=
          (intervalError_eq_and_le_quarter hμ (P.leftEnd_lt_rightEnd k) hkpos).2
    _ = boundQuarter μ (P.leftEnd k) (P.rightEnd k) := (boundQuarter_def _ _ _).symm
    _ ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr
          ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one P.one_le⟩⟩)
          (fun j : Fin n ↦ boundQuarter μ (P.leftEnd j) (P.rightEnd j)) :=
          Finset.le_sup' (fun j : Fin n ↦ boundQuarter μ (P.leftEnd j) (P.rightEnd j))
            (Finset.mem_univ k)

/-- Remark 3.8 (`\label{remark:uniform}`, `main.tex:570`, Barnett–Dragomir 2000, Theorem 2):
for a density $f : \mathbb{R} \to \mathbb{R}$ on `[a, b]` with $\int_a^b f(x)\,\mathrm{d}x = 1$
and Lipschitz constant $L = \|f'\|_\infty$ on `[a, b]`,
$\left|\int_a^b x f(x)\,\mathrm{d}x - \frac{a + b}{2}\right| \le \frac{(b - a)^3}{12} L$. -/
theorem barnett_dragomir_mean_midpoint_bound {a b : ℝ} (hab : a ≤ b) {L : ℝ≥0} {f : ℝ → ℝ}
    (hf_lip : LipschitzOnWith L f (Set.Icc a b))
    (hf_one : ∫ x in a..b, f x = 1) :
    |(∫ x in a..b, x * f x) - (a + b) / 2| ≤ (b - a) ^ 3 / 12 * (L : ℝ) := by
  set m := (a + b) / 2
  have hm_mem : m ∈ Set.Icc a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hint_shift : ∫ x in a..b, (x - m) = 0 := by
    rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    dsimp [m]
    ring
  have hint_id : (∫ x in a..b, x * f x) - m = ∫ x in a..b, (x - m) * (f x - f m) := by
    have hi1 : IntervalIntegrable (fun x ↦ x * f x) volume a b :=
      (continuousOn_id.mul hf_lip.continuousOn).intervalIntegrable_of_Icc hab
    have hi2 : IntervalIntegrable (fun x ↦ m * f x) volume a b :=
      (hf_lip.continuousOn.const_mul m).intervalIntegrable_of_Icc hab
    have hi3 : IntervalIntegrable (fun x ↦ (x - m) * f m) volume a b :=
      ((continuousOn_id.sub continuousOn_const).mul continuousOn_const
        ).intervalIntegrable_of_Icc hab
    have hpt : ∀ x : ℝ, (x - m) * (f x - f m) = (x * f x - m * f x) - (x - m) * f m := by
      intro x; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      hf_one, hint_shift, mul_one, zero_mul, sub_zero]
  have hsq_int : ∫ x in a..b, (x - m) ^ 2 = (b - a) ^ 3 / 12 := by
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ (t - m) ^ 3 / 3) ((x - m) ^ 2) x := by
      intro x _
      have hd : HasDerivAt (fun t : ℝ ↦ (t - m) ^ 3 / 3) ((3 : ℝ) * (x - m) ^ 2 * 1 / 3) x :=
        (((hasDerivAt_id x).sub_const m).pow 3).div_const 3
      convert hd using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuousOn_id.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc hab)]
    dsimp [m]
    ring
  rw [hint_id]
  have hcont_rhs : ContinuousOn (fun x : ℝ ↦ (L : ℝ) * (x - m) ^ 2) (Set.Icc a b) :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)
  calc
    |∫ x in a..b, (x - m) * (f x - f m)|
        ≤ ∫ x in a..b, |(x - m) * (f x - f m)| :=
          intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ x in a..b, (L : ℝ) * (x - m) ^ 2 := by
        refine intervalIntegral.integral_mono_on hab
          (((continuousOn_id.sub continuousOn_const).mul
            (hf_lip.continuousOn.sub continuousOn_const)).abs.intervalIntegrable_of_Icc hab)
          (hcont_rhs.intervalIntegrable_of_Icc hab) (fun x hx ↦ ?_)
        rw [abs_mul, ← Real.dist_eq]
        have hlip_x := hf_lip.dist_le_mul x hx m hm_mem
        rw [Real.dist_eq] at hlip_x
        calc
          |x - m| * |f x - f m| ≤ |x - m| * ((L : ℝ) * |x - m|) :=
            mul_le_mul_of_nonneg_left hlip_x (abs_nonneg _)
          _ = (L : ℝ) * |x - m| ^ 2 := by ring
          _ = (L : ℝ) * (x - m) ^ 2 := by rw [sq_abs]
    _ = (b - a) ^ 3 / 12 * (L : ℝ) := by
        rw [intervalIntegral.integral_const_mul, hsq_int, mul_comm]

/-- Lemma A.2 (`\label{lemma:lower_delta}`, `main.tex:1183`): monotonicity of the interval error
functional $\Delta_X(I) \le \Delta_X(I')$ whenever $I = (u, v] \subseteq (u', v'] = I'$. -/
theorem intervalError_mono {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ)
    {u' u v v' : ℝ} (hu : u' ≤ u) (huv : u < v) (hv : v ≤ v') :
    intervalError μ u v ≤ intervalError μ u' v' := by
  rw [intervalError_def, intervalError_def]
  refine csSup_le ((Set.nonempty_Ioc.mpr huv).image _) ?_
  rintro _ ⟨s, hs, rfl⟩
  dsimp only
  have hsub : Set.Ioc u v ⊆ Set.Ioc u' v' := Set.Ioc_subset_Ioc hu hv
  rw [prob_mul_min_cellMean_sub_setIntegral_min_eq_min hμ (Set.Ioc u v) s]
  calc
    min (∫ x in Set.Ioc u v, max (x - s) 0 ∂μ) (∫ x in Set.Ioc u v, max (s - x) 0 ∂μ)
        ≤ min (∫ x in Set.Ioc u' v', max (x - s) 0 ∂μ)
            (∫ x in Set.Ioc u' v', max (s - x) 0 ∂μ) := by
          refine min_le_min ?_ ?_
          · exact setIntegral_mono_set
              ((hμ.sub (integrable_const s)).sup (integrable_zero _ _ _)).integrableOn
              (ae_of_all _ fun _ ↦ le_max_right _ _) (Eventually.of_forall hsub)
          · exact setIntegral_mono_set
              (((integrable_const s).sub hμ).sup (integrable_zero _ _ _)).integrableOn
              (ae_of_all _ fun _ ↦ le_max_right _ _) (Eventually.of_forall hsub)
    _ = μ.real (Set.Ioc u' v') * min s (cellMean μ (Set.Ioc u' v')) -
          ∫ x in Set.Ioc u' v', min s x ∂μ :=
        (prob_mul_min_cellMean_sub_setIntegral_min_eq_min hμ (Set.Ioc u' v') s).symm
    _ ≤ sSup ((fun t ↦ μ.real (Set.Ioc u' v') * min t (cellMean μ (Set.Ioc u' v')) -
          ∫ x in Set.Ioc u' v', min t x ∂μ) '' Set.Ioc u' v') :=
        le_csSup (bddAbove_intervalError_image hμ u' v') ⟨s, hsub hs, rfl⟩

end ErrorAnalysis

end Papers.arxiv_2309_10666
