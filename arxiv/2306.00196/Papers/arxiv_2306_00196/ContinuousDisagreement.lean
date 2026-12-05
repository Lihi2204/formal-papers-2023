module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yige Hong, Qiaomin Xie, Yudong Chen, Weina
   Wang, "Restless Bandits with Average Reward: Breaking the Uniform Global Attractor
   Assumption", arXiv:2306.00196 (v1), https://arxiv.org/abs/2306.00196v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00196.ContinuousDisagreementPeriods

/-!
# Continuous-Time Disagreement Analysis (`FTVA-CT`)

This module formalizes the rate-independent continuous-time disagreement definitions, Little's Law
identity, synchronization-based period-length bound, and expected state-disagreement bounds for
Algorithm 2 (`FTVA-CT`) from Section 5 and
Appendix F.2–F.4 (`CT-proof-neurips23f.tex`) of `arXiv:2306.00196v1`:

1. **Continuous-time disagreement events & periods (`CT-proof-neurips23f.tex`, Defs. 3–4):**
   `ctBadArmsCount`, `ctExpectedStateDisagree`, `ctExpectedActionDisagree`,
   `IsCTDisagreementPeriod` (faithful to `CT-proof-neurips23f.tex:206-213`, fixing the
   typographical $S_i(t) \ne S_i(t)$ to $S_i(t) \ne \widehat{S}_i(t)$), `ctInstDisagreeRate`,
   `ctAvgDisagreeRate`, and `ctAvgDisagreePeriodLen` (defined genuinely from
   `ctTotalDisagreePeriodWork` via the uniformized exponential-timer disagreement-period
   decomposition in `ContinuousDisagreementPeriods`).
2. **Lemma 9:**
   `ctInstDisagreeRate_le`, `ctAvgDisagreeRate_le_two_mul_maxExitRate_mul_avgDisagreeRate`, and
   `ctAvgDisagreeRate_le_maxExitRate_mul_sqrt` ($\bar{D}_{\mathrm{rate}} \le g_{\max} \sqrt{N}$).
3. **Lemma 8, Lemma 10,
   and Lemma 7:**
   Genuine stationary excursion Little's Law (`ctTotalDisagreePeriodWork_eq_ctExpectedStateDisagree`
   and `ctExpectedStateDisagree_eq_ctAvgDisagreeRate_mul_ctAvgDisagreePeriodLen`), survival-based
   period-length bound (`ctAvgDisagreePeriodLen_le_ctMaxMeanSyncTime`), and the resulting
   rate-independent expected state-disagreement bounds.
-/

@[expose] public section

namespace Papers.arxiv_2306_00196

open MeasureTheory ProbabilityTheory Filter Topology Matrix

section CTDisagreementDefinitions
variable {S : Type*}

/-- Number of arms whose real state disagrees with their virtual state at joint configuration
`(s, sHat)`. -/
def ctBadArmsCount {N : ℕ} [DecidableEq S] (s sHat : Fin N → S) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ s i ≠ sHat i).card

lemma ctBadArmsCount_def {N : ℕ} [DecidableEq S] (s sHat : Fin N → S) :
    ctBadArmsCount s sHat = (Finset.univ.filter fun i : Fin N ↦ s i ≠ sHat i).card := rfl

@[simp, grind =]
lemma ctBadArmsCount_apply {N : ℕ} [DecidableEq S] (s sHat : Fin N → S) :
    ctBadArmsCount s sHat = (Finset.univ.filter fun i : Fin N ↦ s i ≠ sHat i).card := rfl

/-- Stationary expected number of state-disagreeing arms
$\mathbb{E}[\sum_{i=1}^N \mathbf{1}_{\{\widehat{S}_i(\infty) \ne S_i(\infty)\}}]$ under joint state
distribution `μ`. -/
def ctExpectedStateDisagree {N : ℕ} [Fintype S] [DecidableEq S]
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : ℝ :=
  ∑ ssHat : (Fin N → S) × (Fin N → S),
    μ ssHat * ∑ i : Fin N, if ssHat.1 i ≠ ssHat.2 i then (1 : ℝ) else 0

lemma ctExpectedStateDisagree_def {N : ℕ} [Fintype S] [DecidableEq S]
    (μ : (Fin N → S) × (Fin N → S) → ℝ) :
    ctExpectedStateDisagree μ =
      ∑ ssHat : (Fin N → S) × (Fin N → S),
        μ ssHat * ∑ i : Fin N, if ssHat.1 i ≠ ssHat.2 i then (1 : ℝ) else 0 := rfl

/-- `ctExpectedStateDisagree μ` equals the expectation of `(ctBadArmsCount ssHat.1 ssHat.2 : ℝ)`
under `μ`. -/
theorem ctExpectedStateDisagree_eq_sum_card {N : ℕ} [Fintype S] [DecidableEq S]
    (μ : (Fin N → S) × (Fin N → S) → ℝ) :
    ctExpectedStateDisagree μ =
      ∑ ssHat : (Fin N → S) × (Fin N → S), μ ssHat * (ctBadArmsCount ssHat.1 ssHat.2 : ℝ) := by
  rw [ctExpectedStateDisagree_def]
  refine Finset.sum_congr rfl fun ssHat _ ↦ ?_
  rw [ctBadArmsCount_apply, Finset.card_filter, Nat.cast_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- `ctExpectedStateDisagree μ` is nonnegative whenever `μ` is a probability distribution. -/
theorem ctExpectedStateDisagree_nonneg {N : ℕ} [Fintype S] [DecidableEq S]
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsProbDist μ) : 0 ≤ ctExpectedStateDisagree μ := by
  rw [ctExpectedStateDisagree_def]
  exact Finset.sum_nonneg fun ssHat _ ↦ mul_nonneg (hμ.nonneg ssHat)
    (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num)

/-- Stationary expected number of action-disagreeing arms
$\mathbb{E}[\sum_{i=1}^N \mathbf{1}_{\{\widehat{A}_i(\infty) \ne A_i(\infty)\}}]$ under `FTVA-CT`
with selector `sel` and joint state distribution `μ`. -/
def ctExpectedActionDisagree {N : ℕ} [Fintype S] (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : ℝ :=
  ∑ ssHat : (Fin N → S) × (Fin N → S),
    μ ssHat *
      ∑ aHat : Fin N → Fin 2,
        virtualActionDist π ssHat.2 aHat *
          (((Finset.univ.filter fun i : Fin N ↦
            sel ssHat.1 ssHat.2 aHat i ≠ aHat i).card : ℕ) : ℝ)

lemma ctExpectedActionDisagree_def {N : ℕ} [Fintype S] (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) :
    ctExpectedActionDisagree π sel μ =
      ∑ ssHat : (Fin N → S) × (Fin N → S),
        μ ssHat *
          ∑ aHat : Fin N → Fin 2,
            virtualActionDist π ssHat.2 aHat *
              (((Finset.univ.filter fun i : Fin N ↦
                sel ssHat.1 ssHat.2 aHat i ≠ aHat i).card : ℕ) : ℝ) := rfl

/-- **Lemma 7(2) (`\label{lem:sa-indicator-bounds-cont}`, `\eqref{eq:a-disagree-bound-cont}`):**
under any `FTVA-CT` budget-matching selector `sel` and any stationary distribution `μ` with virtual
state marginal `prodStateDist N ν`, the expected number of action-disagreeing arms equals
$\mathbb{E}[|\sum_{i=1}^N \widehat{A}_i(\infty) - \alpha N|] = \mathrm{avgDisagreeRate}$. -/
theorem ctExpectedActionDisagree_eq_avgDisagreeRate {N B : ℕ} [Fintype S]
    (π : Matrix S (Fin 2) ℝ) (ν : S → ℝ)
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hvirt : ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ (s, sHat)) = prodStateDist N ν sHat) :
    ctExpectedActionDisagree π sel μ = avgDisagreeRate (N := N) ν π B := by
  rw [ctExpectedActionDisagree_def, Fintype.sum_prod_type]
  have hinner (s sHat : Fin N → S) :
      ∑ aHat : Fin N → Fin 2,
          virtualActionDist π sHat aHat *
            (((Finset.univ.filter fun i : Fin N ↦ sel s sHat aHat i ≠ aHat i).card : ℕ) : ℝ) =
        instDisagreeRate π B sHat :=
    sum_card_disagree_eq_instDisagreeRate π B sHat (sel s sHat) (hsel s sHat)
  simp_rw [hinner]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hvirt]
  rfl

/-- Every bad state-action arm `(S_i, A_i) ≠ (Ŝ_i, Â_i)` either disagrees in state `S_i ≠ Ŝ_i`
or disagrees in action `A_i ≠ Â_i`. -/
theorem expectedBadArms_le_ctExpectedStateDisagree_add_ctExpectedActionDisagree {N : ℕ}
    [Fintype S] [DecidableEq S] {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsProbDist μ) :
    expectedBadArms π sel μ ≤
      ctExpectedStateDisagree μ + ctExpectedActionDisagree π sel μ := by
  rw [expectedBadArms_def, ctExpectedStateDisagree_def, ctExpectedActionDisagree_def]
  have hrewrite :
      ∑ ssHat : (Fin N → S) × (Fin N → S),
          μ ssHat * ∑ i : Fin N, (if ssHat.1 i ≠ ssHat.2 i then (1 : ℝ) else 0) =
        ∑ ssHat : (Fin N → S) × (Fin N → S),
          μ ssHat *
            ∑ aHat : Fin N → Fin 2,
              virtualActionDist π ssHat.2 aHat *
                ∑ i : Fin N, (if ssHat.1 i ≠ ssHat.2 i then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun ssHat _ ↦ ?_
    rw [← Finset.sum_mul, (isProbDist_virtualActionDist hπ ssHat.2).sum_eq_one, one_mul]
  rw [hrewrite, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ssHat _ ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun aHat _ ↦ ?_) (hμ.nonneg ssHat)
  rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← mul_add,
    ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    ((isProbDist_virtualActionDist hπ ssHat.2).nonneg aHat)
  by_cases hs : ssHat.1 i = ssHat.2 i <;> by_cases ha : sel ssHat.1 ssHat.2 aHat i = aHat i <;>
    simp [hs, ha]

/-- Expected bad arms bounded by `ctExpectedStateDisagree μ + avgDisagreeRate ν π B`. -/
theorem expectedBadArms_le_ctExpectedStateDisagree_add_avgDisagreeRate {N B : ℕ} [Fintype S]
    [DecidableEq S] {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) {ν : S → ℝ}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsProbDist μ)
    (hvirt : ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ (s, sHat)) = prodStateDist N ν sHat) :
    expectedBadArms π sel μ ≤ ctExpectedStateDisagree μ + avgDisagreeRate (N := N) ν π B := by
  have h1 := expectedBadArms_le_ctExpectedStateDisagree_add_ctExpectedActionDisagree hπ sel hμ
  rwa [ctExpectedActionDisagree_eq_avgDisagreeRate π ν hsel hvirt] at h1

/-- **Definition 4 (`CT-proof-neurips23f.tex:206-213`, continuous-time disagreement period):**
given a sample path `(sPath t, sHatPath t)` and a disagreement event indicator predicate
`disEvent t` on `[0, ∞)`, `[tBegin, tEnd)` is a disagreement period if `tBegin < tEnd`, a
disagreement event occurs at `tBegin`, no disagreement event occurs on `(tBegin, tEnd)` while
`sPath t ≠ sHatPath t` throughout `(tBegin, tEnd)`, and either a disagreement event occurs at
`tEnd` or `sPath tEnd = sHatPath tEnd`. (Fixes the paper's typographical $S_i(t) \ne S_i(t)$.) -/
def IsCTDisagreementPeriod (sPath sHatPath : ℝ → S) (disEvent : ℝ → Prop)
    (tBegin tEnd : ℝ) : Prop :=
  tBegin < tEnd ∧
    disEvent tBegin ∧
    (∀ t : ℝ, tBegin < t → t < tEnd → ¬ disEvent t ∧ sPath t ≠ sHatPath t) ∧
    (disEvent tEnd ∨ sPath tEnd = sHatPath tEnd)

lemma isCTDisagreementPeriod_def (sPath sHatPath : ℝ → S) (disEvent : ℝ → Prop)
    (tBegin tEnd : ℝ) :
    IsCTDisagreementPeriod sPath sHatPath disEvent tBegin tEnd =
      (tBegin < tEnd ∧
        disEvent tBegin ∧
        (∀ t : ℝ, tBegin < t → t < tEnd → ¬ disEvent t ∧ sPath t ≠ sHatPath t) ∧
        (disEvent tEnd ∨ sPath tEnd = sHatPath tEnd)) := rfl

/-- Instantaneous rate of disagreement events
$d(\mathbf{s}, \widehat{\mathbf{s}}) = \mathbb{E}[\sum_{i : A_i \ne \widehat{A}_i}
(G(s_i, A_i) + G(s_i, \widehat{A}_i)) \mid \mathbf{S}=\mathbf{s},
\widehat{\mathbf{S}}=\widehat{\mathbf{s}}]$
(`CT-proof-neurips23f.tex:215, 236-240`). -/
def ctInstDisagreeRate {N : ℕ} [Fintype S] [DecidableEq S]
    (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (s sHat : Fin N → S) : ℝ :=
  ∑ aHat : Fin N → Fin 2,
    virtualActionDist π sHat aHat *
      ∑ i : Fin N,
        if sel s sHat aHat i ≠ aHat i then
          ctExitRate G (s i) (sel s sHat aHat i) + ctExitRate G (s i) (aHat i)
        else 0

lemma ctInstDisagreeRate_def {N : ℕ} [Fintype S] [DecidableEq S]
    (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (s sHat : Fin N → S) :
    ctInstDisagreeRate G π sel s sHat =
      ∑ aHat : Fin N → Fin 2,
        virtualActionDist π sHat aHat *
          ∑ i : Fin N,
            if sel s sHat aHat i ≠ aHat i then
              ctExitRate G (s i) (sel s sHat aHat i) + ctExitRate G (s i) (aHat i)
            else 0 := rfl

/-- Long-run average disagreement event rate
$\bar{D}_{\mathrm{rate}} = \mathbb{E}[d(\mathbf{S}(\infty), \widehat{\mathbf{S}}(\infty))]$
(`CT-proof-neurips23f.tex:223`). -/
def ctAvgDisagreeRate {N : ℕ} [Fintype S] [DecidableEq S]
    (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : ℝ :=
  ∑ ssHat : (Fin N → S) × (Fin N → S),
    μ ssHat * ctInstDisagreeRate G π sel ssHat.1 ssHat.2

lemma ctAvgDisagreeRate_def {N : ℕ} [Fintype S] [DecidableEq S]
    (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) :
    ctAvgDisagreeRate G π sel μ =
      ∑ ssHat : (Fin N → S) × (Fin N → S),
        μ ssHat * ctInstDisagreeRate G π sel ssHat.1 ssHat.2 := rfl

/-- `ctAvgDisagreeRate G π sel μ` is nonnegative whenever `G` is a valid rate kernel, `π` is
row-stochastic, and `μ` is a probability distribution. -/
theorem ctAvgDisagreeRate_nonneg {N : ℕ} [Fintype S] [DecidableEq S]
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsProbDist μ) :
    0 ≤ ctAvgDisagreeRate G π sel μ := by
  rw [ctAvgDisagreeRate_def]
  refine Finset.sum_nonneg fun ssHat _ ↦ mul_nonneg (hμ.nonneg ssHat)
    (Finset.sum_nonneg fun aHat _ ↦ mul_nonneg ((isProbDist_virtualActionDist hπ ssHat.2).nonneg _)
      (Finset.sum_nonneg fun i _ ↦ ?_))
  split_ifs
  · exact add_nonneg (hG.ctExitRate_nonneg _ _) (hG.ctExitRate_nonneg _ _)
  · exact le_rfl

/-- **Lemma 9 (`\label{lem:disagree-rate-bd-cont}`, instantaneous disagreement rate bound):**
$d(\mathbf{s}, \widehat{\mathbf{s}}) \le 2 g_{\max} \mathbb{E}[|\sum_{i=1}^N \widehat{A}_i - B|
\mid \widehat{\mathbf{S}} = \widehat{\mathbf{s}}]$. -/
theorem ctInstDisagreeRate_le {N B : ℕ} [Fintype S] [DecidableEq S]
    (G : S → Fin 2 → S → ℝ) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) (s sHat : Fin N → S)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (hsel : ∀ aHat : Fin N → Fin 2, IsFTVAActionSelection B aHat (sel s sHat aHat)) :
    ctInstDisagreeRate G π sel s sHat ≤
      2 * maxExitRate G * instDisagreeRate π B sHat := by
  have h2 :
      2 * maxExitRate G * instDisagreeRate π B sHat =
        ∑ aHat : Fin N → Fin 2,
          virtualActionDist π sHat aHat *
            ∑ i : Fin N, if sel s sHat aHat i ≠ aHat i then 2 * maxExitRate G else 0 := by
    rw [← sum_card_disagree_eq_instDisagreeRate π B sHat (sel s sHat) hsel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun aHat _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum, ← mul_assoc,
      mul_comm (2 * maxExitRate G) (virtualActionDist π sHat aHat), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [ctInstDisagreeRate_def, h2]
  refine Finset.sum_le_sum fun aHat _ ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      ((isProbDist_virtualActionDist hπ sHat).nonneg aHat)
  split_ifs
  · linarith [ctExitRate_le_maxExitRate G (s i) (sel s sHat aHat i),
      ctExitRate_le_maxExitRate G (s i) (aHat i)]
  · exact le_rfl

/-- **Lemma 9 (`\label{lem:disagree-rate-bd-cont}`, stationary disagreement rate bound):**
$\bar{D}_{\mathrm{rate}} \le 2 g_{\max} \mathbb{E}[|\sum_{i=1}^N \widehat{A}_i(\infty) - \alpha
N|]$.
-/
theorem ctAvgDisagreeRate_le_two_mul_maxExitRate_mul_avgDisagreeRate {N B : ℕ}
    [Fintype S] [DecidableEq S]
    (G : S → Fin 2 → S → ℝ) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (ν : S → ℝ) {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsProbDist μ)
    (hvirt : ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ (s, sHat)) = prodStateDist N ν sHat) :
    ctAvgDisagreeRate G π sel μ ≤ 2 * maxExitRate G * avgDisagreeRate (N := N) ν π B := by
  have h2 :
      2 * maxExitRate G * avgDisagreeRate (N := N) ν π B =
        ∑ ssHat : (Fin N → S) × (Fin N → S),
          μ ssHat * (2 * maxExitRate G * instDisagreeRate π B ssHat.2) := by
    rw [Fintype.sum_prod_type]
    have hswap :
        ∑ s : Fin N → S, ∑ sHat : Fin N → S,
            μ (s, sHat) * (2 * maxExitRate G * instDisagreeRate π B sHat) =
          ∑ sHat : Fin N → S,
            (∑ s : Fin N → S, μ (s, sHat)) * (2 * maxExitRate G * instDisagreeRate π B sHat) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun sHat _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hswap]
    simp_rw [hvirt, avgDisagreeRate_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun sHat _ ↦ ?_
    rw [prodStateDist_apply]
    ring
  rw [ctAvgDisagreeRate_def, h2]
  exact Finset.sum_le_sum fun ssHat _ ↦ mul_le_mul_of_nonneg_left
    (ctInstDisagreeRate_le G hπ ssHat.1 ssHat.2 sel (hsel ssHat.1 ssHat.2)) (hμ.nonneg ssHat)

/-- **Lemma 9:**
under any stationary `FTVA-CT` distribution `μ`, $\bar{D}_{\mathrm{rate}} \le g_{\max} \sqrt{N}$. -/
theorem ctAvgDisagreeRate_le_maxExitRate_mul_sqrt {N B : ℕ} [Fintype S] [DecidableEq S]
    {G : S → Fin 2 → S → ℝ} (_hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) {ν : S → ℝ} (hν : IsProbDist ν) {α : ℝ}
    (hB : (B : ℝ) = α * (N : ℝ)) (hbud : ∑ s : S, ν s * π s 1 = α)
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVACTStationaryDist G π ν sel μ) :
    ctAvgDisagreeRate G π sel μ ≤ maxExitRate G * Real.sqrt (N : ℝ) := by
  have h1 := ctAvgDisagreeRate_le_two_mul_maxExitRate_mul_avgDisagreeRate G hπ ν hsel
    hμ.isProbDist hμ.sum_real_eq_prodStateDist
  have h2 : avgDisagreeRate (N := N) ν π B ≤ Real.sqrt (N : ℝ) / 2 :=
    avgDisagreeRate_le_half_sqrt hν hπ hbud hB
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two (maxExitRate_nonneg G))
  linarith

/-- Genuine total continuous-time disagreement-period work summed over all arms `i : Fin N`:
for each disagreement arrival `x → y` (occurring at rate `Γ * μ x * ctDisMatrix i x y`), the
mean real-time duration of the resulting disagreement period is
`(1 / Γ) * ∑' k, ctArmDisagreeSurv G π sel i k y`, so the uniformization rate `Γ` cancels
identically. -/
noncomputable def ctTotalDisagreePeriodWork {N : ℕ} [Fintype S] [DecidableEq S]
    (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : ℝ :=
  ∑ i : Fin N, ∑' k : ℕ,
    ∑ x : (Fin N → S) × (Fin N → S), ∑ y : (Fin N → S) × (Fin N → S),
      μ x * ctDisMatrix G π (ctTimerRate G) sel i x y * ctArmDisagreeSurv G π sel i k y

lemma ctTotalDisagreePeriodWork_def {N : ℕ} [Fintype S] [DecidableEq S]
    (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) :
    ctTotalDisagreePeriodWork G π sel μ =
      ∑ i : Fin N, ∑' k : ℕ,
        ∑ x : (Fin N → S) × (Fin N → S), ∑ y : (Fin N → S) × (Fin N → S),
          μ x * ctDisMatrix G π (ctTimerRate G) sel i x y * ctArmDisagreeSurv G π sel i k y := rfl

/-- `ctTotalDisagreePeriodWork G π sel μ` is nonnegative for any probability distribution `μ`. -/
theorem ctTotalDisagreePeriodWork_nonneg {N : ℕ} [Fintype S] [DecidableEq S]
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsProbDist μ) :
    0 ≤ ctTotalDisagreePeriodWork G π sel μ := by
  rw [ctTotalDisagreePeriodWork_def]
  exact Finset.sum_nonneg fun i _ ↦ tsum_nonneg fun k ↦
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (mul_nonneg (hμ.nonneg x)
        (ctDisMatrix_nonneg hG hπ (ctTimerRate_pos G) sel i x y))
        (ctArmDisagreeSurv_nonneg hG hπ sel i k y)

/-- Genuine average length $\bar{L}$ of a continuous-time disagreement period defined via the
uniformized exponential-timer total disagreement-period work `ctTotalDisagreePeriodWork` divided
by the disagreement event rate `ctAvgDisagreeRate` (when nonzero, and `0` when
`ctAvgDisagreeRate = 0`; Definitions 3–4 and Lemma 8 `\label{lem:littles-law-cont}`). -/
noncomputable def ctAvgDisagreePeriodLen {N : ℕ} [Fintype S] [DecidableEq S]
    (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : ℝ :=
  if ctAvgDisagreeRate G π sel μ = 0 then 0
  else ctTotalDisagreePeriodWork G π sel μ / ctAvgDisagreeRate G π sel μ

lemma ctAvgDisagreePeriodLen_def {N : ℕ} [Fintype S] [DecidableEq S]
    (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) :
    ctAvgDisagreePeriodLen G π sel μ =
      if ctAvgDisagreeRate G π sel μ = 0 then 0
      else ctTotalDisagreePeriodWork G π sel μ / ctAvgDisagreeRate G π sel μ := rfl
end CTDisagreementDefinitions

section CTGeneratorDriftAndTheorem2
variable {S : Type*}

/-- Single-arm reward difference is bounded by `2 * maxAbsReward r`. -/
lemma ctReward_sub_le_two_mul_maxAbsReward [Fintype S] (r : S → Fin 2 → ℝ)
    (sHat : S) (aHat : Fin 2) (s : S) (a : Fin 2) :
    r sHat aHat - r s a ≤ 2 * maxAbsReward r := by
  have h1 : r sHat aHat ≤ |r sHat aHat| := le_abs_self _
  have h2 : |r sHat aHat| ≤ maxAbsReward r := abs_reward_le_maxAbsReward r sHat aHat
  have h3 : -r s a ≤ |r s a| := neg_le_abs _
  have h4 : |r s a| ≤ maxAbsReward r := abs_reward_le_maxAbsReward r s a
  linarith

/-- Active-arm budget `B = α * N` is at most the total number of arms `N`. -/
lemma budget_le_arms_ct {N B : ℕ} [Fintype S] {ν : S → ℝ} (hν : IsProbDist ν)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) {α : ℝ}
    (hα : ∑ s : S, ν s * π s 1 = α) (hB : (B : ℝ) = α * (N : ℝ)) : B ≤ N := by
  have hα_le : α ≤ 1 := by
    rw [← hα, ← hν.sum_eq_one]
    refine Finset.sum_le_sum fun s _ ↦ mul_le_of_le_one_right (hν.nonneg s) ?_
    have hrow := hπ.row_sum s; rw [Fin.sum_univ_two] at hrow; linarith [hπ.nonneg s 0]
  exact Nat.cast_le.mp (hB ▸ mul_le_of_le_one_left (Nat.cast_nonneg N) hα_le)

variable [Fintype S] [DecidableEq S]

/-- Generator-level action-disagreement perturbation bound for `ctCoupledArmGenerator`: for any
nonnegative function `f : S × S → ℝ` bounded above by `M` that vanishes on the diagonal
`f (u, u) = 0`, changing the real action from `aHat` to `a` increases the generator drift of `f`
by at most $\mathbf{1}_{\{a \ne \widehat{a}\}} (G(s, a) + G(s, \widehat{a})) M$. -/
theorem sum_ctCoupledArmGenerator_sub_match_le {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    {f : S × S → ℝ} {M : ℝ} (hf_nn : ∀ p, 0 ≤ f p) (hf_le : ∀ p, f p ≤ M)
    (hf_diag : ∀ u, f (u, u) = 0) (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) :
    (∑ u : S, ∑ v : S, ctCoupledArmGenerator G s a sHat aHat u v * f (u, v)) -
        (∑ u : S, ∑ v : S, ctCoupledArmGenerator G s aHat sHat aHat u v * f (u, v)) ≤
      if a ≠ aHat then (ctExitRate G s a + ctExitRate G s aHat) * M else 0 := by
  by_cases ha : a = aHat
  · subst ha; simp
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h ha).elim)]
    by_cases hs : sHat = s
    · subst hs
      have hsecond :
          ∑ u : S, ∑ v : S, ctCoupledArmGenerator G sHat aHat sHat aHat u v * f (u, v) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
        rw [ctCoupledArmGenerator_apply]
        by_cases huv : u = v
        · subst huv; simp [hf_diag u]
        · simp [huv]
      rw [hsecond, sub_zero]
      have hterm (u v : S) :
          ctCoupledArmGenerator G sHat a sHat aHat u v * f (u, v) ≤
            ((if u ≠ sHat ∧ v = sHat then G sHat a u else 0) +
              (if u = sHat ∧ v ≠ sHat then G sHat aHat v else 0)) * M := by
        by_cases hus : u = sHat
        · subst hus
          by_cases hvs : v = u
          · subst hvs; simp [hf_diag]
          · simp only [ctCoupledArmGenerator_apply, ne_eq, not_true_eq_false, ite_false,
              true_and, hvs, not_false_eq_true, ha, and_self, ite_true, zero_add]
            exact mul_le_mul_of_nonneg_left (hf_le (u, v)) (hG.nonneg_of_ne u aHat hvs)
        · by_cases hvs : v = sHat
          · subst hvs
            simp only [ctCoupledArmGenerator_apply, hus, ne_eq, not_false_eq_true, and_self,
              true_and, ha, ite_true, false_and, ite_false, add_zero]
            exact mul_le_mul_of_nonneg_left (hf_le (u, v)) (hG.nonneg_of_ne v a hus)
          · simp [ctCoupledArmGenerator_apply, hus, hvs, ha]
      refine (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hterm u v).trans_eq ?_
      simp_rw [← Finset.sum_mul, Finset.sum_add_distrib]
      have hsum1 :
          ∑ u : S, ∑ v : S, (if u ≠ sHat ∧ v = sHat then G sHat a u else 0) =
            ctExitRate G sHat a := by
        have hv (u : S) :
            ∑ v : S, (if u ≠ sHat ∧ v = sHat then G sHat a u else 0) =
              if u ≠ sHat then G sHat a u else 0 := by
          rw [Finset.sum_eq_single sHat]
          · simp
          · intro v _ hvs; simp [hvs]
          · intro h; exact (h (Finset.mem_univ sHat)).elim
        simp_rw [hv, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ sHat),
          ctExitRate_def, ne_eq, not_true_eq_false, ite_false, zero_add]
        exact Finset.sum_congr rfl fun u hu ↦
          ite_eq_left_iff.mpr fun h ↦ (h (Finset.ne_of_mem_erase hu)).elim
      have hsum2 :
          ∑ u : S, ∑ v : S, (if u = sHat ∧ v ≠ sHat then G sHat aHat v else 0) =
            ctExitRate G sHat aHat := by
        rw [Finset.sum_comm]
        have hu (v : S) :
            ∑ u : S, (if u = sHat ∧ v ≠ sHat then G sHat aHat v else 0) =
              if v ≠ sHat then G sHat aHat v else 0 := by
          rw [Finset.sum_eq_single sHat]
          · simp
          · intro u _ hus; simp [hus]
          · intro h; exact (h (Finset.mem_univ sHat)).elim
        simp_rw [hu, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ sHat),
          ctExitRate_def, ne_eq, not_true_eq_false, ite_false, zero_add]
        exact Finset.sum_congr rfl fun v hv ↦
          ite_eq_left_iff.mpr fun h ↦ (h (Finset.ne_of_mem_erase hv)).elim
      rw [hsum1, hsum2]
    · have hs' : s ≠ sHat := Ne.symm hs
      simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
      have hv_collapse (u : S) :
          ∑ v : S,
              (ctCoupledArmGenerator G s a sHat aHat u v -
                ctCoupledArmGenerator G s aHat sHat aHat u v) * f (u, v) =
            (ctCoupledArmGenerator G s a sHat aHat u sHat -
              ctCoupledArmGenerator G s aHat sHat aHat u sHat) * f (u, sHat) := by
        rw [Finset.sum_eq_single sHat]
        · intro v _ hv; simp [ctCoupledArmGenerator_apply, hs', hv]
        · intro h; exact (h (Finset.mem_univ sHat)).elim
      simp_rw [hv_collapse]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
      have hhead :
          (ctCoupledArmGenerator G s a sHat aHat s sHat -
              ctCoupledArmGenerator G s aHat sHat aHat s sHat) * f (s, sHat) ≤
            ctExitRate G s aHat * M := by
        have hval :
            ctCoupledArmGenerator G s a sHat aHat s sHat -
              ctCoupledArmGenerator G s aHat sHat aHat s sHat =
              ctExitRate G s aHat - ctExitRate G s a := by
          simp only [ctCoupledArmGenerator_apply, hs', false_and, ite_false, and_self, ite_true]
          ring
        rw [hval]
        have hle1 : ctExitRate G s aHat - ctExitRate G s a ≤ ctExitRate G s aHat := by
          linarith [hG.ctExitRate_nonneg s a]
        exact (mul_le_mul_of_nonneg_right hle1 (hf_nn (s, sHat))).trans
          (mul_le_mul_of_nonneg_left (hf_le (s, sHat)) (hG.ctExitRate_nonneg s aHat))
      have htail :
          ∑ u ∈ Finset.univ.erase s,
              (ctCoupledArmGenerator G s a sHat aHat u sHat -
                ctCoupledArmGenerator G s aHat sHat aHat u sHat) * f (u, sHat) ≤
            ctExitRate G s a * M := by
        calc ∑ u ∈ Finset.univ.erase s,
              (ctCoupledArmGenerator G s a sHat aHat u sHat -
                ctCoupledArmGenerator G s aHat sHat aHat u sHat) * f (u, sHat)
            ≤ ∑ u ∈ Finset.univ.erase s, G s a u * M := by
              refine Finset.sum_le_sum fun u hu ↦ ?_
              have hus : u ≠ s := Finset.ne_of_mem_erase hu
              have hval :
                  ctCoupledArmGenerator G s a sHat aHat u sHat -
                    ctCoupledArmGenerator G s aHat sHat aHat u sHat =
                    G s a u - G s aHat u := by
                simp only [ctCoupledArmGenerator_apply, hs', false_and, ite_false, hus, and_true,
                  ne_eq, not_false_eq_true, ite_true]
              rw [hval]
              have hle1 : G s a u - G s aHat u ≤ G s a u := by
                linarith [hG.nonneg_of_ne s aHat hus]
              exact (mul_le_mul_of_nonneg_right hle1 (hf_nn (u, sHat))).trans
                (mul_le_mul_of_nonneg_left (hf_le (u, sHat)) (hG.nonneg_of_ne s a hus))
          _ = ctExitRate G s a * M := by rw [← Finset.sum_mul, ← ctExitRate_def]
      exact (add_le_add hhead htail).trans_eq (by ring)

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Unified rate-independent generator Poisson equation for `ctRealMeanSyncTime` across all
`p : S × S`: $\mathbf{1}_{\{s \ne \widehat{s}\}} + \sum_q Q_{\mathrm{LF}}(p, q) h(q) = 0$. -/
theorem add_sum_ctLeaderFollowerGenerator_ctRealMeanSyncTime_eq_zero {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {hG : IsCTMDPRateKernel G} {hπ : IsStochasticMatrix π}
    (hSync : HasCTFiniteSyncTime hG hπ) (p : S × S) :
    (if p.1 ≠ p.2 then (1 : ℝ) else 0) +
        ∑ q : S × S,
          ctLeaderFollowerGenerator G π p q * ctRealMeanSyncTime hG hπ q = 0 := by
  by_cases hp : p ∈ ctSyncSet S
  · have hpeq : p.1 = p.2 := hp
    simp only [ne_eq, hpeq, not_true_eq_false, ite_false, zero_add]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hq : q ∈ ctSyncSet S
    · rw [ctRealMeanSyncTime_eq_zero_of_mem hG hπ hq, mul_zero]
    · have hzero : ctLeaderFollowerGenerator G π p q = 0 := by
        rw [ctLeaderFollowerGenerator_apply]
        have h1 : p.1 = p.2 := hp
        have h2 : q.1 ≠ q.2 := fun hqq ↦ hq (mem_ctSyncSet_iff q |>.mpr hqq)
        simp [h1, h2]
      rw [hzero, zero_mul]
  · have hpne : p.1 ≠ p.2 := hp
    simp only [ne_eq, hpne, not_false_eq_true, ite_true]
    exact add_sum_ctLeaderFollowerGenerator_ctRealMeanSyncTime hSync hp

private noncomputable def ctArmDisagreeEntry {N : ℕ} (G : S → Fin 2 → S → ℝ)
    (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (i : Fin N) (k : ℕ) : ℝ :=
  ∑ x : (Fin N → S) × (Fin N → S), ∑ y : (Fin N → S) × (Fin N → S),
    μ x * ctDisMatrix G π (ctTimerRate G) sel i x y * ctArmDisagreeSurv G π sel i k y

private noncomputable def ctArmDisagreeCont {N : ℕ} (G : S → Fin 2 → S → ℝ)
    (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (i : Fin N) (k : ℕ) : ℝ :=
  ∑ x : (Fin N → S) × (Fin N → S), ∑ y : (Fin N → S) × (Fin N → S),
    μ x * ctContMatrix G π (ctTimerRate G) sel i x y * ctArmDisagreeSurv G π sel i k y

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma ctArmDisagreeEntry_add_cont_eq {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) {ν : S → ℝ}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVACTStationaryDist G π ν sel μ)
    (i : Fin N) (k : ℕ) :
    ctArmDisagreeEntry G π sel μ i k + ctArmDisagreeCont G π sel μ i k =
      ∑ y : (Fin N → S) × (Fin N → S), μ y * ctArmDisagreeSurv G π sel i k y := by
  have hstat := hμ.isStationaryMeasure_ftvaCTJointMatrix (Fin.pos i) hG hπ (ctTimerRate_ne_zero G)
  dsimp only [ctArmDisagreeEntry, ctArmDisagreeCont]
  rw [← Finset.sum_add_distrib]
  have hinner (x : (Fin N → S) × (Fin N → S)) :
      (∑ y : (Fin N → S) × (Fin N → S),
          μ x * ctDisMatrix G π (ctTimerRate G) sel i x y * ctArmDisagreeSurv G π sel i k y) +
        (∑ y : (Fin N → S) × (Fin N → S),
          μ x * ctContMatrix G π (ctTimerRate G) sel i x y * ctArmDisagreeSurv G π sel i k y) =
        ∑ y : (Fin N → S) × (Fin N → S),
          μ x * ftvaCTJointMatrix G π (ctTimerRate G) sel x y *
            ctArmDisagreeSurv G π sel i k y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hsplit := ctContMatrix_add_ctDisMatrix_eq G π (ctTimerRate G) sel i x y
    calc μ x * ctDisMatrix G π (ctTimerRate G) sel i x y * ctArmDisagreeSurv G π sel i k y +
          μ x * ctContMatrix G π (ctTimerRate G) sel i x y * ctArmDisagreeSurv G π sel i k y
        = μ x * (ctContMatrix G π (ctTimerRate G) sel i x y +
            ctDisMatrix G π (ctTimerRate G) sel i x y) * ctArmDisagreeSurv G π sel i k y := by
          ring
      _ = μ x * ftvaCTJointMatrix G π (ctTimerRate G) sel x y *
            ctArmDisagreeSurv G π sel i k y := by rw [hsplit]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_mul]
  have hy : ∑ x, μ x * ftvaCTJointMatrix G π (ctTimerRate G) sel x y = μ y := by
    simpa only [Matrix.vecMul, dotProduct] using congrFun hstat y
  rw [hy]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma ctArmDisagreeCont_eq_sum_succ {N : ℕ} (G : S → Fin 2 → S → ℝ)
    (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (i : Fin N) (k : ℕ) :
    ctArmDisagreeCont G π sel μ i k =
      ∑ x : (Fin N → S) × (Fin N → S), μ x * ctArmDisagreeSurv G π sel i (k + 1) x := by
  dsimp only [ctArmDisagreeCont]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, ctArmDisagreeSurv_succ_eq_sum]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma sum_ctBadArm_eq_sum_range_entry_add_cont {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) {ν : S → ℝ}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVACTStationaryDist G π ν sel μ)
    (i : Fin N) (K : ℕ) :
    (∑ y : (Fin N → S) × (Fin N → S), μ y * (if y.1 i ≠ y.2 i then (1 : ℝ) else 0)) =
      (∑ k ∈ Finset.range (K + 1), ctArmDisagreeEntry G π sel μ i k) +
        ctArmDisagreeCont G π sel μ i K := by
  induction K with
  | zero =>
    rw [Finset.sum_range_one, ctArmDisagreeEntry_add_cont_eq hG hπ hμ i 0]
    simp [ctArmDisagreeSurv_zero]
  | succ K ih =>
    have hstep : ctArmDisagreeCont G π sel μ i K =
        ctArmDisagreeEntry G π sel μ i (K + 1) + ctArmDisagreeCont G π sel μ i (K + 1) := by
      rw [ctArmDisagreeCont_eq_sum_succ, ctArmDisagreeEntry_add_cont_eq hG hπ hμ i (K + 1)]
    rw [ih, hstep, Finset.sum_range_succ (n := K + 1), add_assoc]

/-- **Stationary excursion identity (Lemma 8 core):**
under `HasCTFiniteSyncTime hG hπ` and any stationary `FTVA-CT` distribution `μ`,
`ctTotalDisagreePeriodWork G π sel μ = ctExpectedStateDisagree μ`. -/
theorem ctTotalDisagreePeriodWork_eq_ctExpectedStateDisagree {N : ℕ}
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) (hSync : HasCTFiniteSyncTime hG hπ) {ν : S → ℝ}
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVACTStationaryDist G π ν sel μ) :
    ctTotalDisagreePeriodWork G π sel μ = ctExpectedStateDisagree μ := by
  have harm (i : Fin N) :
      (∑' k : ℕ, ctArmDisagreeEntry G π sel μ i k) =
        ∑ y : (Fin N → S) × (Fin N → S), μ y * (if y.1 i ≠ y.2 i then (1 : ℝ) else 0) := by
    have hN_pos : 0 < N := Fin.pos i
    have hΓ_pos : 0 < 2 * (N : ℝ) * ctTimerRate G := by
      have hγ := ctTimerRate_pos G; positivity
    have hΓ_le : 2 * maxExitRate G ≤ 2 * (N : ℝ) * ctTimerRate G :=
      two_mul_maxExitRate_le_two_mul_nat_mul_ctTimerRate hN_pos G
    have hcont_zero : Tendsto (ctArmDisagreeCont G π sel μ i) atTop (𝓝 0) := by
      have hub_zero :
          Tendsto (fun K : ℕ ↦ ∑ x : (Fin N → S) × (Fin N → S),
              μ x * ctLFSyncSurv G π (2 * (N : ℝ) * ctTimerRate G) (K + 1) (x.1 i, x.2 i))
            atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun x _ ↦
          (((hasSum_ctLFSyncSurv hSync hΓ_pos hΓ_le (x.1 i, x.2 i)).summable.tendsto_atTop_zero.comp
            (tendsto_add_atTop_nat 1)).const_mul (μ x))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub_zero
        (fun K ↦ ?_) (fun K ↦ ?_)
      · rw [ctArmDisagreeCont_eq_sum_succ]
        exact Finset.sum_nonneg fun x _ ↦
          mul_nonneg (hμ.isProbDist.nonneg x) (ctArmDisagreeSurv_nonneg hG hπ sel i (K + 1) x)
      · rw [ctArmDisagreeCont_eq_sum_succ]
        exact Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left
            (ctArmDisagreeSurv_le_ctLFSyncSurv hG hπ sel i (K + 1) x)
            (hμ.isProbDist.nonneg x)
    have hsumm : Summable (ctArmDisagreeEntry G π sel μ i) :=
      summable_sum fun x _ ↦ summable_sum fun y _ ↦
        (summable_ctArmDisagreeSurv hSync sel i y).mul_left _
    have hpartial :
        Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range (K + 1), ctArmDisagreeEntry G π sel μ i k)
          atTop (𝓝 (∑' k : ℕ, ctArmDisagreeEntry G π sel μ i k)) :=
      (hsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hconst :
        Tendsto (fun K : ℕ ↦
            (∑ k ∈ Finset.range (K + 1), ctArmDisagreeEntry G π sel μ i k) +
              ctArmDisagreeCont G π sel μ i K)
          atTop (𝓝 (∑ y : (Fin N → S) × (Fin N → S),
            μ y * (if y.1 i ≠ y.2 i then (1 : ℝ) else 0))) :=
      tendsto_const_nhds.congr fun K ↦ sum_ctBadArm_eq_sum_range_entry_add_cont hG hπ hμ i K
    have hadd := hpartial.add hcont_zero
    rw [add_zero] at hadd
    exact tendsto_nhds_unique hadd hconst
  rw [ctTotalDisagreePeriodWork_def, ctExpectedStateDisagree_def]
  change (∑ i : Fin N, ∑' k : ℕ, ctArmDisagreeEntry G π sel μ i k) = _
  simp_rw [harm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm

/-- **Survival-domination period-work bound (Lemma 10 core):** under `HasCTFiniteSyncTime hG hπ`
and any probability
distribution `μ`, `ctTotalDisagreePeriodWork G π sel μ ≤ ctAvgDisagreeRate G π sel μ *
ctMaxMeanSyncTime hG hπ`. -/
theorem ctTotalDisagreePeriodWork_le_ctAvgDisagreeRate_mul_ctMaxMeanSyncTime {N : ℕ}
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) (hSync : HasCTFiniteSyncTime hG hπ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsProbDist μ) :
    ctTotalDisagreePeriodWork G π sel μ ≤
      ctAvgDisagreeRate G π sel μ * ctMaxMeanSyncTime hG hπ := by
  by_cases hN : N = 0
  · subst hN; simp [ctTotalDisagreePeriodWork_def, ctAvgDisagreeRate_def, ctInstDisagreeRate_def]
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    have hΓ_pos : 0 < 2 * (N : ℝ) * ctTimerRate G := by
      have hγ := ctTimerRate_pos G; positivity
    rw [ctTotalDisagreePeriodWork_def]
    have harm (i : Fin N) :
        (∑' k : ℕ, ∑ x : (Fin N → S) × (Fin N → S), ∑ y : (Fin N → S) × (Fin N → S),
            μ x * ctDisMatrix G π (ctTimerRate G) sel i x y * ctArmDisagreeSurv G π sel i k y) ≤
          (∑ x : (Fin N → S) × (Fin N → S),
            μ x *
              ∑ aHat : Fin N → Fin 2,
                virtualActionDist π x.2 aHat *
                  (if sel x.1 x.2 aHat i ≠ aHat i then
                    ctExitRate G (x.1 i) (sel x.1 x.2 aHat i) + ctExitRate G (x.1 i) (aHat i)
                  else 0)) *
            ctMaxMeanSyncTime hG hπ := by
      have hsumm_xy (x y : (Fin N → S) × (Fin N → S)) :
          Summable fun k : ℕ ↦
            μ x * ctDisMatrix G π (ctTimerRate G) sel i x y * ctArmDisagreeSurv G π sel i k y :=
        (summable_ctArmDisagreeSurv hSync sel i y).mul_left _
      have hsumm_x (x : (Fin N → S) × (Fin N → S)) :
          Summable fun k : ℕ ↦ ∑ y : (Fin N → S) × (Fin N → S),
            μ x * ctDisMatrix G π (ctTimerRate G) sel i x y * ctArmDisagreeSurv G π sel i k y :=
        summable_sum fun y _ ↦ hsumm_xy x y
      rw [Summable.tsum_finsetSum (fun x _ ↦ hsumm_x x)]
      calc ∑ x : (Fin N → S) × (Fin N → S),
            ∑' k : ℕ, ∑ y : (Fin N → S) × (Fin N → S),
              μ x * ctDisMatrix G π (ctTimerRate G) sel i x y * ctArmDisagreeSurv G π sel i k y
          = ∑ x : (Fin N → S) × (Fin N → S), ∑ y : (Fin N → S) × (Fin N → S),
              μ x * ctDisMatrix G π (ctTimerRate G) sel i x y *
                (∑' k : ℕ, ctArmDisagreeSurv G π sel i k y) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Summable.tsum_finsetSum (fun y _ ↦ hsumm_xy x y)]
            exact Finset.sum_congr rfl fun y _ ↦ tsum_mul_left
        _ ≤ ∑ x : (Fin N → S) × (Fin N → S), ∑ y : (Fin N → S) × (Fin N → S),
              μ x * ctDisMatrix G π (ctTimerRate G) sel i x y *
                ((2 * (N : ℝ) * ctTimerRate G) * ctMaxMeanSyncTime hG hπ) :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
              mul_le_mul_of_nonneg_left (tsum_ctArmDisagreeSurv_le hSync sel i y)
                (mul_nonneg (hμ.nonneg x)
                  (ctDisMatrix_nonneg hG hπ (ctTimerRate_pos G) sel i x y))
        _ = (∑ x : (Fin N → S) × (Fin N → S),
              μ x *
                ∑ aHat : Fin N → Fin 2,
                  virtualActionDist π x.2 aHat *
                    (if sel x.1 x.2 aHat i ≠ aHat i then
                      ctExitRate G (x.1 i) (sel x.1 x.2 aHat i) + ctExitRate G (x.1 i) (aHat i)
                    else 0)) *
              ctMaxMeanSyncTime hG hπ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum, sum_ctDisMatrix_eq]
            have hcancel :
                (1 / (2 * (N : ℝ) * ctTimerRate G)) * (2 * (N : ℝ) * ctTimerRate G) = 1 :=
              one_div_mul_cancel hΓ_pos.ne'
            calc μ x * ((1 / (2 * (N : ℝ) * ctTimerRate G)) *
                    ∑ aHat : Fin N → Fin 2,
                      virtualActionDist π x.2 aHat *
                        (if sel x.1 x.2 aHat i ≠ aHat i then
                          ctExitRate G (x.1 i) (sel x.1 x.2 aHat i) + ctExitRate G (x.1 i) (aHat i)
                        else 0)) *
                  ((2 * (N : ℝ) * ctTimerRate G) * ctMaxMeanSyncTime hG hπ)
                = μ x * ((1 / (2 * (N : ℝ) * ctTimerRate G)) * (2 * (N : ℝ) * ctTimerRate G)) *
                    (∑ aHat : Fin N → Fin 2,
                      virtualActionDist π x.2 aHat *
                        (if sel x.1 x.2 aHat i ≠ aHat i then
                          ctExitRate G (x.1 i) (sel x.1 x.2 aHat i) + ctExitRate G (x.1 i) (aHat i)
                        else 0)) *
                    ctMaxMeanSyncTime hG hπ := by ring
              _ = _ := by rw [hcancel, mul_one]
    calc ∑ i : Fin N, ∑' k : ℕ, ∑ x : (Fin N → S) × (Fin N → S), ∑ y : (Fin N → S) × (Fin N → S),
          μ x * ctDisMatrix G π (ctTimerRate G) sel i x y * ctArmDisagreeSurv G π sel i k y
        ≤ ∑ i : Fin N,
            (∑ x : (Fin N → S) × (Fin N → S),
              μ x *
                ∑ aHat : Fin N → Fin 2,
                  virtualActionDist π x.2 aHat *
                    (if sel x.1 x.2 aHat i ≠ aHat i then
                      ctExitRate G (x.1 i) (sel x.1 x.2 aHat i) + ctExitRate G (x.1 i) (aHat i)
                    else 0)) *
              ctMaxMeanSyncTime hG hπ :=
          Finset.sum_le_sum fun i _ ↦ harm i
      _ = ctAvgDisagreeRate G π sel μ * ctMaxMeanSyncTime hG hπ := by
          rw [ctAvgDisagreeRate_def, ← Finset.sum_mul, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [ctInstDisagreeRate_def, ← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun aHat _ ↦ (Finset.mul_sum _ _ _).symm

/-- **Lemma 8 (`\label{lem:littles-law-cont}`, Little's Law for continuous-time disagreement
periods):** under any stationary `FTVA-CT` distribution `μ` and `HasCTFiniteSyncTime hG hπ`,
$\mathbb{E}[N - |\mathcal{G}(\infty)|] = \bar{D}_{\mathrm{rate}} \cdot \bar{L}$. -/
theorem ctExpectedStateDisagree_eq_ctAvgDisagreeRate_mul_ctAvgDisagreePeriodLen {N : ℕ}
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) (hSync : HasCTFiniteSyncTime hG hπ) {ν : S → ℝ}
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVACTStationaryDist G π ν sel μ) :
    ctExpectedStateDisagree μ =
      ctAvgDisagreeRate G π sel μ * ctAvgDisagreePeriodLen G π sel μ := by
  rw [← ctTotalDisagreePeriodWork_eq_ctExpectedStateDisagree hG hπ hSync sel hμ,
    ctAvgDisagreePeriodLen_def]
  by_cases hD : ctAvgDisagreeRate G π sel μ = 0
  · simp only [hD, ↓reduceIte, mul_zero]
    have hle := ctTotalDisagreePeriodWork_le_ctAvgDisagreeRate_mul_ctMaxMeanSyncTime
      hG hπ hSync sel hμ.isProbDist
    rw [hD, zero_mul] at hle
    exact le_antisymm hle (ctTotalDisagreePeriodWork_nonneg hG hπ sel hμ.isProbDist)
  · simp only [hD, ↓reduceIte]
    exact (mul_div_cancel₀ _ hD).symm

/-- **Lemma 10 (`\label{lem:disagree-period-length-cont}`, $\bar{L} \le
\overline{\tau}^{\mathrm{sync}}_{\max}$):** under any stationary `FTVA-CT` distribution `μ` and
`HasCTFiniteSyncTime hG hπ`, the average disagreement period length `ctAvgDisagreePeriodLen` is at
most `ctMaxMeanSyncTime hG hπ`. -/
theorem ctAvgDisagreePeriodLen_le_ctMaxMeanSyncTime {N : ℕ}
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) (hSync : HasCTFiniteSyncTime hG hπ) {ν : S → ℝ}
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVACTStationaryDist G π ν sel μ) :
    ctAvgDisagreePeriodLen G π sel μ ≤ ctMaxMeanSyncTime hG hπ := by
  rw [ctAvgDisagreePeriodLen_def]
  by_cases hD : ctAvgDisagreeRate G π sel μ = 0
  · simp only [hD, ↓reduceIte]
    exact ctMaxMeanSyncTime_nonneg hG hπ
  · simp only [hD, ↓reduceIte]
    have hD_pos : 0 < ctAvgDisagreeRate G π sel μ :=
      lt_of_le_of_ne (ctAvgDisagreeRate_nonneg hG hπ sel hμ.isProbDist) (Ne.symm hD)
    rw [div_le_iff₀' hD_pos]
    exact ctTotalDisagreePeriodWork_le_ctAvgDisagreeRate_mul_ctMaxMeanSyncTime
      hG hπ hSync sel hμ.isProbDist

/-- **Rate-independent stationary synchronization bound in continuous time (Lemmas 8 + 10):**
under any stationary `FTVA-CT` distribution `μ` and `HasCTFiniteSyncTime hG hπ`,
$\mathbb{E}[N - |\mathcal{G}(\infty)|] \le \bar{D}_{\mathrm{rate}} \cdot
\overline{\tau}^{\mathrm{sync}}_{\max}$, with **zero uniformization rate parameter**. -/
theorem ctExpectedStateDisagree_le_ctAvgDisagreeRate_mul_ctMaxMeanSyncTime {N : ℕ}
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) (hSync : HasCTFiniteSyncTime hG hπ) {ν : S → ℝ}
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVACTStationaryDist G π ν sel μ) :
    ctExpectedStateDisagree μ ≤ ctAvgDisagreeRate G π sel μ * ctMaxMeanSyncTime hG hπ := by
  rw [ctExpectedStateDisagree_eq_ctAvgDisagreeRate_mul_ctAvgDisagreePeriodLen hG hπ hSync sel hμ]
  exact mul_le_mul_of_nonneg_left
    (ctAvgDisagreePeriodLen_le_ctMaxMeanSyncTime hG hπ hSync sel hμ)
    (ctAvgDisagreeRate_nonneg hG hπ sel hμ.isProbDist)

/-- **Lemma 7(1) (`\label{lem:sa-indicator-bounds-cont}`, `\eqref{eq:s-disagree-bound-cont}`):**
$\mathbb{E}[\sum_{i=1}^N \mathbf{1}_{\{\widehat{S}_i(\infty) \ne S_i(\infty)\}}] \le 2 g_{\max}
\overline{\tau}^{\mathrm{sync}}_{\max} \mathbb{E}[|\sum_{i=1}^N \widehat{A}_i(\infty) - \alpha N|]$.
-/
theorem ctExpectedStateDisagree_le_two_mul_maxExitRate_mul_ctMaxMeanSyncTime_mul_avgDisagreeRate
    {N B : ℕ} {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) (hSync : HasCTFiniteSyncTime hG hπ) {ν : S → ℝ}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVACTStationaryDist G π ν sel μ) :
    ctExpectedStateDisagree μ ≤
      2 * maxExitRate G * ctMaxMeanSyncTime hG hπ * avgDisagreeRate (N := N) ν π B := by
  calc ctExpectedStateDisagree μ
      ≤ ctAvgDisagreeRate G π sel μ * ctMaxMeanSyncTime hG hπ :=
        ctExpectedStateDisagree_le_ctAvgDisagreeRate_mul_ctMaxMeanSyncTime hG hπ hSync sel hμ
    _ ≤ (2 * maxExitRate G * avgDisagreeRate (N := N) ν π B) * ctMaxMeanSyncTime hG hπ :=
        mul_le_mul_of_nonneg_right
          (ctAvgDisagreeRate_le_two_mul_maxExitRate_mul_avgDisagreeRate G hπ ν hsel
            hμ.isProbDist hμ.sum_real_eq_prodStateDist)
          (ctMaxMeanSyncTime_nonneg hG hπ)
    _ = 2 * maxExitRate G * ctMaxMeanSyncTime hG hπ * avgDisagreeRate (N := N) ν π B := by ring

/-- **Combined $O(\sqrt{N})$ expected state-disagreement bound in continuous time:**
$\mathbb{E}[N - |\mathcal{G}(\infty)|] \le g_{\max} \overline{\tau}^{\mathrm{sync}}_{\max}
\sqrt{N}$. -/
theorem ctExpectedStateDisagree_le_maxExitRate_mul_ctMaxMeanSyncTime_mul_sqrt {N B : ℕ}
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) (hSync : HasCTFiniteSyncTime hG hπ) {ν : S → ℝ}
    (hν : IsProbDist ν) {α : ℝ} (hB : (B : ℝ) = α * (N : ℝ))
    (hbud : ∑ s : S, ν s * π s 1 = α)
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVACTStationaryDist G π ν sel μ) :
    ctExpectedStateDisagree μ ≤
      maxExitRate G * ctMaxMeanSyncTime hG hπ * Real.sqrt (N : ℝ) := by
  calc ctExpectedStateDisagree μ
      ≤ ctAvgDisagreeRate G π sel μ * ctMaxMeanSyncTime hG hπ :=
        ctExpectedStateDisagree_le_ctAvgDisagreeRate_mul_ctMaxMeanSyncTime hG hπ hSync sel hμ
    _ ≤ (maxExitRate G * Real.sqrt (N : ℝ)) * ctMaxMeanSyncTime hG hπ :=
        mul_le_mul_of_nonneg_right
          (ctAvgDisagreeRate_le_maxExitRate_mul_sqrt hG hπ hν hB hbud hsel hμ)
          (ctMaxMeanSyncTime_nonneg hG hπ)
    _ = maxExitRate G * ctMaxMeanSyncTime hG hπ * Real.sqrt (N : ℝ) := by ring
end CTGeneratorDriftAndTheorem2

end Papers.arxiv_2306_00196
