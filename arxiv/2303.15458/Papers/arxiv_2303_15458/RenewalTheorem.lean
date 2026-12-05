module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas L. Guidotti, Juan Acebrón, José
   Monteiro, "A Stochastic Method for Solving Time-Fractional Differential Equations",
   arXiv:2303.15458, https://arxiv.org/abs/2303.15458, DOI:
   https://doi.org/10.1016/j.camwa.2024.02.020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15458.RenewalPathSpace

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Renewal Equation, Volterra Series, Repaired Theorem 1, and Discrepancy Witnesses

Formalizes the main theorems and counterexamples of Section 3.1 (`\label{theorem1}`,
`sections/method.tex:28-118`) of Guidotti, Acebrón, and Monteiro, *A Stochastic Method for Solving
Time-Fractional Differential Equations* (`arXiv:2303.15458`), building on the waiting-time bridges,
convolution engine, and path-space measures in `Papers.arxiv_2303_15458.RenewalPathSpace`:

1. **Transition probabilities, renewal equation, and row stochasticity**
   (`\label{prob_def1}`, `sections/method.tex:43-68`): defines the $\eta$-jump
   transition probabilities $p_{ij}^{(\eta)}(t)$ and total transition probabilities
   $p_{ij}(t) = \sum_{\eta = 0}^\infty p_{ij}^{(\eta)}(t)$, proves the one-jump formula (14),
   path-space representation `etaStepTransProb_eq_sum_path`, geometric exponential bounds,
   continuity, the renewal integral equation (12), and row stochasticity $\sum_j p_{ij}(t) = 1$.
2. **Volterra operator `H` and repaired Theorem 1** (`sections/method.tex:70-118`): defines the
   Volterra integral operator `volterraOp`, proves the alternating iterate formula (16) for
   `posJumpContrib`, the unsigned iterate formula for `literalJumpContrib`, the Volterra integral
   equation (19) for `repairedProbRep`, the Laplace-domain linear system
   $(s^\alpha \mat{I} - \mat{A})\hat{\vec{y}}(s) = s^{\alpha - 1}\vec{u}$, and Laplace inversion
   via Lerch uniqueness yielding `repairedProbRep_eq_fractionalRateSolution`.
3. **Characterization of the literal weight and concrete discrepancy witnesses**: proves that
   the literal weight $r_i = (\sum_j |m_{ij}|)/d_i$ in display equation (8) (`\label{def.R}`,
   `sections/method.tex:22`) computes $E_\alpha((\mat{D} - \mat{M}) t^\alpha) \vec{u}$
   (`literalProbRep_eq_flipped`), gives a concrete $2 \times 2$ counterexample with non-vacuous
   standing hypotheses (`literalProbRep_ne_fractionalRateSolution_witness`), and gives a concrete
   $\beta = 3 \ne 1$ discrepancy witness (`mittagLefflerAction_beta_ne_one_witness`) for
   `sections/method.tex:8`.

## Main declarations

- `Papers.arxiv_2303_15458.etaStepTransProb`, `Papers.arxiv_2303_15458.etaStepTransProb_one`,
  `Papers.arxiv_2303_15458.etaStepTransProb_eq_sum_path`,
  `Papers.arxiv_2303_15458.transProb`, `Papers.arxiv_2303_15458.transProb_renewal_eq`,
  `Papers.arxiv_2303_15458.sum_transProb_row`: renewal transition probabilities and row
  stochasticity.
- `Papers.arxiv_2303_15458.volterraOp`, `Papers.arxiv_2303_15458.posJumpContrib`,
  `Papers.arxiv_2303_15458.literalJumpContrib`,
  `Papers.arxiv_2303_15458.literalJumpContrib_eq_iterate_volterraOp`,
  `Papers.arxiv_2303_15458.posJumpContrib_eq_neg_one_pow_iterate_volterraOp`: Volterra operator
  and path-space jump contributions.
- `Papers.arxiv_2303_15458.repairedProbRep`, `Papers.arxiv_2303_15458.literalProbRep`,
  `Papers.arxiv_2303_15458.repairedProbRep_volterra_eq`,
  `Papers.arxiv_2303_15458.realLaplaceTransform_repairedProbRep_eq`,
  `Papers.arxiv_2303_15458.repairedProbRep_eq_fractionalRateSolution`,
  `Papers.arxiv_2303_15458.literalProbRep_eq_flipped`,
  `Papers.arxiv_2303_15458.literalProbRep_ne_fractionalRateSolution_witness`,
  `Papers.arxiv_2303_15458.mittagLefflerAction_beta_ne_one_witness`: repaired Theorem 1 and
  discrepancy witnesses.
-/

public section

open Filter LaplaceTransform Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Nat Real Topology

namespace Papers.arxiv_2303_15458

variable {n : Type*}

/-! ### Section 2: Transition Probabilities, Renewal Equation, and Row Stochasticity -/

section RenewalEquations

variable [Fintype n] [DecidableEq n]

/-- $\eta$-jump transition probability $p_{ij}^{(\eta)}(t)$ of moving from state $i$ to state $j$
via exactly $\eta$ jumps in $[0, t]$ (`sections/method.tex:63-68`). -/
noncomputable def etaStepTransProb (α : ℝ) (A : Matrix n n ℝ) : ℕ → ℝ → n → n → ℝ
  | 0, t, i, j => if i = j then mlSurvival α (A i i) t else 0
  | η + 1, t, i, j =>
    ∫ s in Ioc 0 t, mlDensity α (A i i) s *
      ∑ l : n, transitionMatrix A i l * etaStepTransProb α A η (t - s) l j

@[simp]
lemma etaStepTransProb_zero (α : ℝ) (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    etaStepTransProb α A 0 t i j = if i = j then mlSurvival α (A i i) t else 0 := by
  rfl

lemma etaStepTransProb_succ (α : ℝ) (A : Matrix n n ℝ) (η : ℕ) (t : ℝ) (i j : n) :
    etaStepTransProb α A (η + 1) t i j =
      ∫ s in Ioc 0 t, mlDensity α (A i i) s *
        ∑ l : n, transitionMatrix A i l * etaStepTransProb α A η (t - s) l j := by
  rfl

private lemma etaStepTransProb_eq_convIter (α : ℝ) (A : Matrix n n ℝ) (η : ℕ) (t : ℝ) (i j : n) :
    etaStepTransProb α A η t i j =
      convIter α A (transitionMatrix A) (fun l ↦ if l = j then 1 else 0) η t i := by
  induction η generalizing t i with
  | zero =>
    simp [etaStepTransProb_zero, convIter_zero]
  | succ η ih =>
    simp only [etaStepTransProb_succ, convIter_succ, ih]

/-- One-jump transition probability formula matching display equation (14)
(`sections/method.tex:67`):
$p_{ij}^{(1)}(t) = \int_0^t f_i(s) \, q_{ij} E_\alpha(d_j (t - s)^\alpha) \, ds$. -/
theorem etaStepTransProb_one (α : ℝ) (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    etaStepTransProb α A 1 t i j =
      ∫ s in Ioc 0 t, mlDensity α (A i i) s *
        (transitionMatrix A i j * mlSurvival α (A j j) (t - s)) := by
  rw [etaStepTransProb_succ]
  congr 1 with s
  congr 1
  simp [etaStepTransProb_zero]

/-- At $t = 0$, $p_{ij}^{(\eta + 1)}(0) = 0$ because the interval $(0, 0]$ is empty. -/
@[simp]
lemma etaStepTransProb_succ_zero (α : ℝ) (A : Matrix n n ℝ) (η : ℕ) (i j : n) :
    etaStepTransProb α A (η + 1) 0 i j = 0 := by
  rw [etaStepTransProb_succ, Ioc_self, setIntegral_empty]

/-- Non-negativity of $p_{ij}^{(\eta)}(t)$ for $0 < \alpha \le 1$, `HasNegDiag A`, and $t \ge 0$
(`sections/method.tex:63-68`). -/
theorem etaStepTransProb_nonneg {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) (η : ℕ) {t : ℝ} (ht : 0 ≤ t) (i j : n) :
    0 ≤ etaStepTransProb α A η t i j := by
  induction η generalizing t i with
  | zero =>
    rw [etaStepTransProb_zero]
    split_ifs
    · exact mlSurvival_nonneg hα ((hasNegDiag_iff A).mp hA i) ht
    · exact le_refl 0
  | succ η ih =>
    rw [etaStepTransProb_succ]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
    refine mul_nonneg (mlDensity_nonneg hα ((hasNegDiag_iff A).mp hA i) hs.1) ?_
    exact Finset.sum_nonneg fun l _ ↦
      mul_nonneg (transitionMatrix_nonneg A i l) (ih (sub_nonneg.mpr hs.2) l)

/-- Continuity of $t \mapsto p_{ij}^{(\eta)}(t)$ on $[0, \infty)$ for $0 < \alpha \le 1$ and
`HasNegDiag A`. -/
theorem continuousOn_etaStepTransProb {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) (η : ℕ) (i j : n) :
    ContinuousOn (fun t ↦ etaStepTransProb α A η t i j) (Ici 0) := by
  simp_rw [etaStepTransProb_eq_convIter]
  exact continuousOn_convIter hα hA (transitionMatrix A) (fun l ↦ if l = j then 1 else 0) η i

private lemma sum_transitionMatrix_row_le_one (A : Matrix n n ℝ) (i : n) :
    ∑ l : n, transitionMatrix A i l ≤ 1 := by
  simp_rw [transitionMatrix_eq_abs_offDiagPart_div, ← Finset.sum_div, ← offDiagRowSum_def]
  by_cases h : offDiagRowSum A i = 0
  · simp [h]
  · rw [div_self h]

/-- Geometric exponential bound $p_{ij}^{(\eta)}(t) \le 2^{-\eta} e^{s_0 t}$ whenever
$s_0 \ge 0$ satisfies $-a_{ii} \le s_0^\alpha$ for all $i$ (`sections/method.tex:61-65`). -/
theorem etaStepTransProb_le_geometric_exp {α s₀ : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) (hs₀ : 0 ≤ s₀) (hdom : ∀ i : n, -A i i ≤ s₀ ^ α) (η : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (i j : n) :
    etaStepTransProb α A η t i j ≤ (1 / 2 : ℝ) ^ η * Real.exp (s₀ * t) := by
  have hdomK : ∀ k : n,
      ((-A k k) / (-A k k + s₀ ^ α)) * (∑ l : n, |transitionMatrix A k l|) ≤ 1 / 2 := by
    intro k
    have hpos : 0 < -A k k + s₀ ^ α := by
      linarith [neg_pos.mpr ((hasNegDiag_iff A).mp hA k), hdom k]
    have hhalf : (-A k k) / (-A k k + s₀ ^ α) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
      linarith [hdom k]
    have hrow : ∑ l : n, |transitionMatrix A k l| ≤ 1 := by
      simpa only [abs_of_nonneg (transitionMatrix_nonneg A k _)] using
        sum_transitionMatrix_row_le_one A k
    calc ((-A k k) / (-A k k + s₀ ^ α)) * (∑ l : n, |transitionMatrix A k l|)
        ≤ ((-A k k) / (-A k k + s₀ ^ α)) * 1 :=
          mul_le_mul_of_nonneg_left hrow
            (div_nonneg (neg_pos.mpr ((hasNegDiag_iff A).mp hA k)).le hpos.le)
      _ ≤ 1 / 2 := by linarith
  have habs :=
    abs_convIter_le hα (transitionMatrix A) hA hs₀ hdomK (fun l ↦ if l = j then 1 else 0) η ht i
  have hsum_v : ∑ l : n, |(if l = j then (1 : ℝ) else 0)| = 1 := by
    have h1 : ∀ l : n, |(if l = j then (1 : ℝ) else 0)| = if l = j then 1 else 0 := fun l ↦ by
      split_ifs <;> norm_num
    simp_rw [h1]
    simp
  rw [hsum_v, one_mul, ← etaStepTransProb_eq_convIter,
    abs_of_nonneg (etaStepTransProb_nonneg hα hA η ht i j)] at habs
  exact habs

/-- Exact path-space representation of $p_{ij}^{(\eta)}(t)$ as the sum over all $\eta$-jump state
trajectories from $i$ to $j$ weighted by the embedded Markov-chain probability and the product
Mittag-Leffler sojourn probability of $\{T_\eta \le t < T_{\eta + 1}\}$
(`sections/method.tex:30-39, 63-68`). -/
theorem etaStepTransProb_eq_sum_path {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) (η : ℕ) {t : ℝ} (ht : 0 ≤ t) (i j : n) :
    etaStepTransProb α A η t i j =
      ∑ x : {x : Fin (η + 1) → n // x 0 = i ∧ x (Fin.last η) = j},
        pathJumpProb A x.1 * (sojournMeasure α A x.1 (etaJumpsEvent η t)).toReal := by
  rw [etaStepTransProb_eq_convIter,
    convIter_eq_sum_path hα hA (transitionMatrix A) (fun l ↦ if l = j then 1 else 0) η ht i]
  have hfilter :
      (∑ x : {x : Fin (η + 1) → n // x 0 = i},
        (∏ k : Fin η, transitionMatrix A (x.1 k.castSucc) (x.1 k.succ)) *
          (if x.1 (Fin.last η) = j then (1 : ℝ) else 0) * pathSojournProb α A x.1 t) =
      ∑ x ∈ Finset.univ.filter (fun x : {x : Fin (η + 1) → n // x 0 = i} ↦
          x.1 (Fin.last η) = j),
        pathJumpProb A x.1 * pathSojournProb α A x.1 t := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp [pathJumpProb_def]
  rw [hfilter]
  symm
  refine Finset.sum_nbij (fun y : {x : Fin (η + 1) → n // x 0 = i ∧ x (Fin.last η) = j} ↦
      (⟨y.1, y.2.1⟩ : {x : Fin (η + 1) → n // x 0 = i})) ?_ ?_ ?_ ?_
  · intro y _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2.2⟩
  · intro y₁ _ y₂ _ h
    apply Subtype.ext
    exact congrArg (Subtype.val : {x : Fin (η + 1) → n // x 0 = i} → Fin (η + 1) → n) h
  · intro x hx
    exact ⟨⟨x.1, x.2, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
  · intro y _
    rw [sojournMeasure_etaJumpsEvent_eq hα hA y.1 ht]

/-- Total transition probability $p_{ij}(t) = \sum_{\eta = 0}^\infty p_{ij}^{(\eta)}(t)$
(`sections/method.tex:63`). -/
noncomputable def transProb (α : ℝ) (A : Matrix n n ℝ) (t : ℝ) (i j : n) : ℝ :=
  ∑' η : ℕ, etaStepTransProb α A η t i j

lemma transProb_def (α : ℝ) (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    transProb α A t i j = ∑' η : ℕ, etaStepTransProb α A η t i j := by
  rfl

private lemma transProb_eq_convSeries (α : ℝ) (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    transProb α A t i j =
      convSeries α A (transitionMatrix A) (fun l ↦ if l = j then 1 else 0) t i := by
  simp only [transProb_def, convSeries_def, etaStepTransProb_eq_convIter]

/-- Summability of the $\eta$-jump transition probability series for all $t \ge 0$. -/
theorem summable_etaStepTransProb {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) {t : ℝ} (ht : 0 ≤ t) (i j : n) :
    Summable fun η : ℕ ↦ etaStepTransProb α A η t i j := by
  simp_rw [etaStepTransProb_eq_convIter]
  exact (summable_norm_convIter hα (transitionMatrix A) hA
    (fun l ↦ if l = j then 1 else 0) ht i).of_norm

/-- Non-negativity of the transition probability $p_{ij}(t) \ge 0$ for $t \ge 0$. -/
theorem transProb_nonneg {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) {t : ℝ} (ht : 0 ≤ t) (i j : n) :
    0 ≤ transProb α A t i j :=
  tsum_nonneg fun η ↦ etaStepTransProb_nonneg hα hA η ht i j

/-- Initial condition $p_{ij}(0) = \delta_{ij}$ for $0 < \alpha \le 1$. -/
@[simp]
theorem transProb_zero {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ} (i j : n) :
    transProb α A 0 i j = if i = j then 1 else 0 := by
  rw [transProb_eq_convSeries, convSeries_zero hα.1]

/-- Continuity of $t \mapsto p_{ij}(t)$ on $[0, \infty)$. -/
theorem continuousOn_transProb {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) (i j : n) :
    ContinuousOn (fun t ↦ transProb α A t i j) (Ici 0) := by
  simp_rw [transProb_eq_convSeries]
  exact continuousOn_convSeries hα (transitionMatrix A) hA (fun l ↦ if l = j then 1 else 0) i

/-- Renewal integral equation (`\label{prob_def2}`, `sections/method.tex:58`):
$p_{ij}(t) = \delta_{ij} E_\alpha(d_i t^\alpha) + \int_0^t f_i(s) \sum_l q_{il} p_{lj}(t - s) \,
ds$. -/
theorem transProb_renewal_eq {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) {t : ℝ} (ht : 0 ≤ t) (i j : n) :
    transProb α A t i j =
      (if i = j then mlSurvival α (A i i) t else 0) +
        ∫ s in Ioc 0 t, mlDensity α (A i i) s *
          ∑ l : n, transitionMatrix A i l * transProb α A (t - s) l j := by
  simp_rw [transProb_eq_convSeries]
  have h := convSeries_renewal_eq hα (transitionMatrix A) hA
    (fun l ↦ if l = j then 1 else 0) ht i
  simpa only [mul_ite, mul_one, mul_zero] using h

/-- Row stochasticity $\sum_{j=1}^n p_{ij}(t) = 1$ for every state $i$ and $t \ge 0$, under
`HasNegDiag A` and `HasNonzeroOffDiag A` (`sections/method.tex:42-60`). -/
theorem sum_transProb_row {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) (hM : HasNonzeroOffDiag A) {t : ℝ} (ht : 0 ≤ t) (i : n) :
    ∑ j : n, transProb α A t i j = 1 := by
  by_cases ht0 : t = 0
  · subst ht0
    simp [transProb_zero hα]
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  obtain ⟨s₀, hs₀, hdomA, hdomK⟩ := exists_conv_dominating_rate hα.1 A (transitionMatrix A)
  let σ : n → ℝ → ℝ := fun k u ↦ convSeries α A (transitionMatrix A) (fun _ ↦ 1) u k
  have hσ_eq : ∀ u ≥ 0, ∀ k : n, ∑ j : n, transProb α A u k j = σ k u := by
    intro u hu k
    have hiter : ∀ η : ℕ, ∀ m : n, ∀ w : ℝ,
        ∑ j : n, etaStepTransProb α A η w m j =
          convIter α A (transitionMatrix A) (fun _ ↦ 1) η w m := by
      intro η
      induction η with
      | zero =>
        intro m w
        simp [etaStepTransProb_zero, convIter_zero]
      | succ η ih =>
        intro m w
        simp_rw [etaStepTransProb_succ]
        rw [convIter_succ, ← integral_sum_finset Finset.univ]
        · refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← Finset.mul_sum, ih]
        · intro j _
          exact integrableOn_mlDensity_mul_comp_sub hα ((hasNegDiag_iff A).mp hA m)
            (continuousOn_sum_finset Finset.univ fun l _ ↦
              continuousOn_const.mul (continuousOn_etaStepTransProb hα hA η l j))
    dsimp only [σ]
    rw [convSeries_def]
    simp_rw [transProb_def]
    rw [← Summable.tsum_finsetSum (fun j _ ↦ summable_etaStepTransProb hα hA hu k j)]
    exact tsum_congr fun η ↦ hiter η k u
  rw [hσ_eq t ht i]
  let s₁ : ℝ := s₀ + 1
  have hs₁_gt : s₀ < s₁ := by linarith
  have hlap_eq : ∀ s ≥ s₁, ∀ k : n,
      realLaplaceTransform (σ k) s = realLaplaceTransform (fun _ : ℝ ↦ (1 : ℝ)) s := by
    intro s hs
    have hs_gt : s₀ < s := lt_of_lt_of_le hs₁_gt hs
    have hs_pos : 0 < s := lt_of_le_of_lt hs₀ hs_gt
    have hs_dom : ∀ k : n, |A k k| < s ^ α := by
      intro k
      rw [abs_of_neg ((hasNegDiag_iff A).mp hA k)]
      exact lt_of_le_of_lt (hdomA k) (Real.rpow_lt_rpow hs₀ hs_gt hα.1)
    have hlap_one : realLaplaceTransform (fun _ : ℝ ↦ (1 : ℝ)) s = s⁻¹ := by
      rw [realLaplaceTransform_def]
      simpa using integral_exp_mul_Ioi (a := -s) (by linarith) 0
    have hδ_eq : ∀ k : n,
        realLaplaceTransform (σ k) s - s⁻¹ =
          ((-A k k) / (-A k k + s ^ α)) *
            ∑ l : n, transitionMatrix A k l * (realLaplaceTransform (σ l) s - s⁻¹) := by
      intro k
      have hlap := realLaplaceTransform_convSeries_eq hα (transitionMatrix A) hA hs₀ hdomA hdomK
        (fun _ ↦ 1) hs_gt k
      have hsurv : realLaplaceTransform (mlSurvival α (A k k)) s =
          s⁻¹ * (1 - (-A k k) / (-A k k + s ^ α)) := by
        rw [realLaplaceTransform_mlSurvival hα.1 hs_pos (hs_dom k)]
        have hsα : s ^ α ≠ 0 := (Real.rpow_pos_of_pos hs_pos α).ne'
        have hden : s ^ α - A k k ≠ 0 := by
          linarith [neg_pos.mpr ((hasNegDiag_iff A).mp hA k), Real.rpow_pos_of_pos hs_pos α]
        have hden2 : 1 - A k k * s ^ (-α) ≠ 0 := by
          rw [Real.rpow_neg hs_pos.le]
          intro h0
          have h1 := congrArg (· * s ^ α) h0
          simp only [sub_mul, one_mul, zero_mul, mul_assoc, inv_mul_cancel₀ hsα, mul_one] at h1
          linarith [neg_pos.mpr ((hasNegDiag_iff A).mp hA k), Real.rpow_pos_of_pos hs_pos α]
        rw [Real.rpow_neg hs_pos.le, show -A k k + s ^ α = s ^ α - A k k by ring]
        field_simp [hsα, hden, hden2]
        ring
      have hsum_s : ∑ l : n, transitionMatrix A k l * (realLaplaceTransform (σ l) s - s⁻¹) =
          (∑ l : n, transitionMatrix A k l * realLaplaceTransform (σ l) s) - s⁻¹ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_transitionMatrix_row hM k,
          one_mul]
      rw [hlap, mul_one, hsurv,
        realLaplaceTransform_mlDensity_uncond hα ((hasNegDiag_iff A).mp hA k) hs_pos.le, hsum_s]
      ring
    have hnonempty : Nonempty n := ⟨i⟩
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ
      (fun k : n ↦ |realLaplaceTransform (σ k) s - s⁻¹|) Finset.univ_nonempty
    set M := |realLaplaceTransform (σ k₀) s - s⁻¹|
    have hM_le : M ≤ (1 / 2) * M := by
      have hdk : 0 < -A k₀ k₀ := neg_pos.mpr ((hasNegDiag_iff A).mp hA k₀)
      have hden : 0 < -A k₀ k₀ + s ^ α := by linarith [Real.rpow_pos_of_pos hs_pos α]
      have hhalf : (-A k₀ k₀) / (-A k₀ k₀ + s ^ α) ≤ 1 / 2 := by
        have hle : -A k₀ k₀ ≤ s ^ α := by
          have := (hs_dom k₀).le
          rwa [abs_of_neg ((hasNegDiag_iff A).mp hA k₀)] at this
        rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hfac_nn : 0 ≤ (-A k₀ k₀) / (-A k₀ k₀ + s ^ α) := div_nonneg hdk.le hden.le
      calc M = |((-A k₀ k₀) / (-A k₀ k₀ + s ^ α)) *
                ∑ l : n, transitionMatrix A k₀ l * (realLaplaceTransform (σ l) s - s⁻¹)| := by
              rw [← hδ_eq k₀]
        _ = ((-A k₀ k₀) / (-A k₀ k₀ + s ^ α)) *
              |∑ l : n, transitionMatrix A k₀ l * (realLaplaceTransform (σ l) s - s⁻¹)| := by
              rw [abs_mul, abs_of_nonneg hfac_nn]
        _ ≤ ((-A k₀ k₀) / (-A k₀ k₀ + s ^ α)) * ∑ l : n, transitionMatrix A k₀ l * M := by
              refine mul_le_mul_of_nonneg_left ?_ hfac_nn
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
              rw [abs_mul, abs_of_nonneg (transitionMatrix_nonneg A k₀ l)]
              exact mul_le_mul_of_nonneg_left (hk₀ l (Finset.mem_univ l))
                (transitionMatrix_nonneg A k₀ l)
        _ = ((-A k₀ k₀) / (-A k₀ k₀ + s ^ α)) * M := by
              rw [← Finset.sum_mul, sum_transitionMatrix_row hM k₀, one_mul]
        _ ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right hhalf (abs_nonneg _)
    have hM0 : M = 0 := le_antisymm (by linarith) (abs_nonneg _)
    intro k
    have hk0 : |realLaplaceTransform (σ k) s - s⁻¹| = 0 :=
      le_antisymm ((hk₀ k (Finset.mem_univ k)).trans_eq hM0) (abs_nonneg _)
    rw [hlap_one]
    exact sub_eq_zero.mp (abs_eq_zero.mp hk0)
  have hint_σ : IntegrableOn (fun u ↦ Real.exp (-(s₁ * u)) * σ i u) (Ioi 0) :=
    (integrableOn_exp_neg_mul_of_exp_bound
      (continuousOn_convSeries hα (transitionMatrix A) hA (fun _ ↦ 1) i)
      (fun u hu ↦ abs_convSeries_le hα (transitionMatrix A) hA hs₀ hdomK (fun _ ↦ 1) hu i)
      hs₁_gt).congr_fun
      (fun u _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  have hint_1 : IntegrableOn (fun u ↦ Real.exp (-(s₁ * u)) * (1 : ℝ)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -s₁) (by linarith) 0).congr_fun
      (fun u _ ↦ by dsimp only; rw [mul_one, neg_mul]) measurableSet_Ioi
  exact eq_of_laplace_eq_of_continuousOn
    ((continuousOn_convSeries hα (transitionMatrix A) hA (fun _ ↦ 1) i).mono Ioi_subset_Ici_self)
    continuousOn_const hint_σ hint_1
    (fun s hs ↦ by
      have h := hlap_eq s hs i
      simp only [realLaplaceTransform_def, neg_mul] at h
      exact h) ht_pos

end RenewalEquations

/-! ### Section 4: Volterra Operator, Repaired Theorem 1, Laplace Inversion, and Witnesses -/

section Theorem1

variable [Fintype n] [DecidableEq n]

/-- Volterra integral operator $(\mat{H}\psi)(t)_i = \int_0^t f_i(s) (\mat{D}^{-1}\mat{M}
\psi(t - s))_i \, ds$ (`sections/method.tex:91`). -/
noncomputable def volterraOp (α : ℝ) (A : Matrix n n ℝ) (ψ : ℝ → n → ℝ) (t : ℝ) (i : n) : ℝ :=
  ∫ s in Ioc 0 t, mlDensity α (A i i) s *
    ((invDiagPart A * offDiagPart A).mulVec (ψ (t - s)) i)

lemma volterraOp_def (α : ℝ) (A : Matrix n n ℝ) (ψ : ℝ → n → ℝ) (t : ℝ) :
    volterraOp α A ψ t = fun i ↦
      ∫ s in Ioc 0 t, mlDensity α (A i i) s *
        ((invDiagPart A * offDiagPart A).mulVec (ψ (t - s)) i) := by
  rfl

@[simp]
lemma volterraOp_apply (α : ℝ) (A : Matrix n n ℝ) (ψ : ℝ → n → ℝ) (t : ℝ) (i : n) :
    volterraOp α A ψ t i =
      ∫ s in Ioc 0 t, mlDensity α (A i i) s *
        ((invDiagPart A * offDiagPart A).mulVec (ψ (t - s)) i) := by
  rfl

private lemma iterate_volterraOp_eq_convIter (α : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) (η : ℕ)
    (t : ℝ) (i : n) :
    (volterraOp α A)^[η] (fun τ k ↦ mlSurvival α (A k k) τ * u k) t i =
      convIter α A (invDiagPart A * offDiagPart A) u η t i := by
  induction η generalizing t i with
  | zero => simp [convIter_zero]
  | succ η ih =>
    rw [Function.iterate_succ_apply', volterraOp_apply, convIter_succ]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    congr 1
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ih]

/-- Repaired $\eta$-jump contribution $\boldsymbol{\nu}^{(\eta)}$ using the positive-rate weight
vector $r_i^+ = (\sum_j |m_{ij}|) / |d_i|$ (`sections/method.tex:36, 71-88`). -/
noncomputable def posJumpContrib (α : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) (η : ℕ) (t : ℝ) (i : n) :
    ℝ :=
  weightedPathExpectation α A (posWeightVec A) u η t i

lemma posJumpContrib_def (α : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) (η : ℕ) (t : ℝ) (i : n) :
    posJumpContrib α A u η t i = weightedPathExpectation α A (posWeightVec A) u η t i := by
  rfl

/-- Literal $\eta$-jump contribution using the literal weight vector $r_i = (\sum_j |m_{ij}|) /
d_i$ from display equation (8) (`\label{def.R}`, `sections/method.tex:22, 36`). -/
noncomputable def literalJumpContrib (α : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) (η : ℕ) (t : ℝ)
    (i : n) : ℝ :=
  weightedPathExpectation α A (literalWeightVec A) u η t i

lemma literalJumpContrib_def (α : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) (η : ℕ) (t : ℝ) (i : n) :
    literalJumpContrib α A u η t i =
      weightedPathExpectation α A (literalWeightVec A) u η t i := by
  rfl

private lemma literal_kernel_eq (A : Matrix n n ℝ) :
    (Matrix.of fun r c ↦ literalWeightVec A r * signMatrix A r c * transitionMatrix A r c) =
      invDiagPart A * offDiagPart A := by
  ext r c
  rw [Matrix.of_apply, invDiagPart_def, Matrix.diagonal_mul, mul_assoc,
    literalWeightVec_mul_sign_mul_transition, div_eq_inv_mul]

private lemma pos_kernel_eq {A : Matrix n n ℝ} (hA : HasNegDiag A) :
    (Matrix.of fun r c ↦ posWeightVec A r * signMatrix A r c * transitionMatrix A r c) =
      -(invDiagPart A * offDiagPart A) := by
  ext r c
  rw [Matrix.of_apply, Matrix.neg_apply, invDiagPart_def, Matrix.diagonal_mul, mul_assoc,
    posWeightVec_mul_sign_mul_transition hA, neg_div, div_eq_inv_mul]

/-- The literal-weight $\eta$-jump path expectation equals the unsigned Volterra iterate
$\mat{H}^\eta (E_\alpha(\mat{D} t^\alpha) \vec{u})$ (`sections/method.tex:75-91`). -/
theorem literalJumpContrib_eq_iterate_volterraOp {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1)
    {A : Matrix n n ℝ} (hA : HasNegDiag A) (u : n → ℝ) (η : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    literalJumpContrib α A u η t =
      (volterraOp α A)^[η] (fun τ k ↦ mlSurvival α (A k k) τ * u k) t := by
  ext i
  rw [literalJumpContrib_def, weightedPathExpectation_eq_convIter hα hA _ u η ht i,
    literal_kernel_eq, iterate_volterraOp_eq_convIter]

/-- Display equation (16) (`sections/method.tex:87`): the repaired positive-weight $\eta$-jump
contribution satisfies $\boldsymbol{\nu}^{(\eta)}(t) = (-1)^\eta \mat{H}^\eta (E_\alpha(\mat{D}
t^\alpha) \vec{u})$. -/
theorem posJumpContrib_eq_neg_one_pow_iterate_volterraOp {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1)
    {A : Matrix n n ℝ} (hA : HasNegDiag A) (u : n → ℝ) (η : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    posJumpContrib α A u η t =
      (-1 : ℝ) ^ η • (volterraOp α A)^[η] (fun τ k ↦ mlSurvival α (A k k) τ * u k) t := by
  ext i
  rw [posJumpContrib_def, weightedPathExpectation_eq_convIter hα hA _ u η ht i,
    pos_kernel_eq hA, convIter_neg_kernel, ← iterate_volterraOp_eq_convIter, Pi.smul_apply,
    smul_eq_mul]

/-- Repaired probabilistic representation $\vec{y}(t) = \sum_{\eta = 0}^\infty
\boldsymbol{\nu}^{(\eta)}(t)$ using the positive-rate jump weights $r_i^+$
(`sections/method.tex:36, 95`). -/
noncomputable def repairedProbRep (α : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) (t : ℝ) (i : n) : ℝ :=
  ∑' η : ℕ, posJumpContrib α A u η t i

lemma repairedProbRep_def (α : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) (t : ℝ) :
    repairedProbRep α A u t = fun i ↦ ∑' η : ℕ, posJumpContrib α A u η t i := by
  rfl

@[simp]
lemma repairedProbRep_apply (α : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) (t : ℝ) (i : n) :
    repairedProbRep α A u t i = ∑' η : ℕ, posJumpContrib α A u η t i := by
  rfl

/-- Literal probabilistic representation from display equation (10) (`\label{prob_rep}`,
`sections/method.tex:36`) using the literal weight vector $r_i = (\sum_j |m_{ij}|) / d_i$. -/
noncomputable def literalProbRep (α : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) (t : ℝ) (i : n) : ℝ :=
  ∑' η : ℕ, literalJumpContrib α A u η t i

lemma literalProbRep_def (α : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) (t : ℝ) :
    literalProbRep α A u t = fun i ↦ ∑' η : ℕ, literalJumpContrib α A u η t i := by
  rfl

@[simp]
lemma literalProbRep_apply (α : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) (t : ℝ) (i : n) :
    literalProbRep α A u t i = ∑' η : ℕ, literalJumpContrib α A u η t i := by
  rfl

private lemma repairedProbRep_eq_convSeries {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) (u : n → ℝ) {t : ℝ} (ht : 0 ≤ t) (i : n) :
    repairedProbRep α A u t i = convSeries α A (-(invDiagPart A * offDiagPart A)) u t i := by
  rw [repairedProbRep_apply, convSeries_def]
  refine tsum_congr fun η ↦ ?_
  rw [posJumpContrib_def, weightedPathExpectation_eq_convIter hα hA _ u η ht i, pos_kernel_eq hA]

private lemma literalProbRep_eq_convSeries {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) (u : n → ℝ) {t : ℝ} (ht : 0 ≤ t) (i : n) :
    literalProbRep α A u t i = convSeries α A (invDiagPart A * offDiagPart A) u t i := by
  rw [literalProbRep_apply, convSeries_def]
  refine tsum_congr fun η ↦ ?_
  rw [literalJumpContrib_def, weightedPathExpectation_eq_convIter hα hA _ u η ht i,
    literal_kernel_eq]

/-- Continuity of $t \mapsto \vec{y}(t)_i$ on $[0, \infty)$ for the repaired probabilistic
representation. -/
theorem continuousOn_repairedProbRep {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) (u : n → ℝ) (i : n) :
    ContinuousOn (fun t ↦ repairedProbRep α A u t i) (Ici 0) :=
  (continuousOn_convSeries hα (-(invDiagPart A * offDiagPart A)) hA u i).congr fun _ ht ↦
    repairedProbRep_eq_convSeries hα hA u ht i

/-- Volterra integral equation (19) (`sections/method.tex:99`):
$y_i(t) = E_\alpha(d_i t^\alpha) u_i - (\mat{H}\vec{y})(t)_i$. -/
theorem repairedProbRep_volterra_eq {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) (u : n → ℝ) {t : ℝ} (ht : 0 ≤ t) (i : n) :
    repairedProbRep α A u t i =
      mlSurvival α (A i i) t * u i - volterraOp α A (repairedProbRep α A u) t i := by
  rw [repairedProbRep_eq_convSeries hα hA u ht i,
    convSeries_renewal_eq hα (-(invDiagPart A * offDiagPart A)) hA u ht i, sub_eq_add_neg,
    volterraOp_apply, ← integral_neg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  rw [Matrix.mulVec, dotProduct]
  have hrhs : -(mlDensity α (A i i) s *
      ∑ l : n, (invDiagPart A * offDiagPart A) i l * repairedProbRep α A u (t - s) l) =
      mlDensity α (A i i) s *
        ∑ l : n, (-(invDiagPart A * offDiagPart A)) i l * repairedProbRep α A u (t - s) l := by
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.neg_apply, neg_mul]
  rw [hrhs]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [repairedProbRep_eq_convSeries hα hA u (sub_nonneg.mpr hs.2) l]

/-- Laplace-domain linear system for the repaired probabilistic representation
(`sections/method.tex:105-112`): for all sufficiently large $s$,
$(s^\alpha \mat{I} - \mat{A}) \hat{\vec{y}}(s) = s^{\alpha - 1} \vec{u}$. -/
theorem realLaplaceTransform_repairedProbRep_eq {α s₀ s : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1)
    {A : Matrix n n ℝ} (hA : HasNegDiag A) (hs₀ : 0 ≤ s₀) (hdomA : ∀ i : n, -A i i ≤ s₀ ^ α)
    (hdomK : ∀ i : n, ((-A i i) / (-A i i + s₀ ^ α)) *
      (∑ l : n, |(invDiagPart A * offDiagPart A) i l|) ≤ 1 / 2)
    (u : n → ℝ) (hs : s₀ < s) :
    (s ^ α • (1 : Matrix n n ℝ) - A).mulVec
        (fun j ↦ realLaplaceTransform (fun t ↦ repairedProbRep α A u t j) s) =
      s ^ (α - 1) • u := by
  have hs_pos : 0 < s := lt_of_le_of_lt hs₀ hs
  have hs_dom : ∀ i : n, |A i i| < s ^ α := fun i ↦ by
    rw [abs_of_neg ((hasNegDiag_iff A).mp hA i)]
    exact lt_of_le_of_lt (hdomA i) (Real.rpow_lt_rpow hs₀ hs hα.1)
  have hdomNeg : ∀ i : n, ((-A i i) / (-A i i + s₀ ^ α)) *
      (∑ l : n, |(-(invDiagPart A * offDiagPart A)) i l|) ≤ 1 / 2 := by
    intro i
    simpa only [Matrix.neg_apply, abs_neg] using hdomK i
  have hlap_congr : ∀ j : n,
      realLaplaceTransform (fun t ↦ repairedProbRep α A u t j) s =
        realLaplaceTransform (fun t ↦ convSeries α A (-(invDiagPart A * offDiagPart A)) u t j) s :=
    fun j ↦ by
      rw [realLaplaceTransform_def, realLaplaceTransform_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [repairedProbRep_eq_convSeries hα hA u (mem_Ioi.mp ht).le j]
  ext i
  have hlap := realLaplaceTransform_convSeries_eq hα (-(invDiagPart A * offDiagPart A)) hA hs₀
    hdomA hdomNeg u hs i
  simp_rw [← hlap_congr] at hlap
  have hd_ne : A i i ≠ 0 := ((hasNegDiag_iff A).mp hA i).ne
  have hsα_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs_pos α
  have hden : 0 < s ^ α - A i i := by linarith [neg_pos.mpr ((hasNegDiag_iff A).mp hA i)]
  have hsurv : realLaplaceTransform (mlSurvival α (A i i)) s = s ^ (α - 1) / (s ^ α - A i i) := by
    rw [realLaplaceTransform_mlSurvival hα.1 hs_pos (hs_dom i), Real.rpow_sub hs_pos,
      Real.rpow_neg hs_pos.le, Real.rpow_one]
    have hden2 : 1 - A i i * (s ^ α)⁻¹ ≠ 0 := by
      intro h0
      have h1 := congrArg (· * s ^ α) h0
      simp only [sub_mul, one_mul, zero_mul, mul_assoc, inv_mul_cancel₀ hsα_pos.ne', mul_one] at h1
      linarith
    field_simp [hs_pos.ne', hsα_pos.ne', hden.ne', hden2]
  have hdens : realLaplaceTransform (mlDensity α (A i i)) s = (-A i i) / (s ^ α - A i i) := by
    rw [realLaplaceTransform_mlDensity_uncond hα ((hasNegDiag_iff A).mp hA i) hs_pos.le]
    congr 1
    ring
  rw [hsurv, hdens] at hlap
  have hmul : (s ^ α - A i i) * realLaplaceTransform (fun t ↦ repairedProbRep α A u t i) s =
      s ^ (α - 1) * u i +
        ∑ l : n, offDiagPart A i l *
          realLaplaceTransform (fun t ↦ repairedProbRep α A u t l) s := by
    rw [hlap, mul_add]
    have h1 : (s ^ α - A i i) * (s ^ (α - 1) / (s ^ α - A i i) * u i) = s ^ (α - 1) * u i := by
      field_simp [hden.ne']
    have h2 : (s ^ α - A i i) * ((-A i i) / (s ^ α - A i i) *
        ∑ l : n, (-(invDiagPart A * offDiagPart A)) i l *
          realLaplaceTransform (fun t ↦ repairedProbRep α A u t l) s) =
        ∑ l : n, offDiagPart A i l *
          realLaplaceTransform (fun t ↦ repairedProbRep α A u t l) s := by
      rw [← mul_assoc, mul_div_cancel₀ _ hden.ne', Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.neg_apply, invDiagPart_def, Matrix.diagonal_mul]
      field_simp [hd_ne]
    rw [h1, h2]
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hrow : ∑ j : n, (s ^ α • (1 : Matrix n n ℝ) - A) i j *
      realLaplaceTransform (fun t ↦ repairedProbRep α A u t j) s =
      (s ^ α - A i i) * realLaplaceTransform (fun t ↦ repairedProbRep α A u t i) s -
        ∑ j : n, offDiagPart A i j *
          realLaplaceTransform (fun t ↦ repairedProbRep α A u t j) s := by
    have hsplit : ∀ j : n, (s ^ α • (1 : Matrix n n ℝ) - A) i j =
        (if i = j then s ^ α - A i i else 0) - offDiagPart A i j := by
      intro j
      by_cases hij : i = j
      · subst hij
        simp [offDiagPart_apply_self]
      · simp [hij, offDiagPart_apply_ne]
    simp_rw [hsplit, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [hrow, hmul, add_sub_cancel_right]

private lemma hasSum_mittagLefflerOne_entry {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ) (i j : n) :
    HasSum (fun k : ℕ ↦ (Real.Gamma (α * k + 1))⁻¹ * (A ^ k) i j)
      ((NormedSpace.mittagLefflerOne α A) i j) := by
  have hmap := (Matrix.hasSum_mittagLefflerOne hα A).map
    (AddMonoidHom.mk' (fun M : Matrix n n ℝ ↦ M i j) fun _ _ ↦ rfl)
    (continuous_id.matrix_elem i j)
  exact hmap.congr_fun fun k ↦ rfl

private lemma hasSum_fractionalRateSolution_entry {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ)
    (u : n → ℝ) (t : ℝ) (i : n) :
    HasSum (fun k : ℕ ↦ (Real.Gamma (α * k + 1))⁻¹ * ((t ^ α • A) ^ k).mulVec u i)
      (fractionalRateSolution α A u t i) := by
  rw [fractionalRateSolution_apply, Matrix.mulVec, dotProduct]
  have hterm : ∀ j : n,
      HasSum (fun k : ℕ ↦ ((Real.Gamma (α * k + 1))⁻¹ * ((t ^ α • A) ^ k) i j) * u j)
        ((NormedSpace.mittagLefflerOne α (t ^ α • A)) i j * u j) :=
    fun j ↦ (hasSum_mittagLefflerOne_entry hα (t ^ α • A) i j).mul_right (u j)
  have hsum := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  refine hsum.congr_fun fun k ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma continuousOn_fractionalRateSolution {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ)
    (u : n → ℝ) (i : n) :
    ContinuousOn (fun t ↦ fractionalRateSolution α A u t i) (Ici 0) := by
  let R : ℝ := 1 + ∑ p : n, ∑ q : n, |A p q|
  have hR : 0 ≤ R := by
    have : 0 ≤ ∑ p : n, ∑ q : n, |A p q| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hentry : ∀ j : n,
      ContinuousOn (fun t : ℝ ↦ (NormedSpace.mittagLefflerOne α (t ^ α • A)) i j) (Ici 0) := by
    intro j t₀ ht₀
    have hcont_Icc : ContinuousOn (fun t : ℝ ↦ (NormedSpace.mittagLefflerOne α (t ^ α • A)) i j)
        (Icc 0 (t₀ + 1)) := by
      have hterm_eq : ∀ t : ℝ, (NormedSpace.mittagLefflerOne α (t ^ α • A)) i j =
          ∑' k : ℕ, (Real.Gamma (α * k + 1))⁻¹ * (t ^ α) ^ k * (A ^ k) i j := by
        intro t
        rw [← (hasSum_mittagLefflerOne_entry hα (t ^ α • A) i j).tsum_eq]
        refine tsum_congr fun k ↦ ?_
        rw [smul_pow, Matrix.smul_apply, smul_eq_mul, mul_assoc]
      have hcont_unif : Continuous (fun t : Icc (0 : ℝ) (t₀ + 1) ↦
          (NormedSpace.mittagLefflerOne α (t.1 ^ α • A)) i j) := by
        simp_rw [hterm_eq]
        refine continuous_tsum
          (f := fun (k : ℕ) (t : Icc (0 : ℝ) (t₀ + 1)) ↦
            (Real.Gamma (α * k + 1))⁻¹ * (t.1 ^ α) ^ k * (A ^ k) i j)
          (u := fun k : ℕ ↦ (R * (t₀ + 1) ^ α) ^ k / Real.Gamma (α * k + 1)) ?_ ?_ ?_
        · intro k
          have hval : Continuous fun t : Icc (0 : ℝ) (t₀ + 1) ↦ (t.1 : ℝ) := continuous_subtype_val
          exact (continuous_const.mul ((hval.rpow_const fun _ ↦ Or.inr hα.le).pow k)).mul
            continuous_const
        · have hsum := (Real.hasSum_mittagLeffler hα 1 (R * (t₀ + 1) ^ α)).summable
          simpa using hsum
        · intro k t
          have ht0 : 0 ≤ t.1 := t.2.1
          have ht1 : t.1 ≤ t₀ + 1 := t.2.2
          have hG : 0 < Real.Gamma (α * k + 1) := Real.Gamma_pos_of_pos (by positivity)
          have hpow : t.1 ^ α ≤ (t₀ + 1) ^ α := Real.rpow_le_rpow ht0 ht1 hα.le
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos hG,
            abs_of_nonneg (pow_nonneg (Real.rpow_nonneg ht0 α) k), div_eq_inv_mul, mul_pow]
          calc (Real.Gamma (α * k + 1))⁻¹ * (t.1 ^ α) ^ k * |(A ^ k) i j|
              ≤ (Real.Gamma (α * k + 1))⁻¹ * ((t₀ + 1) ^ α) ^ k * R ^ k := by
                have ht₀1 : 0 ≤ t₀ + 1 := by linarith [mem_Ici.mp ht₀]
                gcongr
                exact Matrix.mittagLeffler_entry_pow_le A k i j
            _ = (Real.Gamma (α * k + 1))⁻¹ * (R ^ k * ((t₀ + 1) ^ α) ^ k) := by ring
      exact continuousOn_iff_continuous_domRestrict.mpr hcont_unif
    have hnhds : Icc 0 (t₀ + 1) ∈ 𝓝[Ici (0 : ℝ)] t₀ := by
      have hupper : Iio (t₀ + 1) ∈ 𝓝 t₀ := Iio_mem_nhds (by linarith)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hupper] with t ht1 ht2
      exact ⟨ht1, ht2.le⟩
    exact (hcont_Icc t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin hnhds
  have hfun : (fun t ↦ fractionalRateSolution α A u t i) =
      fun t ↦ ∑ j : n, (NormedSpace.mittagLefflerOne α (t ^ α • A)) i j * u j := by
    ext t
    simp [fractionalRateSolution_apply, Matrix.mulVec, dotProduct]
  rw [hfun]
  exact continuousOn_sum_finset Finset.univ fun j _ ↦ (hentry j).mul continuousOn_const

private lemma laplace_fractionalRateSolution_eq_neumann {α s : ℝ} (hα : 0 < α)
    (A : Matrix n n ℝ) (u : n → ℝ) (hs : 0 < s)
    (hR : 1 + ∑ p : n, ∑ q : n, |A p q| < s ^ α) :
    let B : Matrix n n ℝ := Matrix.of fun i j ↦ ∑' k : ℕ, (s ^ (-α)) ^ k * (A ^ k) i j
    (∀ i : n, IntegrableOn (fun t ↦ Real.exp (-s * t) * fractionalRateSolution α A u t i) (Ioi 0)) ∧
      (∀ i : n, realLaplaceTransform (fun t ↦ fractionalRateSolution α A u t i) s =
        ((s⁻¹ • B).mulVec u) i) ∧
      (s ^ (-α) • B) * (s ^ α • (1 : Matrix n n ℝ) - A) = 1 := by
  let R : ℝ := 1 + ∑ p : n, ∑ q : n, |A p q|
  have hR_pos : 0 < R := by
    have : 0 ≤ ∑ p : n, ∑ q : n, |A p q| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hsα_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hq : R / s ^ α < 1 := (div_lt_one hsα_pos).mpr hR
  let B : Matrix n n ℝ := Matrix.of fun i j ↦ ∑' k : ℕ, (s ^ (-α)) ^ k * (A ^ k) i j
  have hB_summable : ∀ i j : n, Summable fun k : ℕ ↦ (s ^ (-α)) ^ k * (A ^ k) i j := by
    intro i j
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (f := fun k ↦ (R / s ^ α) ^ k)
      (fun k ↦ ?_) (summable_geometric_of_lt_one (by positivity) hq)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (Real.rpow_nonneg hs.le _) k),
      Real.rpow_neg hs.le, div_eq_inv_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (Matrix.mittagLeffler_entry_pow_le A k i j) (by positivity)
  have hentry_int : ∀ i j : n,
      IntegrableOn (fun t ↦ Real.exp (-s * t) * (NormedSpace.mittagLefflerOne α (t ^ α • A)) i j)
        (Ioi 0) ∧
      realLaplaceTransform (fun t ↦ (NormedSpace.mittagLefflerOne α (t ^ α • A)) i j) s =
        s⁻¹ * B i j := by
    intro i j
    have hdom : IntegrableOn (fun t ↦ Real.exp (-s * t) * Real.mittagLefflerOne α (R * t ^ α))
        (Ioi 0) :=
      Real.integrableOn_exp_neg_mul_mittagLefflerOne hα hs (by rwa [abs_of_pos hR_pos])
    have hint_ij : IntegrableOn
        (fun t ↦ Real.exp (-s * t) * (NormedSpace.mittagLefflerOne α (t ^ α • A)) i j) (Ioi 0) := by
      refine Integrable.mono' hdom ?_ ?_
      · exact ((Continuous.continuousOn (by fun_prop)).mul
          ((continuousOn_fractionalRateSolution hα A (Pi.single j 1) i).congr fun t _ ↦ by
            simp [fractionalRateSolution_apply, Matrix.mulVec, dotProduct, Pi.single_apply])).mono
          Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hhas := hasSum_mittagLefflerOne_entry hα (t ^ α • A) i j
        have hml_sum := Real.hasSum_mittagLeffler hα 1 (R * t ^ α)
        rw [Real.mittagLefflerOne_def, ← hml_sum.tsum_eq, ← hhas.tsum_eq]
        have hterm_le : ∀ k : ℕ, ‖(Real.Gamma (α * k + 1))⁻¹ * ((t ^ α • A) ^ k) i j‖ ≤
            (R * t ^ α) ^ k / Real.Gamma (α * k + 1) := fun k ↦ by
          have hG : 0 < Real.Gamma (α * k + 1) := Real.Gamma_pos_of_pos (by positivity)
          rw [smul_pow, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_inv, abs_of_pos hG, abs_of_nonneg (pow_nonneg (Real.rpow_nonneg ht0 α) k),
            div_eq_inv_mul, mul_pow]
          calc (Real.Gamma (α * k + 1))⁻¹ * ((t ^ α) ^ k * |(A ^ k) i j|)
              ≤ (Real.Gamma (α * k + 1))⁻¹ * ((t ^ α) ^ k * R ^ k) := by
                gcongr
                exact Matrix.mittagLeffler_entry_pow_le A k i j
            _ = (Real.Gamma (α * k + 1))⁻¹ * (R ^ k * (t ^ α) ^ k) := by ring
        have hnorm_sum : Summable fun k : ℕ ↦
            ‖(Real.Gamma (α * k + 1))⁻¹ * ((t ^ α • A) ^ k) i j‖ :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hml_sum.summable
        calc |∑' k : ℕ, (Real.Gamma (α * k + 1))⁻¹ * ((t ^ α • A) ^ k) i j|
            ≤ ∑' k : ℕ, ‖(Real.Gamma (α * k + 1))⁻¹ * ((t ^ α • A) ^ k) i j‖ :=
              norm_tsum_le_tsum_norm hnorm_sum
          _ ≤ ∑' k : ℕ, (R * t ^ α) ^ k / Real.Gamma (α * k + 1) :=
              Summable.tsum_le_tsum hterm_le hnorm_sum hml_sum.summable
    refine ⟨hint_ij, ?_⟩
    let F : ℕ → ℝ → ℝ := fun k t ↦
      Real.exp (-s * t) * ((Real.Gamma (α * k + 1))⁻¹ * (t ^ α) ^ k * (A ^ k) i j)
    have hF_eq : ∀ k : ℕ, ∀ t ∈ Ioi (0 : ℝ),
        F k t = ((Real.Gamma (α * k + 1))⁻¹ * (A ^ k) i j) *
          (t ^ (α * k + 1 - 1) * Real.exp (-(s * t))) := by
      intro k t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      dsimp only [F]
      rw [← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht0.le, add_sub_cancel_right, neg_mul]
      ring
    have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioi 0)) := by
      intro k
      have hpos : 0 < α * (k : ℝ) + 1 := by positivity
      have hscale : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (s * t) ^ (α * k + 1 - 1))
          (Ioi 0) :=
        ((integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u) * u ^ (α * k + 1 - 1))
          0 hs).mpr (by simpa [mul_zero] using Real.GammaIntegral_convergent hpos)).congr_fun
          (fun t _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
      have hbase : IntegrableOn (fun t : ℝ ↦ t ^ (α * k + 1 - 1) * Real.exp (-(s * t)))
          (Ioi 0) := by
        have hmul : IntegrableOn (fun t : ℝ ↦ s ^ (-(α * k + 1 - 1)) *
            (Real.exp (-s * t) * (s * t) ^ (α * k + 1 - 1))) (Ioi 0) :=
          hscale.const_mul (s ^ (-(α * k + 1 - 1)))
        refine hmul.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
        dsimp only
        have hs_c : s ^ (-(α * k + 1 - 1)) * s ^ (α * k + 1 - 1) = 1 := by
          rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
        rw [Real.mul_rpow hs.le (mem_Ioi.mp ht).le, neg_mul]
        linear_combination t ^ (α * k + 1 - 1) * Real.exp (-(s * t)) * hs_c
      have hconst : IntegrableOn (fun t : ℝ ↦ ((Real.Gamma (α * k + 1))⁻¹ * (A ^ k) i j) *
          (t ^ (α * k + 1 - 1) * Real.exp (-(s * t)))) (Ioi 0) :=
        hbase.const_mul _
      exact hconst.congr_fun (fun t ht ↦ (hF_eq k t ht).symm) measurableSet_Ioi
    have hF_val : ∀ k : ℕ, ∫ t in Ioi (0 : ℝ), F k t = s⁻¹ * ((s ^ (-α)) ^ k * (A ^ k) i j) := by
      intro k
      have hpos : 0 < α * (k : ℝ) + 1 := by positivity
      have hG : Real.Gamma (α * k + 1) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
      rw [setIntegral_congr_fun measurableSet_Ioi (hF_eq k), integral_const_mul,
        Real.integral_rpow_mul_exp_neg_mul_Ioi hpos hs, one_div, Real.inv_rpow hs.le,
        Real.rpow_add hs, Real.rpow_one, Real.rpow_mul hs.le, Real.rpow_natCast,
        Real.rpow_neg hs.le, inv_pow]
      field_simp [hG, hs.ne', (pow_pos hsα_pos k).ne']
    have hF_norm : Summable fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖F k t‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (f := fun k ↦ s⁻¹ * (R / s ^ α) ^ k) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (by positivity) hq).mul_left _)
      have hpos : 0 < α * (k : ℝ) + 1 := by positivity
      have hG : 0 < Real.Gamma (α * k + 1) := Real.Gamma_pos_of_pos hpos
      have hnorm_eq : ∫ t in Ioi (0 : ℝ), ‖F k t‖ =
          ((Real.Gamma (α * k + 1))⁻¹ * |(A ^ k) i j|) *
            ∫ t in Ioi (0 : ℝ), t ^ (α * k + 1 - 1) * Real.exp (-(s * t)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have ht0 : 0 < t := mem_Ioi.mp ht
        rw [Real.norm_eq_abs, hF_eq k t ht, abs_mul, abs_mul, abs_inv, abs_of_pos hG,
          abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.exp_pos _))]
      rw [hnorm_eq, Real.integral_rpow_mul_exp_neg_mul_Ioi hpos hs, one_div, Real.inv_rpow hs.le,
        Real.rpow_add hs, Real.rpow_one, Real.rpow_mul hs.le, Real.rpow_natCast, div_pow]
      have heq_s : (Real.Gamma (α * k + 1))⁻¹ * |(A ^ k) i j| *
          (((s ^ α) ^ k * s)⁻¹ * Real.Gamma (α * k + 1)) =
          s⁻¹ * (|(A ^ k) i j| / (s ^ α) ^ k) := by
        field_simp [hG.ne', hs.ne', (pow_pos hsα_pos k).ne']
      rw [heq_s]
      gcongr
      exact Matrix.mittagLeffler_entry_pow_le A k i j
    have htsum := hasSum_integral_of_summable_integral_norm hF_int hF_norm
    rw [realLaplaceTransform_def]
    have hpoint : ∀ t ∈ Ioi (0 : ℝ),
        Real.exp (-s * t) * (NormedSpace.mittagLefflerOne α (t ^ α • A)) i j =
          ∑' k : ℕ, F k t := by
      intro t _
      rw [← (hasSum_mittagLefflerOne_entry hα (t ^ α • A) i j).tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      simp only [F, smul_pow, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Ioi hpoint, ← htsum.tsum_eq]
    simp_rw [hF_val, tsum_mul_left]
    rfl
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · have hfun : (fun t ↦ Real.exp (-s * t) * fractionalRateSolution α A u t i) =
        fun t ↦ ∑ j : n, (Real.exp (-s * t) * (NormedSpace.mittagLefflerOne α (t ^ α • A)) i j) *
          u j := by
      ext t
      simp only [fractionalRateSolution_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun]
    exact integrable_sum_finset Finset.univ fun j _ ↦ (hentry_int i j).1.mul_const _
  · rw [realLaplaceTransform_def]
    have hfun : (fun t ↦ Real.exp (-s * t) * fractionalRateSolution α A u t i) =
        fun t ↦ ∑ j : n, (Real.exp (-s * t) * (NormedSpace.mittagLefflerOne α (t ^ α • A)) i j) *
          u j := by
      ext t
      simp only [fractionalRateSolution_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun, integral_sum_finset Finset.univ (fun j _ ↦ (hentry_int i j).1.mul_const _)]
    simp only [integral_mul_const, ← realLaplaceTransform_def, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hentry_int i j).2]
  · ext i j
    have hmul_A : (B * A) i j = ∑' k : ℕ, (s ^ (-α)) ^ k * (A ^ (k + 1)) i j := by
      rw [Matrix.mul_apply]
      have hterm : ∀ l : n, B i l * A l j = ∑' k : ℕ, ((s ^ (-α)) ^ k * (A ^ k) i l) * A l j :=
        fun l ↦ (tsum_mul_right).symm
      simp_rw [hterm]
      rw [← Summable.tsum_finsetSum fun l _ ↦ (hB_summable i l).mul_right (A l j)]
      refine tsum_congr fun k ↦ ?_
      rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have htele : B i j - s ^ (-α) * (B * A) i j = (1 : Matrix n n ℝ) i j := by
      rw [hmul_A, ← tsum_mul_left]
      have hshift : (∑' k : ℕ, s ^ (-α) * ((s ^ (-α)) ^ k * (A ^ (k + 1)) i j)) =
          ∑' k : ℕ, (s ^ (-α)) ^ (k + 1) * (A ^ (k + 1)) i j :=
        tsum_congr fun k ↦ by rw [pow_succ]; ring
      rw [hshift]
      have h0 : B i j = (1 : Matrix n n ℝ) i j +
          ∑' k : ℕ, (s ^ (-α)) ^ (k + 1) * (A ^ (k + 1)) i j := by
        change (∑' k : ℕ, (s ^ (-α)) ^ k * (A ^ k) i j) = _
        rw [(hB_summable i j).tsum_eq_zero_add, pow_zero, pow_zero, one_mul]
      linarith
    have hcancel : s ^ (-α) * s ^ α = 1 := by
      rw [Real.rpow_neg hs.le, inv_mul_cancel₀ hsα_pos.ne']
    rw [Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, hcancel, one_mul]
    exact htele

/-- **Repaired Theorem 1** (`\label{theorem1}`, `sections/method.tex:28-118`): for every
$0 < \alpha \le 1$, matrix $\mat{A}$ with negative diagonal (`HasNegDiag A`), initial vector
$\vec{u}$, and $t \ge 0$, the repaired positive-weight probabilistic representation
`repairedProbRep α A u t` equals the Mittag-Leffler solution
`fractionalRateSolution α A u t` ($= E_\alpha(\mat{A} t^\alpha) \vec{u}$). -/
theorem repairedProbRep_eq_fractionalRateSolution {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1)
    {A : Matrix n n ℝ} (hA : HasNegDiag A) (u : n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    repairedProbRep α A u t = fractionalRateSolution α A u t := by
  by_cases ht0 : t = 0
  · subst ht0
    ext i
    rw [repairedProbRep_eq_convSeries hα hA u (le_refl 0) i, convSeries_zero hα.1,
      fractionalRateSolution_zero hα.1]
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  obtain ⟨s₀, hs₀, hdomA, hdomK⟩ :=
    exists_conv_dominating_rate hα.1 A (invDiagPart A * offDiagPart A)
  let R : ℝ := 1 + ∑ p : n, ∑ q : n, |A p q|
  have hR_pos : 0 < R := by
    have : 0 ≤ ∑ p : n, ∑ q : n, |A p q| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let s₁ : ℝ := max (s₀ + 1) ((R + 1) ^ α⁻¹)
  have hs₁_gt_s₀ : s₀ < s₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs₁_pos : 0 < s₁ := lt_of_le_of_lt hs₀ hs₁_gt_s₀
  have hR_lt : ∀ s ≥ s₁, R < s ^ α := by
    intro s hs
    have hle : (R + 1) ^ α⁻¹ ≤ s := (le_max_right _ _).trans hs
    have hrpow : R + 1 ≤ s ^ α := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hle hα.1.le
      rwa [← Real.rpow_mul (by linarith), inv_mul_cancel₀ hα.1.ne', Real.rpow_one] at h1
    linarith
  have hlap_eq : ∀ s ≥ s₁, ∀ i : n,
      realLaplaceTransform (fun τ ↦ repairedProbRep α A u τ i) s =
        realLaplaceTransform (fun τ ↦ fractionalRateSolution α A u τ i) s := by
    intro s hs
    have hs_gt : s₀ < s := lt_of_lt_of_le hs₁_gt_s₀ hs
    have hs_pos : 0 < s := lt_of_le_of_lt hs₀ hs_gt
    have hsys := realLaplaceTransform_repairedProbRep_eq hα hA hs₀ hdomA hdomK u hs_gt
    obtain ⟨_, hfrac_lap, hleft_inv⟩ :=
      laplace_fractionalRateSolution_eq_neumann hα.1 A u hs_pos (hR_lt s hs)
    let B : Matrix n n ℝ := Matrix.of fun i j ↦ ∑' k : ℕ, (s ^ (-α)) ^ k * (A ^ k) i j
    have hvec : (fun j ↦ realLaplaceTransform (fun τ ↦ repairedProbRep α A u τ j) s) =
        (s⁻¹ • B).mulVec u := by
      calc (fun j ↦ realLaplaceTransform (fun τ ↦ repairedProbRep α A u τ j) s)
          = (1 : Matrix n n ℝ).mulVec _ := (Matrix.one_mulVec _).symm
        _ = ((s ^ (-α) • B) * (s ^ α • (1 : Matrix n n ℝ) - A)).mulVec _ := by rw [hleft_inv]
        _ = (s ^ (-α) • B).mulVec (s ^ (α - 1) • u) := by rw [← Matrix.mulVec_mulVec, hsys]
        _ = ((s ^ (-α) * s ^ (α - 1)) • B).mulVec u := by
            rw [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, Matrix.smul_mulVec, mul_comm]
        _ = (s⁻¹ • B).mulVec u := by
            congr 2
            rw [← Real.rpow_add hs_pos]
            have hexp : -α + (α - 1) = -1 := by ring
            rw [hexp, Real.rpow_neg_one]
    intro i
    rw [hfrac_lap i]
    exact congrFun hvec i
  ext i
  have hdomNeg : ∀ k : n, ((-A k k) / (-A k k + s₀ ^ α)) *
      (∑ l : n, |(-(invDiagPart A * offDiagPart A)) k l|) ≤ 1 / 2 := by
    intro k
    simpa only [Matrix.neg_apply, abs_neg] using hdomK k
  have hint_rep : IntegrableOn (fun τ ↦ Real.exp (-(s₁ * τ)) * repairedProbRep α A u τ i)
      (Ioi 0) :=
    (integrableOn_exp_neg_mul_of_exp_bound
      (continuousOn_repairedProbRep hα hA u i)
      (fun τ hτ ↦ by
        rw [repairedProbRep_eq_convSeries hα hA u hτ i]
        exact abs_convSeries_le hα (-(invDiagPart A * offDiagPart A)) hA hs₀ hdomNeg u hτ i)
      hs₁_gt_s₀).congr_fun
      (fun τ _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  have hint_frac : IntegrableOn (fun τ ↦ Real.exp (-(s₁ * τ)) * fractionalRateSolution α A u τ i)
      (Ioi 0) :=
    ((laplace_fractionalRateSolution_eq_neumann hα.1 A u hs₁_pos
      (hR_lt s₁ (le_refl _))).1 i).congr_fun
      (fun τ _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  exact eq_of_laplace_eq_of_continuousOn
    ((continuousOn_repairedProbRep hα hA u i).mono Ioi_subset_Ici_self)
    ((continuousOn_fractionalRateSolution hα.1 A u i).mono Ioi_subset_Ici_self)
    hint_rep hint_frac
    (fun s hs ↦ by
      have h := hlap_eq s hs i
      simp only [realLaplaceTransform_def, neg_mul] at h
      exact h) ht_pos

/-- Exact characterization of the literal weight $r_i = (\sum_j |m_{ij}|) / d_i$ from display
equation (8) (`\label{def.R}`, `sections/method.tex:22`): the literal probabilistic representation
`literalProbRep α A u t` computes the Mittag-Leffler solution for the off-diagonal sign-flipped
generator $\mat{D} - \mat{M}$ rather than $\mat{A} = \mat{D} + \mat{M}$. -/
theorem literalProbRep_eq_flipped {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) (u : n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    literalProbRep α A u t = fractionalRateSolution α (diagPart A - offDiagPart A) u t := by
  let A' : Matrix n n ℝ := diagPart A - offDiagPart A
  have hdiag' : ∀ i : n, A' i i = A i i := fun i ↦ by
    simp [A', diagPart_apply_self, offDiagPart_apply_self]
  have hA' : HasNegDiag A' := (hasNegDiag_iff A').mpr fun i ↦ by
    rw [hdiag' i]
    exact (hasNegDiag_iff A).mp hA i
  have hinv' : invDiagPart A' = invDiagPart A := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [invDiagPart_apply_self, hdiag' i]
    · simp [invDiagPart_apply_ne _ hij]
  have hoff' : offDiagPart A' = -offDiagPart A := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [offDiagPart_apply_self]
    · simp [A', offDiagPart_apply_ne _ hij, diagPart_apply_ne _ hij]
  have hkern' : -(invDiagPart A' * offDiagPart A') = invDiagPart A * offDiagPart A := by
    rw [hinv', hoff', Matrix.mul_neg, neg_neg]
  have heq : literalProbRep α A u t = repairedProbRep α A' u t := by
    ext i
    rw [literalProbRep_eq_convSeries hα hA u ht i,
      repairedProbRep_eq_convSeries hα hA' u ht i, hkern']
    have hiter : ∀ η : ℕ, ∀ τ : ℝ, ∀ k : n,
        convIter α A (invDiagPart A * offDiagPart A) u η τ k =
          convIter α A' (invDiagPart A * offDiagPart A) u η τ k := by
      intro η
      induction η with
      | zero =>
        intro τ k
        simp [convIter_zero, hdiag' k]
      | succ η ih =>
        intro τ k
        rw [convIter_succ, convIter_succ, hdiag' k]
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [ih]
    simp only [convSeries_def, hiter]
  rw [heq]
  exact repairedProbRep_eq_fractionalRateSolution hα hA' u ht

/-! ### Concrete Discrepancy Witnesses -/

/-- Concrete $2 \times 2$ counterexample to literal Theorem 1 (`\label{theorem1}`,
`sections/method.tex:22, 36`): for $\mat{A} = \begin{pmatrix} -1 & 1 \\ 1 & -1 \end{pmatrix}$,
$\vec{u} = (1, 1)^T$, $\alpha = 1$, $t = 1$, the standing hypotheses `HasNegDiag A` and
`HasNonzeroOffDiag A` both hold, yet `literalProbRep 1 A u 1 0 = Real.exp (-2)` while
`fractionalRateSolution 1 A u 1 0 = 1`. -/
theorem literalProbRep_ne_fractionalRateSolution_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![1, -1]]
    let u : Fin 2 → ℝ := ![1, 1]
    HasNegDiag A ∧ HasNonzeroOffDiag A ∧
      literalProbRep 1 A u 1 0 = Real.exp (-2) ∧
      fractionalRateSolution 1 A u 1 0 = 1 ∧
      literalProbRep 1 A u 1 0 ≠ fractionalRateSolution 1 A u 1 0 := by
  intro A u
  have hA : HasNegDiag A := (hasNegDiag_iff A).mpr fun i ↦ by
    fin_cases i <;> norm_num [A]
  have hM : HasNonzeroOffDiag A := (hasNonzeroOffDiag_iff A).mpr fun i ↦ by
    fin_cases i <;> simp [A, offDiagRowSum_def, Fin.sum_univ_two, offDiagPart_def, diagPart_def]
  have hAu : A.mulVec u = 0 := by
    ext i
    fin_cases i <;> simp [A, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hApow : ∀ k : ℕ, (A ^ k).mulVec u = if k = 0 then u else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k _ =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hAu, Matrix.mulVec_zero]
      simp
  have hfrac : fractionalRateSolution 1 A u 1 0 = 1 := by
    rw [← (hasSum_fractionalRateSolution_entry zero_lt_one A u 1 0).tsum_eq, tsum_eq_single 0]
    · simp [u]
    · intro k hk
      simp [Real.rpow_one, one_smul, hApow k, hk]
  let A' : Matrix (Fin 2) (Fin 2) ℝ := diagPart A - offDiagPart A
  have hA'u : A'.mulVec u = (-2 : ℝ) • u := by
    ext i
    fin_cases i <;>
      simp [A', A, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, diagPart_def,
        offDiagPart_def] <;>
      norm_num
  have hA'pow : ∀ k : ℕ, (A' ^ k).mulVec u = (-2 : ℝ) ^ k • u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hA'u, Matrix.mulVec_smul, ih, smul_smul, pow_succ]
      ring_nf
  have hlit : literalProbRep 1 A u 1 0 = Real.exp (-2) := by
    have heq := congrFun (literalProbRep_eq_flipped (⟨zero_lt_one, le_refl 1⟩ : (1 : ℝ) ∈ Ioc 0 1)
      hA u zero_le_one) 0
    rw [heq]
    change fractionalRateSolution 1 A' u 1 0 = Real.exp (-2)
    rw [← (hasSum_fractionalRateSolution_entry zero_lt_one A' u 1 0).tsum_eq]
    have hexp := (Real.hasSum_mittagLeffler zero_lt_one 1 (-2)).tsum_eq
    rw [← Real.mittagLefflerOne_def, Real.mittagLefflerOne_one] at hexp
    rw [← hexp]
    refine tsum_congr fun k ↦ ?_
    simp only [Real.rpow_one, one_smul, one_mul, hA'pow k, Pi.smul_apply, smul_eq_mul, u,
      Matrix.cons_val_zero, mul_one, div_eq_inv_mul]
  have hne : Real.exp (-2) ≠ 1 := by
    have hlt : Real.exp (-2) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at hlt
    exact hlt.ne
  exact ⟨hA, hM, hlit, hfrac, by rw [hlit, hfrac]; exact hne⟩

/-- Discrepancy witness for general $\beta \ne 1$ in `sections/method.tex:8`: at $\alpha = 1$,
$\beta = 3$, $t = 0$, the probabilistic representation evaluates to $E_1(0) u_0 = 1$, whereas
$E_{1, 3}(0) u_0 = 1 / \Gamma(3) = 1 / 2 \ne 1$. -/
theorem mittagLefflerAction_beta_ne_one_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![1, -1]]
    let u : Fin 2 → ℝ := ![1, 1]
    repairedProbRep 1 A u 0 0 = 1 ∧
      mittagLefflerAction 1 3 A u 0 0 = 1 / 2 ∧
      repairedProbRep 1 A u 0 0 ≠ mittagLefflerAction 1 3 A u 0 0 := by
  intro A u
  have hA : HasNegDiag A := (hasNegDiag_iff A).mpr fun i ↦ by
    fin_cases i <;> norm_num [A]
  have hrep : repairedProbRep 1 A u 0 0 = 1 := by
    have h := congrFun (repairedProbRep_eq_fractionalRateSolution
      (⟨zero_lt_one, le_refl 1⟩ : (1 : ℝ) ∈ Ioc 0 1) hA u (le_refl 0)) 0
    rw [h, fractionalRateSolution_zero zero_lt_one]
    rfl
  have hact : mittagLefflerAction 1 3 A u 0 0 = 1 / 2 := by
    rw [mittagLefflerAction_apply, Real.zero_rpow one_ne_zero, zero_smul,
      NormedSpace.mittagLeffler_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul]
    have hG3 : Real.Gamma (3 : ℝ) = 2 := by
      have h : Real.Gamma ((2 : ℕ) + 1 : ℝ) = ((2 : ℕ).factorial : ℝ) :=
        Real.Gamma_nat_eq_factorial 2
      have h3 : ((2 : ℕ) + 1 : ℝ) = 3 := by norm_num
      have h2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
      rwa [h3, h2] at h
    rw [hG3]
    norm_num [u]
  exact ⟨hrep, hact, by rw [hrep, hact]; norm_num⟩

end Theorem1

end Papers.arxiv_2303_15458
