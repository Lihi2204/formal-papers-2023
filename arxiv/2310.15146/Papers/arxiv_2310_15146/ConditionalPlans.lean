module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kosmas, Özlem Ergun, "When Should
   the FDA Inspect Pharmaceutical Manufacturing Facilities to Better Mitigate Drug Shortages?",
   arXiv:2310.15146 (v1), https://arxiv.org/abs/2310.15146. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15146.Model

/-!
# Structural Analysis and Sensitivity of Conditional Inspection Plans

This module formalizes the structural monotonicity, threshold optimality, unimodality, and
penalty-parameter sensitivity analysis of conditional inspection plans from Daniel Kosmas and
Özlem Ergun, *When Should the FDA Inspect Pharmaceutical Manufacturing Facilities to Better
Mitigate Drug Shortages?* (`arXiv:2310.15146v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.15146».baseSSMScore`,
  `Papers.«arxiv-2310.15146».baseSSMScore_beliefAt_eq`,
  `Papers.«arxiv-2310.15146».antitoneOn_baseSSMScore_beliefAt`: one-step urgency score
  $V^t(b^t, (ni, i)) - V^t(b^t, (i))$ for integration with the FDA Site Selection Model (SSM)
  and its antitonicity over time under monotone disruption probabilities.
- `Papers.«arxiv-2310.15146».survivalProb`,
  `Papers.«arxiv-2310.15146».baseValueRec_succ_sub`: survival-weighted telescoping identity
  relating adjacent conditional plan values to the future SSM score.
- `Papers.«arxiv-2310.15146».baseValueRec_ge_succ_time`,
  `Papers.«arxiv-2310.15146».lemma_timeinc_forward`,
  `Papers.«arxiv-2310.15146».baseValueRec_le_pred_time`,
  `Papers.«arxiv-2310.15146».lemma_timeinc_backward`: forward and backward time propagation of
  pairwise preferences between adjacent conditional plans $\sigma^t_j$ and $\sigma^t_{j+1}$.
- `Papers.«arxiv-2310.15146».baseValueRec_antitone_of_inspect_ge`,
  `Papers.«arxiv-2310.15146».theorem_nii`,
  `Papers.«arxiv-2310.15146».corollary_nii`,
  `Papers.«arxiv-2310.15146».horizonBaseValue_le_zero_of_inspect_ge`,
  `Papers.«arxiv-2310.15146».inspect_ge_of_le_time`: immediate-inspection dominance and reduction
  of optimal stopping to the two-plan comparison between $(i)$ and $(ni, i)$.
- `Papers.«arxiv-2310.15146».corollary_structure`,
  `Papers.«arxiv-2310.15146».corollary_structure_horizon`,
  `Papers.«arxiv-2310.15146».optimal_waitSteps_iff_neighbors`: unimodal structure of conditional
  plan values around an optimal wait duration and equivalence between global optimality and local
  neighbor optimality.
- `Papers.«arxiv-2310.15146».pathFactorSum`,
  `Papers.«arxiv-2310.15146».pathFactorGap`,
  `Papers.«arxiv-2310.15146».sensitivity_earlier_perturbation_iff`,
  `Papers.«arxiv-2310.15146».stepReward_le_of_disruption_le`,
  `Papers.«arxiv-2310.15146».sensitivity_no_later_iff`,
  `Papers.«arxiv-2310.15146».sensitivity_no_earlier_iff`,
  `Papers.«arxiv-2310.15146».InSensitivityPolytope`,
  `Papers.«arxiv-2310.15146».inSensitivityPolytope_iff_optimal`: exact linear inequalities in the
  penalty parameters $(d, c)$ and perturbations $(\delta, \gamma)$ characterizing when a target
  inspection time is optimal.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.15146v1`):

- Section 4 (`\label{sec:vf}`, lines 218–253) and Appendix B (`\label{app:pfvar}`, lines 874–949):
  - SSM urgency score and monotonicity (lines 220–244): `baseSSMScore`,
    `baseSSMScore_beliefAt_eq`, `antitoneOn_baseSSMScore_beliefAt`.
  - Lemma 1 (`\label{lm:timeinc}`, lines 224–227, proof lines 874–926):
    `baseValueRec_ge_succ_time`, `lemma_timeinc_forward`, `baseValueRec_le_pred_time`,
    `lemma_timeinc_backward`.
  - Theorem 2 (`\label{thrm:nii}`, lines 231–234, proof lines 929–948):
    `baseValueRec_antitone_of_inspect_ge`, `theorem_nii`.
  - Corollary 1 (`\label{cor:nii}`, lines 238–243): `corollary_nii`,
    `horizonBaseValue_le_zero_of_inspect_ge`, `horizonBaseValue_plan_le_immediatePlan`,
    `inspect_ge_of_le_time`.
  - Corollary 2 (`\label{cor:structure}`, lines 246–249): `survivalProb`, `baseValueRec_succ_sub`,
    `corollary_structure`, `corollary_structure_horizon`.
- Appendix C (`\label{app:sens}`, lines 1091–1131):
  `pathFactorSum`, `pathFactorGap`, `sensitivity_earlier_perturbation_iff`,
  `stepReward_le_of_disruption_le`, `optimal_waitSteps_iff_neighbors`, `sensitivity_no_later_iff`,
  `sensitivity_no_earlier_iff`, `InSensitivityPolytope`, `inSensitivityPolytope_iff_optimal`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2310_15146

/-! ### SSM urgency score and survival-weighted value differences -/

/-- One-step Site Selection Model (SSM) inspection urgency score
$V(b, (ni, i)) - V(b, (i))$ comparing waiting one operating period against inspecting
immediately from operational belief `b`. Decreasing values indicate greater urgency to inspect. -/
noncomputable def baseSSMScore (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (b : OpState → ℝ) : ℝ :=
  baseValueRec P d c b 1 - baseValueRec P d c b 0

lemma baseSSMScore_def (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ) (b : OpState → ℝ) :
    baseSSMScore P d c b = baseValueRec P d c b 1 - baseValueRec P d c b 0 := rfl

/-- Explicit observation-probability formula $P[(nr)] - P[(dr)] d - P[(cr)] c$ for the one-step
SSM urgency score at operational belief `b`. -/
@[simp, grind =]
lemma baseSSMScore_eq (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ) (b : OpState → ℝ) :
    baseSSMScore P d c b = probNR P b - probDR P b * d - probCR P b * c := by
  rw [baseSSMScore_def, baseValueRec_succ, baseValueRec_zero, baseValueRec_zero, mul_one]
  ring

/-- Along the filtered operational belief trajectory $b^t$, the SSM urgency score equals
$P[(nr)]^{t+1} - P[(dr)]^{t+1} d - P[(cr)]^{t+1} c$. -/
lemma baseSSMScore_beliefAt_eq (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (b₁ : OpState → ℝ) (t : ℕ) :
    baseSSMScore P d c (beliefAt P b₁ t) =
      obsProbNR P b₁ (t + 1) - obsProbDR P b₁ (t + 1) * d - obsProbCR P b₁ (t + 1) * c := by
  rw [baseSSMScore_eq, obsProbNR_succ, obsProbDR_succ, obsProbCR_succ]

/-- For $t < T$, the finite-horizon difference $V^t(b, (ni, i)) - V^t(b, (i))$ equals
`baseSSMScore P d c b`. -/
lemma horizonBaseValue_one_sub_zero (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    {T t : ℕ} (ht : t < T) (b : OpState → ℝ) :
    horizonBaseValue P d c T t b 1 - horizonBaseValue P d c T t b 0 = baseSSMScore P d c b := by
  rw [horizonBaseValue_def P d c T t b (by omega), horizonBaseValue_zero,
    baseSSMScore_def, baseValueRec_zero]

/-- Under nonnegative penalties $d, c \ge 0$, non-decreasing disruption probabilities
$P[(dr)]^s, P[(cr)]^s$, and non-increasing no-issue probabilities $P[(nr)]^s$ for $s \ge 2$, the
SSM urgency score $V^t(b^t, (ni, i)) - V^t(b^t, (i))$ is antitone in $t$ for $t \ge 1$. -/
theorem antitoneOn_baseSSMScore_beliefAt (P : Matrix FacilityState FacilityState ℝ) {d c : ℝ}
    (hd : 0 ≤ d) (hc : 0 ≤ c) (b₁ : OpState → ℝ)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2)) :
    AntitoneOn (fun t ↦ baseSSMScore P d c (beliefAt P b₁ t)) (Set.Ici 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  simp only [Set.mem_Ici] at ht₁ ht₂
  have hs₁ : t₁ + 1 ∈ Set.Ici 2 := by change 2 ≤ t₁ + 1; omega
  have hs₂ : t₂ + 1 ∈ Set.Ici 2 := by change 2 ≤ t₂ + 1; omega
  have hsle : t₁ + 1 ≤ t₂ + 1 := Nat.add_le_add_right hle 1
  have hd_le := mul_le_mul_of_nonneg_right (hDR hs₁ hs₂ hsle) hd
  have hc_le := mul_le_mul_of_nonneg_right (hCR hs₁ hs₂ hsle) hc
  have hnr_le := hNR hs₁ hs₂ hsle
  dsimp only
  rw [baseSSMScore_beliefAt_eq, baseSSMScore_beliefAt_eq]
  linarith

/-- Finite-window antitonicity of the SSM urgency score on $[1, M]$ when observation monotonicity
holds on $[2, M + 1]$. -/
lemma antitoneOn_baseSSMScore_beliefAt_Icc (P : Matrix FacilityState FacilityState ℝ) {d c : ℝ}
    (hd : 0 ≤ d) (hc : 0 ≤ c) (b₁ : OpState → ℝ) (M : ℕ)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Icc 2 (M + 1)))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Icc 2 (M + 1)))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Icc 2 (M + 1))) :
    AntitoneOn (fun t ↦ baseSSMScore P d c (beliefAt P b₁ t)) (Set.Icc 1 M) := by
  intro t₁ ht₁ t₂ ht₂ hle
  simp only [Set.mem_Icc] at ht₁ ht₂
  have hs₁ : t₁ + 1 ∈ Set.Icc 2 (M + 1) := ⟨by omega, by omega⟩
  have hs₂ : t₂ + 1 ∈ Set.Icc 2 (M + 1) := ⟨by omega, by omega⟩
  have hsle : t₁ + 1 ≤ t₂ + 1 := Nat.add_le_add_right hle 1
  have hd_le := mul_le_mul_of_nonneg_right (hDR hs₁ hs₂ hsle) hd
  have hc_le := mul_le_mul_of_nonneg_right (hCR hs₁ hs₂ hsle) hc
  have hnr_le := hNR hs₁ hs₂ hsle
  dsimp only
  rw [baseSSMScore_beliefAt_eq, baseSSMScore_beliefAt_eq]
  linarith

/-- Cumulative no-issue survival probability $\prod_{k=0}^{j-1} P[(nr)]^{k+2}$ over the first $j$
operating periods starting from initial belief `b₁` at $t = 1$. -/
noncomputable def survivalProb (P : Matrix FacilityState FacilityState ℝ) (b₁ : OpState → ℝ)
    (j : ℕ) : ℝ :=
  ∏ k ∈ Finset.range j, obsProbNR P b₁ (k + 2)

lemma survivalProb_def (P : Matrix FacilityState FacilityState ℝ) (b₁ : OpState → ℝ) (j : ℕ) :
    survivalProb P b₁ j = ∏ k ∈ Finset.range j, obsProbNR P b₁ (k + 2) := rfl

@[simp, grind =]
lemma survivalProb_zero (P : Matrix FacilityState FacilityState ℝ) (b₁ : OpState → ℝ) :
    survivalProb P b₁ 0 = 1 := rfl

@[simp, grind =]
lemma survivalProb_succ (P : Matrix FacilityState FacilityState ℝ) (b₁ : OpState → ℝ) (j : ℕ) :
    survivalProb P b₁ (j + 1) = survivalProb P b₁ j * obsProbNR P b₁ (j + 2) :=
  Finset.prod_range_succ _ j

lemma survivalProb_nonneg {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S) (j : ℕ) :
    0 ≤ survivalProb P b₁ j :=
  Finset.prod_nonneg fun k _ ↦ obsProbNR_nonneg hP hb₁ (k + 2)

lemma survivalProb_pos_of_le (P : Matrix FacilityState FacilityState ℝ) (b₁ : OpState → ℝ)
    {j : ℕ} (hpos : ∀ s, 2 ≤ s → s ≤ j + 1 → 0 < obsProbNR P b₁ s) :
    0 < survivalProb P b₁ j := by
  refine Finset.prod_pos fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact hpos (k + 2) (by omega) (by omega)

lemma survivalProb_pos (P : Matrix FacilityState FacilityState ℝ) (b₁ : OpState → ℝ)
    (hpos : ∀ s, 2 ≤ s → 0 < obsProbNR P b₁ s) (j : ℕ) :
    0 < survivalProb P b₁ j :=
  survivalProb_pos_of_le P b₁ fun s hs _ ↦ hpos s hs

/-- One-step recursive factorization of adjacent conditional-plan value differences. -/
lemma baseValueRec_succ_sub_succ (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (b : OpState → ℝ) (j : ℕ) :
    baseValueRec P d c b (j + 2) - baseValueRec P d c b (j + 1) =
      probNR P b *
        (baseValueRec P d c (beliefUpdate P b) (j + 1) -
          baseValueRec P d c (beliefUpdate P b) j) := by
  rw [baseValueRec_succ P d c b (j + 1), baseValueRec_succ P d c b j]
  ring

/-- General period-$t$ survival-product identity: for any $t \ge 1$ and $j \in \mathbb{N}$, the
value increment $V^t(b^t, \sigma^t_{j+1}) - V^t(b^t, \sigma^t_j)$ factors as the product of the
intervening no-issue probabilities times the period-$(t + j)$ SSM urgency score. -/
theorem baseValueRec_beliefAt_succ_sub (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (b₁ : OpState → ℝ) {t : ℕ} (ht : 1 ≤ t) (j : ℕ) :
    baseValueRec P d c (beliefAt P b₁ t) (j + 1) - baseValueRec P d c (beliefAt P b₁ t) j =
      (∏ k ∈ Finset.range j, obsProbNR P b₁ (t + 1 + k)) *
        baseSSMScore P d c (beliefAt P b₁ (t + j)) := by
  induction j generalizing t with
  | zero =>
    simp
    ring
  | succ j ih =>
    rw [baseValueRec_succ_sub_succ, ← obsProbNR_succ, ← beliefAt_succ P b₁ ht,
      ih (t := t + 1) (by omega), Finset.prod_range_succ', mul_comm ( _ : ℝ) (obsProbNR P b₁ _)]
    have hidx : t + 1 + j = t + (j + 1) := by omega
    have hprod :
        (∏ k ∈ Finset.range j, obsProbNR P b₁ (t + 1 + (k + 1))) =
          ∏ k ∈ Finset.range j, obsProbNR P b₁ (t + 1 + 1 + k) :=
      Finset.prod_congr rfl fun k _ ↦ by ring_nf
    rw [hprod, hidx]
    ring

/-- Survival-product telescoping identity from $t = 1$: for every $j \in \mathbb{N}$,
$V^1(b^1, \sigma^1_{j+1}) - V^1(b^1, \sigma^1_j) =
(\prod_{k=0}^{j-1} P[(nr)]^{k+2}) \cdot \mathrm{SSM}(b^{j+1})$. -/
theorem baseValueRec_succ_sub (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (b₁ : OpState → ℝ) (j : ℕ) :
    baseValueRec P d c b₁ (j + 1) - baseValueRec P d c b₁ j =
      survivalProb P b₁ j * baseSSMScore P d c (beliefAt P b₁ (j + 1)) := by
  have h := baseValueRec_beliefAt_succ_sub P d c b₁ (t := 1) (by omega) j
  rw [beliefAt_one] at h
  have hidx : 1 + j = j + 1 := Nat.add_comm 1 j
  have hprod :
      (∏ k ∈ Finset.range j, obsProbNR P b₁ (1 + 1 + k)) = survivalProb P b₁ j :=
    Finset.prod_congr rfl fun k _ ↦ by
      have hk : 1 + 1 + k = k + 2 := by omega
      rw [hk]
  rw [hidx, hprod] at h
  exact h

/-- Finite-horizon survival-product identity at $t = 1$ for $j + 1 \le T - 1$. -/
lemma horizonBaseValue_one_succ_sub (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (b₁ : OpState → ℝ) {T j : ℕ} (hj : j + 1 ≤ T - 1) :
    horizonBaseValue P d c T 1 b₁ (j + 1) - horizonBaseValue P d c T 1 b₁ j =
      survivalProb P b₁ j * baseSSMScore P d c (beliefAt P b₁ (j + 1)) := by
  rw [horizonBaseValue_def P d c T 1 b₁ hj, horizonBaseValue_def P d c T 1 b₁ (by omega)]
  exact baseValueRec_succ_sub P d c b₁ j

/-! ### Time-monotonicity of adjacent conditional plans -/

/-- Forward time propagation on `baseValueRec`: under $d, c \ge 0$ and monotone observation
probabilities on $s \ge 2$, if waiting $j$ operating periods dominates waiting $j + 1$ periods at
period $t \ge 1$, then waiting $j$ periods continues to dominate waiting $j + 1$ periods at period
$t + 1$. -/
theorem baseValueRec_ge_succ_time {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    (j : ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hge : baseValueRec P d c (beliefAt P b₁ t) (j + 1) ≤
      baseValueRec P d c (beliefAt P b₁ t) j) :
    baseValueRec P d c (beliefAt P b₁ (t + 1)) (j + 1) ≤
      baseValueRec P d c (beliefAt P b₁ (t + 1)) j := by
  induction j generalizing t with
  | zero =>
    have hanti := antitoneOn_baseSSMScore_beliefAt P hd hc b₁ hDR hCR hNR
      (by change 1 ≤ t; omega) (by change 1 ≤ t + 1; omega) (Nat.le_succ t)
    dsimp only at hanti
    rw [baseSSMScore_def, baseSSMScore_def, baseValueRec_zero, baseValueRec_zero] at hanti
    rw [baseValueRec_zero] at hge ⊢
    linarith
  | succ l ih =>
    have hdiff := baseValueRec_succ_sub_succ P d c (beliefAt P b₁ t) l
    rw [← obsProbNR_succ, ← beliefAt_succ P b₁ ht] at hdiff
    have hprod_nonpos :
        obsProbNR P b₁ (t + 1) *
          (baseValueRec P d c (beliefAt P b₁ (t + 1)) (l + 1) -
            baseValueRec P d c (beliefAt P b₁ (t + 1)) l) ≤ 0 := by
      linarith
    have hnr_nn : 0 ≤ obsProbNR P b₁ (t + 1) := obsProbNR_nonneg hP hb₁ (t + 1)
    have hnr_next_nn : 0 ≤ obsProbNR P b₁ (t + 2) := obsProbNR_nonneg hP hb₁ (t + 2)
    have hdiff_next := baseValueRec_succ_sub_succ P d c (beliefAt P b₁ (t + 1)) l
    rw [← obsProbNR_succ, ← beliefAt_succ P b₁ (by omega)] at hdiff_next
    rcases eq_or_lt_of_le hnr_nn with hzero | hpos
    · have hnr_le : obsProbNR P b₁ (t + 2) ≤ obsProbNR P b₁ (t + 1) :=
        hNR (by change 2 ≤ t + 1; omega) (by change 2 ≤ t + 2; omega) (by omega)
      have hzero_next : obsProbNR P b₁ (t + 2) = 0 := by linarith
      rw [hzero_next, zero_mul] at hdiff_next
      linarith
    · have hsub_le :
          baseValueRec P d c (beliefAt P b₁ (t + 1)) (l + 1) ≤
            baseValueRec P d c (beliefAt P b₁ (t + 1)) l := by
        by_contra hlt
        push Not at hlt
        have hpos_prod :
            0 < obsProbNR P b₁ (t + 1) *
              (baseValueRec P d c (beliefAt P b₁ (t + 1)) (l + 1) -
                baseValueRec P d c (beliefAt P b₁ (t + 1)) l) :=
          mul_pos hpos (sub_pos.mpr hlt)
        linarith
      have hstep := ih (t := t + 1) (by omega) hsub_le
      have hmul_nonpos :
          obsProbNR P b₁ (t + 2) *
            (baseValueRec P d c (beliefAt P b₁ (t + 2)) (l + 1) -
              baseValueRec P d c (beliefAt P b₁ (t + 2)) l) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hnr_next_nn (sub_nonpos.mpr hstep)
      linarith

/-- Multi-step forward time propagation on `baseValueRec` from period $t$ to any period
$\bar{t} \ge t$. -/
lemma baseValueRec_ge_of_le_time {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    (j : ℕ) {t tBar : ℕ} (ht : 1 ≤ t) (hle : t ≤ tBar)
    (hge : baseValueRec P d c (beliefAt P b₁ t) (j + 1) ≤
      baseValueRec P d c (beliefAt P b₁ t) j) :
    baseValueRec P d c (beliefAt P b₁ tBar) (j + 1) ≤
      baseValueRec P d c (beliefAt P b₁ tBar) j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simpa using hge
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact baseValueRec_ge_succ_time hP hd hc hb₁ hDR hCR hNR j (by omega) (ih (by omega))

/-- Forward finite-horizon time-monotonicity of conditional plans: if
$V^t(b^t, \sigma^t_j) \ge V^t(b^t, \sigma^t_{j+1})$ for $1 \le t$ and $j + 1 \le T - (t + 1)$,
then $V^{t+1}(b^{t+1}, \sigma^{t+1}_j) \ge V^{t+1}(b^{t+1}, \sigma^{t+1}_{j+1})$. -/
theorem lemma_timeinc_forward {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    {T t j : ℕ} (ht : 1 ≤ t) (hj : j + 1 ≤ T - (t + 1))
    (hge : horizonBaseValue P d c T t (beliefAt P b₁ t) (j + 1) ≤
      horizonBaseValue P d c T t (beliefAt P b₁ t) j) :
    horizonBaseValue P d c T (t + 1) (beliefAt P b₁ (t + 1)) (j + 1) ≤
      horizonBaseValue P d c T (t + 1) (beliefAt P b₁ (t + 1)) j := by
  rw [horizonBaseValue_def P d c T t _ (by omega),
    horizonBaseValue_def P d c T t _ (by omega)] at hge
  rw [horizonBaseValue_def P d c T (t + 1) _ hj,
    horizonBaseValue_def P d c T (t + 1) _ (by omega)]
  exact baseValueRec_ge_succ_time hP hd hc hb₁ hDR hCR hNR j ht hge

/-- Backward time propagation on `baseValueRec` with scoped positive no-issue probabilities: if
waiting $j + 1$ operating periods dominates waiting $j$ periods at period $t \ge 2$, then waiting
$j + 1$ periods also dominates waiting $j$ periods at period $t - 1$. -/
theorem baseValueRec_le_pred_time_of_pos {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    (j : ℕ) {t : ℕ} (ht : 2 ≤ t)
    (hpos : ∀ s, t + 1 ≤ s → s ≤ t + j → 0 < obsProbNR P b₁ s)
    (hle : baseValueRec P d c (beliefAt P b₁ t) j ≤
      baseValueRec P d c (beliefAt P b₁ t) (j + 1)) :
    baseValueRec P d c (beliefAt P b₁ (t - 1)) j ≤
      baseValueRec P d c (beliefAt P b₁ (t - 1)) (j + 1) := by
  induction j generalizing t with
  | zero =>
    have hanti := antitoneOn_baseSSMScore_beliefAt P hd hc b₁ hDR hCR hNR
      (by change 1 ≤ t - 1; omega) (by change 1 ≤ t; omega) (by omega)
    dsimp only at hanti
    rw [baseSSMScore_def, baseSSMScore_def, baseValueRec_zero, baseValueRec_zero] at hanti
    rw [baseValueRec_zero] at hle ⊢
    linarith
  | succ l ih =>
    have hdiff := baseValueRec_succ_sub_succ P d c (beliefAt P b₁ t) l
    rw [← obsProbNR_succ, ← beliefAt_succ P b₁ (by omega)] at hdiff
    have hprod_nonneg :
        0 ≤ obsProbNR P b₁ (t + 1) *
          (baseValueRec P d c (beliefAt P b₁ (t + 1)) (l + 1) -
            baseValueRec P d c (beliefAt P b₁ (t + 1)) l) := by
      linarith
    have hnr_pos : 0 < obsProbNR P b₁ (t + 1) := hpos (t + 1) le_rfl (by omega)
    have hsub_ge :
        baseValueRec P d c (beliefAt P b₁ (t + 1)) l ≤
          baseValueRec P d c (beliefAt P b₁ (t + 1)) (l + 1) := by
      by_contra hlt
      push Not at hlt
      have hneg :
          obsProbNR P b₁ (t + 1) *
            (baseValueRec P d c (beliefAt P b₁ (t + 1)) (l + 1) -
              baseValueRec P d c (beliefAt P b₁ (t + 1)) l) < 0 :=
        mul_neg_of_pos_of_neg hnr_pos (sub_neg.mpr hlt)
      linarith
    have hstep := ih (t := t + 1) (by omega)
      (fun s hs₁ hs₂ ↦ hpos s (by omega) (by omega)) hsub_ge
    have ht_sub : (t - 1) + 1 = t := Nat.sub_add_cancel (by omega)
    have hdiff_prev := baseValueRec_succ_sub_succ P d c (beliefAt P b₁ (t - 1)) l
    rw [← obsProbNR_succ, ← beliefAt_succ P b₁ (by omega), ht_sub] at hdiff_prev
    have hnr_prev_nn : 0 ≤ obsProbNR P b₁ t := obsProbNR_nonneg hP hb₁ t
    have hmul_nonneg :
        0 ≤ obsProbNR P b₁ t *
          (baseValueRec P d c (beliefAt P b₁ t) (l + 1) -
            baseValueRec P d c (beliefAt P b₁ t) l) :=
      mul_nonneg hnr_prev_nn (sub_nonneg.mpr hstep)
    linarith

/-- Backward time propagation on `baseValueRec` under positive no-issue probabilities for all
$s \ge 2$. -/
theorem baseValueRec_le_pred_time {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    (hpos : ∀ s, 2 ≤ s → 0 < obsProbNR P b₁ s)
    (j : ℕ) {t : ℕ} (ht : 2 ≤ t)
    (hle : baseValueRec P d c (beliefAt P b₁ t) j ≤
      baseValueRec P d c (beliefAt P b₁ t) (j + 1)) :
    baseValueRec P d c (beliefAt P b₁ (t - 1)) j ≤
      baseValueRec P d c (beliefAt P b₁ (t - 1)) (j + 1) :=
  baseValueRec_le_pred_time_of_pos hP hd hc hb₁ hDR hCR hNR j ht
    (fun s hs _ ↦ hpos s (by omega)) hle

/-- Backward finite-horizon time-monotonicity of conditional plans: if $2 \le t$,
$j + 1 \le T - t$, and $V^t(b^t, \sigma^t_j) \le V^t(b^t, \sigma^t_{j+1})$, then
$V^{t-1}(b^{t-1}, \sigma^{t-1}_j) \le V^{t-1}(b^{t-1}, \sigma^{t-1}_{j+1})$ assuming positive
no-issue probabilities up to horizon $T$. -/
theorem lemma_timeinc_backward {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    {T t j : ℕ} (ht : 2 ≤ t) (hj : j + 1 ≤ T - t)
    (hpos : ∀ s, 2 ≤ s → s ≤ T → 0 < obsProbNR P b₁ s)
    (hle : horizonBaseValue P d c T t (beliefAt P b₁ t) j ≤
      horizonBaseValue P d c T t (beliefAt P b₁ t) (j + 1)) :
    horizonBaseValue P d c T (t - 1) (beliefAt P b₁ (t - 1)) j ≤
      horizonBaseValue P d c T (t - 1) (beliefAt P b₁ (t - 1)) (j + 1) := by
  rw [horizonBaseValue_def P d c T t _ (by omega),
    horizonBaseValue_def P d c T t _ hj] at hle
  rw [horizonBaseValue_def P d c T (t - 1) _ (by omega),
    horizonBaseValue_def P d c T (t - 1) _ (by omega)]
  exact baseValueRec_le_pred_time_of_pos hP hd hc hb₁ hDR hCR hNR j ht
    (fun s hs₁ hs₂ ↦ hpos s (by omega) (by omega)) hle

/-! ### Immediate-inspection dominance and two-plan stopping criterion -/

/-- If inspecting immediately at period $t \ge 1$ is at least as good as waiting one period, then
waiting $j$ operating periods is at least as good as waiting $j + 1$ periods for every
$j \in \mathbb{N}$. -/
theorem baseValueRec_antitone_of_inspect_ge {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    {t : ℕ} (ht : 1 ≤ t)
    (hinsp : baseValueRec P d c (beliefAt P b₁ t) 1 ≤
      baseValueRec P d c (beliefAt P b₁ t) 0) (j : ℕ) :
    baseValueRec P d c (beliefAt P b₁ t) (j + 1) ≤
      baseValueRec P d c (beliefAt P b₁ t) j := by
  induction j with
  | zero => exact hinsp
  | succ l ih =>
    have hstep := baseValueRec_ge_succ_time hP hd hc hb₁ hDR hCR hNR l ht ih
    have hdiff := baseValueRec_succ_sub_succ P d c (beliefAt P b₁ t) l
    rw [← obsProbNR_succ, ← beliefAt_succ P b₁ ht] at hdiff
    have hmul_nonpos :
        obsProbNR P b₁ (t + 1) *
          (baseValueRec P d c (beliefAt P b₁ (t + 1)) (l + 1) -
            baseValueRec P d c (beliefAt P b₁ (t + 1)) l) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (obsProbNR_nonneg hP hb₁ (t + 1)) (sub_nonpos.mpr hstep)
    linarith

/-- Finite-horizon immediate-inspection dominance: if $1 \le t$ and
$V^t(b^t, (i)) \ge V^t(b^t, (ni, i))$, then $V^t(b^t, \sigma^t_j) \ge V^t(b^t, \sigma^t_{j+1})$
for all $1 \le j < T - t$. -/
theorem theorem_nii {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    {T t : ℕ} (ht : 1 ≤ t)
    (hinsp : horizonBaseValue P d c T t (beliefAt P b₁ t) 1 ≤
      horizonBaseValue P d c T t (beliefAt P b₁ t) 0)
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j < T - t) :
    horizonBaseValue P d c T t (beliefAt P b₁ t) (j + 1) ≤
      horizonBaseValue P d c T t (beliefAt P b₁ t) j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj₁
  rw [horizonBaseValue_def P d c T t _ (by omega), horizonBaseValue_zero,
    ← baseValueRec_zero P d c (beliefAt P b₁ t)] at hinsp
  rw [horizonBaseValue_def P d c T t _ (by omega),
    horizonBaseValue_def P d c T t _ (by omega)]
  exact baseValueRec_antitone_of_inspect_ge hP hd hc hb₁ hDR hCR hNR ht hinsp (k + 1)

/-- If $V^t(b^t, (i)) \ge V^t(b^t, (ni, i))$ at period $t \ge 1$, then waiting one period
dominates waiting $j$ operating periods on `baseValueRec` for every $j \ge 1$. -/
lemma baseValueRec_le_one_of_inspect_ge {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    {t : ℕ} (ht : 1 ≤ t)
    (hinsp : baseValueRec P d c (beliefAt P b₁ t) 1 ≤
      baseValueRec P d c (beliefAt P b₁ t) 0) {j : ℕ} (hj : 1 ≤ j) :
    baseValueRec P d c (beliefAt P b₁ t) j ≤
      baseValueRec P d c (beliefAt P b₁ t) 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hstep := baseValueRec_antitone_of_inspect_ge hP hd hc hb₁ hDR hCR hNR ht hinsp (k + 1)
    exact le_trans hstep (ih (by omega))

/-- Finite-horizon dominance of $(ni, i)$ over all longer wait plans $\sigma^t_j$
($2 \le j \le T - t$) whenever $V^t(b^t, (i)) \ge V^t(b^t, (ni, i))$. -/
theorem corollary_nii {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    {T t : ℕ} (ht : 1 ≤ t)
    (hinsp : horizonBaseValue P d c T t (beliefAt P b₁ t) 1 ≤
      horizonBaseValue P d c T t (beliefAt P b₁ t) 0)
    {j : ℕ} (hj₁ : 2 ≤ j) (hj₂ : j ≤ T - t) :
    horizonBaseValue P d c T t (beliefAt P b₁ t) j ≤
      horizonBaseValue P d c T t (beliefAt P b₁ t) 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj₁
  induction k with
  | zero =>
    exact theorem_nii hP hd hc hb₁ hDR hCR hNR ht hinsp (by omega) (by omega)
  | succ k ih =>
    have hstep := theorem_nii hP hd hc hb₁ hDR hCR hNR ht hinsp (j := k + 2)
      (by omega) (by omega)
    exact le_trans hstep (ih (by omega) (by omega))

/-- Whenever $V^t(b^t, (i)) \ge V^t(b^t, (ni, i))$, immediate inspection $(i)$ achieves the
global maximum of `baseValueRec` over all wait durations $j \in \mathbb{N}$ at period $t$. -/
theorem baseValueRec_le_zero_of_inspect_ge {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    {t : ℕ} (ht : 1 ≤ t)
    (hinsp : baseValueRec P d c (beliefAt P b₁ t) 1 ≤
      baseValueRec P d c (beliefAt P b₁ t) 0) (j : ℕ) :
    baseValueRec P d c (beliefAt P b₁ t) j ≤
      baseValueRec P d c (beliefAt P b₁ t) 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact le_rfl
  · exact le_trans (baseValueRec_le_one_of_inspect_ge hP hd hc hb₁ hDR hCR hNR ht hinsp hj) hinsp

/-- Whenever $V^t(b^t, (i)) \ge V^t(b^t, (ni, i))$ at $1 \le t$, immediate inspection $(i)$
maximizes `horizonBaseValue` over all admissible wait lengths $j \le T - t$. -/
theorem horizonBaseValue_le_zero_of_inspect_ge {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    {T t : ℕ} (ht : 1 ≤ t)
    (hinsp : horizonBaseValue P d c T t (beliefAt P b₁ t) 1 ≤
      horizonBaseValue P d c T t (beliefAt P b₁ t) 0)
    {j : ℕ} (hj : j ≤ T - t) :
    horizonBaseValue P d c T t (beliefAt P b₁ t) j ≤
      horizonBaseValue P d c T t (beliefAt P b₁ t) 0 := by
  rcases j with _ | _ | k
  · exact le_rfl
  · exact hinsp
  · exact le_trans (corollary_nii hP hd hc hb₁ hDR hCR hNR ht hinsp (by omega) hj) hinsp

/-- Optimality of `immediatePlan T t` over all admissible `ConditionalPlan T t` once immediate
inspection dominates waiting one period at period $t \ge 1$. -/
theorem horizonBaseValue_plan_le_immediatePlan {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    {T t : ℕ} (ht : 1 ≤ t)
    (hinsp : horizonBaseValue P d c T t (beliefAt P b₁ t) 1 ≤
      horizonBaseValue P d c T t (beliefAt P b₁ t) (immediatePlan T t).waitSteps)
    (σ : ConditionalPlan T t) :
    horizonBaseValue P d c T t (beliefAt P b₁ t) σ.waitSteps ≤
      horizonBaseValue P d c T t (beliefAt P b₁ t) (immediatePlan T t).waitSteps := by
  rw [immediatePlan_waitSteps] at hinsp ⊢
  exact horizonBaseValue_le_zero_of_inspect_ge hP hd hc hb₁ hDR hCR hNR ht hinsp σ.waitSteps_le

/-- Persistence of immediate-inspection optimality: if $V^t(b^t, (i)) \ge V^t(b^t, (ni, i))$ at
period $t \ge 1$, then $V^{\bar{t}}(b^{\bar{t}}, (i)) \ge V^{\bar{t}}(b^{\bar{t}}, (ni, i))$ for
all $\bar{t}$ with $t \le \bar{t} < T$. -/
theorem inspect_ge_of_le_time {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    {T t tBar : ℕ} (ht : 1 ≤ t) (hle : t ≤ tBar) (htBar : tBar < T)
    (hinsp : horizonBaseValue P d c T t (beliefAt P b₁ t) 1 ≤
      horizonBaseValue P d c T t (beliefAt P b₁ t) 0) :
    horizonBaseValue P d c T tBar (beliefAt P b₁ tBar) 1 ≤
      horizonBaseValue P d c T tBar (beliefAt P b₁ tBar) 0 := by
  rw [horizonBaseValue_def P d c T t _ (by omega), horizonBaseValue_zero,
    ← baseValueRec_zero P d c (beliefAt P b₁ t)] at hinsp
  rw [horizonBaseValue_def P d c T tBar _ (by omega), horizonBaseValue_zero,
    ← baseValueRec_zero P d c (beliefAt P b₁ tBar)]
  exact baseValueRec_ge_of_le_time hP hd hc hb₁ hDR hCR hNR 0 ht hle hinsp

/-! ### Unimodal value structure and local-to-global neighbor optimality -/

private lemma baseValueRec_mono_left_of_score_nonneg
    {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    {m : ℕ} (hscore : 0 ≤ baseSSMScore P d c (beliefAt P b₁ (m + 1))) :
    ∀ a b, a ≤ b → b ≤ m + 1 → baseValueRec P d c b₁ a ≤ baseValueRec P d c b₁ b := by
  intro a b hab hbm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hprev := ih (by omega) (by omega)
    have hanti := antitoneOn_baseSSMScore_beliefAt P hd hc b₁ hDR hCR hNR
      (by change 1 ≤ a + k + 1; omega) (by change 1 ≤ m + 1; omega) (by omega)
    dsimp only at hanti
    have hstep := baseValueRec_succ_sub P d c b₁ (a + k)
    have hmul :
        0 ≤ survivalProb P b₁ (a + k) * baseSSMScore P d c (beliefAt P b₁ (a + k + 1)) :=
      mul_nonneg (survivalProb_nonneg hP hb₁ (a + k)) (le_trans hscore hanti)
    have hidx : a + (k + 1) = a + k + 1 := by omega
    rw [hidx]
    linarith

private lemma baseValueRec_anti_right_of_score_nonpos
    {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    {m : ℕ} (hscore : baseSSMScore P d c (beliefAt P b₁ (m + 1)) ≤ 0) :
    ∀ a b, m ≤ a → a ≤ b → baseValueRec P d c b₁ b ≤ baseValueRec P d c b₁ a := by
  intro a b hma hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hprev := ih (by omega)
    have hanti := antitoneOn_baseSSMScore_beliefAt P hd hc b₁ hDR hCR hNR
      (by change 1 ≤ m + 1; omega) (by change 1 ≤ a + k + 1; omega) (by omega)
    dsimp only at hanti
    have hstep := baseValueRec_succ_sub P d c b₁ (a + k)
    have hmul :
        survivalProb P b₁ (a + k) * baseSSMScore P d c (beliefAt P b₁ (a + k + 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (survivalProb_nonneg hP hb₁ (a + k)) (le_trans hanti hscore)
    have hidx : a + (k + 1) = a + k + 1 := by omega
    rw [hidx]
    linarith

/-- Unimodal structure of conditional-plan values around any optimal wait count $j^* \le N$:
expected plan value is non-decreasing for $j < j^*$ and non-increasing for $j^* \le j$ with
$j + 1 \le N$, requiring only nonnegative (not strictly positive) no-issue probabilities. -/
theorem corollary_structure {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    {N jStar : ℕ} (hjStar : jStar ≤ N)
    (hopt : ∀ j ≤ N, baseValueRec P d c b₁ j ≤ baseValueRec P d c b₁ jStar) :
    (∀ j, j < jStar → baseValueRec P d c b₁ j ≤ baseValueRec P d c b₁ (j + 1)) ∧
      (∀ j, jStar ≤ j → j + 1 ≤ N → baseValueRec P d c b₁ (j + 1) ≤ baseValueRec P d c b₁ j) := by
  refine ⟨fun j hj ↦ ?_, fun j hj₁ hj₂ ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    have hstep := baseValueRec_succ_sub P d c b₁ j
    have hsurv_nn : 0 ≤ survivalProb P b₁ j := survivalProb_nonneg hP hb₁ j
    have hscore_neg : baseSSMScore P d c (beliefAt P b₁ (j + 1)) < 0 := by
      by_contra hge
      push Not at hge
      have hnn := mul_nonneg hsurv_nn hge
      linarith
    have hanti_tail := baseValueRec_anti_right_of_score_nonpos hP hd hc hb₁ hDR hCR hNR
      (le_of_lt hscore_neg) (j + 1) jStar (by omega) (by omega)
    have hopt_j := hopt j (by omega)
    linarith
  · by_contra hlt
    push Not at hlt
    have hstep := baseValueRec_succ_sub P d c b₁ j
    have hsurv_nn : 0 ≤ survivalProb P b₁ j := survivalProb_nonneg hP hb₁ j
    have hscore_pos : 0 < baseSSMScore P d c (beliefAt P b₁ (j + 1)) := by
      by_contra hle
      push Not at hle
      have hnp := mul_nonpos_of_nonneg_of_nonpos hsurv_nn hle
      linarith
    have hmono_head := baseValueRec_mono_left_of_score_nonneg hP hd hc hb₁ hDR hCR hNR
      (le_of_lt hscore_pos) jStar j hj₁ (by omega)
    have hopt_succ := hopt (j + 1) hj₂
    linarith

/-- Infinite-horizon unimodality around a globally optimal wait duration $j^* \in \mathbb{N}$. -/
theorem corollary_structure_nat {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    {jStar : ℕ} (hopt : ∀ j : ℕ, baseValueRec P d c b₁ j ≤ baseValueRec P d c b₁ jStar) :
    (∀ j, j < jStar → baseValueRec P d c b₁ j ≤ baseValueRec P d c b₁ (j + 1)) ∧
      (∀ j, jStar ≤ j → baseValueRec P d c b₁ (j + 1) ≤ baseValueRec P d c b₁ j) := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · exact (corollary_structure hP hd hc hb₁ hDR hCR hNR (N := jStar) le_rfl
      (fun k _ ↦ hopt k)).1 j hj
  · exact (corollary_structure hP hd hc hb₁ hDR hCR hNR (N := j + 1) (by omega)
      (fun k _ ↦ hopt k)).2 j hj le_rfl

/-- Finite-horizon unimodal structure of `horizonBaseValue` at period $t = 1$ across admissible
conditional plans $0 \le j \le T - 1$. -/
theorem corollary_structure_horizon {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    {T jStar : ℕ} (hjStar : jStar ≤ T - 1)
    (hopt : ∀ j ≤ T - 1, horizonBaseValue P d c T 1 b₁ j ≤ horizonBaseValue P d c T 1 b₁ jStar) :
    (∀ j, j < jStar →
        horizonBaseValue P d c T 1 b₁ j ≤ horizonBaseValue P d c T 1 b₁ (j + 1)) ∧
      (∀ j, jStar ≤ j → j + 1 ≤ T - 1 →
        horizonBaseValue P d c T 1 b₁ (j + 1) ≤ horizonBaseValue P d c T 1 b₁ j) := by
  have hopt_rec : ∀ j ≤ T - 1, baseValueRec P d c b₁ j ≤ baseValueRec P d c b₁ jStar := by
    intro j hj
    have h := hopt j hj
    rwa [horizonBaseValue_def P d c T 1 b₁ hj, horizonBaseValue_def P d c T 1 b₁ hjStar] at h
  rcases corollary_structure hP hd hc hb₁ hDR hCR hNR hjStar hopt_rec with ⟨hleft, hright⟩
  refine ⟨fun j hj ↦ ?_, fun j hj₁ hj₂ ↦ ?_⟩
  · rw [horizonBaseValue_def P d c T 1 b₁ (by omega),
      horizonBaseValue_def P d c T 1 b₁ (by omega)]
    exact hleft j hj
  · rw [horizonBaseValue_def P d c T 1 b₁ hj₂,
      horizonBaseValue_def P d c T 1 b₁ (by omega)]
    exact hright j hj₁ hj₂

/-- Finite-horizon unimodal structure at horizon $T + 1$ ($N = T$ admissible wait steps from
$t = 1$). -/
theorem corollary_structure_horizon_succ {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    {T jStar : ℕ} (hjStar : jStar ≤ T)
    (hopt : ∀ j ≤ T,
      horizonBaseValue P d c (T + 1) 1 b₁ j ≤ horizonBaseValue P d c (T + 1) 1 b₁ jStar) :
    (∀ j, j < jStar →
        horizonBaseValue P d c (T + 1) 1 b₁ j ≤ horizonBaseValue P d c (T + 1) 1 b₁ (j + 1)) ∧
      (∀ j, jStar ≤ j → j + 1 ≤ T →
        horizonBaseValue P d c (T + 1) 1 b₁ (j + 1) ≤ horizonBaseValue P d c (T + 1) 1 b₁ j) :=
  corollary_structure_horizon hP hd hc hb₁ hDR hCR hNR (T := T + 1) hjStar hopt

/-- Zero-wait characterization: immediate inspection $j^* = 0$ is globally optimal on
`baseValueRec` if and only if it beats waiting one operating period. -/
theorem optimal_waitSteps_zero_iff {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2)) :
    (∀ j : ℕ, baseValueRec P d c b₁ j ≤ baseValueRec P d c b₁ 0) ↔
      baseValueRec P d c b₁ 1 ≤ baseValueRec P d c b₁ 0 := by
  refine ⟨fun h ↦ h 1, fun h j ↦ ?_⟩
  simpa [beliefAt_one] using
    baseValueRec_le_zero_of_inspect_ge hP hd hc hb₁ hDR hCR hNR (t := 1) le_rfl
      (by simpa [beliefAt_one] using h) j

/-- Bounded local-to-global optimality equivalence: for $1 \le j^*$ and $j^* + 1 \le N$, $j^*$
maximizes `baseValueRec` over $0 \le j \le N$ if and only if $j^*$ beats its two immediate
neighbors $j^* - 1$ and $j^* + 1$, provided no-issue probabilities are positive up to $j^* + 1$. -/
theorem optimal_waitSteps_le_iff_neighbors {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    {N jStar : ℕ} (hj₁ : 1 ≤ jStar) (hj₂ : jStar + 1 ≤ N)
    (hpos : ∀ s, 2 ≤ s → s ≤ jStar + 1 → 0 < obsProbNR P b₁ s) :
    (∀ j ≤ N, baseValueRec P d c b₁ j ≤ baseValueRec P d c b₁ jStar) ↔
      (baseValueRec P d c b₁ (jStar - 1) ≤ baseValueRec P d c b₁ jStar ∧
        baseValueRec P d c b₁ (jStar + 1) ≤ baseValueRec P d c b₁ jStar) := by
  refine ⟨fun h ↦ ⟨h (jStar - 1) (by omega), h (jStar + 1) hj₂⟩, ?_⟩
  rintro ⟨hprev, hnext⟩ j hjN
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj₁
  have hsub : m + 1 - 1 = m := rfl
  rw [hsub] at hprev
  have hstep_prev := baseValueRec_succ_sub P d c b₁ m
  have hsurv_m_pos : 0 < survivalProb P b₁ m :=
    survivalProb_pos_of_le P b₁ fun s hs₁ hs₂ ↦ hpos s hs₁ (by omega)
  have hscore_prev : 0 ≤ baseSSMScore P d c (beliefAt P b₁ (m + 1)) := by
    by_contra hlt
    push Not at hlt
    have hneg := mul_neg_of_pos_of_neg hsurv_m_pos hlt
    linarith
  have hstep_next := baseValueRec_succ_sub P d c b₁ (m + 1)
  have hsurv_next_pos : 0 < survivalProb P b₁ (m + 1) :=
    survivalProb_pos_of_le P b₁ hpos
  have hscore_next : baseSSMScore P d c (beliefAt P b₁ (m + 1 + 1)) ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have hpos_prod := mul_pos hsurv_next_pos hgt
    linarith
  rcases le_or_gt j (m + 1) with hjle | hjgt
  · exact baseValueRec_mono_left_of_score_nonneg hP hd hc hb₁ hDR hCR hNR hscore_prev
      j (m + 1) hjle le_rfl
  · exact baseValueRec_anti_right_of_score_nonpos hP hd hc hb₁ hDR hCR hNR hscore_next
      (m + 1) j le_rfl (by omega)

/-- Global local-to-global optimality equivalence: under positive no-issue probabilities for
$s \ge 2$, a wait duration $j^* \ge 1$ maximizes `baseValueRec` over all $j \in \mathbb{N}$ if and
only if it dominates both $j^* - 1$ and $j^* + 1$. -/
theorem optimal_waitSteps_iff_neighbors {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    (hpos : ∀ s, 2 ≤ s → 0 < obsProbNR P b₁ s)
    {jStar : ℕ} (hjStar : 1 ≤ jStar) :
    (∀ j : ℕ, baseValueRec P d c b₁ j ≤ baseValueRec P d c b₁ jStar) ↔
      (baseValueRec P d c b₁ (jStar - 1) ≤ baseValueRec P d c b₁ jStar ∧
        baseValueRec P d c b₁ (jStar + 1) ≤ baseValueRec P d c b₁ jStar) := by
  refine ⟨fun h ↦ ⟨h (jStar - 1), h (jStar + 1)⟩, fun h j ↦ ?_⟩
  exact (optimal_waitSteps_le_iff_neighbors hP hd hc hb₁ hDR hCR hNR hjStar
    (N := max j (jStar + 1)) (by omega) (fun s hs _ ↦ hpos s hs)).mpr h j (le_max_left _ _)

/-- Finite-horizon neighbor optimality characterization on `horizonBaseValue` at $t = 1$ for
$1 \le j^*$ and $j^* + 1 \le T - 1$. -/
theorem optimal_horizonBaseValue_iff_neighbors {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S)
    (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    {T jStar : ℕ} (hj₁ : 1 ≤ jStar) (hj₂ : jStar + 1 ≤ T - 1)
    (hpos : ∀ s, 2 ≤ s → s ≤ jStar + 1 → 0 < obsProbNR P b₁ s) :
    (∀ j ≤ T - 1, horizonBaseValue P d c T 1 b₁ j ≤ horizonBaseValue P d c T 1 b₁ jStar) ↔
      (horizonBaseValue P d c T 1 b₁ (jStar - 1) ≤ horizonBaseValue P d c T 1 b₁ jStar ∧
        horizonBaseValue P d c T 1 b₁ (jStar + 1) ≤ horizonBaseValue P d c T 1 b₁ jStar) := by
  have hiff := optimal_waitSteps_le_iff_neighbors hP hd hc hb₁ hDR hCR hNR hj₁ hj₂ hpos
  have hprev_eq := horizonBaseValue_def P d c T 1 b₁ (j := jStar - 1) (by omega)
  have hstar_eq := horizonBaseValue_def P d c T 1 b₁ (j := jStar) (by omega)
  have hnext_eq := horizonBaseValue_def P d c T 1 b₁ (j := jStar + 1) hj₂
  refine ⟨fun h ↦ ⟨h (jStar - 1) (by omega), h (jStar + 1) hj₂⟩, fun h j hj ↦ ?_⟩
  rw [hprev_eq, hstar_eq, hnext_eq] at h
  rw [horizonBaseValue_def P d c T 1 b₁ hj, hstar_eq]
  exact hiff.mpr h j hj

/-! ### Sensitivity of optimal inspection time to penalty parameters -/

/-- Total path weight $\sum_{\theta \in \Theta^m_{SS'}} f_\theta$ over monotone operational paths
of length $m$ from $S$ to $S'$. -/
noncomputable def pathFactorSum (P : Matrix FacilityState FacilityState ℝ) (m : ℕ)
    (S S' : OpState) : ℝ :=
  ∑ θ ∈ opPaths m S S', pathFactor P θ

lemma pathFactorSum_def (P : Matrix FacilityState FacilityState ℝ) (m : ℕ) (S S' : OpState) :
    pathFactorSum P m S S' = ∑ θ ∈ opPaths m S S', pathFactor P θ := rfl

@[simp, grind =]
lemma pathFactorSum_zero (P : Matrix FacilityState FacilityState ℝ) (S S' : OpState) :
    pathFactorSum P 0 S S' = 0 := by
  simp [pathFactorSum]

@[simp, grind =]
lemma pathFactorSum_one_self (P : Matrix FacilityState FacilityState ℝ) (S : OpState) :
    pathFactorSum P 1 S S = 1 := by
  simp [pathFactorSum]

lemma pathFactorSum_nonneg {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    (m : ℕ) (S S' : OpState) : 0 ≤ pathFactorSum P m S S' :=
  Finset.sum_nonneg fun θ _ ↦ pathFactor_nonneg hP θ

lemma pathRewardCoeff_eq_mul_pathFactorSum (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (m : ℕ) (S S' : OpState) :
    pathRewardCoeff P d c m S S' = stepReward P d c S' * pathFactorSum P m S S' := by
  rw [pathRewardCoeff_def, pathFactorSum_def]

/-- Difference $\sum_{\theta \in \Theta^{m_1}_{N S'}} f_\theta -
\sum_{\theta \in \Theta^{m_2}_{N S'}} f_\theta$ of cumulative path weights starting from state `N`
between wait lengths `m₁` and `m₂`. -/
noncomputable def pathFactorGap (P : Matrix FacilityState FacilityState ℝ) (m₁ m₂ : ℕ)
    (S' : OpState) : ℝ :=
  pathFactorSum P m₁ .N S' - pathFactorSum P m₂ .N S'

lemma pathFactorGap_def (P : Matrix FacilityState FacilityState ℝ) (m₁ m₂ : ℕ) (S' : OpState) :
    pathFactorGap P m₁ m₂ S' = pathFactorSum P m₁ .N S' - pathFactorSum P m₂ .N S' := rfl

@[simp, grind =]
lemma pathFactorGap_self (P : Matrix FacilityState FacilityState ℝ) (m : ℕ) (S' : OpState) :
    pathFactorGap P m m S' = 0 :=
  sub_self _

lemma pathFactorGap_swap (P : Matrix FacilityState FacilityState ℝ) (m₁ m₂ : ℕ) (S' : OpState) :
    pathFactorGap P m₂ m₁ S' = -pathFactorGap P m₁ m₂ S' := by
  rw [pathFactorGap_def, pathFactorGap_def]
  ring

/-- Closed-form difference of `baseValueRec` at initial belief $b^1 = (1, 0, 0)$ between any two
wait durations $m_1, m_2 \in \mathbb{N}$. -/
lemma baseValueRec_initialOpBelief_sub_eq {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (d c : ℝ) (m₁ m₂ : ℕ) :
    baseValueRec P d c initialOpBelief m₁ - baseValueRec P d c initialOpBelief m₂ =
      ∑ S' : OpState, stepReward P d c S' * pathFactorGap P m₁ m₂ S' := by
  rw [baseValueRec_eq_baseValueClosed hP d c isProbDist_initialOpBelief m₁,
    baseValueRec_eq_baseValueClosed hP d c isProbDist_initialOpBelief m₂,
    baseValueClosed_initialOpBelief, baseValueClosed_initialOpBelief]
  simp only [pathRewardCoeff_eq_mul_pathFactorSum, pathFactorGap_def, sum_opState]
  ring

private lemma baseValueRec_initialOpBelief_le_iff_linear {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (d c : ℝ) (m₁ m₂ : ℕ) :
    baseValueRec P d c initialOpBelief m₂ ≤ baseValueRec P d c initialOpBelief m₁ ↔
      (∑ S' : OpState, pathFactorGap P m₁ m₂ S' * P S'.toFacilityState .D) * d +
        (∑ S' : OpState, pathFactorGap P m₁ m₂ S' * P S'.toFacilityState .C) * c ≤
        ∑ S' : OpState,
          (1 - P S'.toFacilityState .D - P S'.toFacilityState .C) * pathFactorGap P m₁ m₂ S' := by
  have hsub := baseValueRec_initialOpBelief_sub_eq hP d c m₁ m₂
  simp only [sum_opState, stepReward_def] at hsub ⊢
  constructor <;> intro h <;> linarith

/-- Exact linear inequality on penalty perturbations $(\delta, \gamma)$ under which inspecting one
period earlier ($t^* - 1$) dominates inspecting at $t^*$ starting from $b^1 = (1, 0, 0)$. -/
theorem sensitivity_earlier_perturbation_iff {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (d δ c γ : ℝ) {tStar : ℕ} (htStar : 1 ≤ tStar) :
    baseValueRec P (d + δ) (c + γ) initialOpBelief tStar ≤
        baseValueRec P (d + δ) (c + γ) initialOpBelief (tStar - 1) ↔
      (∑ S' : OpState, pathFactorGap P (tStar - 1) tStar S' * P S'.toFacilityState .D) * δ +
        (∑ S' : OpState, pathFactorGap P (tStar - 1) tStar S' * P S'.toFacilityState .C) * γ ≤
        ∑ S' : OpState, stepReward P d c S' * pathFactorGap P (tStar - 1) tStar S' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' htStar
  have hsub_idx : m + 1 - 1 = m := rfl
  rw [hsub_idx]
  have hsub := baseValueRec_initialOpBelief_sub_eq hP (d + δ) (c + γ) m (m + 1)
  simp only [sum_opState, stepReward_add] at hsub ⊢
  constructor <;> intro h <;> linarith

/-- Monotone sensitivity of the one-step continuation constant $k_{S'}$ to unexpected disruptive
event probabilities: for $d, c \ge -1$, higher probabilities $p_{S'D}$ and $p_{S'C}$ decrease
$k_{S'}$. -/
theorem stepReward_le_of_disruption_le {P₁ P₂ : Matrix FacilityState FacilityState ℝ}
    {d c : ℝ} (hd : -1 ≤ d) (hc : -1 ≤ c) {S' : OpState}
    (hD : P₁ S'.toFacilityState .D ≤ P₂ S'.toFacilityState .D)
    (hC : P₁ S'.toFacilityState .C ≤ P₂ S'.toFacilityState .C) :
    stepReward P₂ d c S' ≤ stepReward P₁ d c S' := by
  rw [stepReward_def, stepReward_def]
  nlinarith

/-- Strict decrease of $k_{S'}$ when the manufacturing-failure probability strictly increases and
$d > -1$, $c \ge -1$. -/
lemma stepReward_lt_of_disruption_lt {P₁ P₂ : Matrix FacilityState FacilityState ℝ}
    {d c : ℝ} (hd : -1 < d) (hc : -1 ≤ c) {S' : OpState}
    (hD : P₁ S'.toFacilityState .D < P₂ S'.toFacilityState .D)
    (hC : P₁ S'.toFacilityState .C ≤ P₂ S'.toFacilityState .C) :
    stepReward P₂ d c S' < stepReward P₁ d c S' := by
  rw [stepReward_def, stepReward_def]
  nlinarith

/-- Exact linear inequality on $(d, c)$ ensuring that waiting beyond $t^*$ ($t^* + 1$) does not
improve expected value over inspecting at $t^*$ from $b^1 = (1, 0, 0)$. -/
theorem sensitivity_no_later_iff {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (d c : ℝ) (tStar : ℕ) :
    baseValueRec P d c initialOpBelief (tStar + 1) ≤
        baseValueRec P d c initialOpBelief tStar ↔
      (∑ S' : OpState, pathFactorGap P tStar (tStar + 1) S' * P S'.toFacilityState .D) * d +
        (∑ S' : OpState, pathFactorGap P tStar (tStar + 1) S' * P S'.toFacilityState .C) * c ≤
        ∑ S' : OpState,
          (1 - P S'.toFacilityState .D - P S'.toFacilityState .C) *
            pathFactorGap P tStar (tStar + 1) S' :=
  baseValueRec_initialOpBelief_le_iff_linear hP d c tStar (tStar + 1)

/-- Exact linear inequality on $(d, c)$ ensuring that inspecting earlier than $t^*$ ($t^* - 1$)
does not improve expected value over inspecting at $t^*$ ($t^* \ge 1$) from $b^1 = (1, 0, 0)$. -/
theorem sensitivity_no_earlier_iff {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (d c : ℝ) {tStar : ℕ} (htStar : 1 ≤ tStar) :
    baseValueRec P d c initialOpBelief (tStar - 1) ≤
        baseValueRec P d c initialOpBelief tStar ↔
      (∑ S' : OpState, pathFactorGap P tStar (tStar - 1) S' * P S'.toFacilityState .D) * d +
        (∑ S' : OpState, pathFactorGap P tStar (tStar - 1) S' * P S'.toFacilityState .C) * c ≤
        ∑ S' : OpState,
          (1 - P S'.toFacilityState .D - P S'.toFacilityState .C) *
            pathFactorGap P tStar (tStar - 1) S' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' htStar
  exact baseValueRec_initialOpBelief_le_iff_linear hP d c (m + 1) m

/-- Planar sensitivity polytope in penalty space $(d, c)$ cut out by the no-later-than-$t^*$ and
no-earlier-than-$t^*$ linear half-spaces for initial belief $b^1 = (1, 0, 0)$. -/
def InSensitivityPolytope (P : Matrix FacilityState FacilityState ℝ) (tStar : ℕ)
    (d c : ℝ) : Prop :=
  ((∑ S' : OpState, pathFactorGap P tStar (tStar + 1) S' * P S'.toFacilityState .D) * d +
      (∑ S' : OpState, pathFactorGap P tStar (tStar + 1) S' * P S'.toFacilityState .C) * c ≤
      ∑ S' : OpState,
        (1 - P S'.toFacilityState .D - P S'.toFacilityState .C) *
          pathFactorGap P tStar (tStar + 1) S') ∧
    ((∑ S' : OpState, pathFactorGap P tStar (tStar - 1) S' * P S'.toFacilityState .D) * d +
      (∑ S' : OpState, pathFactorGap P tStar (tStar - 1) S' * P S'.toFacilityState .C) * c ≤
      ∑ S' : OpState,
        (1 - P S'.toFacilityState .D - P S'.toFacilityState .C) *
          pathFactorGap P tStar (tStar - 1) S')

lemma inSensitivityPolytope_def (P : Matrix FacilityState FacilityState ℝ) (tStar : ℕ)
    (d c : ℝ) :
    InSensitivityPolytope P tStar d c =
      (((∑ S' : OpState, pathFactorGap P tStar (tStar + 1) S' * P S'.toFacilityState .D) * d +
          (∑ S' : OpState, pathFactorGap P tStar (tStar + 1) S' * P S'.toFacilityState .C) * c ≤
          ∑ S' : OpState,
            (1 - P S'.toFacilityState .D - P S'.toFacilityState .C) *
              pathFactorGap P tStar (tStar + 1) S') ∧
        ((∑ S' : OpState, pathFactorGap P tStar (tStar - 1) S' * P S'.toFacilityState .D) * d +
          (∑ S' : OpState, pathFactorGap P tStar (tStar - 1) S' * P S'.toFacilityState .C) * c ≤
          ∑ S' : OpState,
            (1 - P S'.toFacilityState .D - P S'.toFacilityState .C) *
              pathFactorGap P tStar (tStar - 1) S')) := rfl

@[simp, grind =]
lemma inSensitivityPolytope_iff {P : Matrix FacilityState FacilityState ℝ} {tStar : ℕ}
    {d c : ℝ} :
    InSensitivityPolytope P tStar d c ↔
      ((∑ S' : OpState, pathFactorGap P tStar (tStar + 1) S' * P S'.toFacilityState .D) * d +
          (∑ S' : OpState, pathFactorGap P tStar (tStar + 1) S' * P S'.toFacilityState .C) * c ≤
          ∑ S' : OpState,
            (1 - P S'.toFacilityState .D - P S'.toFacilityState .C) *
              pathFactorGap P tStar (tStar + 1) S') ∧
        ((∑ S' : OpState, pathFactorGap P tStar (tStar - 1) S' * P S'.toFacilityState .D) * d +
          (∑ S' : OpState, pathFactorGap P tStar (tStar - 1) S' * P S'.toFacilityState .C) * c ≤
          ∑ S' : OpState,
            (1 - P S'.toFacilityState .D - P S'.toFacilityState .C) *
              pathFactorGap P tStar (tStar - 1) S') := Iff.rfl

/-- Equivalence between membership in `InSensitivityPolytope P tStar d c` and local neighbor
optimality of $t^* \ge 1$ against $t^* - 1$ and $t^* + 1$. -/
lemma inSensitivityPolytope_iff_neighbors {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (d c : ℝ) {tStar : ℕ} (htStar : 1 ≤ tStar) :
    InSensitivityPolytope P tStar d c ↔
      baseValueRec P d c initialOpBelief (tStar - 1) ≤
          baseValueRec P d c initialOpBelief tStar ∧
        baseValueRec P d c initialOpBelief (tStar + 1) ≤
          baseValueRec P d c initialOpBelief tStar := by
  rw [inSensitivityPolytope_iff, ← sensitivity_no_later_iff hP d c tStar,
    ← sensitivity_no_earlier_iff hP d c htStar, and_comm]

/-- Global optimality characterization via the sensitivity polytope: under nonnegative penalties
$d, c \ge 0$, monotone disruption probabilities, and positive no-issue probabilities from
$b^1 = (1, 0, 0)$, $(d, c)$ lies in `InSensitivityPolytope P tStar d c` ($t^* \ge 1$) if and only
if $t^*$ maximizes `baseValueRec` over all $j \in \mathbb{N}$. -/
theorem inSensitivityPolytope_iff_optimal {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hDR : MonotoneOn (obsProbDR P initialOpBelief) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P initialOpBelief) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P initialOpBelief) (Set.Ici 2))
    (hpos : ∀ s, 2 ≤ s → 0 < obsProbNR P initialOpBelief s)
    {tStar : ℕ} (htStar : 1 ≤ tStar) :
    InSensitivityPolytope P tStar d c ↔
      ∀ j : ℕ, baseValueRec P d c initialOpBelief j ≤ baseValueRec P d c initialOpBelief tStar := by
  rw [inSensitivityPolytope_iff_neighbors hP d c htStar,
    ← optimal_waitSteps_iff_neighbors hP hd hc isProbDist_initialOpBelief.nonneg
      hDR hCR hNR hpos htStar]

/-- Finite-horizon optimality characterization via the sensitivity polytope for $1 \le t^*$ and
$t^* + 1 \le T - 1$. -/
theorem inSensitivityPolytope_iff_horizonOptimal {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hDR : MonotoneOn (obsProbDR P initialOpBelief) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P initialOpBelief) (Set.Ici 2))
    (hNR : AntitoneOn (obsProbNR P initialOpBelief) (Set.Ici 2))
    {T tStar : ℕ} (htStar : 1 ≤ tStar) (hT : tStar + 1 ≤ T - 1)
    (hpos : ∀ s, 2 ≤ s → s ≤ tStar + 1 → 0 < obsProbNR P initialOpBelief s) :
    InSensitivityPolytope P tStar d c ↔
      ∀ j ≤ T - 1,
        horizonBaseValue P d c T 1 initialOpBelief j ≤
          horizonBaseValue P d c T 1 initialOpBelief tStar := by
  rw [inSensitivityPolytope_iff_neighbors hP d c htStar,
    ← optimal_waitSteps_le_iff_neighbors hP hd hc isProbDist_initialOpBelief.nonneg
      hDR hCR hNR htStar hT hpos]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · rw [horizonBaseValue_def P d c T 1 initialOpBelief hj,
      horizonBaseValue_def P d c T 1 initialOpBelief (by omega)]
    exact h j hj
  · have hj' := h j hj
    rwa [horizonBaseValue_def P d c T 1 initialOpBelief hj,
      horizonBaseValue_def P d c T 1 initialOpBelief (by omega)] at hj'

/-! ### Non-vacuity verification on a degrading three-state facility matrix -/

/-- Concrete three-state operational degradation matrix with strictly positive transitions
$N \to V \to O$ and monotone disruption rates across all operating periods. -/
noncomputable def monotoneDegradationMatrix : Matrix FacilityState FacilityState ℝ :=
  Matrix.of fun S S' ↦
    match S, S' with
    | .N, .N => 1 / 2 | .N, .V => 1 / 4 | .N, .D => 1 / 8 | .N, .C => 1 / 8
    | .V, .V => 1 / 4 | .V, .O => 1 / 4 | .V, .D => 1 / 4 | .V, .C => 1 / 4
    | .O, .O => 1 / 2 | .O, .D => 1 / 4 | .O, .C => 1 / 4
    | .D, .D => 1     | .C, .C => 1     | .I, .I => 1
    | _, _ => 0

/-- `monotoneDegradationMatrix` satisfies `IsDegradationMatrix`. -/
theorem isDegradationMatrix_monotoneDegradationMatrix :
    IsDegradationMatrix monotoneDegradationMatrix := by
  rw [isDegradationMatrix_iff_entries, Matrix.mem_rowStochastic_iff_sum]
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, by norm_num [monotoneDegradationMatrix]⟩
  · cases i <;> cases j <;> norm_num [monotoneDegradationMatrix]
  · cases i <;> simp [sum_facilityState, monotoneDegradationMatrix] <;> norm_num

private lemma probDR_monotoneDegradationMatrix {b : OpState → ℝ}
    (hb : ProbabilityTheory.IsProbDist b) :
    probDR monotoneDegradationMatrix b = 1 / 4 - 1 / 8 * b .N := by
  have hsum := hb.sum_eq_one
  rw [sum_opState] at hsum
  rw [probDR_eq]
  norm_num [monotoneDegradationMatrix]
  linarith

private lemma probCR_monotoneDegradationMatrix {b : OpState → ℝ}
    (hb : ProbabilityTheory.IsProbDist b) :
    probCR monotoneDegradationMatrix b = 1 / 4 - 1 / 8 * b .N := by
  have hsum := hb.sum_eq_one
  rw [sum_opState] at hsum
  rw [probCR_eq]
  norm_num [monotoneDegradationMatrix]
  linarith

private lemma probNR_monotoneDegradationMatrix {b : OpState → ℝ}
    (hb : ProbabilityTheory.IsProbDist b) :
    probNR monotoneDegradationMatrix b = 1 / 2 + 1 / 4 * b .N := by
  have hsum := hb.sum_eq_one
  rw [sum_opState] at hsum
  rw [probNR_eq isDegradationMatrix_monotoneDegradationMatrix]
  norm_num [monotoneDegradationMatrix]
  linarith

private lemma isProbDist_beliefAt_monotoneDegradationMatrix (t : ℕ) :
    ProbabilityTheory.IsProbDist
      (beliefAt monotoneDegradationMatrix initialOpBelief t) := by
  induction t with
  | zero => simpa using isProbDist_initialOpBelief
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using isProbDist_initialOpBelief
    · rw [beliefAt_succ _ _ hn]
      refine isProbDist_beliefUpdate isDegradationMatrix_monotoneDegradationMatrix ih ?_
      rw [probNR_monotoneDegradationMatrix ih]
      linarith [ih.nonneg .N]

private lemma antitone_beliefAt_N_monotoneDegradationMatrix :
    Antitone (fun t ↦ beliefAt monotoneDegradationMatrix initialOpBelief t .N) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have hb := isProbDist_beliefAt_monotoneDegradationMatrix t
    have hbN : 0 ≤ beliefAt monotoneDegradationMatrix initialOpBelief t .N := hb.nonneg .N
    have hnr := probNR_monotoneDegradationMatrix hb
    have hpos : 0 < probNR monotoneDegradationMatrix
        (beliefAt monotoneDegradationMatrix initialOpBelief t) := by linarith
    rw [beliefAt_succ _ _ ht,
      beliefUpdate_N isDegradationMatrix_monotoneDegradationMatrix, hnr]
    have hNN : monotoneDegradationMatrix .N .N = 1 / 2 := rfl
    rw [hNN, div_le_iff₀ (by linarith)]
    nlinarith

private lemma monotoneOn_obsProbDR_monotoneDegradationMatrix :
    MonotoneOn (obsProbDR monotoneDegradationMatrix initialOpBelief) (Set.Ici 2) := by
  intro s₁ _ s₂ _ hs
  rw [obsProbDR_def, obsProbDR_def,
    probDR_monotoneDegradationMatrix (isProbDist_beliefAt_monotoneDegradationMatrix (s₁ - 1)),
    probDR_monotoneDegradationMatrix (isProbDist_beliefAt_monotoneDegradationMatrix (s₂ - 1))]
  have hN := antitone_beliefAt_N_monotoneDegradationMatrix (Nat.sub_le_sub_right hs 1)
  linarith

private lemma monotoneOn_obsProbCR_monotoneDegradationMatrix :
    MonotoneOn (obsProbCR monotoneDegradationMatrix initialOpBelief) (Set.Ici 2) := by
  intro s₁ _ s₂ _ hs
  rw [obsProbCR_def, obsProbCR_def,
    probCR_monotoneDegradationMatrix (isProbDist_beliefAt_monotoneDegradationMatrix (s₁ - 1)),
    probCR_monotoneDegradationMatrix (isProbDist_beliefAt_monotoneDegradationMatrix (s₂ - 1))]
  have hN := antitone_beliefAt_N_monotoneDegradationMatrix (Nat.sub_le_sub_right hs 1)
  linarith

private lemma antitoneOn_obsProbNR_monotoneDegradationMatrix :
    AntitoneOn (obsProbNR monotoneDegradationMatrix initialOpBelief) (Set.Ici 2) := by
  intro s₁ _ s₂ _ hs
  rw [obsProbNR_def, obsProbNR_def,
    probNR_monotoneDegradationMatrix (isProbDist_beliefAt_monotoneDegradationMatrix (s₁ - 1)),
    probNR_monotoneDegradationMatrix (isProbDist_beliefAt_monotoneDegradationMatrix (s₂ - 1))]
  have hN := antitone_beliefAt_N_monotoneDegradationMatrix (Nat.sub_le_sub_right hs 1)
  linarith

private lemma obsProbNR_pos_monotoneDegradationMatrix (s : ℕ) :
    0 < obsProbNR monotoneDegradationMatrix initialOpBelief s := by
  have hb := isProbDist_beliefAt_monotoneDegradationMatrix (s - 1)
  rw [obsProbNR_def, probNR_monotoneDegradationMatrix hb]
  linarith [hb.nonneg .N]

/-- Joint non-vacuity witness confirming that all structural, observation-monotonicity, positivity,
interior-optimality, immediate-stopping, and sensitivity-polytope hypotheses are simultaneously
inhabited on `monotoneDegradationMatrix` with $b^1 = (1, 0, 0)$, $d = 4$, $c = 1$, and $T = 5$. -/
theorem exists_conditional_plans_joint_witness :
    ∃ (P : Matrix FacilityState FacilityState ℝ) (b₁ : OpState → ℝ) (d c : ℝ),
      IsDegradationMatrix P ∧ ProbabilityTheory.IsProbDist b₁ ∧ 0 < d ∧ 0 < c ∧
      MonotoneOn (obsProbDR P b₁) (Set.Ici 2) ∧
      MonotoneOn (obsProbCR P b₁) (Set.Ici 2) ∧
      AntitoneOn (obsProbNR P b₁) (Set.Ici 2) ∧
      (∀ s, 2 ≤ s → 0 < obsProbNR P b₁ s) ∧
      horizonBaseValue P d c 5 2 (beliefAt P b₁ 2) 1 <
        horizonBaseValue P d c 5 2 (beliefAt P b₁ 2) 0 ∧
      horizonBaseValue P d c 5 1 b₁ 0 < horizonBaseValue P d c 5 1 b₁ 1 ∧
      (∀ j ≤ 4, horizonBaseValue P d c 5 1 b₁ j ≤ horizonBaseValue P d c 5 1 b₁ 1) ∧
      InSensitivityPolytope P 1 d c := by
  let P := monotoneDegradationMatrix
  have hP := isDegradationMatrix_monotoneDegradationMatrix
  have hDR := monotoneOn_obsProbDR_monotoneDegradationMatrix
  have hCR := monotoneOn_obsProbCR_monotoneDegradationMatrix
  have hNR := antitoneOn_obsProbNR_monotoneDegradationMatrix
  have hpos : ∀ s, 2 ≤ s → 0 < obsProbNR P initialOpBelief s :=
    fun s _ ↦ obsProbNR_pos_monotoneDegradationMatrix s
  have hb2_N : beliefAt P initialOpBelief 2 .N = 2 / 3 := by
    rw [beliefAt_succ P initialOpBelief le_rfl, beliefAt_one,
      beliefUpdate_N hP, probNR_monotoneDegradationMatrix isProbDist_initialOpBelief]
    norm_num [P, monotoneDegradationMatrix]
  have hscore1 : baseSSMScore P 4 1 (beliefAt P initialOpBelief 1) = 1 / 8 := by
    rw [baseSSMScore_beliefAt_eq, obsProbNR_succ, obsProbDR_succ, obsProbCR_succ, beliefAt_one,
      probNR_monotoneDegradationMatrix isProbDist_initialOpBelief,
      probDR_monotoneDegradationMatrix isProbDist_initialOpBelief,
      probCR_monotoneDegradationMatrix isProbDist_initialOpBelief]
    norm_num
  have hscore2 : baseSSMScore P 4 1 (beliefAt P initialOpBelief 2) = -(1 / 6) := by
    have hb2 := isProbDist_beliefAt_monotoneDegradationMatrix 2
    rw [baseSSMScore_beliefAt_eq, obsProbNR_succ, obsProbDR_succ, obsProbCR_succ,
      probNR_monotoneDegradationMatrix hb2, probDR_monotoneDegradationMatrix hb2,
      probCR_monotoneDegradationMatrix hb2, hb2_N]
    norm_num
  have hV2 : horizonBaseValue P 4 1 5 2 (beliefAt P initialOpBelief 2) 1 <
      horizonBaseValue P 4 1 5 2 (beliefAt P initialOpBelief 2) 0 := by
    have hsub := horizonBaseValue_one_sub_zero P 4 1 (T := 5) (t := 2) (by omega)
      (beliefAt P initialOpBelief 2)
    linarith
  have hV1_0 : horizonBaseValue P 4 1 5 1 initialOpBelief 0 <
      horizonBaseValue P 4 1 5 1 initialOpBelief 1 := by
    have hsub := horizonBaseValue_one_sub_zero P 4 1 (T := 5) (t := 1) (by omega) initialOpBelief
    rw [beliefAt_one] at hscore1
    linarith
  have hrec01 : baseValueRec P 4 1 initialOpBelief 0 ≤ baseValueRec P 4 1 initialOpBelief 1 := by
    have h := baseSSMScore_def P 4 1 initialOpBelief
    rw [beliefAt_one] at hscore1
    linarith
  have hrec21 : baseValueRec P 4 1 initialOpBelief 2 ≤ baseValueRec P 4 1 initialOpBelief 1 := by
    have hstep := baseValueRec_succ_sub P 4 1 initialOpBelief 1
    have hsurv : survivalProb P initialOpBelief 1 = 3 / 4 := by
      rw [survivalProb_succ, survivalProb_zero, one_mul, obsProbNR_succ, beliefAt_one,
        probNR_monotoneDegradationMatrix isProbDist_initialOpBelief]
      norm_num
    rw [hsurv, hscore2] at hstep
    linarith
  have hpoly : InSensitivityPolytope P 1 4 1 :=
    (inSensitivityPolytope_iff_neighbors hP 4 1 le_rfl).mpr ⟨hrec01, hrec21⟩
  have hopt : ∀ j ≤ 4,
      horizonBaseValue P 4 1 5 1 initialOpBelief j ≤
        horizonBaseValue P 4 1 5 1 initialOpBelief 1 :=
    (inSensitivityPolytope_iff_horizonOptimal hP (by norm_num) (by norm_num)
      hDR hCR hNR (T := 5) le_rfl (by omega) (fun s hs _ ↦ hpos s hs)).mp hpoly
  exact ⟨P, initialOpBelief, 4, 1, hP, isProbDist_initialOpBelief, by norm_num, by norm_num,
    hDR, hCR, hNR, hpos, hV2, hV1_0, hopt, hpoly⟩

/-- Concrete degradation-matrix witness showing that the typographical $+ p_{NC}$ sign in the
inline prose expression $p_{NO} + p_{NV} + p_{NN} = 1 - p_{ND} + p_{NC}$ fails whenever
$p_{NC} > 0$, whereas `IsDegradationMatrix.row_N_eq` gives $1 - p_{ND} - p_{NC}$. -/
theorem counterexample_row_N_sign_typo :
    IsDegradationMatrix monotoneDegradationMatrix ∧
      0 < monotoneDegradationMatrix .N .C ∧
      monotoneDegradationMatrix .N .O + monotoneDegradationMatrix .N .V +
          monotoneDegradationMatrix .N .N ≠
        1 - monotoneDegradationMatrix .N .D + monotoneDegradationMatrix .N .C ∧
      monotoneDegradationMatrix .N .O + monotoneDegradationMatrix .N .V +
          monotoneDegradationMatrix .N .N =
        1 - monotoneDegradationMatrix .N .D - monotoneDegradationMatrix .N .C :=
  ⟨isDegradationMatrix_monotoneDegradationMatrix, by norm_num [monotoneDegradationMatrix],
    by norm_num [monotoneDegradationMatrix],
    by linarith [isDegradationMatrix_monotoneDegradationMatrix.row_N_eq]⟩

end Papers.arxiv_2310_15146
