module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Edwards, "Quantum Honest Byzantine
   Agreement as a Distributed Quantum Algorithm", arXiv:2301.02944,
   https://arxiv.org/abs/2301.02944. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02944.Neuron

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gate Timing Model, Decoherence Budget, and Participant-Capacity Scaling

This module formalizes Section 4 (*Calculations*, `main.tex:207-393`) and the quantitative
scaling claims in Section 5 (*Discussion*, `main.tex:394-412`) of `arXiv:2301.02944`
(*Quantum Honest Byzantine Agreement as a Distributed Quantum Algorithm*, Marcus Edwards).

## Main definitions

* `HardwareTimingParams`, `HardwareTimingParams.tU2`: IBM Q physical gate-duration and
  coherence-time parameters (all in nanoseconds), instantiated at `melbourneParams`,
  `projected1msParams`, and `projected5msParams` (`main.tex:219, 231, 272, 290, 398`).
* `timeEq5`, `timeTwoCCZ`, `timeEq6`, `timeRepPaper`, `timeRepCorrected`,
  `timeRepTwoCCZCorrected`: gate-cost formulas for $T(U_{ki})$, $T(D)$, and $T_{\mathrm{rep}}$
  (Eqs. (5)–(7), `main.tex:302-328`).
* `tAssoc`: total associative-measuring-neuron execution time $T_{\mathrm{assoc}}$
  (Eq. (8), `main.tex:337`).
* `capacityMaxNTrueGeneral`, `capacityMaxNTrue`: exact algebraic solution of the continuous
  decoherence-budget equation (`main.tex:371`) and its worst-case (`b_k = 1`) specialization.
* `capacityMaxNPaperGeneral`, `capacityMaxNPaper`: the paper's literal formulas in
  `main.tex:375` and `main.tex:385`.

## Main results

* `timeEq5_melbourne`, `timeTwoCCZ_melbourne`: $2 \cdot 0 + 6 \cdot 350 = 2100\text{ ns}$
  (Eq. (5)), while two CCZ gates require $12 \cdot 350 = 4200\text{ ns}$ (`main.tex:241, 307`).
* `timeEq6_melbourne_eq`, `timeEq6_melbourne_ne_640`: formal disproof of the literal Eq. (6)
  sum $2 \cdot 0 + 4 \cdot 70 + 1 \cdot 350 = 640\text{ ns}$ (the true sum is $630\text{ ns}$,
  making $T_{\mathrm{rep}} = 2730\text{ ns}$ rather than $2740\text{ ns}$).
* `tAssoc_le_of_le`, `tAssoc_weightZScore_bounds`: exact upper/lower bounds on Eq. (8),
  including the z-score cancellation bound $(l(b - 1)) T_{\mathrm{rep}} < T_{\mathrm{assoc}}
  \le (l b) T_{\mathrm{rep}}$.
* `solve_L371_iff`, `solve_L371_worstCase_iff`, `paper_L375_eq_true_iff`,
  `paper_L385_not_solution_of_L371`, `paper_L385_melbourne_discrepancy`: formal disproof of
  the algebraic step from `main.tex:371` to `main.tex:375, 385` (omitted distribution of
  $2/|P|$ over $-\sum b_k$) and sharp repair showing linear capacity scaling $|P| < 2 T_2 /
  T_{\mathrm{rep}}$ (`16` participants on Melbourne, `3649` at $T_2 = 5\text{ ms}$).
* `capacityMaxNPaper_pos_iff`, `capacityMaxNPaper_melbourne_threshold`,
  `capacityMaxNPaper_future_thresholds`: exact verification of the paper's numeric thresholds
  ($\approx 6$ on Melbourne, $\approx 85$ at $T_2 = 5\text{ ms}$) under its literal `main.tex:385`
  expression.
-/

public section

namespace Papers.arxiv_2301_02944

open Finset

/-! ### 1. Hardware Timing Parameters and Gate-Time Equations (5)–(7) (`main.tex:219-329`) -/

/-- IBM Q hardware gate-duration and $T_2$ coherence-time parameters, all measured in
nanoseconds (`main.tex:219, 231, 272, 290`). -/
@[ext]
structure HardwareTimingParams where
  /-- Duration of a frame-change (`u1`) gate (ns). -/
  tU1 : ℝ
  /-- Duration of a Gaussian-Derivative (`GD`) pulse (ns). -/
  tGD : ℝ
  /-- Buffer duration invoked by a `GD` pulse (ns). -/
  tBuffer : ℝ
  /-- Duration of a `CX` (CNOT) gate (ns). -/
  tCX : ℝ
  /-- Qubit $T_2$ decoherence time (ns). -/
  t2 : ℝ

/-- Total duration of a `u2` gate (`GD` pulse plus buffer; `main.tex:290`). -/
def HardwareTimingParams.tU2 (p : HardwareTimingParams) : ℝ :=
  p.tGD + p.tBuffer

/-- IBM Q 16 Melbourne parameters (`main.tex:219, 231, 272, 290`):
`tU1 = 0`, `tGD = 60`, `tBuffer = 10`, `tCX = 350`, `T2 = 22.40 μs = 22400 ns`. -/
def melbourneParams : HardwareTimingParams where
  tU1 := 0
  tGD := 60
  tBuffer := 10
  tCX := 350
  t2 := 22400

/-- Projected IBM hardware parameters at $T_2 = 1\text{ ms} = 1{,}000{,}000\text{ ns}$
(`main.tex:398`). -/
def projected1msParams : HardwareTimingParams where
  tU1 := 0
  tGD := 60
  tBuffer := 10
  tCX := 350
  t2 := 1000000

/-- Projected IBM hardware parameters at $T_2 = 5\text{ ms} = 5{,}000{,}000\text{ ns}$
(`main.tex:398`). -/
def projected5msParams : HardwareTimingParams where
  tU1 := 0
  tGD := 60
  tBuffer := 10
  tCX := 350
  t2 := 5000000

/-- On IBM Q 16 Melbourne, a `u2` gate takes `60 + 10 = 70` ns (`main.tex:290`). -/
theorem melbourne_tU2 : melbourneParams.tU2 = 70 := by
  norm_num [HardwareTimingParams.tU2, melbourneParams]

/-- Literal Eq. (5) (`main.tex:307`) formula $2 \cdot t_{u1} + 6 \cdot t_{CX}$. -/
def timeEq5 (p : HardwareTimingParams) : ℝ :=
  2 * p.tU1 + 6 * p.tCX

/-- CX-only duration for two `CCZ` gates ($2 \times 6 = 12$ CX gates; `main.tex:241, 302`). -/
def timeTwoCCZ (p : HardwareTimingParams) : ℝ :=
  12 * p.tCX

/-- Literal Eq. (6) (`main.tex:317`) LHS formula
$2 \cdot t_{u1} + 4 \cdot t_{u2} + 1 \cdot t_{CX}$. -/
def timeEq6 (p : HardwareTimingParams) : ℝ :=
  2 * p.tU1 + 4 * p.tU2 + 1 * p.tCX

/-- Paper's Eq. (7) repetition time $T_{\mathrm{rep}} = 2740\text{ ns}$ (`main.tex:327`). -/
def timeRepPaper : ℝ := 2740

/-- Corrected repetition time $T(U_{ki}) + T(D)$ using `timeEq5` and `timeEq6`. -/
def timeRepCorrected (p : HardwareTimingParams) : ℝ :=
  timeEq5 p + timeEq6 p

/-- Repetition time using two full 6-CX `CCZ` gates (`12` CX gates) plus `timeEq6`. -/
def timeRepTwoCCZCorrected (p : HardwareTimingParams) : ℝ :=
  timeTwoCCZ p + timeEq6 p

/-- Arithmetic verification of Eq. (5) (`main.tex:307`):
$2 \cdot 0 + 6 \cdot 350 = 2100\text{ ns}$. -/
theorem timeEq5_melbourne : timeEq5 melbourneParams = 2100 := by
  norm_num [timeEq5, melbourneParams]

/-- Two `CCZ` gates (each requiring 6 `CX` gates per `main.tex:241`) require `4200` ns of `CX`
time on Melbourne, twice the `2100` ns of Eq. (5). -/
theorem timeTwoCCZ_melbourne :
    timeTwoCCZ melbourneParams = 4200 ∧ timeTwoCCZ melbourneParams ≠ 2100 := by
  norm_num [timeTwoCCZ, melbourneParams]

/-- Exact value of the Eq. (6) LHS on Melbourne (`main.tex:317`):
$2 \cdot 0 + 4 \cdot 70 + 1 \cdot 350 = 630\text{ ns}$. -/
theorem timeEq6_melbourne_eq : timeEq6 melbourneParams = 630 := by
  norm_num [timeEq6, HardwareTimingParams.tU2, melbourneParams]

/-- Formal disproof of the literal Eq. (6) evaluation (`main.tex:317`):
$2 \cdot 0 + 4 \cdot 70 + 1 \cdot 350 \neq 640$. -/
theorem timeEq6_melbourne_ne_640 : timeEq6 melbourneParams ≠ 640 := by
  rw [timeEq6_melbourne_eq]
  norm_num

/-- Eq. (7) (`main.tex:327`) arithmetic comparing the paper's `2100 + 640` with the
corrected `630` and two-CCZ sums. -/
theorem timeRep_melbourne_comparison :
    (2100 : ℝ) + 640 = timeRepPaper ∧
      timeRepCorrected melbourneParams = 2730 ∧
      timeRepCorrected melbourneParams ≠ timeRepPaper ∧
      timeRepTwoCCZCorrected melbourneParams = 4830 := by
  norm_num [timeRepPaper, timeRepCorrected, timeRepTwoCCZCorrected, timeEq5, timeTwoCCZ,
    timeEq6, HardwareTimingParams.tU2, melbourneParams]

/-! ### 2. Equation (8): Total Associative Measuring Neuron Execution Time (`main.tex:336-338`) -/

/-- Eq. (8) (`main.tex:337`): total execution time
$T_{\mathrm{assoc}} = \sum_i \lfloor b_k + N_i \rfloor \cdot T_{\mathrm{rep}}$. -/
noncomputable def tAssoc {m : ℕ} (tRep b : ℝ) (N : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, (⌊b + N i⌋ : ℝ)) * tRep

/-- Upper bounds on $T_{\mathrm{assoc}}$ when every standard score satisfies $N_i \le M$. -/
theorem tAssoc_le_of_le {m : ℕ} {tRep b M : ℝ} (ht : 0 ≤ tRep) {N : Fin m → ℝ}
    (hM : ∀ i : Fin m, N i ≤ M) :
    tAssoc tRep b N ≤ (m : ℝ) * (⌊b + M⌋ : ℝ) * tRep ∧
      tAssoc tRep b N ≤ (m : ℝ) * (b + M) * tRep := by
  have hsum_floor : ∑ i : Fin m, (⌊b + N i⌋ : ℝ) ≤ (m : ℝ) * (⌊b + M⌋ : ℝ) := by
    calc
      ∑ i : Fin m, (⌊b + N i⌋ : ℝ) ≤ ∑ _i : Fin m, (⌊b + M⌋ : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact Int.cast_le.mpr (Int.floor_mono (by linarith [hM i]))
      _ = (m : ℝ) * (⌊b + M⌋ : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfloor_le : (⌊b + M⌋ : ℝ) ≤ b + M := Int.floor_le (b + M)
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  constructor
  · exact mul_le_mul_of_nonneg_right hsum_floor ht
  · calc
      tAssoc tRep b N ≤ (m : ℝ) * (⌊b + M⌋ : ℝ) * tRep :=
        mul_le_mul_of_nonneg_right hsum_floor ht
      _ ≤ (m : ℝ) * (b + M) * tRep := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfloor_le hm_nonneg) ht

/-- Exact z-score cancellation bounds on Eq. (8): when `N = weightZScore w` (`0 < weightStdDev w`,
so `2 ≤ l`, and `0 < tRep`), since $\sum_i N_i = 0$ and $x - 1 < \lfloor x \rfloor \le x$, the
total time satisfies $l (b - 1) T_{\mathrm{rep}} < T_{\mathrm{assoc}} \le l b T_{\mathrm{rep}}$. -/
theorem tAssoc_weightZScore_bounds {l : ℕ} {tRep : ℝ} (ht : 0 < tRep)
    (b : ℝ) (w : Fin l → ℝ) (hsd : 0 < weightStdDev w) :
    (l : ℝ) * (b - 1) * tRep < tAssoc tRep b (weightZScore w) ∧
      tAssoc tRep b (weightZScore w) ≤ (l : ℝ) * b * tRep := by
  have hl : 0 < l := Nat.lt_of_lt_of_le (by omega) (two_le_of_weightStdDev_pos hsd)
  have hsum_id : ∑ i : Fin l, (b + weightZScore w i) = (l : ℝ) * b :=
    sum_bias_add_weightZScore b w hsd
  have hlt : (l : ℝ) * (b - 1) < ∑ i : Fin l, (⌊b + weightZScore w i⌋ : ℝ) := by
    have h1 : (l : ℝ) * (b - 1) = ∑ i : Fin l, (b + weightZScore w i - 1) := by
      rw [Finset.sum_sub_distrib, hsum_id, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      ring
    rw [h1]
    refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hl))
      fun i _ ↦ Int.sub_one_lt_floor (b + weightZScore w i)
  have hle : ∑ i : Fin l, (⌊b + weightZScore w i⌋ : ℝ) ≤ (l : ℝ) * b := by
    rw [← hsum_id]
    exact Finset.sum_le_sum fun i _ ↦ Int.floor_le (b + weightZScore w i)
  exact ⟨mul_lt_mul_of_pos_right hlt ht, mul_le_mul_of_nonneg_right hle ht.le⟩

/-! ### 3. Participant-Capacity Scaling: Disproof of `main.tex:375, 385` and Sharp Repair -/

/-- Exact algebraic solution of `main.tex:371`,
$T_2 / T_{\mathrm{rep}} - S_b = \frac{|P|}{2} \max(N_i)$, for general bias sum $S_b$. -/
noncomputable def capacityMaxNTrueGeneral (t2 tRep p Sb : ℝ) : ℝ :=
  (2 / p) * (t2 / tRep - Sb)

/-- Exact worst-case (`b_k = 1`, $S_b = |P|/2$) solution of `main.tex:371`:
$\max(N_i \mid |P|) = \frac{2}{|P|} \cdot \frac{T_2}{T_{\mathrm{rep}}} - 1$. -/
noncomputable def capacityMaxNTrue (t2 tRep p : ℝ) : ℝ :=
  (2 / p) * (t2 / tRep) - 1

/-- Paper's literal formula in `main.tex:375` (omitting parentheses around $T_2/T_{\mathrm{rep}}
- S_b$ when multiplying by $2/|P|$). -/
noncomputable def capacityMaxNPaperGeneral (t2 tRep p Sb : ℝ) : ℝ :=
  (2 / p) * (t2 / tRep) - Sb

/-- Paper's literal worst-case formula in `main.tex:385`:
$\max(N_i \mid |P|) = \frac{2}{|P|} \cdot \frac{T_2}{T_{\mathrm{rep}}} - \frac{|P|}{2}$. -/
noncomputable def capacityMaxNPaper (t2 tRep p : ℝ) : ℝ :=
  (2 / p) * (t2 / tRep) - p / 2

/-- Exact equivalence solving `main.tex:371` (`B - Sb = (p / 2) * M`) for `M` (`p ≠ 0`,
`tRep ≠ 0`). -/
theorem solve_L371_iff {t2 tRep p Sb M : ℝ} (hp : p ≠ 0) (ht : tRep ≠ 0) :
    t2 / tRep - Sb = (p / 2) * M ↔ M = capacityMaxNTrueGeneral t2 tRep p Sb := by
  unfold capacityMaxNTrueGeneral
  constructor
  · intro h
    calc
      M = (2 / p) * ((p / 2) * M) := by field_simp [hp]
      _ = (2 / p) * (t2 / tRep - Sb) := by rw [← h]
  · intro h
    rw [h]
    field_simp [hp, ht]

/-- Worst-case (`Sb = p / 2`) specialization of `solve_L371_iff`: the exact solution is
`capacityMaxNTrue t2 tRep p = (2 / p) * (t2 / tRep) - 1`, NOT `(2 / p) * (t2 / tRep) - p / 2`. -/
theorem solve_L371_worstCase_iff {t2 tRep p M : ℝ} (hp : p ≠ 0) (ht : tRep ≠ 0) :
    t2 / tRep - p / 2 = (p / 2) * M ↔ M = capacityMaxNTrue t2 tRep p := by
  rw [solve_L371_iff hp ht]
  have hEq : capacityMaxNTrueGeneral t2 tRep p (p / 2) = capacityMaxNTrue t2 tRep p := by
    unfold capacityMaxNTrueGeneral capacityMaxNTrue
    field_simp [hp, ht]
  rw [hEq]

/-- Formal disproof of the algebraic step from `main.tex:371` to `main.tex:375`:
for `p ≠ 0` and `tRep ≠ 0`, the paper's `capacityMaxNPaperGeneral` agrees with the true solution
`capacityMaxNTrueGeneral` iff `Sb = 0 ∨ p = 2`. -/
theorem paper_L375_eq_true_iff {t2 tRep p Sb : ℝ} (hp : p ≠ 0) (ht : tRep ≠ 0) :
    capacityMaxNPaperGeneral t2 tRep p Sb = capacityMaxNTrueGeneral t2 tRep p Sb ↔
      Sb = 0 ∨ p = 2 := by
  unfold capacityMaxNPaperGeneral capacityMaxNTrueGeneral
  have hdiff :
      ((2 / p) * (t2 / tRep) - Sb) - (2 / p) * (t2 / tRep - Sb) = Sb * (2 - p) / p := by
    field_simp [hp, ht]
    ring
  rw [← sub_eq_zero, hdiff, div_eq_zero_iff]
  simp only [hp, or_false, mul_eq_zero, sub_eq_zero, eq_comm (a := (2 : ℝ))]

/-- Formal disproof of `main.tex:385` as a solution of `main.tex:371`: for every `p > 0` with
`p ≠ 2` and `tRep > 0`, substituting `capacityMaxNPaper` into `main.tex:371` fails. -/
theorem paper_L385_not_solution_of_L371 {t2 tRep p : ℝ} (hp : 0 < p) (hp2 : p ≠ 2)
    (ht : 0 < tRep) :
    t2 / tRep - p / 2 ≠ (p / 2) * capacityMaxNPaper t2 tRep p := by
  intro h
  have hsol := (solve_L371_worstCase_iff hp.ne' ht.ne').mp h
  have hne : capacityMaxNPaper t2 tRep p ≠ capacityMaxNTrue t2 tRep p := by
    have hdiff : capacityMaxNPaper t2 tRep p - capacityMaxNTrue t2 tRep p = (2 - p) / 2 := by
      unfold capacityMaxNPaper capacityMaxNTrue
      ring
    intro heq
    rw [heq, sub_self] at hdiff
    have : p = 2 := by linarith
    exact hp2 this
  exact hne hsol

/-- Concrete Melbourne counterexample (`main.tex:385-390`): at `|P| = 6`, `T2 = 22400 ns`,
`T_rep = 2740 ns`, the paper's `main.tex:385` formula is negative (leading to the paper's
claim that 6 participants exhaust coherence), whereas the exact solution of `main.tex:371`
satisfies `capacityMaxNTrue > 1` and 3 inputs (`|P|/2 = 3`) with worst-case bias `b_k = 1` and
`N_i = 1` execute in `16440 ns < 22400 ns = T2`. -/
theorem paper_L385_melbourne_discrepancy :
    capacityMaxNPaper 22400 2740 6 < 0 ∧
      1 < capacityMaxNTrue 22400 2740 6 ∧
      tAssoc 2740 1 (fun _ : Fin 3 ↦ (1 : ℝ)) = 16440 ∧
      tAssoc 2740 1 (fun _ : Fin 3 ↦ (1 : ℝ)) < melbourneParams.t2 := by
  have ht : tAssoc 2740 1 (fun _ : Fin 3 ↦ (1 : ℝ)) = 16440 := by
    unfold tAssoc
    simp
    norm_num
  refine ⟨?_, ?_, ht, ?_⟩
  · unfold capacityMaxNPaper; norm_num
  · unfold capacityMaxNTrue; norm_num
  · rw [ht]; norm_num [melbourneParams]

/-- Exact linear-scaling positivity criterion for the repaired capacity formula:
`0 < capacityMaxNTrue t2 tRep p ↔ p * tRep < 2 * t2` (for `0 < p`, `0 < tRep`). -/
theorem capacityMaxNTrue_pos_iff {t2 tRep p : ℝ} (hp : 0 < p) (ht : 0 < tRep) :
    0 < capacityMaxNTrue t2 tRep p ↔ p * tRep < 2 * t2 := by
  unfold capacityMaxNTrue
  rw [sub_pos]
  have hmul : (2 / p) * (t2 / tRep) = (2 * t2) / (p * tRep) := by ring
  rw [hmul, one_lt_div (mul_pos hp ht)]

/-- Repaired Melbourne participant capacity (`T2 = 22400 ns`): up to `16` participants under both
`T_rep = 2740 ns` and the Eq. (6)-corrected `T_rep = 2730 ns`, and up to `9` participants under
the full two-CCZ `T_rep = 4830 ns`. -/
theorem capacityMaxNTrue_melbourne_thresholds :
    (0 < capacityMaxNTrue 22400 2740 16 ∧ capacityMaxNTrue 22400 2740 17 < 0) ∧
      (0 < capacityMaxNTrue 22400 2730 16 ∧ capacityMaxNTrue 22400 2730 17 < 0) ∧
      (0 < capacityMaxNTrue 22400 4830 9 ∧ capacityMaxNTrue 22400 4830 10 < 0) := by
  unfold capacityMaxNTrue
  norm_num

/-- Repaired future-hardware participant capacity (`T_rep = 2740 ns`, `main.tex:398`):
linear scaling supports up to `729` participants at $T_2 = 1\text{ ms}$ and up to `3649`
participants at $T_2 = 5\text{ ms}$ (rather than the paper's `85`). -/
theorem capacityMaxNTrue_future_thresholds :
    (0 < capacityMaxNTrue 1000000 2740 729 ∧ capacityMaxNTrue 1000000 2740 730 < 0) ∧
      (0 < capacityMaxNTrue 5000000 2740 3649 ∧ capacityMaxNTrue 5000000 2740 3650 < 0) := by
  unfold capacityMaxNTrue
  norm_num

/-- Square-root-scaling positivity criterion for the paper's literal `main.tex:385` expression:
`0 < capacityMaxNPaper t2 tRep p ↔ p ^ 2 < 4 * t2 / tRep` (for `0 < p`, `0 < tRep`). -/
theorem capacityMaxNPaper_pos_iff {t2 tRep p : ℝ} (hp : 0 < p) (ht : 0 < tRep) :
    0 < capacityMaxNPaper t2 tRep p ↔ p ^ 2 < 4 * t2 / tRep := by
  unfold capacityMaxNPaper
  rw [sub_pos]
  have h1 : p / 2 < 2 / p * (t2 / tRep) ↔ p * (p / 2) < p * (2 / p * (t2 / tRep)) :=
    (mul_lt_mul_iff_right₀ hp).symm
  rw [h1]
  have hL : p * (p / 2) = p ^ 2 / 2 := by ring
  have hR : p * (2 / p * (t2 / tRep)) = (4 * t2 / tRep) / 2 := by
    field_simp [hp.ne', ht.ne']
    ring
  rw [hL, hR]
  constructor <;> intro h <;> linarith

/-- Verification of the paper's Melbourne threshold (`main.tex:390, 410`): under its literal
`main.tex:385` formula, the positive-capacity root lies strictly between `5` and `6`
(`5^2 = 25 < 4 * 22400 / 2740 < 36 = 6^2`). -/
theorem capacityMaxNPaper_melbourne_threshold :
    0 < capacityMaxNPaper 22400 2740 5 ∧ capacityMaxNPaper 22400 2740 6 < 0 := by
  unfold capacityMaxNPaper
  norm_num

/-- Verification of the paper's projected $5\text{ ms}$ threshold (`main.tex:398, 410`): under its
literal `main.tex:385` formula, the positive-capacity root at $T_2 = 5\text{ ms}$ lies strictly
between `85` and `86` (explaining "roughly 85 participants"), while $T_2 = 1\text{ ms}$ gives a
root between `38` and `39`. -/
theorem capacityMaxNPaper_future_thresholds :
    (0 < capacityMaxNPaper 5000000 2740 85 ∧ capacityMaxNPaper 5000000 2740 86 < 0) ∧
      (0 < capacityMaxNPaper 1000000 2740 38 ∧ capacityMaxNPaper 1000000 2740 39 < 0) := by
  unfold capacityMaxNPaper
  norm_num

/-- At `|P| = 6`, the repaired capacity on IBM Q 16 Melbourne (`T2 = 22400 ns`, `T_rep = 2740 ns`)
is strictly positive. -/
theorem capacityMaxNTrue_melbourne_six_pos :
    0 < capacityMaxNTrue melbourneParams.t2 timeRepPaper 6 := by
  have h := paper_L385_melbourne_discrepancy.2.1
  change 0 < capacityMaxNTrue 22400 2740 6
  linarith

/-- Off-by-one summation index note (`main.tex:346, 355, 380`): an inclusive 0-indexed sum
$\sum_{i=0}^{m} b_k$ has $m + 1$ terms rather than $m = |P|/2$ terms, exceeding the $m$-term sum
by $b_k$. -/
theorem sum_range_succ_sub_sum_fin (m : ℕ) (b : ℝ) :
    (∑ _i ∈ Finset.range (m + 1), b) - (∑ _i : Fin m, b) = b := by
  simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

end Papers.arxiv_2301_02944

end
