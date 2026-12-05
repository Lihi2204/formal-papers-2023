module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengzi Amy Guo, Donghao Ying, Javad Lavaei,
   Zuo-Jun Max Shen, "No-Regret Learning in Dynamic Competition with Reference Effects Under
   Logit Demand", arXiv:2305.17567 (v1), https://arxiv.org/abs/2305.17567v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_17567/README.md.
-/

public import Papers.arxiv_2305_17567.ConvergenceRate

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concrete Intended-Domain Markets & Source Discrepancy Counterexamples

This module provides:

1. **Non-vacuity witnesses (`section2ExampleMarket`, `section4ExampleMarket`)**:
   Concrete `DuopolyMarket` instances from Section 2 (`sec/2_model.tex:87`: symmetric parameters
   $a_H = a_L = 10$, $b_H = b_L = c_H = c_L = 1$, $\underline{p} = 0.5$, $\overline{p} = 7.5$)
   and Section 4 Figure 1 (`sec/4_convergence.tex:80`: asymmetric parameters
   $(a_H, b_H, c_H) = (8.70, 2.00, 0.82)$, $(a_L, b_L, c_L) = (4.30, 1.20, 0.32)$,
   $\underline{p} = 0.05$, $\overline{p} = 5.0$, $\alpha = 0.90$, together with the paper's
   initial vectors $\mathbf{r}^0 = (0.10, 2.95)$ and $\mathbf{p}^0 = (4.85, 4.86)$), proving
   that `HasLambertBoxBounds` and all main theorem hypotheses are jointly inhabited on genuine
   non-degenerate markets.

2. **Compiling counterexamples for `README.md#formalization-notes`**:
   - **Erratum 1 (`sec/2_model.tex:32`, `appendix/appendix_D.tex:43, 54-58`,
     `appendix/appendix_E.tex:32`)**: When $\alpha = 1 \in [0, 1]$, the reference price path
     $\mathbf{r}^t = \mathbf{r}^0$ is frozen and cannot converge to $\mathbf{p}^{\star\star}$ for
     $\mathbf{r}^0 \ne \mathbf{p}^{\star\star}$ (`erratum_alpha_eq_one_ref_frozen`).
   - **Erratum 2 (`appendix/appendix_E.tex:233, 265`)**: The literal formula
     $\max\{1/((b_H + c_L)\underline{p}), 1/((b_L + c_L)\underline{p})\} + 1$ with subscript
     $c_L$ instead of $c_H$ fails to bound $|G_H(\mathbf{p}, \mathbf{r})|$ on asymmetric markets
     (`erratum_mgBound_subscript_typo`).
   - **Erratum 3 (`appendix/appendix_E.tex:191`)**: Along the quadrant boundary
     $p_i = p_i^{\star\star}$, $\widehat{G}_i(\mathbf{p}) = 0$ can strictly *decrease* (become
     strictly negative) when $p_i$ moves away from $p_i^{\star\star}$ while $p_{-i}$ lies in
     the opposite direction (`erratum_signGrad_boundary_strict_decrease`).

## Source correspondence

- Section 2 (`sec/2_model.tex:32, 87`): $\alpha \in [0, 1]$ boundary and symmetric numerical
  calibration.
- Section 4 (`sec/4_convergence.tex:80`, Figure 1): Asymmetric numerical calibration and initial
  prices.
- Appendix D (`appendix/appendix_D.tex:43, 54-58`) and Appendix E
  (`appendix/appendix_E.tex:32, 191, 233, 265`): Implicit $\alpha < 1$ requirements, Lemma E.4
  boundary statement, and $M_G$ formula in Lemma E.5.

## Formalization Notes

- See `README.md#formalization-notes` for full citations and repaired statements.
-/

public section

namespace Papers.arxiv_2305_17567

section ConcreteExamples

/-- Symmetric benchmark market:
$a_H = a_L = 10$, $b_H = b_L = c_H = c_L = 1$, $\underline{p} = 0.5$, $\overline{p} = 7.5$,
and $\alpha = 0.5$. -/
noncomputable def section2ExampleMarket : DuopolyMarket where
  a := fun _ ↦ 10
  b := fun _ ↦ 1
  c := fun _ ↦ 1
  pMin := 1 / 2
  pMax := 15 / 2
  alpha := 1 / 2
  hb := fun _ ↦ zero_lt_one
  hc := fun _ ↦ zero_lt_one
  hpMin := by norm_num
  hp := by norm_num
  halpha_nonneg := by norm_num
  halpha_lt := by norm_num

/-- `section2ExampleMarket` satisfies `HasLambertBoxBounds`
($1 / (b_i + c_i) + \frac{1}{b_i} W_0(\frac{1}{2} e^{9.5}) \approx 7.3785 < 7.5$). -/
theorem section2ExampleMarket_hasLambertBoxBounds :
    section2ExampleMarket.HasLambertBoxBounds := by
  rw [DuopolyMarket.hasLambertBoxBounds_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · cases i <;> simp [section2ExampleMarket] <;> norm_num
  · rw [DuopolyMarket.lambertUpperBound_def]
    have hcoeff : ∀ j : Firm,
        section2ExampleMarket.b j / (section2ExampleMarket.b j + section2ExampleMarket.c j) =
          1 / 2 := fun j ↦ by cases j <;> simp [section2ExampleMarket] <;> norm_num
    have ha : ∀ j : Firm, section2ExampleMarket.a j = 10 := fun j ↦ by
      cases j <;> simp [section2ExampleMarket]
    have hb : ∀ j : Firm, section2ExampleMarket.b j = 1 := fun j ↦ by
      cases j <;> simp [section2ExampleMarket]
    have hc : ∀ j : Firm, section2ExampleMarket.c j = 1 := fun j ↦ by
      cases j <;> simp [section2ExampleMarket]
    rw [hcoeff i, ha i, hb i, hc i]
    have harg_dom : -Real.exp (-1) ≤ (1 / 2 : ℝ) * Real.exp (10 - 1 / 2) :=
      (neg_nonpos.mpr (Real.exp_pos _).le).trans (by positivity)
    have hW_le : Real.lambertW ((1 / 2 : ℝ) * Real.exp (10 - 1 / 2)) ≤ 7 := by
      rw [Real.lambertW_le_iff harg_dom (by norm_num)]
      have hexp_split : Real.exp (10 - 1 / 2) = Real.exp (5 / 2) * Real.exp 7 := by
        rw [← Real.exp_add]
        norm_num
      have hexp1 : Real.exp 1 < 27182818286 / 10000000000 := by
        linarith [Real.exp_one_lt_d9]
      have hexp5 : Real.exp 5 ≤ 196 := by
        have hpow : Real.exp 5 = (Real.exp 1) ^ 5 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [hpow]
        have h1 : (Real.exp 1) ^ 5 ≤ (27182818286 / 10000000000 : ℝ) ^ 5 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le hexp1.le 5
        linarith [show (27182818286 / 10000000000 : ℝ) ^ 5 ≤ 196 by norm_num]
      have hexp52 : Real.exp (5 / 2) ≤ 14 := by
        have hsq : (Real.exp (5 / 2)) ^ 2 ≤ 14 ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
          exact hexp5
        exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
      rw [hexp_split]
      nlinarith [Real.exp_pos 7]
    have hpmax : section2ExampleMarket.pMax = 15 / 2 := by simp [section2ExampleMarket]
    linarith

/-- Asymmetric benchmark market with parameters
$(a_H, b_H, c_H) = (8.70, 2.00, 0.82)$, $(a_L, b_L, c_L) = (4.30, 1.20, 0.32)$,
$\underline{p} = 0.05$, $\overline{p} = 5.0$, and $\alpha = 0.90$. -/
noncomputable def section4ExampleMarket : DuopolyMarket where
  a := fun i ↦ match i with | .H => 87 / 10 | .L => 43 / 10
  b := fun i ↦ match i with | .H => 2 | .L => 6 / 5
  c := fun i ↦ match i with | .H => 41 / 50 | .L => 8 / 25
  pMin := 1 / 20
  pMax := 5
  alpha := 9 / 10
  hb := fun i ↦ by cases i <;> norm_num
  hc := fun i ↦ by cases i <;> norm_num
  hpMin := by norm_num
  hp := by norm_num
  halpha_nonneg := by norm_num
  halpha_lt := by norm_num

/-- Initial price vector $\mathbf{p}^0 = (4.85, 4.86)$. -/
noncomputable def section4InitPrice : PriceVec :=
  WithLp.toLp 2 (fun i : Firm ↦ match i with | .H => 97 / 20 | .L => 243 / 50)

/-- Initial reference price vector $\mathbf{r}^0 = (0.10, 2.95)$. -/
noncomputable def section4InitRef : PriceVec :=
  WithLp.toLp 2 (fun i : Firm ↦ match i with | .H => 1 / 10 | .L => 59 / 20)

/-- `section4InitPrice` belongs to `section4ExampleMarket.priceBox`. -/
theorem section4InitPrice_mem_priceBox :
    section4InitPrice ∈ section4ExampleMarket.priceBox := by
  intro i
  cases i <;> simp [section4InitPrice, section4ExampleMarket, DuopolyMarket.priceInterval_def] <;>
    norm_num

/-- `section4InitRef` belongs to `section4ExampleMarket.priceBox`. -/
theorem section4InitRef_mem_priceBox :
    section4InitRef ∈ section4ExampleMarket.priceBox := by
  intro i
  cases i <;> simp [section4InitRef, section4ExampleMarket, DuopolyMarket.priceInterval_def] <;>
    norm_num

/-- `section4ExampleMarket` satisfies `HasLambertBoxBounds`. -/
theorem section4ExampleMarket_hasLambertBoxBounds :
    section4ExampleMarket.HasLambertBoxBounds := by
  rw [DuopolyMarket.hasLambertBoxBounds_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · cases i <;> simp [section4ExampleMarket] <;> norm_num
  · rw [DuopolyMarket.lambertUpperBound_def]
    cases i
    · simp only [section4ExampleMarket]
      have harg_dom :
          -Real.exp (-1) ≤ (2 / (2 + 41 / 50 : ℝ)) * Real.exp (87 / 10 - 2 / (2 + 41 / 50)) :=
        (neg_nonpos.mpr (Real.exp_pos _).le).trans (by positivity)
      have hW_le :
          Real.lambertW
            ((2 / (2 + 41 / 50 : ℝ)) * Real.exp (87 / 10 - 2 / (2 + 41 / 50))) ≤ 9 := by
        rw [Real.lambertW_le_iff harg_dom (by norm_num)]
        have hexp : Real.exp (87 / 10 - 2 / (2 + 41 / 50)) ≤ Real.exp 9 :=
          Real.exp_le_exp.mpr (by norm_num)
        nlinarith [Real.exp_pos 9]
      linarith
    · simp only [section4ExampleMarket]
      have harg_dom :
          -Real.exp (-1) ≤
            ((6 / 5) / (6 / 5 + 8 / 25 : ℝ)) * Real.exp (43 / 10 - (6 / 5) / (6 / 5 + 8 / 25)) :=
        (neg_nonpos.mpr (Real.exp_pos _).le).trans (by positivity)
      have hW_le :
          Real.lambertW
            (((6 / 5) / (6 / 5 + 8 / 25 : ℝ)) * Real.exp (43 / 10 - (6 / 5) / (6 / 5 + 8 / 25))) ≤
            5 := by
        rw [Real.lambertW_le_iff harg_dom (by norm_num)]
        have hexp : Real.exp (43 / 10 - (6 / 5) / (6 / 5 + 8 / 25)) ≤ Real.exp 5 :=
          Real.exp_le_exp.mpr (by norm_num)
        nlinarith [Real.exp_pos 5]
      linarith

/-- Non-vacuity witness on the asymmetric market `section4ExampleMarket` starting from the initial
vectors `section4InitPrice` and `section4InitRef`: there exist $\Theta(1/t)$ step-sizes and
constants $d_p, d_r > 0$ achieving $\mathcal{O}(1/t)$ convergence of both prices and reference
prices. -/
theorem section4Example_convergence_rate :
    ∃ (d_eta d_p d_r : ℝ), 0 < d_eta ∧ 0 < d_p ∧ 0 < d_r ∧
      ∀ t ≥ 1,
        ‖section4ExampleMarket.sne -
            section4ExampleMarket.opgaPrice (fun s ↦ d_eta / ((s : ℝ) + 1))
              section4InitPrice section4InitRef t‖ ^ 2 ≤ d_p / (t : ℝ) ∧
        ‖section4ExampleMarket.sne -
            section4ExampleMarket.opgaRef (fun s ↦ d_eta / ((s : ℝ) + 1))
              section4InitPrice section4InitRef t‖ ^ 2 ≤ d_r / (t : ℝ) := by
  have hsne := section4ExampleMarket.sne_mem_priceBox_of_hasLambertBoxBounds
    section4ExampleMarket_hasLambertBoxBounds
  obtain ⟨d_eta, hd_eta, hrate⟩ := section4ExampleMarket.exists_sublinear_convergence_rate hsne
  obtain ⟨d_p, d_r, hdp, hdr, hbound⟩ :=
    hrate section4InitPrice_mem_priceBox section4InitRef_mem_priceBox
  exact ⟨d_eta, d_p, d_r, hd_eta, hdp, hdr, hbound⟩

end ConcreteExamples

section SourceErrataCounterexamples

/-- Counterexample showing that if $\alpha = 1 \in [0, 1]$, the reference-price update
$r_i^{t+1} = 1 \cdot r_i^t + 0 \cdot p_i^t = r_i^t$ freezes the reference price at $\mathbf{r}^0$
for all $t \ge 0$, so $\{\mathbf{r}^t\}_{t \ge 0}$ cannot converge to the unique stationary Nash
equilibrium $\mathbf{p}^{\star\star}$ whenever $\mathbf{r}^0 \ne \mathbf{p}^{\star\star}$. -/
theorem erratum_alpha_eq_one_ref_frozen :
    let r0 : PriceVec := WithLp.toLp 2 (fun _ : Firm ↦ (1 / 2 : ℝ))
    let p0 : PriceVec := WithLp.toLp 2 (fun _ : Firm ↦ (15 / 2 : ℝ))
    let refStep1 : PriceVec → PriceVec → PriceVec := fun p r ↦
      WithLp.toLp 2 (fun i : Firm ↦ 1 * r i + (1 - 1 : ℝ) * p i)
    let traj1 : (ℕ → ℝ) → ℕ → PriceVec × PriceVec := fun eta t ↦
      Nat.rec (p0, r0) (fun k state ↦
        (section2ExampleMarket.opgaNextPrice (eta k) state.1 state.2,
          refStep1 state.1 state.2)) t
    (∀ (eta : ℕ → ℝ) (t : ℕ), (traj1 eta t).2 .H = 1 / 2) ∧
      (1 / 2 : ℝ) < section2ExampleMarket.sne .H := by
  intro r0 p0 refStep1 traj1
  refine ⟨fun eta t ↦ ?_, ?_⟩
  · induction t with
    | zero =>
        change r0 .H = 1 / 2
        rfl
    | succ t ih =>
        have hstep : (traj1 eta (t + 1)).2 .H =
            1 * (traj1 eta t).2 .H + (1 - 1 : ℝ) * (traj1 eta t).1 .H := rfl
        rw [hstep, ih]
        ring
  · have hb := (section2ExampleMarket.sne_bounds .H).1
    have hbc : 1 / (section2ExampleMarket.b .H + section2ExampleMarket.c .H) = 1 / 2 := by
      simp [section2ExampleMarket]
      norm_num
    linarith

/-- Asymmetric market with parameters $a_H = a_L = 0$, $b_H = c_H = 1$, $b_L = c_L = 10$,
$\underline{p} = 1/100$, $\overline{p} = 10$, and $\alpha = 1/2$, used to distinguish
$(b_H + c_H)\underline{p}$ from $(b_H + c_L)\underline{p}$. -/
noncomputable def asymmetricMGBoundMarket : DuopolyMarket where
  a := fun _ ↦ 0
  b := fun i ↦ match i with | .H => 1 | .L => 10
  c := fun i ↦ match i with | .H => 1 | .L => 10
  pMin := 1 / 100
  pMax := 10
  alpha := 1 / 2
  hb := fun i ↦ by cases i <;> norm_num
  hc := fun i ↦ by cases i <;> norm_num
  hpMin := by norm_num
  hp := by norm_num
  halpha_nonneg := by norm_num
  halpha_lt := by norm_num

/-- `asymmetricMGBoundMarket` satisfies `HasLambertBoxBounds`. -/
theorem asymmetricMGBoundMarket_hasLambertBoxBounds :
    asymmetricMGBoundMarket.HasLambertBoxBounds := by
  rw [DuopolyMarket.hasLambertBoxBounds_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · cases i <;> simp [asymmetricMGBoundMarket] <;> norm_num
  · rw [DuopolyMarket.lambertUpperBound_def]
    cases i
    · simp only [asymmetricMGBoundMarket]
      have harg_dom : -Real.exp (-1) ≤ (1 / (1 + 1 : ℝ)) * Real.exp (0 - 1 / (1 + 1)) :=
        (neg_nonpos.mpr (Real.exp_pos _).le).trans (by positivity)
      have hW_le : Real.lambertW ((1 / (1 + 1 : ℝ)) * Real.exp (0 - 1 / (1 + 1))) ≤ 1 := by
        rw [Real.lambertW_le_iff harg_dom (by norm_num)]
        have hexp : Real.exp (0 - 1 / (1 + 1 : ℝ)) ≤ Real.exp 1 :=
          Real.exp_le_exp.mpr (by norm_num)
        nlinarith [Real.exp_pos 1]
      linarith
    · simp only [asymmetricMGBoundMarket]
      have harg_dom :
          -Real.exp (-1) ≤ ((10 : ℝ) / (10 + 10)) * Real.exp (0 - (10 : ℝ) / (10 + 10)) :=
        (neg_nonpos.mpr (Real.exp_pos _).le).trans (by positivity)
      have hW_le :
          Real.lambertW (((10 : ℝ) / (10 + 10)) * Real.exp (0 - (10 : ℝ) / (10 + 10))) ≤ 1 := by
        rw [Real.lambertW_le_iff harg_dom (by norm_num)]
        have hexp : Real.exp (0 - (10 : ℝ) / (10 + 10)) ≤ Real.exp 1 :=
          Real.exp_le_exp.mpr (by norm_num)
        nlinarith [Real.exp_pos 1]
      linarith

/-- Counterexample showing that $\max\{1/((b_H + c_L)\underline{p}), 1/((b_L + c_L)\underline{p})\}
+ 1$ with $c_L$ instead of $c_H$ in the first denominator evaluates on `asymmetricMGBoundMarket` at
$\mathbf{p} = \mathbf{r} = (\underline{p}, \underline{p})$ to $111 / 11 < 11$, whereas
$|G_H(\mathbf{p}, \mathbf{r})| > 49$. -/
theorem erratum_mgBound_subscript_typo :
    let m := asymmetricMGBoundMarket
    let p : PriceVec := WithLp.toLp 2 (fun _ : Firm ↦ m.pMin)
    let literalMG : ℝ :=
      max (1 / ((m.b .H + m.c .L) * m.pMin)) (1 / ((m.b .L + m.c .L) * m.pMin)) + 1
    p ∈ m.priceBox ∧ literalMG < |m.scaledGrad .H p p| := by
  dsimp only
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp [asymmetricMGBoundMarket, DuopolyMarket.priceInterval_def]
    norm_num
  · have hlit :
        max (1 / ((asymmetricMGBoundMarket.b .H + asymmetricMGBoundMarket.c .L) *
            asymmetricMGBoundMarket.pMin))
          (1 / ((asymmetricMGBoundMarket.b .L + asymmetricMGBoundMarket.c .L) *
            asymmetricMGBoundMarket.pMin)) + 1 = 111 / 11 := by
      simp only [asymmetricMGBoundMarket]
      norm_num
    have hdem_pos : 0 < asymmetricMGBoundMarket.demand .H
        (WithLp.toLp 2 (fun _ : Firm ↦ asymmetricMGBoundMarket.pMin))
        (WithLp.toLp 2 (fun _ : Firm ↦ asymmetricMGBoundMarket.pMin)) :=
      asymmetricMGBoundMarket.demand_pos .H _ _
    have hinv :
        1 / ((asymmetricMGBoundMarket.b .H + asymmetricMGBoundMarket.c .H) *
          (WithLp.toLp 2 (fun _ : Firm ↦ asymmetricMGBoundMarket.pMin)) .H) = 50 := by
      simp only [asymmetricMGBoundMarket]
      norm_num
    rw [hlit, DuopolyMarket.scaledGrad_apply, hinv]
    have habs : (49 : ℝ) ≤ |50 + asymmetricMGBoundMarket.demand .H
        (WithLp.toLp 2 (fun _ : Firm ↦ asymmetricMGBoundMarket.pMin))
        (WithLp.toLp 2 (fun _ : Firm ↦ asymmetricMGBoundMarket.pMin)) - 1| := by
      rw [abs_of_pos (by linarith)]
      linarith
    linarith

/-- Counterexample showing that along the quadrant boundary $p_H = p_H^{\star\star}$ with
$p_L = \overline{p} > p_L^{\star\star}$, $\widehat{G}_H(\mathbf{p}) = 0$, whereas increasing
$p_H$ to $p_H^{\star\star} + 1/10$ strictly increases $|p_H^{\star\star} - p_H|$ from $0$ to $1/10$
while making $\widehat{G}_H(\mathbf{q}) = -G_H(\mathbf{q}, \mathbf{q}) < 0$. -/
theorem erratum_signGrad_boundary_strict_decrease :
    let m := section2ExampleMarket
    let p : PriceVec := updatePriceVec m.sne .L m.pMax
    let q : PriceVec := updatePriceVec p .H (m.sne .H + 1 / 10)
    p ∈ m.priceBox ∧ q ∈ m.priceBox ∧
      |m.sne .H - p .H| < |m.sne .H - q .H| ∧
      m.signGrad .H q < m.signGrad .H p := by
  dsimp only
  set m := section2ExampleMarket
  have hsne_box :=
    m.sne_mem_priceBox_of_hasLambertBoxBounds section2ExampleMarket_hasLambertBoxBounds
  have hsne_ioo :=
    m.sne_mem_Ioo_of_hasLambertBoxBounds section2ExampleMarket_hasLambertBoxBounds
  set p : PriceVec := updatePriceVec m.sne .L m.pMax
  set q : PriceVec := updatePriceVec p .H (m.sne .H + 1 / 10)
  have hp_box : p ∈ m.priceBox := by
    intro i
    rcases Firm.eq_or_eq_other i .L with rfl | rfl
    · simp only [p, updatePriceVec_self, DuopolyMarket.mem_priceInterval_iff]
      exact ⟨m.hp, le_rfl⟩
    · simp only [p, updatePriceVec_other]
      exact hsne_box Firm.L.other
  have hsneH_lt_1 : m.sne .H < 1 := by
    have hs_pos : 0 < m.sne .H := m.sne_pos .H
    have hsymm : m.sne .H = m.sne .L := by
      have hm_swap : m.swap = m := by
        ext <;> simp [m, section2ExampleMarket]
      have hsw := m.swap_sne
      rw [hm_swap] at hsw
      have hH := congrArg (fun v : PriceVec ↦ v .H) hsw
      simpa [DuopolyMarket.swapVec_apply] using hH
    have hu_eq : m.utility Firm.H.other m.sne m.sne =
        m.utility .H m.sne m.sne := by
      rw [DuopolyMarket.utility_self, DuopolyMarket.utility_self, Firm.other_H, ← hsymm]
      simp [m, section2ExampleMarket]
    have hdem_lt : m.demand .H m.sne m.sne < 1 / 2 := by
      rw [DuopolyMarket.demand_def, hu_eq]
      have hexp_pos : 0 < Real.exp (m.utility .H m.sne m.sne) := Real.exp_pos _
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hfoc := m.scaledGrad_sne .H
    rw [DuopolyMarket.scaledGrad_apply] at hfoc
    have hbc : m.b .H + m.c .H = 2 := by simp [m, section2ExampleMarket]; norm_num
    rw [hbc] at hfoc
    have hinv_gt : 1 / 2 < 1 / (2 * m.sne .H) := by linarith
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)] at hinv_gt
    linarith
  have hq_box : q ∈ m.priceBox := by
    intro i
    rcases Firm.eq_or_eq_other i .H with rfl | rfl
    · simp only [q, updatePriceVec_self, DuopolyMarket.mem_priceInterval_iff]
      have hlo := (hsne_ioo .H).1
      have hpmax : m.pMax = 15 / 2 := by simp [m, section2ExampleMarket]
      exact ⟨by linarith, by linarith⟩
    · simp only [q, updatePriceVec_other]
      exact hp_box Firm.H.other
  have hpH : p .H = m.sne .H := by
    have heq : Firm.H = Firm.L.other := rfl
    rw [heq]
    exact updatePriceVec_other m.sne .L m.pMax
  have hqH : q .H = m.sne .H + 1 / 10 := updatePriceVec_self p .H _
  have hqL : q .L = m.pMax := by
    have heq : Firm.L = Firm.H.other := rfl
    rw [heq, updatePriceVec_other]
    exact updatePriceVec_self m.sne .L m.pMax
  refine ⟨hp_box, hq_box, ?_, ?_⟩
  · rw [hpH, hqH, sub_self, abs_zero]
    have hdiff : m.sne .H - (m.sne .H + 1 / 10) = -(1 / 10 : ℝ) := by ring
    rw [hdiff, abs_neg, abs_of_pos (by norm_num)]
    norm_num
  · have hsign_p : m.signGrad .H p = 0 := by
      rw [DuopolyMarket.signGrad_def, hpH, sub_self, Real.sign_zero, zero_mul]
    have hqH_gt : m.sne .H < q .H := by linarith
    have hsign_q : m.signGrad .H q = -m.scaledGrad .H q q := by
      rw [DuopolyMarket.signGrad_def, Real.sign_of_neg (sub_neg.mpr hqH_gt)]
      ring
    have hgrad_q_pos : 0 < m.scaledGrad .H q q := by
      have hqH_pos : 0 < q .H := m.coord_pos_of_mem_priceBox hq_box .H
      have hinv : 5 / 11 < 1 / ((m.b .H + m.c .H) * q .H) := by
        have hbc : m.b .H + m.c .H = 2 := by simp [m, section2ExampleMarket]; norm_num
        rw [hbc, div_lt_div_iff₀ (by norm_num) (by positivity)]
        linarith
      have hdem_gt : 2 / 3 < m.demand .H q q := by
        rw [DuopolyMarket.demand_def]
        have huH : 89 / 10 < m.utility .H q q := by
          rw [DuopolyMarket.utility_self]
          have ha : m.a .H = 10 := by simp [m, section2ExampleMarket]
          have hb : m.b .H = 1 := by simp [m, section2ExampleMarket]
          rw [ha, hb]
          linarith
        have huL : m.utility Firm.H.other q q = 5 / 2 := by
          rw [DuopolyMarket.utility_self]
          have ha : m.a Firm.H.other = 10 := by simp [m, section2ExampleMarket]
          have hb : m.b Firm.H.other = 1 := by simp [m, section2ExampleMarket]
          have hpmax : m.pMax = 15 / 2 := by simp [m, section2ExampleMarket]
          rw [ha, hb, Firm.other_H, hqL, hpmax]
          norm_num
        rw [huL]
        have hexpH_gt : 4 < Real.exp (m.utility .H q q) := by
          linarith [Real.add_one_le_exp (m.utility .H q q)]
        have hexp_ratio : 4 * Real.exp (5 / 2) < Real.exp (m.utility .H q q) := by
          have hsplit : Real.exp (m.utility .H q q) =
              Real.exp (m.utility .H q q - 5 / 2) * Real.exp (5 / 2) := by
            rw [← Real.exp_add]
            ring_nf
          have hdiff_exp : 4 < Real.exp (m.utility .H q q - 5 / 2) := by
            linarith [Real.add_one_le_exp (m.utility .H q q - 5 / 2)]
          rw [hsplit]
          exact mul_lt_mul_of_pos_right hdiff_exp (Real.exp_pos _)
        have hden_pos :
            0 < 1 + Real.exp (m.utility .H q q) + Real.exp (5 / 2) := by positivity
        rw [div_lt_div_iff₀ (by norm_num) hden_pos]
        linarith
      rw [DuopolyMarket.scaledGrad_apply]
      linarith
    linarith

end SourceErrataCounterexamples

end Papers.arxiv_2305_17567
