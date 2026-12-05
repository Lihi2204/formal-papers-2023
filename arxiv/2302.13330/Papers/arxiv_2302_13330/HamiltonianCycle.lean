module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.HamiltonianCycleCore
public import Papers.arxiv_2302_13330.HamiltonianODE
public import Papers.arxiv_2302_13330.PathAbsorption

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 5.1 Fiber Trends `(9)--(11)` and Hamiltonian Cycle Upper Bound (Theorem 5.1)

Exact fiber-average trend bounds `(9)--(11)`, application of the Differential Equation Method
(`differential_equation_method_maximal`) along `hamDeferredFiltration`, and **Theorem 5.1**
($\tau_{\mathtt{HAM}}(k) \le u_k$, $u_k \in [1, 3)$) under standard Lean axioms for *Power of
$k$ Choices in the Semi-Random Graph Process* by Paweł Prałat and Harjas Singh
(`arXiv:2302.13330`).

## Main declarations

* `ham_fiber_avg_trend`, `ham_condExp_trend_bound`: exact fiber-average trend bounds `(9)--(11)`.
* `semiRandomTau_hamiltonianProp_le`, `evenSemiRandomTau_hamiltonianProp_le`:
  **Theorem 5.1** ($\tau_{\mathtt{HAM}}(k) \le u_k$, with $u_k \in [1, 3)$ via
  `one_le_hamThreshold_lt_three`).

## Source correspondence

Source file: `main.tex`:
* Section 5.1 (`\label{sec:ham_upperbound}`, lines 522--648, Theorem 5.1,
  `\label{diff-X}`--`\label{diff-R}`).

## Formalization Notes

* None in Section 5.1.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter Graph MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section FiberTrends


private lemma ham_fiber_avg_trend_alg {k n : ℕ} {ε x y r xG xRU ucard s : ℝ} {vec : Fin 3 → ℝ}
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (hn_pos : 0 < (n : ℝ))
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hr0 : 0 ≤ r) (hxy1 : x + y ≤ 1) (hrx : r ≤ x)
    (h1mx_gt : ε / 3 < 1 - x) (hxG0 : 0 ≤ xG) (hxG_le : xG ≤ x)
    (hxG_diff : |xG ^ k - (x - 2 * r) ^ k| ≤ 2 * (k : ℝ) / n)
    (hxRU_diff : |xRU ^ k - (3 * r) ^ k| ≤ 6 * (k : ℝ) * (3 : ℝ) ^ k / n)
    (hucard_nn : 0 ≤ ucard) (hU_eq : ucard = (1 - x - y) * n)
    (hv0 : vec 0 = x) (hv1 : vec 1 = y) (hv2 : vec 2 = r) (j : Fin 3) :
    |(1 - (x + y) ^ k) * (if j = 1 then 2 * (1 - ucard⁻¹) else 0) +
        ((x + y) ^ k - x ^ k) *
          (if j = 0 then 2 else if j = 1 then -2 else -(2 * r / (1 - x))) +
        (x ^ k - xG ^ k) *
          (if j = 0 then 1 + y / (1 - x)
           else if j = 1 then -2 * y / (1 - x)
           else -((1 - x + y) * r / (1 - x) ^ 2 + 1) +
             (1 - x + y) / ((1 - x) ^ 2 * n)) +
        (xG ^ k - xRU ^ k) * (if j = 2 then 1 else 0) -
        hamODEField k j (s, vec)| ≤
      (60 * (k : ℝ) * (3 : ℝ) ^ k + 24) / (ε ^ 2 * n) := by
  have he_sq : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le (by linarith)
  have he_1 : ε ≤ 1 := by linarith
  have h1n_le : ∀ a : ℝ, 0 ≤ a → a / n ≤ a / (ε ^ 2 * n) := fun a ha ↦
    div_le_div_of_nonneg_left ha (by positivity) (mul_le_of_le_one_left hn_pos.le he_sq)
  have h1en_le : ∀ a : ℝ, 0 ≤ a → a / (ε * n) ≤ a / (ε ^ 2 * n) := fun a ha ↦
    div_le_div_of_nonneg_left ha (by positivity)
      (mul_le_mul_of_nonneg_right (by nlinarith only [hε0, hε_le] : ε ^ 2 ≤ ε) hn_pos.le)
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3k_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hk_le_k3 : (k : ℝ) ≤ (k : ℝ) * (3 : ℝ) ^ k := le_mul_of_one_le_right hk_nn h3k_ge1
  have h1mx_pos : 0 < 1 - x := by linarith
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · have h02 : (0 : Fin 3) ≠ 2 := by decide
    simp only [hamODEField_zero, hv0, hv1, hv2, zero_ne_one, h02, ↓reduceIte, Fin.isValue]
    rw [show (1 - (x + y) ^ k) * 0 + ((x + y) ^ k - x ^ k) * 2 +
          (x ^ k - xG ^ k) * (1 + y / (1 - x)) + (xG ^ k - xRU ^ k) * 0 -
          (2 * ((x + y) ^ k - x ^ k) + (1 + y / (1 - x)) * (x ^ k - (x - 2 * r) ^ k)) =
        -(1 + y / (1 - x)) * (xG ^ k - (x - 2 * r) ^ k) by ring, abs_mul, abs_neg]
    have hc0 : |1 + y / (1 - x)| ≤ 4 / ε := by
      rw [abs_of_nonneg (by positivity)]
      have hy_div : y / (1 - x) ≤ 3 / ε := by
        have hy1 : y ≤ 1 := by linarith
        exact (div_le_div₀ zero_le_one hy1 (by positivity) h1mx_gt.le).trans_eq (by ring)
      have h1_e : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr he_1
      linarith only [hy_div, h1_e, show 1 / ε + 3 / ε = 4 / ε by ring]
    have hprod := (mul_le_mul hc0 hxG_diff (abs_nonneg _) (by positivity)).trans_eq
      (show (4 / ε) * (2 * (k : ℝ) / n) = (8 * (k : ℝ)) / (ε * n) by ring)
    exact (hprod.trans (h1en_le _ (by positivity))).trans
      (div_le_div_of_nonneg_right (by linarith only [hk_le_k3]) (by positivity))
  · have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [hamODEField_one, hv0, hv1, hv2, one_ne_zero, h12, ↓reduceIte, Fin.isValue]
    have hA_err : |(1 - (x + y) ^ k) * (2 * (1 - ucard⁻¹)) -
        2 * (1 - (x + y) ^ k)| ≤ 2 * (k : ℝ) / n := by
      by_cases hU0 : ucard = 0
      · have hxy_eq1 : x + y = 1 := by
          rw [hU0, eq_comm, mul_eq_zero, or_iff_left hn_pos.ne'] at hU_eq
          linarith only [hU_eq]
        rw [hxy_eq1, one_pow, sub_self, zero_mul, mul_zero, sub_self, abs_zero]; positivity
      · have hU_pos : 0 < ucard := lt_of_le_of_ne hucard_nn (Ne.symm hU0)
        rw [show (1 - (x + y) ^ k) * (2 * (1 - ucard⁻¹)) - 2 * (1 - (x + y) ^ k) =
          -(2 * (1 - (x + y) ^ k) * ucard⁻¹) by ring, abs_neg]
        have h1_xy : 1 - (x + y) = ucard / n := by
          rw [hU_eq]; field_simp [hn_pos.ne']; ring
        have hp := ham_abs_pow_sub_pow_le (a := 1) (b := x + y) (M := 1) (k := k) zero_le_one
          (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
        rw [one_pow, one_pow, mul_one, h1_xy, abs_of_pos (div_pos hU_pos hn_pos)] at hp
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (inv_pos.mpr hU_pos)]
        calc 2 * |1 - (x + y) ^ k| * ucard⁻¹
            ≤ 2 * ((k : ℝ) * (ucard / n)) * ucard⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp zero_le_two)
                (inv_nonneg.mpr hU_pos.le)
          _ = 2 * (k : ℝ) / n := by field_simp [hU_pos.ne', hn_pos.ne']
    have hC_err : |(x ^ k - xG ^ k) * (-2 * y / (1 - x)) -
        (-2 * (x ^ k - (x - 2 * r) ^ k) * y / (1 - x))| ≤ 12 * (k : ℝ) / (ε * n) := by
      rw [show (x ^ k - xG ^ k) * (-2 * y / (1 - x)) -
          (-2 * (x ^ k - (x - 2 * r) ^ k) * y / (1 - x)) =
          (2 * y / (1 - x)) * (xG ^ k - (x - 2 * r) ^ k) by ring, abs_mul]
      have hc1 : |2 * y / (1 - x)| ≤ 6 / ε := by
        rw [abs_of_nonneg (by positivity)]
        have hy2 : 2 * y ≤ 2 := by linarith
        exact (div_le_div₀ zero_le_two hy2 (by positivity) h1mx_gt.le).trans_eq (by ring)
      exact (mul_le_mul hc1 hxG_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [show (1 - (x + y) ^ k) * (2 * (1 - ucard⁻¹)) + ((x + y) ^ k - x ^ k) * (-2) +
          (x ^ k - xG ^ k) * (-2 * y / (1 - x)) + (xG ^ k - xRU ^ k) * 0 -
          (2 * (1 - (x + y) ^ k) - 2 * ((x + y) ^ k - x ^ k) -
            2 * (x ^ k - (x - 2 * r) ^ k) * y / (1 - x)) =
        ((1 - (x + y) ^ k) * (2 * (1 - ucard⁻¹)) - 2 * (1 - (x + y) ^ k)) +
        ((x ^ k - xG ^ k) * (-2 * y / (1 - x)) -
          (-2 * (x ^ k - (x - 2 * r) ^ k) * y / (1 - x))) by ring]
    have htot := (abs_add_le _ _).trans
      (add_le_add (hA_err.trans (h1n_le _ (by positivity)))
        (hC_err.trans (h1en_le _ (by positivity))))
    refine htot.trans (calc
      2 * (k : ℝ) / (ε ^ 2 * n) + 12 * (k : ℝ) / (ε ^ 2 * n)
          = (14 * (k : ℝ)) / (ε ^ 2 * n) := by ring
      _ ≤ (60 * (k : ℝ) * (3 : ℝ) ^ k + 24) / (ε ^ 2 * n) :=
          div_le_div_of_nonneg_right (by linarith only [hk_le_k3]) (by positivity))
  · have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [hamODEField_two, hv0, hv1, hv2, h20, h21, ↓reduceIte, Fin.isValue]
    set B2 := (1 - x + y) * r / (1 - x) ^ 2 + 1
    set rem := (1 - x + y) / ((1 - x) ^ 2 * n)
    rw [show (1 - (x + y) ^ k) * 0 + ((x + y) ^ k - x ^ k) * -(2 * r / (1 - x)) +
          (x ^ k - xG ^ k) * (-B2 + rem) + (xG ^ k - xRU ^ k) * 1 -
          (-(2 * r / (1 - x)) * ((x + y) ^ k - x ^ k) -
            B2 * (x ^ k - (x - 2 * r) ^ k) + ((x - 2 * r) ^ k - (3 * r) ^ k)) =
        B2 * (xG ^ k - (x - 2 * r) ^ k) + (x ^ k - xG ^ k) * rem +
          ((xG ^ k - (x - 2 * r) ^ k) - (xRU ^ k - (3 * r) ^ k)) by ring]
    have hB2_bd : |B2| ≤ 19 / ε ^ 2 := by
      dsimp [B2]; rw [abs_of_nonneg (by positivity)]
      have hnum : (1 - x + y) * r ≤ 2 := by nlinarith only [hx0, hy0, hr0, hxy1, hrx]
      have h1 : (1 - x + y) * r / (1 - x) ^ 2 ≤ 18 / ε ^ 2 :=
        (div_le_div₀ (by norm_num) hnum (by positivity : 0 < (ε / 3) ^ 2)
          (pow_le_pow_left₀ (by positivity) h1mx_gt.le 2)).trans_eq (by ring)
      have h2 : (1 : ℝ) ≤ 1 / ε ^ 2 := (one_le_div (sq_pos_of_pos hε0)).mpr he_sq
      linarith only [h1, h2, show 18 / ε ^ 2 + 1 / ε ^ 2 = 19 / ε ^ 2 by ring]
    have hpC_bd : |x ^ k - xG ^ k| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hxG0 hxG_le k))]
      linarith [pow_nonneg hxG0 k, pow_le_one₀ hx0 (by linarith) (n := k)]
    have hrem_bd : |rem| ≤ 18 / (ε ^ 2 * n) := by
      dsimp [rem]; rw [abs_of_nonneg (by positivity)]
      exact (div_le_div₀ (by norm_num) (show 1 - x + y ≤ 2 by linarith)
        (by positivity : 0 < (ε / 3) ^ 2 * n)
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) h1mx_gt.le 2) hn_pos.le)).trans_eq
          (by ring)
    have ht1 : |B2 * (xG ^ k - (x - 2 * r) ^ k)| ≤ 38 * (k : ℝ) / (ε ^ 2 * n) := by
      rw [abs_mul]
      exact (mul_le_mul hB2_bd hxG_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : |(x ^ k - xG ^ k) * rem| ≤ 18 / (ε ^ 2 * n) := by
      rw [abs_mul]
      exact (mul_le_mul hpC_bd hrem_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have ht3 : |(xG ^ k - (x - 2 * r) ^ k) - (xRU ^ k - (3 * r) ^ k)| ≤
        (8 * (k : ℝ) * (3 : ℝ) ^ k) / (ε ^ 2 * n) := by
      have hsum := (abs_sub _ _).trans (add_le_add hxG_diff hxRU_diff)
      refine hsum.trans (calc
        2 * (k : ℝ) / n + 6 * (k : ℝ) * (3 : ℝ) ^ k / n
            ≤ (8 * (k : ℝ) * (3 : ℝ) ^ k) / n := by
              rw [← add_div]
              exact div_le_div_of_nonneg_right (by linarith only [hk_le_k3]) hn_pos.le
        _ ≤ (8 * (k : ℝ) * (3 : ℝ) ^ k) / (ε ^ 2 * n) := h1n_le _ (by positivity))
    have htot := (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
    refine htot.trans (calc
      38 * (k : ℝ) / (ε ^ 2 * n) + 18 / (ε ^ 2 * n) + 8 * (k : ℝ) * (3 : ℝ) ^ k / (ε ^ 2 * n)
          = (38 * (k : ℝ) + 8 * (k : ℝ) * (3 : ℝ) ^ k + 18) / (ε ^ 2 * n) := by ring
      _ ≤ (60 * (k : ℝ) * (3 : ℝ) ^ k + 24) / (ε ^ 2 * n) :=
          div_le_div_of_nonneg_right (by linarith only [hk_le_k3]) (by positivity))

theorem ham_fiber_avg_trend {n k t : ℕ} [NeZero n] [NeZero k] {ε : ℝ}
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) (hX : hamYHist 0 hist / n < 1 - ε / 3) (j : Fin 3) :
    let st := hamStateOfHist hist
    let R_set := hamRedFinset st; let O_set := hamOutFinset st
    |((Fintype.card (R_set → O_set) : ℝ))⁻¹ * ∑ f : R_set → O_set,
        (hamAdaptiveStrategy n k).oneStepExp
          (fun h1 ↦ hamYHist j h1 - hamYHist j hist) ((hamFiberEquiv hvalid).symm f).1 -
        hamODEField k j ((t : ℝ) / n, fun i ↦ hamYHist i hist / n)| ≤
      (60 * (k : ℝ) * (3 : ℝ) ^ k + 24) / (ε ^ 2 * n) := by
  classical
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsp := hamValidHist_state_spec hvalid; dsimp only at hsp
  obtain ⟨hMc, hRc, hGc, ⟨hG_lo, hG_hi⟩, hUsc, hUs_min, hpath_sum, hPc, hUc,
      hG_in, hUs_in, hR_in⟩ := hamValidHist_color_counts hvalid
  have hY0 : hamYHist 0 hist = hamX hist := (hamYHist_of_valid hvalid 0).trans rfl
  have hY1 : hamYHist 1 hist = hamY hist := (hamYHist_of_valid hvalid 1).trans rfl
  have hY2 : hamYHist 2 hist = hamR hist := (hamYHist_of_valid hvalid 2).trans rfl
  set st := hamStateOfHist hist
  set R_set := hamRedFinset st; set O_set := hamOutFinset st
  let U_set := Finset.univ.filter fun v : Fin n ↦ st.isUnsat v
  let M_set := Finset.univ.filter fun v : Fin n ↦ st.isMatched v
  let G_set := Finset.univ.filter fun v : Fin n ↦ st.isGreen v
  let P_set := Finset.univ.filter fun v : Fin n ↦ st.isPermissible v
  have hXY_le : st.path.length + 2 * st.pairs.length ≤ n := by
    have h := hamX_add_hamY_le hvalid; rw [hamX_def, hamY_def] at h; exact_mod_cast h
  have hX_lt : st.path.length < n := by
    have hX' := hX; rw [hY0, hamX_def] at hX'
    change (st.path.length : ℝ) / n < 1 - ε / 3 at hX'
    have hlt := (div_lt_iff₀ hn_pos).mp hX'
    have hlt_r : (st.path.length : ℝ) < (n : ℝ) := by nlinarith only [hlt, hε0, hn_pos]
    exact_mod_cast hlt_r
  let x := hamX hist / n; let y := hamY hist / n; let r := hamR hist / n
  have hY0d : hamYHist 0 hist / n = x := by rw [hY0]
  have hY1d : hamYHist 1 hist / n = y := by rw [hY1]
  have hY2d : hamYHist 2 hist / n = r := by rw [hY2]
  have hx0 : 0 ≤ x := by dsimp [x]; exact div_nonneg (hamX_bounds hvalid).1 hn_pos.le
  have hy0 : 0 ≤ y := by dsimp [y]; exact div_nonneg (hamY_bounds hvalid).1 hn_pos.le
  have hr0 : 0 ≤ r := by dsimp [r]; exact div_nonneg (hamR_bounds hvalid).1 hn_pos.le
  have hxy1 : x + y ≤ 1 := by
    dsimp [x, y]; rw [← add_div, div_le_one hn_pos]; exact hamX_add_hamY_le hvalid
  have hrx : r ≤ x := by
    dsimp [r, x]; exact div_le_div_of_nonneg_right (hamR_bounds hvalid).2.1 hn_pos.le
  have hx_lt : x < 1 - ε / 3 := by rwa [← hY0d]
  have h1mx_gt : ε / 3 < 1 - x := by linarith
  have h1mx_pos : 0 < 1 - x := by linarith
  have hO_eq : (O_set.card : ℝ) = (1 - x) * n := by
    rw [card_hamOutFinset hsp.2.1, Nat.cast_sub hX_lt.le]; dsimp [x]; rw [hamX_def]
    dsimp only [st]; field_simp [hn_pos.ne']
  have hO_pos : (0 : ℝ) < O_set.card := by rw [hO_eq]; positivity
  have hM_eq : (M_set.card : ℝ) = y * n := by
    dsimp [M_set, y]; rw [hMc, hamY_def]; dsimp only [st]; field_simp [hn_pos.ne']
  have hU_eq : (U_set.card : ℝ) = (1 - x - y) * n := by
    dsimp [U_set, x, y]
    rw [hUc, Nat.sub_sub, Nat.cast_sub hXY_le, hamX_def, hamY_def]
    dsimp only [st]; push_cast; field_simp [hn_pos.ne']; ring
  have hR_eq : (R_set.card : ℝ) = r * n := by
    rw [card_hamRedFinset hvalid]; dsimp [r]; rw [hamR_def]; field_simp [hn_pos.ne']
  let SqA := Finset.univ.filter fun sq : Fin k → Fin n ↦ ∃ i, st.isUnsat (sq i) = true
  let SqB := Finset.univ.filter fun sq : Fin k → Fin n ↦
    (∀ i, st.isUnsat (sq i) = false) ∧ ∃ i, st.isMatched (sq i) = true
  let SqC := Finset.univ.filter fun sq : Fin k → Fin n ↦
    (∀ i, st.isUnsat (sq i) = false) ∧ (∀ i, st.isMatched (sq i) = false) ∧
      ∃ i, st.isGreen (sq i) = true
  let SqD := Finset.univ.filter fun sq : Fin k → Fin n ↦
    (∀ i, st.isUnsat (sq i) = false) ∧ (∀ i, st.isMatched (sq i) = false) ∧
      (∀ i, st.isGreen (sq i) = false) ∧ ∃ i, st.isPermissible (sq i) = true
  have hcompl_div (T : Finset (Fin k → Fin n)) (A : Finset (Fin n))
      (hT : Tᶜ = Fintype.piFinset fun _ : Fin k ↦ A) :
      (T.card : ℝ) / (n : ℝ) ^ k = 1 - ((A.card : ℝ) / n) ^ k := by
    have hc : (T.card : ℝ) + (Tᶜ).card = (n : ℝ) ^ k := by exact_mod_cast (by
      rw [Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
    rw [show (T.card : ℝ) = (n : ℝ) ^ k - (Tᶜ).card by linarith, sub_div,
      div_self (pow_ne_zero k hn_pos.ne'), hT, Fintype.card_piFinset_const, Nat.cast_pow, div_pow]
  have hSqA_card : (SqA.card : ℝ) / (n : ℝ) ^ k = 1 - (x + y) ^ k := by
    have h1 := hcompl_div SqA U_setᶜ (by ext sq; simp [SqA, U_set, Fintype.mem_piFinset])
    have hc : (U_setᶜ.card : ℝ) / n = x + y := by
      rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _), Fintype.card_fin, hU_eq]
      field_simp [hn_pos.ne']; ring
    rwa [hc] at h1
  have hdisj_AB : Disjoint SqA SqB := Finset.disjoint_filter.mpr fun _ _ ⟨_, hi⟩ ⟨ha, _⟩ ↦
    Bool.false_ne_true ((ha _).symm.trans hi)
  have hdisj_UM : Disjoint U_set M_set := Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by
    simp [HamState.isUnsat_def, h2] at h1
  have hSqAB_card : ((SqA ∪ SqB).card : ℝ) / (n : ℝ) ^ k = 1 - x ^ k := by
    have h1 := hcompl_div (SqA ∪ SqB) (U_set ∪ M_set)ᶜ (by
      ext sq; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Fintype.mem_piFinset, not_or, not_and, not_exists, Bool.not_eq_true,
        SqA, SqB, U_set, M_set]
      exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 h1 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun _ i ↦ (h i).2⟩⟩)
    have hc : ((U_set ∪ M_set)ᶜ.card : ℝ) / n = x := by
      rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _), Fintype.card_fin,
        Finset.card_union_of_disjoint hdisj_UM, Nat.cast_add, hU_eq, hM_eq]
      field_simp [hn_pos.ne']; ring
    rwa [hc] at h1
  have hSqB_card : (SqB.card : ℝ) / (n : ℝ) ^ k = (x + y) ^ k - x ^ k := by
    have h1 := hSqAB_card; rw [Finset.card_union_of_disjoint hdisj_AB, Nat.cast_add, add_div,
      hSqA_card] at h1; linarith
  have hdisj_ABC : Disjoint (SqA ∪ SqB) SqC := Finset.disjoint_left.mpr fun sq h1 h2 ↦ by
    rcases Finset.mem_union.mp h1 with ha | hb
    · obtain ⟨i, hi⟩ := (Finset.mem_filter.mp ha).2
      exact Bool.false_ne_true (((Finset.mem_filter.mp h2).2.1 i).symm.trans hi)
    · obtain ⟨_, i, hi⟩ := (Finset.mem_filter.mp hb).2
      exact Bool.false_ne_true (((Finset.mem_filter.mp h2).2.2.1 i).symm.trans hi)
  have hdisj_UM_G : Disjoint (U_set ∪ M_set) G_set := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    have hvp := (hG_in v (Finset.mem_filter.mp h2).2).1
    rcases Finset.mem_union.mp h1 with hu | hm
    · have hu' := (Finset.mem_filter.mp hu).2; simp [HamState.isUnsat_def, hvp] at hu'
    · exact hsp.2.2.2.1 v hvp (by simpa [HamState.isMatched_def] using (Finset.mem_filter.mp hm).2)
  let xG := ((st.path.length - G_set.card : ℕ) : ℝ) / n
  have hG_le_X : G_set.card ≤ st.path.length := by rw [hGc]; omega
  have hSqABC_card : ((SqA ∪ SqB ∪ SqC).card : ℝ) / (n : ℝ) ^ k = 1 - xG ^ k := by
    have h1 := hcompl_div (SqA ∪ SqB ∪ SqC) (U_set ∪ M_set ∪ G_set)ᶜ (by
      ext sq; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Fintype.mem_piFinset, not_or, not_and, not_exists, Bool.not_eq_true,
        SqA, SqB, SqC, U_set, M_set, G_set]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ i ↦ ⟨⟨h1 i, h2 h1 i⟩, h3 h1 (h2 h1) i⟩,
        fun h ↦ ⟨⟨fun i ↦ (h i).1.1, fun _ i ↦ (h i).1.2⟩, fun _ _ i ↦ (h i).2⟩⟩)
    have hc : ((U_set ∪ M_set ∪ G_set)ᶜ.card : ℝ) / n = xG := by
      rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _), Fintype.card_fin,
        Finset.card_union_of_disjoint hdisj_UM_G, Finset.card_union_of_disjoint hdisj_UM,
        Nat.cast_add, Nat.cast_add, hU_eq, hM_eq]
      dsimp [xG, x, y]; rw [Nat.cast_sub hG_le_X, hamX_def, hamY_def]
      dsimp only [st]; field_simp [hn_pos.ne']; ring
    rwa [hc] at h1
  have hSqC_card : (SqC.card : ℝ) / (n : ℝ) ^ k = x ^ k - xG ^ k := by
    have h1 := hSqABC_card
    rw [Finset.card_union_of_disjoint hdisj_ABC, Nat.cast_add, add_div, hSqAB_card] at h1
    linarith
  have hdisj_ABCD : Disjoint (SqA ∪ SqB ∪ SqC) SqD := Finset.disjoint_left.mpr fun sq h1 h2 ↦ by
    have hd := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hab | hc
    · rcases Finset.mem_union.mp hab with ha | hb
      · obtain ⟨i, hi⟩ := (Finset.mem_filter.mp ha).2
        exact Bool.false_ne_true ((hd.1 i).symm.trans hi)
      · obtain ⟨_, i, hi⟩ := (Finset.mem_filter.mp hb).2
        exact Bool.false_ne_true ((hd.2.1 i).symm.trans hi)
    · obtain ⟨_, _, i, hi⟩ := (Finset.mem_filter.mp hc).2
      exact Bool.false_ne_true ((hd.2.2.1 i).symm.trans hi)
  let RU_set := Finset.univ.filter fun v : Fin n ↦ st.isRed v || st.isUseless v
  have hRU_card : RU_set.card = st.numRed + st.uselessList.length := by
    have heq : RU_set = (Finset.univ.filter fun v : Fin n ↦ st.isRed v) ∪
        (Finset.univ.filter fun v : Fin n ↦ st.isUseless v) := by
      ext v; simp [RU_set]
    rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun v _ hr hu ↦ by
      simp [(hUs_in v hu).2.1] at hr), hRc, hUsc]
  have hUMGP_compl : (U_set ∪ M_set ∪ G_set ∪ P_set)ᶜ = RU_set := by
    ext v; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, U_set, M_set, G_set, P_set, RU_set, Bool.or_eq_true, not_or, Bool.not_eq_true]
    constructor
    · rintro ⟨⟨⟨hu, hm⟩, hg⟩, hp⟩
      have hvp : v ∈ st.path := by
        by_contra hnp; simp [HamState.isUnsat_def, hnp, hm] at hu
      simp only [HamState.isPermissible_def, hvp, decide_true, hg, Bool.not_false, Bool.true_and,
        Bool.and_true, Bool.and_eq_false_imp, Bool.not_eq_false'] at hp
      by_cases hr : st.isRed v = true
      · exact Or.inl hr
      · exact Or.inr (hp (by simp [Bool.eq_false_iff.mpr hr]))
    · intro hru
      have hvp : v ∈ st.path := hru.elim (hR_in v) (fun hu ↦ (hUs_in v hu).1)
      have hnm : st.isMatched v = false := Bool.eq_false_iff.mpr fun hm ↦
        hsp.2.2.2.1 v hvp (by simpa [HamState.isMatched_def] using hm)
      have hnu : st.isUnsat v = false := by simp [HamState.isUnsat_def, hvp]
      rcases hru with hr | hus
      · have hng : st.isGreen v = false := Bool.eq_false_iff.mpr fun hg ↦ by
          simp [(hG_in v hg).2] at hr
        exact ⟨⟨⟨hnu, hnm⟩, hng⟩, by simp [HamState.isPermissible_def, hr]⟩
      · exact ⟨⟨⟨hnu, hnm⟩, (hUs_in v hus).2.2⟩, by simp [HamState.isPermissible_def, hus]⟩
  let xRU := (RU_set.card : ℝ) / n
  have hSqD_card : (SqD.card : ℝ) / (n : ℝ) ^ k = xG ^ k - xRU ^ k := by
    have h1 := hcompl_div (SqA ∪ SqB ∪ SqC ∪ SqD) RU_set (by
      rw [← hUMGP_compl]
      ext sq; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Fintype.mem_piFinset, not_or, not_and, not_exists, Bool.not_eq_true,
        SqA, SqB, SqC, SqD, U_set, M_set, G_set, P_set]
      exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ i ↦
          ⟨⟨⟨h1 i, h2 h1 i⟩, h3 h1 (h2 h1) i⟩, h4 h1 (h2 h1) (h3 h1 (h2 h1)) i⟩,
        fun h ↦ ⟨⟨⟨fun i ↦ (h i).1.1.1, fun _ i ↦ (h i).1.1.2⟩, fun _ _ i ↦ (h i).1.2⟩,
          fun _ _ _ i ↦ (h i).2⟩⟩)
    rw [Finset.card_union_of_disjoint hdisj_ABCD, Nat.cast_add, add_div, hSqABC_card] at h1
    linarith
  -- Discretization bounds on `xG^k` vs `(x - 2*r)^k` and `xRU^k` vs `(3*r)^k`:
  have hxG0 : 0 ≤ xG := by dsimp [xG]; positivity
  have hxG_diff : |xG ^ k - (x - 2 * r) ^ k| ≤ 2 * (k : ℝ) / n := by
    have hxG_abs : |xG| ≤ 1 := abs_le.mpr
      ⟨by linarith [hxG0], by
        dsimp [xG]; rw [div_le_one hn_pos]; exact_mod_cast (Nat.sub_le _ _).trans hX_lt.le⟩
    have hxr_abs : |x - 2 * r| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsub : |xG - (x - 2 * r)| ≤ 2 / n := by
      have hG_r1 : 2 * (st.numRed : ℝ) - 2 ≤ G_set.card := by
        rw [hGc]
        have hnat : 2 * st.numRed ≤ (st.path.filter st.isGreen).length + 2 := by omega
        have hreal : (2 * st.numRed : ℝ) ≤ ((st.path.filter st.isGreen).length : ℝ) + 2 := by
          exact_mod_cast hnat
        linarith only [hreal]
      have hG_r2 : (G_set.card : ℝ) ≤ 2 * st.numRed := by rw [hGc]; exact_mod_cast hG_hi
      have heq_sub : xG - (x - 2 * r) = (2 * (st.numRed : ℝ) - G_set.card) / n := by
        dsimp [xG, x, r]; rw [Nat.cast_sub hG_le_X, hamX_def, hamR_def]
        dsimp only [st]; field_simp [hn_pos.ne']; ring
      rw [heq_sub, abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hn_pos.le
    have hp := ham_abs_pow_sub_pow_le (k := k) zero_le_one hxG_abs hxr_abs
    rw [one_pow, mul_one] at hp
    exact hp.trans ((mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg k)).trans_eq (by ring))
  have hxRU_diff : |xRU ^ k - (3 * r) ^ k| ≤ 6 * (k : ℝ) * (3 : ℝ) ^ k / n := by
    have hxRU0 : 0 ≤ xRU := by dsimp [xRU]; positivity
    have hxRU_abs : |xRU| ≤ 3 := abs_le.mpr
      ⟨by linarith [hxRU0], by
        dsimp [xRU]; rw [div_le_iff₀ hn_pos]
        have : RU_set.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        have : (RU_set.card : ℝ) ≤ n := by exact_mod_cast this
        linarith⟩
    have h3r_abs : |3 * r| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hRU_bounds : 3 * (st.numRed : ℝ) - 6 ≤ RU_set.card ∧
        (RU_set.card : ℝ) ≤ 3 * st.numRed := by
      have h5 := hsp.2.2.2.2.2.2
      have h1 : 3 * st.numRed ≤ RU_set.card + 6 := by rw [hRU_card, hUs_min]; omega
      have h2 : RU_set.card ≤ 3 * st.numRed := by rw [hRU_card, hUs_min]; omega
      have hr1 : (3 * st.numRed : ℝ) ≤ (RU_set.card : ℝ) + 6 := by exact_mod_cast h1
      exact ⟨by linarith only [hr1], by exact_mod_cast h2⟩
    have hsub : |xRU - 3 * r| ≤ 6 / n := by
      have heq_sub : xRU - 3 * r = ((RU_set.card : ℝ) - 3 * st.numRed) / n := by
        dsimp [xRU, r]; rw [hamR_def]; dsimp only [st]; field_simp [hn_pos.ne']
      rw [heq_sub, abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right
        (abs_le.mpr ⟨by linarith [hRU_bounds.1], by linarith [hRU_bounds.2]⟩) hn_pos.le
    have hp := ham_abs_pow_sub_pow_le (M := 3) (k := k) (by norm_num) hxRU_abs h3r_abs
    have h3k : (3 : ℝ) ^ (k - 1) ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
    calc |xRU ^ k - (3 * r) ^ k|
        ≤ (k : ℝ) * (3 : ℝ) ^ k * (6 / n) :=
          hp.trans (mul_le_mul (mul_le_mul_of_nonneg_left h3k (Nat.cast_nonneg k)) hsub
            (abs_nonneg _) (by positivity))
      _ = 6 * (k : ℝ) * (3 : ℝ) ^ k / n := by ring
  -- Rewrite fiber sum via `ham_fiber_step_avg`:
  let cA : ℝ := if j = 1 then 2 * (1 - (U_set.card : ℝ)⁻¹) else 0
  let cB : ℝ := if j = 0 then 2 else if j = 1 then -2 else -2 * (R_set.card : ℝ) / O_set.card
  let cC : ℝ :=
    if j = 0 then ((U_set.card : ℝ) + 2 * M_set.card) / O_set.card
    else if j = 1 then -2 * (M_set.card : ℝ) / O_set.card
    else -1 - ((U_set.card : ℝ) + 2 * M_set.card) *
      ((R_set.card : ℝ) - 1) / (O_set.card : ℝ) ^ 2
  let cD : ℝ := if j = 2 then 1 else 0
  have hsq_avg : ∀ sq : Fin k → Fin n,
      ((Fintype.card (R_set → O_set) : ℝ))⁻¹ * ∑ f : R_set → O_set,
        ((n : ℝ) ^ k)⁻¹ * ∑ iv : Fin k × Fin n,
          ((hamAdaptiveStrategy n k).choose t (hamFib hvalid f) sq iv).toReal *
            (hamYHist j (Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hamFib hvalid f)
                (sq iv.1, iv.2)) - hamYHist j hist) =
        ((n : ℝ) ^ k)⁻¹ * ((if sq ∈ SqA then cA else 0) + (if sq ∈ SqB then cB else 0) +
          (if sq ∈ SqC then cC else 0) + (if sq ∈ SqD then cD else 0)) := fun sq ↦ by
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((Fintype.card (R_set → O_set) : ℝ))⁻¹, mul_assoc,
      ham_fiber_step_avg hvalid hX_lt j sq]
    congr 1
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    by_cases hA : ∃ i, st.isUnsat (sq i) = true
    · have hA_in : sq ∈ SqA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
      have hnB := Finset.disjoint_left.mp hdisj_AB hA_in
      have hnC := Finset.disjoint_left.mp hdisj_ABC (Finset.mem_union_left _ hA_in)
      have hnD := Finset.disjoint_left.mp hdisj_ABCD
        (Finset.mem_union_left _ (Finset.mem_union_left _ hA_in))
      rw [ite_eq_left hA, ite_eq_left hA_in, ite_eq_right hnB, ite_eq_right hnC, ite_eq_right hnD]
      change cA = _; ring
    · have hAf : ∀ i, st.isUnsat (sq i) = false :=
        fun i ↦ Bool.eq_false_iff.mpr fun h ↦ hA ⟨i, h⟩
      have hnA : sq ∉ SqA := fun h ↦ hA (Finset.mem_filter.mp h).2
      by_cases hB : ∃ i, st.isMatched (sq i) = true
      · have hB_in : sq ∈ SqB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAf, hB⟩
        have hnC := Finset.disjoint_left.mp hdisj_ABC (Finset.mem_union_right _ hB_in)
        have hnD := Finset.disjoint_left.mp hdisj_ABCD
          (Finset.mem_union_left _ (Finset.mem_union_right _ hB_in))
        rw [ite_eq_right hA, ite_eq_left hB, ite_eq_right hnA, ite_eq_left hB_in, ite_eq_right hnC,
          ite_eq_right hnD]
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
          (dsimp only [cB, R_set, O_set, st];
           simp only [one_ne_zero, h20, h21, ↓reduceIte, Fin.isValue]; ring)
      · have hBf : ∀ i, st.isMatched (sq i) = false :=
          fun i ↦ Bool.eq_false_iff.mpr fun h ↦ hB ⟨i, h⟩
        have hnB : sq ∉ SqB := fun h ↦ hB (Finset.mem_filter.mp h).2.2
        by_cases hC : ∃ i, st.isGreen (sq i) = true
        · have hC_in : sq ∈ SqC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAf, hBf, hC⟩
          have hnD := Finset.disjoint_left.mp hdisj_ABCD (Finset.mem_union_right _ hC_in)
          rw [ite_eq_right hA, ite_eq_right hB, ite_eq_left hC, ite_eq_right hnA, ite_eq_right hnB,
            ite_eq_left hC_in, ite_eq_right hnD]
          rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
            (dsimp only [cC, U_set, M_set, R_set, O_set, st];
             simp only [one_ne_zero, h20, h21, ↓reduceIte, Fin.isValue]; ring)
        · have hCf : ∀ i, st.isGreen (sq i) = false :=
            fun i ↦ Bool.eq_false_iff.mpr fun h ↦ hC ⟨i, h⟩
          have hnC : sq ∉ SqC := fun h ↦ hC (Finset.mem_filter.mp h).2.2.2
          by_cases hD : ∃ i, st.isPermissible (sq i) = true
          · have hD_in : sq ∈ SqD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAf, hBf, hCf, hD⟩
            rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, ite_eq_left hD, ite_eq_right hnA,
              ite_eq_right hnB, ite_eq_right hnC, ite_eq_left hD_in]
            change cD = _; ring
          · have hnD : sq ∉ SqD := fun h ↦ hD (Finset.mem_filter.mp h).2.2.2.2
            rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, ite_eq_right hD,
              ite_eq_right hnA, ite_eq_right hnB, ite_eq_right hnC, ite_eq_right hnD]
            ring
  have hfib_sum : ((Fintype.card (R_set → O_set) : ℝ))⁻¹ * ∑ f : R_set → O_set,
      (hamAdaptiveStrategy n k).oneStepExp
        (fun h1 ↦ hamYHist j h1 - hamYHist j hist) ((hamFiberEquiv hvalid).symm f).1 =
      ((SqA.card : ℝ) / n ^ k) * cA + ((SqB.card : ℝ) / n ^ k) * cB +
        ((SqC.card : ℝ) / n ^ k) * cC + ((SqD.card : ℝ) / n ^ k) * cD := by
    simp only [SemiRandomStrategy.oneStepExp_def]; rw [Finset.sum_comm, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun sq _ ↦ hsq_avg sq, ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]; ring
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hcB_eq : cB = if j = 0 then 2 else if j = 1 then -2 else -(2 * r / (1 - x)) := by
    dsimp only [cB]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simp
    · simp
    · simp only [h20, h21, ↓reduceIte]; rw [hR_eq, hO_eq]; field_simp [hn_pos.ne', h1mx_pos.ne']
  have hcC_eq : cC =
      if j = 0 then 1 + y / (1 - x)
      else if j = 1 then -2 * y / (1 - x)
      else -((1 - x + y) * r / (1 - x) ^ 2 + 1) + (1 - x + y) / ((1 - x) ^ 2 * n) := by
    dsimp only [cC]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simp only [↓reduceIte, Fin.isValue]
      rw [hU_eq, hM_eq, hO_eq]; field_simp [hn_pos.ne', h1mx_pos.ne']; ring
    · simp only [one_ne_zero, ↓reduceIte, Fin.isValue]
      rw [hM_eq, hO_eq]; field_simp [hn_pos.ne', h1mx_pos.ne']
    · simp only [h20, h21, ↓reduceIte]
      rw [hU_eq, hM_eq, hR_eq, hO_eq]; field_simp [hn_pos.ne', h1mx_pos.ne']; ring
  have hxG_le : xG ≤ x := by
    dsimp [xG, x]; rw [hamX_def]; dsimp only [st]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) hn_pos.le
  rw [hfib_sum, hSqA_card, hSqB_card, hSqC_card, hSqD_card, hcB_eq, hcC_eq]
  exact ham_fiber_avg_trend_alg hε0 hε_le hn_pos hx0 hy0 hr0 hxy1 hrx h1mx_gt hxG0 hxG_le
    hxG_diff hxRU_diff (Nat.cast_nonneg U_set.card) hU_eq hY0d hY1d hY2d j

theorem ham_condExp_trend_bound {n k : ℕ} [NeZero n] [NeZero k] {ε : ℝ}
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (hlog : 28 ≤ Real.log n)
    (hlog2 : 27 / ε ≤ (Real.log n) ^ 2) (t : ℕ) (j : Fin 3) :
    ∀ᵐ ω ∂(hamAdaptiveStrategy n k).trajMeasure,
      (t : WithTop ℕ) < domainExitTime n (hamODEDomain ε) (hamTrajY n k) ω →
      |(hamAdaptiveStrategy n k).trajMeasure[(hamStepGood n k t).indicator
          (fun ω' ↦ hamTrajY n k j (t + 1) ω' - hamTrajY n k j t ω') |
            hamDeferredFiltration n k t] ω -
        hamODEField k j (scaledState n (hamTrajY n k) t ω)| ≤ hamDelta k n ε := by
  classical
  let S := hamAdaptiveStrategy n k
  have hproj : ∀ q : Quotient (hamDeferredSetoid n t),
      MeasurableSet (hamDeferredKey (n := n) (k := k) t ⁻¹' {q}) :=
    fun _ ↦ MeasurableSet.of_discrete.preimage (measurable_hamDeferredKey t)
  let Z : (ℕ → StepSample n k) → ℝ := fun ω ↦ hamTrajY n k j (t + 1) ω - hamTrajY n k j t ω
  have hZ_int : Integrable Z S.trajMeasure := Integrable.of_bound
    (((stronglyAdapted_hamTrajY n k j (t + 1)).mono
        ((hamDeferredFiltration n k).le (t + 1))).sub
      ((stronglyAdapted_hamTrajY n k j t).mono
        ((hamDeferredFiltration n k).le t))).aestronglyMeasurable
    n (Filter.Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using hamTrajY_abs_step_le j t ω)
  have hB_meas : MeasurableSet (hamStepGood n k t) :=
    (hamDeferredFiltration n k).le (t + 1) _ (hamStepGood_measurable n k t)
  let target : Quotient (hamDeferredSetoid n t) → ℝ :=
    fun q ↦ hamODEField k j ((t : ℝ) / n, fun i ↦ hamYHist i q.out / n)
  have hfib := abs_condExp_sub_le_of_fiber_bound_top hproj (hZ_int.indicator hB_meas)
    (target := target)
    (ActiveSet := {ω | (t : WithTop ℕ) < domainExitTime n (hamODEDomain ε) (hamTrajY n k) ω})
    (δ := hamDelta k n ε) fun q hμq ⟨ω, hω_act, hωq⟩ ↦ by
      have hmem := (lt_domainExitTime_iff.mp hω_act) t le_rfl
      rw [scaledState_apply, mem_hamODEDomain] at hmem
      have hqX : hamYHist 0 q.out / n < 1 - ε / 3 := by
        have heq := hamDeferredKey_out_equiv (t := t) ω; rw [hωq] at heq
        simpa [hamTrajY_apply, hamDeferredEquiv_hamYHist_eq 0 heq] using hmem.2.2.2.1
      have htrunc := abs_fiber_indicator_sub_le (hproj q) hB_meas hμq hZ_int.integrableOn
        (Nat.cast_nonneg n) (fun ω' _ ↦ hamTrajY_abs_step_le j t ω')
      have hbad := ham_fiber_bad_prob_le (n := n) (k := k) hε0 hε_le hlog hlog2 q hqX
      have hμq_pos : 0 < S.trajMeasure.real (hamDeferredKey (n := n) (k := k) t ⁻¹' {q}) :=
        ENNReal.toReal_pos hμq (measure_ne_top _ _)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      have htrunc_le : (n : ℝ) * (S.trajMeasure.real (hamDeferredKey (n := n) (k := k) t ⁻¹' {q} ∩
          (hamStepGood n k t)ᶜ) /
          S.trajMeasure.real (hamDeferredKey (n := n) (k := k) t ⁻¹' {q})) ≤ 1 / (ε ^ 2 * n) := by
        have h5 : (n : ℝ) * (n : ℝ) ^ (-6 : ℝ) ≤ (n : ℝ)⁻¹ := by
          conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (NeZero.pos n)) (by norm_num)
        exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hμq_pos).mpr (hbad.trans_eq (mul_comm _ _)))
          hn_pos.le).trans (h5.trans ((one_div _).symm.trans_le
            (div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_of_le_one_left hn_pos.le (pow_le_one₀ hε0.le (by linarith))))))
      have hZ_fib : ∫ ω' in hamDeferredKey (n := n) (k := k) t ⁻¹' {q}, Z ω' ∂S.trajMeasure =
          ∫ ω' in hamDeferredKey (n := n) (k := k) t ⁻¹' {q},
            (hamYHist j (SemiRandomStrategy.trajEdgePrefix (t + 1) ω') -
              hamYHist j q.out) ∂S.trajMeasure :=
        setIntegral_congr_fun (hproj q) fun ω' hω' ↦ by
          have heq := hamDeferredKey_out_equiv (n := n) (k := k) (t := t) ω'
          rw [show hamDeferredKey (n := n) (k := k) t ω' = q from hω'] at heq
          dsimp only [Z]
          rw [hamTrajY_apply, hamTrajY_apply, hamDeferredEquiv_hamYHist_eq j heq]
      rw [hZ_fib] at htrunc; dsimp only [S] at htrunc ⊢
      obtain ⟨hvalid, hf_eq⟩ := hamFiber_integral_eq_sum q hμq
        (fun h1 ↦ hamYHist j h1 - hamYHist j q.out)
      rw [hf_eq] at htrunc
      rw [hamDelta_def]
      exact (abs_sub_le _ _ _).trans ((add_le_add (htrunc.trans htrunc_le)
        (ham_fiber_avg_trend (k := k) hε0 hε_le hvalid hqX j)).trans_eq (by ring))
  rw [← hamDeferredFiltration_seq] at hfib
  filter_upwards [hfib] with ω hω hact
  have heq := hamDeferredKey_out_equiv (t := t) ω
  rw [show hamODEField k j (scaledState n (hamTrajY n k) t ω) =
    target (hamDeferredKey (n := n) (k := k) t ω) from by
      dsimp only [target]; rw [scaledState_apply]; congr 2; ext i
      simp [hamTrajY_apply, hamDeferredEquiv_hamYHist_eq i heq]]
  exact hω hact

end FiberTrends

/-! ### Section 3: DE Concentration Phase 1 and Theorem 5.1 -/

section MainTheorem51

private lemma ham_log_four_le_rpow_one_fourth {n : ℕ} (hn : 1 ≤ n) :
    ((Real.log (n : ℝ)) ^ 2) ^ 2 ≤ 65536 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have h16 : Real.log (n : ℝ) ≤ 16 * (n : ℝ) ^ (1 / 16 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 16 : ℝ))
    rw [Real.log_rpow hn_pos] at h; linarith
  have hsq : (Real.log (n : ℝ)) ^ 2 ≤ 256 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    calc (Real.log (n : ℝ)) ^ 2
        ≤ (16 * (n : ℝ) ^ (1 / 16 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn h16 2
      _ = 256 * ((n : ℝ) ^ (1 / 16 : ℝ)) ^ 2 := by ring
      _ = 256 * (n : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 16 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
  calc ((Real.log (n : ℝ)) ^ 2) ^ 2
      ≤ (256 * (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
    _ = 65536 * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by ring
    _ = 65536 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num

private lemma ham_phase1_eventually {k : ℕ} [NeZero k] (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 20) :
    ∃ σ₀ ∈ Set.Ico (0 : ℝ) (hamMaxTime k ε),
      ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in Filter.atTop,
        ∀ [NeZero n],
          q ≤ (hamAdaptiveStrategy n k).probGraph
            (hasPathOrderGe (n - ⌊ε * (n : ℝ)⌋₊)) ⌊σ₀ * (n : ℝ)⌋₊ := by
  have hε_le8 : ε ≤ 1 / 8 := by linarith
  obtain ⟨σ₀, hσ₀_ico, hσ₀_eq, hσ₀_dist⟩ := exists_hamHitTime hk hε0 hε_le8
  refine ⟨σ₀, hσ₀_ico, fun q hq ↦ ?_⟩
  let L : ℝ := (hamODELipConst k ε : ℝ)
  let R : ℝ := hamODEBound k ε
  let Ck : ℝ := 60 * (k : ℝ) * (3 : ℝ) ^ k + 25
  have hL : 0 ≤ L := NNReal.coe_nonneg _
  have hR : 1 ≤ R := one_le_hamODEBound k hε0
  have hσS : σ₀ ≤ 3 := hσ₀_ico.2.le.trans (hamMaxTime_lt_three hk hε0 hε_le8).le
  have ht_log : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_rpow34 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 4 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
  have ht_rpow14 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 4 : ℝ)) Filter.atTop (nhds 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by dsimp only [Function.comp_apply]; norm_num
  have ht_rpow2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have ht_exp : Tendsto (fun n : ℕ ↦
      Real.exp (-((n : ℝ) ^ (1 / 4 : ℝ) / 8388608))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num))
  filter_upwards [eventually_ge_atTop 3,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (24 / ε),
    ht_log.eventually_ge_atTop 28,
    ht_log.eventually_ge_atTop (Real.sqrt (27 / ε) + 1),
    ht_rpow34.eventually_ge_atTop (3 * Ck / ε ^ 2 + R + 1),
    ht_rpow14.eventually (Iio_mem_nhds
      (show 0 < ε / (18 * Real.exp (L * 3)) by positivity)),
    ht_rpow2.eventually (Iio_mem_nhds (show 0 < (1 - q) / 2 by linarith [hq.2])),
    ht_exp.eventually (Iio_mem_nhds (show 0 < (1 - q) / 12 by linarith [hq.2]))] with
    n hn3 hn_24e hlog28 hlog_sq hrp34 hlam_small hrp2_small hexp_small _
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog2 : 27 / ε ≤ (Real.log (n : ℝ)) ^ 2 := by
    have hs : 0 ≤ Real.sqrt (27 / ε) := Real.sqrt_nonneg _
    calc 27 / ε = (Real.sqrt (27 / ε)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (Real.sqrt (27 / ε) + 1) ^ 2 := by nlinarith
      _ ≤ (Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hlog_sq 2
  let lam : ℝ := (n : ℝ) ^ (-1 / 4 : ℝ)
  have hlam_n : lam * n = (n : ℝ) ^ (3 / 4 : ℝ) := by
    dsimp [lam]
    rw [show (n : ℝ) ^ (-1 / 4 : ℝ) * (n : ℝ) = (n : ℝ) ^ (-1 / 4 : ℝ) * (n : ℝ) ^ (1 : ℝ) by
      rw [Real.rpow_one], ← Real.rpow_add hn_pos]
    norm_num
  have hlam : hamDelta k n ε * (if 0 < L then min 3 L⁻¹ else 3) + R / n ≤ lam := by
    have hmin_le : (if 0 < L then min (3 : ℝ) L⁻¹ else 3) ≤ 3 := by
      split_ifs <;> [exact min_le_left _ _; exact le_rfl]
    have hCk_pos : 0 ≤ Ck := by dsimp [Ck]; positivity
    calc hamDelta k n ε * (if 0 < L then min 3 L⁻¹ else 3) + R / n
        ≤ (Ck / (ε ^ 2 * n)) * 3 + R / n := by
          rw [hamDelta_def]; change (Ck / (ε ^ 2 * n)) * _ + _ ≤ _; gcongr
      _ = (3 * Ck / ε ^ 2 + R) * (n : ℝ)⁻¹ := by field_simp [hε0.ne', hn_pos.ne']
      _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]
          exact mul_le_mul_of_nonneg_right (by linarith [hrp34]) (inv_nonneg.mpr hn_pos.le)
      _ = lam := by dsimp [lam]; rw [← Real.rpow_add hn_pos]; norm_num
  have h3lam_lt : 3 * lam * Real.exp (L * 3) < ε / 6 := by
    have hlt : lam < ε / (18 * Real.exp (L * 3)) := hlam_small
    have hm := mul_lt_mul_of_pos_right hlt (Real.exp_pos (L * 3))
    field_simp [(Real.exp_pos (L * 3)).ne'] at hm; linarith
  have hinit : ∀ ω (j : Fin 3), |hamTrajY n k j 0 ω - (0 : Fin 3 → ℝ) j * n| ≤ lam * n :=
    fun ω j ↦ by
      rw [hamTrajY_apply, hamYHist_of_valid (hamValidHist_zero n _) j, hlam_n]
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) :=
        Real.one_le_rpow (Nat.one_le_cast.mpr hn1) (by norm_num)
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        simp [hamX_zero, hamY_zero, hamR_zero, h1_le, le_trans zero_le_one h1_le]
  have hT : IsStoppingTime (hamDeferredFiltration n k) (fun _ ↦ (⊤ : WithTop ℕ)) :=
    fun t ↦ by simp
  have hde := differential_equation_method_maximal (μ := (hamAdaptiveStrategy n k).trajMeasure)
    hn1 (isOpen_hamODEDomain ε) (isBounded_hamODEDomain hε0) hL hR (by norm_num : (0 : ℝ) < 3)
    (fun j p hp q' hq' ↦ by
      simpa [L, Real.dist_eq] using
        (lipschitzOnWith_iff_dist_le_mul.mp (hamODEField_lipschitzOn hε0 hε_le8 j)) p hp q' hq')
    (fun j p hp _ ↦ hamODEField_abs_le hε0 hε_le8 hp j)
    (stronglyAdapted_hamTrajY n k) hT (by rw [hamDelta_def]; positivity)
    (by rw [hamBeta_def]; positivity)
    (by positivity : 0 ≤ (n : ℝ) ^ (-2 : ℝ)) hlam hinit (fun t ↦ hamStepGood_measurable n k t)
    (fun _ j _ hB ↦ hamStepGood_iff.mp hB j) (hamGood_compl_prob_le hn3 hε0 hε_le8 hlog28 hlog2)
    (fun _ hG _ _ htD ↦ hamGood_subset_stepGood hG htD)
    (fun t j ↦ (ham_condExp_trend_bound hε0 hε_le8 hlog28 hlog2 t j).mono fun _ h _ htD ↦ h htD)
    hσ₀_ico.1 hσS (hamMaxSol_maximal hε0 hε_le8)
    (fun s hs ↦ h3lam_lt.le.trans (hσ₀_dist s hs))
  let t₁ := ⌊σ₀ * (n : ℝ)⌋₊
  have hsub_ev : {ω | ∀ t : ℕ, (t : WithTop ℕ) ≤ ⊤ → t ≤ t₁ →
      ∀ j : Fin 3, |hamTrajY n k j t ω - hamMaxSol k ε ((t : ℝ) / n) j * n| <
        3 * lam * Real.exp (L * 3) * n} ⊆
      {ω | hasPathOrderGe (n - ⌊ε * (n : ℝ)⌋₊) (trajGraph n ω t₁)} := by
    intro ω hω
    have h0 := hω t₁ le_top le_rfl 0
    rw [hamTrajY_apply] at h0
    set hist := SemiRandomStrategy.trajEdgePrefix t₁ ω
    have ht₁_le : (t₁ : ℝ) / n ≤ σ₀ := by
      rw [div_le_iff₀ hn_pos]; exact Nat.floor_le (mul_nonneg hσ₀_ico.1 hn_pos.le)
    have ht₁_diff : σ₀ - (t₁ : ℝ) / n ≤ 1 / (n : ℝ) := by
      have hmul : (σ₀ - (t₁ : ℝ) / n) * n ≤ 1 := by
        have hfl := Nat.lt_floor_add_one (σ₀ * (n : ℝ))
        have h1 : (σ₀ - (t₁ : ℝ) / n) * n = σ₀ * n - t₁ := by field_simp [hn_pos.ne']
        dsimp [t₁] at h1 ⊢; linarith
      exact (le_div_iff₀ hn_pos).mpr hmul
    have hx_diff : (1 - ε / 2) - hamMaxSol k ε ((t₁ : ℝ) / n) 0 ≤ 4 / (n : ℝ) := by
      rw [← hσ₀_eq]
      exact (hamMaxSol_zero_lipschitz hk hε0 hε_le8 (by positivity) ht₁_le hσ₀_ico.2).trans
        (by linarith [show 4 * (1 / (n : ℝ)) = 4 / n by ring])
    have hY0_gt : (1 - ε) * (n : ℝ) < hamYHist 0 hist := by
      have hmul : (1 - ε / 2) * n - hamMaxSol k ε ((t₁ : ℝ) / n) 0 * n ≤ 4 := by
        have := mul_le_mul_of_nonneg_right hx_diff hn_pos.le
        rw [sub_mul, div_mul_cancel₀ _ hn_pos.ne'] at this; exact this
      have herr : 3 * lam * Real.exp (L * 3) * n < (ε / 6) * n :=
        mul_lt_mul_of_pos_right h3lam_lt hn_pos
      have h4_lt : (4 : ℝ) < (ε / 6) * n := by
        have := (div_lt_iff₀ hε0).mp hn_24e; linarith
      linarith [(abs_lt.mp h0).1]
    have hvalid_hist : hamValidHist hist := by
      by_contra hnv
      rw [hamYHist_of_not_valid hnv 0] at hY0_gt
      nlinarith only [hY0_gt, hn_pos, hε_le]
    rw [(hamYHist_of_valid hvalid_hist 0).trans rfl, hamX_def] at hY0_gt
    have hm_le : n - ⌊ε * (n : ℝ)⌋₊ ≤ (hamStateOfHist hist).path.length := by
      by_contra! hlt_m
      have hfl := Nat.lt_floor_add_one (ε * (n : ℝ))
      have hnat : (hamStateOfHist hist).path.length + 1 + ⌊ε * (n : ℝ)⌋₊ ≤ n := by omega
      have hreal : ((hamStateOfHist hist).path.length : ℝ) + 1 + (⌊ε * (n : ℝ)⌋₊ : ℝ) ≤
          (n : ℝ) := by exact_mod_cast hnat
      linarith
    rw [Set.mem_ofPred_eq, trajGraph_def, semiRandomGraph_eq_ofHist,
      show (fun s : Fin t₁ ↦ trajEdges ω s) = hist from
        funext fun s ↦ (SemiRandomStrategy.trajEdgePrefix_apply t₁ ω s).symm]
    exact hasPathOrderGe_anti_order hm_le (hasPathOrderGe_hamX hvalid_hist)
  have hexp_bound : Real.exp (-(n : ℝ) * lam ^ 2 / (8 * 3 * (hamBeta n) ^ 2)) ≤
      Real.exp (-((n : ℝ) ^ (1 / 4 : ℝ) / 8388608)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_mul, neg_div, neg_le_neg_iff]
    have hlam2 : (n : ℝ) * lam ^ 2 = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp [lam]
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-1 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
        show (n : ℝ) * (n : ℝ) ^ (-1 / 4 * (2 : ℕ) : ℝ) =
          (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-1 / 4 * (2 : ℕ) : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      norm_num
    have hβ4 : 8 * 3 * (hamBeta n) ^ 2 ≤ 8388608 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [hamBeta_def]
      have hrp_nn : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hn_pos.le _
      linarith [ham_log_four_le_rpow_one_fourth hn1]
    have hrp_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    calc (n : ℝ) ^ (1 / 4 : ℝ) / 8388608
        = ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) /
            (8388608 * (n : ℝ) ^ (1 / 4 : ℝ)) := by field_simp [hrp_pos.ne']
      _ ≤ ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) / (8 * 3 * (hamBeta n) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity)
            (by rw [hamBeta_def]; positivity) hβ4
      _ = (n : ℝ) * lam ^ 2 / (8 * 3 * (hamBeta n) ^ 2) := by rw [hlam2]
  have hprob_mono := (measureReal_mono hsub_ev (measure_ne_top _ _)).trans_eq
    ((hamAdaptiveStrategy n k).trajMeasure_real_trajGraph_eq_probGraph
      (hasPathOrderGe (n - ⌊ε * (n : ℝ)⌋₊)) t₁)
  have hcast3 : (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 := by norm_num
  rw [hcast3] at hde
  change Real.exp (-((n : ℝ) ^ (1 / 4 : ℝ) / 8388608)) < (1 - q) / 12 at hexp_small
  change (n : ℝ) ^ (-2 : ℝ) < (1 - q) / 2 at hrp2_small
  linarith

/-- **Theorem 5.1 (Hamiltonian Cycles on All Orders)**: for every `k ≥ 1`,
`semiRandomTau hamiltonianProp k ≤ ENNReal.ofReal (hamThreshold k)`, where
`1 ≤ hamThreshold k ∧ hamThreshold k < 3` (`one_le_hamThreshold_lt_three`). -/
theorem semiRandomTau_hamiltonianProp_le {k : ℕ} (hk : 1 ≤ k) :
    semiRandomTau hamiltonianProp k ≤ ENNReal.ofReal (hamThreshold k) := by
  let _ : NeZero k := ⟨by omega⟩
  refine semiRandomTau_hamiltonianProp_le_of_forall_pos_hasPathOrderGe hk
    (by linarith [one_le_hamThreshold hk]) fun ε hε ↦ ?_
  have hε_ioo : ε ∈ Set.Ioo (0 : ℝ) (1 / 8) := ⟨hε.1, by linarith [hε.2]⟩
  obtain ⟨σ₀, hσ₀_ico, hphase1⟩ := ham_phase1_eventually hk hε.1 hε.2
  refine ⟨fun n ↦ ⌊σ₀ * (n : ℝ)⌋₊, ?_,
    fun q hq ↦ (hphase1 q hq).mono fun n hn _ ↦ ⟨hamAdaptiveStrategy n k, hn⟩⟩
  have hle_σ₀ : Filter.limsup (fun n : ℕ ↦ ((⌊σ₀ * (n : ℝ)⌋₊ : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞))
      Filter.atTop ≤ ENNReal.ofReal σ₀ := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    rw [ENNReal.div_le_iff_le_mul (Or.inl hn_ne) (Or.inl (ENNReal.natCast_ne_top n)),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast n,
      ← ENNReal.ofReal_mul' (Nat.cast_nonneg n)]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (mul_nonneg hσ₀_ico.1 (Nat.cast_nonneg n)))
  have hσ_le : σ₀ ≤ hamThreshold k + ε :=
    (hσ₀_ico.2.le.trans (hamMaxTime_le_hamThreshold hk hε_ioo)).trans (by linarith [hε.1])
  exact hle_σ₀.trans (ENNReal.ofReal_le_ofReal hσ_le)

/-- **Theorem 5.1 (Hamiltonian Cycles on Even Orders)**: for every `k ≥ 1`,
`evenSemiRandomTau hamiltonianProp k ≤ ENNReal.ofReal (hamThreshold k)`. -/
theorem evenSemiRandomTau_hamiltonianProp_le {k : ℕ} (hk : 1 ≤ k) :
    evenSemiRandomTau hamiltonianProp k ≤ ENNReal.ofReal (hamThreshold k) :=
  (evenSemiRandomTau_le_semiRandomTau hamiltonianProp k).trans
    (semiRandomTau_hamiltonianProp_le hk)

end MainTheorem51

end Papers.arxiv_2302_13330
