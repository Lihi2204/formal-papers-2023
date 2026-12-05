module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, Lukas Spiegelhofer,
   "Block occurrences in the binary expansion", arXiv:2309.00142,
   https://arxiv.org/abs/2309.00142. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00142.CharacteristicFunctions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Means, Variances, and Linear Variance Growth

This module defines the means $m_t^\alpha, m_t^\beta, m_t$ and variances
$v_t^\alpha, v_t^\beta, \widetilde{v}_t$ of the distributions $a_t, b_t, c_t$, establishes the
constant mean vector $M_t = (0, 0, 1/2, -1/2, 0, 0)^T$ and matrix recurrence for $V_t$ with
initial value $V_0 = \frac{1}{4}(0, 0, 1, 9, 6, 14)^T$, defines the
2-regular variance sequence $(v_t)_{t \in \mathbb{N}}$ (`\eqref{eqn_variance_def}`), proves that
$c_t$ has mean $0$ and variance $v_t$, bounds
$|v_t^\alpha - v_t^\beta| \le 48$, and proves the linear growth
bounds $\frac{3}{4} N \le v_t \le 5 N$ where $N = |t|_{\mathtt{01}}$
from Bartosz Sobolewski and Lukas Spiegelhofer, *Block occurrences in the binary expansion*
(`arXiv:2309.00142`, `Block_occurences.tex`, Sections 2–3).

## Main declarations

* `Papers.arxiv_2309_00142.evenMean`, `Papers.arxiv_2309_00142.oddMean`,
  `Papers.arxiv_2309_00142.diffMean`: first moments $m_t^\alpha, m_t^\beta, m_t$.
* `Papers.arxiv_2309_00142.evenVar`, `Papers.arxiv_2309_00142.oddVar`,
  `Papers.arxiv_2309_00142.diffVar`: variances $v_t^\alpha, v_t^\beta, \widetilde{v}_t$.
* `Papers.arxiv_2309_00142.meanVec`, `Papers.arxiv_2309_00142.varVec`,
  `Papers.arxiv_2309_00142.meanVec_eq`, `Papers.arxiv_2309_00142.varVec_two_mul`,
  `Papers.arxiv_2309_00142.varVec_two_mul_add_one`, `Papers.arxiv_2309_00142.varVec_zero`:
  Proposition `\ref{prop_moments_rec}`.
* `Papers.arxiv_2309_00142.recVar`, `Papers.arxiv_2309_00142.diffMean_eq_zero`,
  `Papers.arxiv_2309_00142.diffVar_eq_recVar`: equation `\eqref{eqn_variance_def}` and
  Proposition `\ref{prop_variance_v}`.
* `Papers.arxiv_2309_00142.abs_evenVar_sub_oddVar_le`: Lemma `\ref{lem_var_diff_bound}`.
* `Papers.arxiv_2309_00142.recVar_bounds`: Proposition `\ref{prop_linear_var}`.

## Source correspondence

From `Block_occurences.tex` (`arXiv:2309.00142`):
* Section 2 (lines 297–303): sequence $(v_t)_{t \in \mathbb{N}}$ (`recVar`).
* Subsection 3.1 (lines 738–920): $m_t^\alpha, m_t^\beta, v_t^\alpha, v_t^\beta, M_t, V_t$,
  Proposition `\ref{prop_moments_rec}`, and Proposition `\ref{prop_variance_v}`.
* Subsection 3.2 (lines 1027–1054): Lemma `\ref{lem_var_diff_bound}`.
* Subsection 3.4 (lines 1419–1449): Proposition `\ref{prop_linear_var}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_00142

/-! ### Means and variances of $a_t$, $b_t$, and $c_t$ -/

/-- Mean $m_t^\alpha = \sum_{k\in\mathbb{Z}} k a_t(k)$ (`Block_occurences.tex`, line 738). -/
noncomputable def evenMean (t : ℕ) : ℝ :=
  ∑' k : ℤ, (k : ℝ) * evenDiffDensity t k

/-- Mean $m_t^\beta = \sum_{k\in\mathbb{Z}} k b_t(k)$ (`Block_occurences.tex`, line 739). -/
noncomputable def oddMean (t : ℕ) : ℝ :=
  ∑' k : ℤ, (k : ℝ) * oddDiffDensity t k

/-- Mean $m_t = \sum_{k\in\mathbb{Z}} k c_t(k)$ of $c_t$. -/
noncomputable def diffMean (t : ℕ) : ℝ :=
  ∑' k : ℤ, (k : ℝ) * diffDensity t k

/-- Variance $v_t^\alpha = \sum_{k\in\mathbb{Z}} (k - m_t^\alpha)^2 a_t(k)$
(`Block_occurences.tex`, line 742). -/
noncomputable def evenVar (t : ℕ) : ℝ :=
  ∑' k : ℤ, ((k : ℝ) - evenMean t) ^ 2 * evenDiffDensity t k

lemma evenVar_def (t : ℕ) :
    evenVar t = ∑' k : ℤ, ((k : ℝ) - evenMean t) ^ 2 * evenDiffDensity t k := rfl

/-- Variance $v_t^\beta = \sum_{k\in\mathbb{Z}} (k - m_t^\beta)^2 b_t(k)$
(`Block_occurences.tex`, line 743). -/
noncomputable def oddVar (t : ℕ) : ℝ :=
  ∑' k : ℤ, ((k : ℝ) - oddMean t) ^ 2 * oddDiffDensity t k

lemma oddVar_def (t : ℕ) :
    oddVar t = ∑' k : ℤ, ((k : ℝ) - oddMean t) ^ 2 * oddDiffDensity t k := rfl

/-- Variance $\widetilde{v}_t = \sum_{k\in\mathbb{Z}} (k - m_t)^2 c_t(k)$ of $c_t$
(`Block_occurences.tex`, line 915). -/
noncomputable def diffVar (t : ℕ) : ℝ :=
  ∑' k : ℤ, ((k : ℝ) - diffMean t) ^ 2 * diffDensity t k

/-- Column vector $M_t = (m_{2t}^\alpha, m_{2t}^\beta, m_{2t+1}^\alpha, m_{2t+1}^\beta,
m_{2t+2}^\alpha, m_{2t+2}^\beta)^T$ (`Block_occurences.tex`, line 748). -/
noncomputable def meanVec (t : ℕ) : Fin 6 → ℝ :=
  ![evenMean (2 * t), oddMean (2 * t),
    evenMean (2 * t + 1), oddMean (2 * t + 1),
    evenMean (2 * t + 2), oddMean (2 * t + 2)]

/-- Column vector $V_t = (v_{2t}^\alpha, v_{2t}^\beta, v_{2t+1}^\alpha, v_{2t+1}^\beta,
v_{2t+2}^\alpha, v_{2t+2}^\beta)^T$ (`Block_occurences.tex`, line 758). -/
noncomputable def varVec (t : ℕ) : Fin 6 → ℝ :=
  ![evenVar (2 * t), oddVar (2 * t),
    evenVar (2 * t + 1), oddVar (2 * t + 1),
    evenVar (2 * t + 2), oddVar (2 * t + 2)]

lemma varVec_zero_apply (t : ℕ) : varVec t 0 = evenVar (2 * t) := rfl
lemma varVec_one_apply (t : ℕ) : varVec t 1 = oddVar (2 * t) := rfl
lemma varVec_two_apply (t : ℕ) : varVec t 2 = evenVar (2 * t + 1) := rfl
lemma varVec_three_apply (t : ℕ) : varVec t 3 = oddVar (2 * t + 1) := rfl

/-- Transition matrix $D_0(0)$ appearing in $V_{2t}$ (`Block_occurences.tex`, line 785). -/
noncomputable def varMat0 : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / 2 : ℝ) • !![
    1, 1, 0, 0, 0, 0;
    1, 1, 0, 0, 0, 0;
    1, 1, 0, 0, 0, 0;
    0, 0, 1, 1, 0, 0;
    0, 0, 1, 1, 0, 0;
    0, 0, 1, 1, 0, 0]

/-- Transition matrix $D_1(0)$ appearing in $V_{2t+1}$ (`Block_occurences.tex`, line 804). -/
noncomputable def varMat1 : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / 2 : ℝ) • !![
    0, 0, 1, 1, 0, 0;
    0, 0, 1, 1, 0, 0;
    0, 0, 1, 1, 0, 0;
    0, 0, 0, 0, 1, 1;
    0, 0, 0, 0, 1, 1;
    0, 0, 0, 0, 1, 1]

/-! ### Moment shift identities and variance expansion -/

private lemma summable_int_shift_sub {f : ℤ → ℝ}
    (hf0 : Summable f) (hf1 : Summable (fun k : ℤ ↦ (k : ℝ) * f k)) :
    Summable (fun k : ℤ ↦ (k : ℝ) * f (k - 1)) := by
  have h1 : Summable (fun k : ℤ ↦ (k : ℝ) * f k + f k) := hf1.add hf0
  have h2 : Summable (fun k : ℤ ↦ ((k - 1 : ℤ) : ℝ) * f (k - 1) + f (k - 1)) :=
    h1.comp_injective (fun a b (h : a - 1 = b - 1) ↦ by omega)
  refine h2.congr fun k ↦ ?_
  push_cast; ring

private lemma summable_int_shift_add {f : ℤ → ℝ}
    (hf0 : Summable f) (hf1 : Summable (fun k : ℤ ↦ (k : ℝ) * f k)) :
    Summable (fun k : ℤ ↦ (k : ℝ) * f (k + 1)) := by
  have h1 : Summable (fun k : ℤ ↦ (k : ℝ) * f k - f k) := hf1.sub hf0
  have h2 : Summable (fun k : ℤ ↦ ((k + 1 : ℤ) : ℝ) * f (k + 1) - f (k + 1)) :=
    h1.comp_injective (fun a b (h : a + 1 = b + 1) ↦ by omega)
  refine h2.congr fun k ↦ ?_
  push_cast; ring

private lemma summable_sq_shift_sub {f : ℤ → ℝ}
    (hf0 : Summable f) (hf1 : Summable (fun k : ℤ ↦ (k : ℝ) * f k))
    (hf2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * f k)) :
    Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * f (k - 1)) := by
  have h1 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * f k + 2 * ((k : ℝ) * f k) + f k) :=
    (hf2.add (hf1.mul_left 2)).add hf0
  have h2 : Summable (fun k : ℤ ↦
      ((k - 1 : ℤ) : ℝ) ^ 2 * f (k - 1) + 2 * (((k - 1 : ℤ) : ℝ) * f (k - 1)) + f (k - 1)) :=
    h1.comp_injective (fun a b (h : a - 1 = b - 1) ↦ by omega)
  refine h2.congr fun k ↦ ?_
  push_cast; ring

private lemma summable_sq_shift_add {f : ℤ → ℝ}
    (hf0 : Summable f) (hf1 : Summable (fun k : ℤ ↦ (k : ℝ) * f k))
    (hf2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * f k)) :
    Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * f (k + 1)) := by
  have h1 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * f k - 2 * ((k : ℝ) * f k) + f k) :=
    (hf2.sub (hf1.mul_left 2)).add hf0
  have h2 : Summable (fun k : ℤ ↦
      ((k + 1 : ℤ) : ℝ) ^ 2 * f (k + 1) - 2 * (((k + 1 : ℤ) : ℝ) * f (k + 1)) + f (k + 1)) :=
    h1.comp_injective (fun a b (h : a + 1 = b + 1) ↦ by omega)
  refine h2.congr fun k ↦ ?_
  push_cast; ring

private lemma tsum_int_shift_sub {f : ℤ → ℝ}
    (hf0 : Summable f) (hf1 : Summable (fun k : ℤ ↦ (k : ℝ) * f k)) :
    (∑' k : ℤ, (k : ℝ) * f (k - 1)) = (∑' k : ℤ, (k : ℝ) * f k) + (∑' k : ℤ, f k) := by
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  have hcongr : (fun k : ℤ ↦ (((Equiv.addRight (1 : ℤ)) k : ℤ) : ℝ) *
      f ((Equiv.addRight (1 : ℤ)) k - 1)) =
      fun k : ℤ ↦ (k : ℝ) * f k + f k := by
    ext k; simp only [Equiv.coe_addRight, add_sub_cancel_right]; push_cast; ring
  rw [hcongr, hf1.tsum_add hf0]

private lemma tsum_int_shift_add {f : ℤ → ℝ}
    (hf0 : Summable f) (hf1 : Summable (fun k : ℤ ↦ (k : ℝ) * f k)) :
    (∑' k : ℤ, (k : ℝ) * f (k + 1)) = (∑' k : ℤ, (k : ℝ) * f k) - (∑' k : ℤ, f k) := by
  rw [← (Equiv.subRight (1 : ℤ)).tsum_eq]
  have hcongr : (fun k : ℤ ↦ (((Equiv.subRight (1 : ℤ)) k : ℤ) : ℝ) *
      f ((Equiv.subRight (1 : ℤ)) k + 1)) =
      fun k : ℤ ↦ (k : ℝ) * f k - f k := by
    ext k
    change (((k - 1 : ℤ) : ℝ) * f ((k - 1) + 1)) = (k : ℝ) * f k - f k
    rw [sub_add_cancel]; push_cast; ring
  rw [hcongr, hf1.tsum_sub hf0]

private lemma tsum_sq_shift_sub {f : ℤ → ℝ}
    (hf0 : Summable f) (hf1 : Summable (fun k : ℤ ↦ (k : ℝ) * f k))
    (hf2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * f k)) :
    (∑' k : ℤ, (k : ℝ) ^ 2 * f (k - 1)) =
      (∑' k : ℤ, (k : ℝ) ^ 2 * f k) + 2 * (∑' k : ℤ, (k : ℝ) * f k) + (∑' k : ℤ, f k) := by
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  have hcongr : (fun k : ℤ ↦ (((Equiv.addRight (1 : ℤ)) k : ℤ) : ℝ) ^ 2 *
      f ((Equiv.addRight (1 : ℤ)) k - 1)) =
      fun k : ℤ ↦ (k : ℝ) ^ 2 * f k + 2 * ((k : ℝ) * f k) + f k := by
    ext k; simp only [Equiv.coe_addRight, add_sub_cancel_right]; push_cast; ring
  rw [hcongr, (hf2.add (hf1.mul_left 2)).tsum_add hf0, hf2.tsum_add (hf1.mul_left 2),
    tsum_mul_left]

private lemma tsum_sq_shift_add {f : ℤ → ℝ}
    (hf0 : Summable f) (hf1 : Summable (fun k : ℤ ↦ (k : ℝ) * f k))
    (hf2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * f k)) :
    (∑' k : ℤ, (k : ℝ) ^ 2 * f (k + 1)) =
      (∑' k : ℤ, (k : ℝ) ^ 2 * f k) - 2 * (∑' k : ℤ, (k : ℝ) * f k) + (∑' k : ℤ, f k) := by
  rw [← (Equiv.subRight (1 : ℤ)).tsum_eq]
  have hcongr : (fun k : ℤ ↦ (((Equiv.subRight (1 : ℤ)) k : ℤ) : ℝ) ^ 2 *
      f ((Equiv.subRight (1 : ℤ)) k + 1)) =
      fun k : ℤ ↦ (k : ℝ) ^ 2 * f k - 2 * ((k : ℝ) * f k) + f k := by
    ext k
    change (((k - 1 : ℤ) : ℝ) ^ 2 * f ((k - 1) + 1)) =
      (k : ℝ) ^ 2 * f k - 2 * ((k : ℝ) * f k) + f k
    rw [sub_add_cancel]; push_cast; ring
  rw [hcongr, (hf2.sub (hf1.mul_left 2)).tsum_add hf0, hf2.tsum_sub (hf1.mul_left 2),
    tsum_mul_left]

private lemma tsum_sub_sq_mul_eq {f : ℤ → ℝ}
    (hf0 : Summable f) (hf1 : Summable (fun k : ℤ ↦ (k : ℝ) * f k))
    (hf2 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * f k)) (hsum1 : (∑' k : ℤ, f k) = 1) :
    (∑' k : ℤ, ((k : ℝ) - ∑' j : ℤ, (j : ℝ) * f j) ^ 2 * f k) =
      (∑' k : ℤ, (k : ℝ) ^ 2 * f k) - (∑' k : ℤ, (k : ℝ) * f k) ^ 2 := by
  set μ : ℝ := ∑' j : ℤ, (j : ℝ) * f j
  have h1 : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * f k - 2 * μ * ((k : ℝ) * f k) + μ ^ 2 * f k) :=
    (hf2.sub (hf1.mul_left (2 * μ))).add (hf0.mul_left (μ ^ 2))
  have hcongr : (fun k : ℤ ↦ ((k : ℝ) - μ) ^ 2 * f k) =
      fun k : ℤ ↦ (k : ℝ) ^ 2 * f k - 2 * μ * ((k : ℝ) * f k) + μ ^ 2 * f k := by
    ext k; ring
  rw [hcongr, (hf2.sub (hf1.mul_left (2 * μ))).tsum_add (hf0.mul_left (μ ^ 2)),
    hf2.tsum_sub (hf1.mul_left (2 * μ)), tsum_mul_left, tsum_mul_left, hsum1]
  change (∑' k : ℤ, (k : ℝ) ^ 2 * f k) - 2 * μ * μ + μ ^ 2 * 1 =
    (∑' k : ℤ, (k : ℝ) ^ 2 * f k) - μ ^ 2
  ring

private lemma evenVar_eq_tsum_sq_sub (t : ℕ) :
    evenVar t = (∑' k : ℤ, (k : ℝ) ^ 2 * evenDiffDensity t k) - (evenMean t) ^ 2 :=
  tsum_sub_sq_mul_eq (summable_evenDiffDensity t) (summable_int_mul_evenDiffDensity t)
    (summable_sq_mul_evenDiffDensity t) (tsum_evenDiffDensity t)

private lemma oddVar_eq_tsum_sq_sub (t : ℕ) :
    oddVar t = (∑' k : ℤ, (k : ℝ) ^ 2 * oddDiffDensity t k) - (oddMean t) ^ 2 :=
  tsum_sub_sq_mul_eq (summable_oddDiffDensity t) (summable_int_mul_oddDiffDensity t)
    (summable_sq_mul_oddDiffDensity t) (tsum_oddDiffDensity t)

/-! ### First-moment recurrences and Proposition `\ref{prop_moments_rec}` (means) -/

private lemma evenMean_four_mul_zero (t : ℕ) :
    evenMean (4 * t) = (evenMean (2 * t) + oddMean (2 * t)) / 2 := by
  unfold evenMean oddMean
  have hterm : (fun k : ℤ ↦ (k : ℝ) * evenDiffDensity (4 * t) k) =
      fun k : ℤ ↦ ((k : ℝ) * evenDiffDensity (2 * t) k +
        (k : ℝ) * oddDiffDensity (2 * t) k) / 2 := by
    ext k; rw [evenDiffDensity_four_mul_zero]; ring
  rw [hterm, tsum_div_const,
    (summable_int_mul_evenDiffDensity (2 * t)).tsum_add (summable_int_mul_oddDiffDensity (2 * t))]

private lemma oddMean_four_mul_zero (t : ℕ) :
    oddMean (4 * t) = (evenMean (2 * t) + oddMean (2 * t)) / 2 := by
  unfold evenMean oddMean
  have hterm : (fun k : ℤ ↦ (k : ℝ) * oddDiffDensity (4 * t) k) =
      fun k : ℤ ↦ ((k : ℝ) * evenDiffDensity (2 * t) k +
        (k : ℝ) * oddDiffDensity (2 * t) k) / 2 := by
    ext k; rw [oddDiffDensity_four_mul_zero]; ring
  rw [hterm, tsum_div_const,
    (summable_int_mul_evenDiffDensity (2 * t)).tsum_add (summable_int_mul_oddDiffDensity (2 * t))]

private lemma evenMean_four_mul_one (t : ℕ) :
    evenMean (4 * t + 1) = (evenMean (2 * t) + oddMean (2 * t) + 1) / 2 := by
  unfold evenMean oddMean
  have hterm : (fun k : ℤ ↦ (k : ℝ) * evenDiffDensity (4 * t + 1) k) =
      fun k : ℤ ↦ ((k : ℝ) * evenDiffDensity (2 * t) k +
        (k : ℝ) * oddDiffDensity (2 * t) (k - 1)) / 2 := by
    ext k; rw [evenDiffDensity_four_mul_one]; ring
  rw [hterm, tsum_div_const,
    (summable_int_mul_evenDiffDensity (2 * t)).tsum_add
      (summable_int_shift_sub (summable_oddDiffDensity _) (summable_int_mul_oddDiffDensity _)),
    tsum_int_shift_sub (summable_oddDiffDensity _) (summable_int_mul_oddDiffDensity _),
    tsum_oddDiffDensity]
  ring

private lemma oddMean_four_mul_one (t : ℕ) :
    oddMean (4 * t + 1) = (evenMean (2 * t + 1) + oddMean (2 * t + 1) - 1) / 2 := by
  unfold evenMean oddMean
  have hterm : (fun k : ℤ ↦ (k : ℝ) * oddDiffDensity (4 * t + 1) k) =
      fun k : ℤ ↦ ((k : ℝ) * evenDiffDensity (2 * t + 1) k +
        (k : ℝ) * oddDiffDensity (2 * t + 1) (k + 1)) / 2 := by
    ext k; rw [oddDiffDensity_four_mul_one]; ring
  rw [hterm, tsum_div_const,
    (summable_int_mul_evenDiffDensity (2 * t + 1)).tsum_add
      (summable_int_shift_add (summable_oddDiffDensity _) (summable_int_mul_oddDiffDensity _)),
    tsum_int_shift_add (summable_oddDiffDensity _) (summable_int_mul_oddDiffDensity _),
    tsum_oddDiffDensity]
  ring

private lemma evenMean_four_mul_two (t : ℕ) :
    evenMean (4 * t + 2) = (evenMean (2 * t + 1) + oddMean (2 * t + 1)) / 2 := by
  unfold evenMean oddMean
  have hterm : (fun k : ℤ ↦ (k : ℝ) * evenDiffDensity (4 * t + 2) k) =
      fun k : ℤ ↦ ((k : ℝ) * evenDiffDensity (2 * t + 1) k +
        (k : ℝ) * oddDiffDensity (2 * t + 1) k) / 2 := by
    ext k; rw [evenDiffDensity_four_mul_two]; ring
  rw [hterm, tsum_div_const,
    (summable_int_mul_evenDiffDensity (2 * t + 1)).tsum_add
      (summable_int_mul_oddDiffDensity (2 * t + 1))]

private lemma oddMean_four_mul_two (t : ℕ) :
    oddMean (4 * t + 2) = (evenMean (2 * t + 1) + oddMean (2 * t + 1)) / 2 := by
  unfold evenMean oddMean
  have hterm : (fun k : ℤ ↦ (k : ℝ) * oddDiffDensity (4 * t + 2) k) =
      fun k : ℤ ↦ ((k : ℝ) * evenDiffDensity (2 * t + 1) (k - 1) +
        (k : ℝ) * oddDiffDensity (2 * t + 1) (k + 1)) / 2 := by
    ext k; rw [oddDiffDensity_four_mul_two]; ring
  have hs1 := summable_int_shift_sub (summable_evenDiffDensity (2 * t + 1))
    (summable_int_mul_evenDiffDensity (2 * t + 1))
  have hs2 := summable_int_shift_add (summable_oddDiffDensity (2 * t + 1))
    (summable_int_mul_oddDiffDensity (2 * t + 1))
  rw [hterm, tsum_div_const, hs1.tsum_add hs2,
    tsum_int_shift_sub (summable_evenDiffDensity _) (summable_int_mul_evenDiffDensity _),
    tsum_int_shift_add (summable_oddDiffDensity _) (summable_int_mul_oddDiffDensity _),
    tsum_evenDiffDensity, tsum_oddDiffDensity]
  ring

private lemma evenMean_four_mul_three (t : ℕ) :
    evenMean (4 * t + 3) = (evenMean (2 * t + 1) + oddMean (2 * t + 1) + 1) / 2 := by
  unfold evenMean oddMean
  have hterm : (fun k : ℤ ↦ (k : ℝ) * evenDiffDensity (4 * t + 3) k) =
      fun k : ℤ ↦ ((k : ℝ) * evenDiffDensity (2 * t + 1) (k - 1) +
        (k : ℝ) * oddDiffDensity (2 * t + 1) k) / 2 := by
    ext k; rw [evenDiffDensity_four_mul_three]; ring
  have hs1 := summable_int_shift_sub (summable_evenDiffDensity (2 * t + 1))
    (summable_int_mul_evenDiffDensity (2 * t + 1))
  rw [hterm, tsum_div_const, hs1.tsum_add (summable_int_mul_oddDiffDensity (2 * t + 1)),
    tsum_int_shift_sub (summable_evenDiffDensity _) (summable_int_mul_evenDiffDensity _),
    tsum_evenDiffDensity]
  ring

private lemma oddMean_four_mul_three (t : ℕ) :
    oddMean (4 * t + 3) = (evenMean (2 * t + 2) + oddMean (2 * t + 2) - 1) / 2 := by
  unfold evenMean oddMean
  have hterm : (fun k : ℤ ↦ (k : ℝ) * oddDiffDensity (4 * t + 3) k) =
      fun k : ℤ ↦ ((k : ℝ) * evenDiffDensity (2 * t + 2) k +
        (k : ℝ) * oddDiffDensity (2 * t + 2) (k + 1)) / 2 := by
    ext k; rw [oddDiffDensity_four_mul_three]; ring
  rw [hterm, tsum_div_const,
    (summable_int_mul_evenDiffDensity (2 * t + 2)).tsum_add
      (summable_int_shift_add (summable_oddDiffDensity _) (summable_int_mul_oddDiffDensity _)),
    tsum_int_shift_add (summable_oddDiffDensity _) (summable_int_mul_oddDiffDensity _),
    tsum_oddDiffDensity]
  ring

private lemma evenMean_zero : evenMean 0 = 0 := by
  unfold evenMean
  have hfin : ∀ k : ℤ, k ∉ ({0} : Finset ℤ) → (k : ℝ) * evenDiffDensity 0 k = 0 := by
    intro k hk; simp only [Finset.mem_singleton] at hk; simp [evenDiffDensity_zero, hk]
  rw [tsum_eq_sum hfin, Finset.sum_singleton, evenDiffDensity_zero]; simp

private lemma oddMean_zero : oddMean 0 = 0 := by
  unfold oddMean
  have hfin : ∀ k : ℤ, k ∉ ({0} : Finset ℤ) → (k : ℝ) * oddDiffDensity 0 k = 0 := by
    intro k hk; simp only [Finset.mem_singleton] at hk; simp [oddDiffDensity_zero, hk]
  rw [tsum_eq_sum hfin, Finset.sum_singleton, oddDiffDensity_zero]; simp

private lemma evenMean_one : evenMean 1 = 1 / 2 := by
  unfold evenMean
  have hfin : ∀ k : ℤ, k ∉ ({0, 1} : Finset ℤ) → (k : ℝ) * evenDiffDensity 1 k = 0 := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [evenDiffDensity_one_of_ne hk.1 hk.2]
  rw [tsum_eq_sum hfin, Finset.sum_pair (by decide),
    evenDiffDensity_one_zero, evenDiffDensity_one_one]
  norm_num

private lemma oddMean_one : oddMean 1 = -1 / 2 := by
  have h := oddMean_four_mul_one 0
  simp only [mul_zero, zero_add] at h
  rw [evenMean_one] at h
  linarith

/-- Exact values $m_{2t}^\alpha = m_{2t}^\beta = 0$, $m_{2t+1}^\alpha = 1/2$, and
$m_{2t+1}^\beta = -1/2$ for all $t \in \mathbb{N}$ (`Block_occurences.tex`, line 957). -/
theorem evenMean_and_oddMean_eq (t : ℕ) :
    evenMean (2 * t) = 0 ∧ oddMean (2 * t) = 0 ∧
      evenMean (2 * t + 1) = 1 / 2 ∧ oddMean (2 * t + 1) = -1 / 2 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [evenMean_zero, oddMean_zero, evenMean_one, oddMean_one]
    rcases eq_or_ne t 1 with rfl | ht1
    · have ha2 : evenMean 2 = 0 := by
        have h := evenMean_four_mul_two 0
        simp only [mul_zero, zero_add, evenMean_one, oddMean_one] at h
        linarith
      have hb2 : oddMean 2 = 0 := by
        have h := oddMean_four_mul_two 0
        simp only [mul_zero, zero_add, evenMean_one, oddMean_one] at h
        linarith
      have ha3 : evenMean 3 = 1 / 2 := by
        have h := evenMean_four_mul_three 0
        simp only [mul_zero, zero_add, evenMean_one, oddMean_one] at h
        linarith
      have hb3 : oddMean 3 = -1 / 2 := by
        have h := oddMean_four_mul_three 0
        simp only [mul_zero, zero_add, ha2, hb2] at h
        linarith
      simp [ha2, hb2, ha3, hb3]
    rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · have hs : s < s + s := by omega
      obtain ⟨ha2s, hb2s, ha2s1, hb2s1⟩ := ih s hs
      have h2s : 2 * (s + s) = 4 * s := by omega
      rw [h2s, evenMean_four_mul_zero, oddMean_four_mul_zero, evenMean_four_mul_one, ha2s,
        hb2s]
      refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
      have h1 := oddMean_four_mul_one s
      rw [ha2s1, hb2s1] at h1
      linarith
    · have hs : s < 2 * s + 1 := by omega
      have hs1 : s + 1 < 2 * s + 1 := by omega
      obtain ⟨_, _, ha2s1, hb2s1⟩ := ih s hs
      obtain ⟨ha2s2, hb2s2, _, _⟩ := ih (s + 1) hs1
      have h2s : 2 * (2 * s + 1) = 4 * s + 2 := by omega
      have h2s2 : 2 * (s + 1) = 2 * s + 2 := by omega
      rw [h2s2] at ha2s2 hb2s2
      rw [h2s, evenMean_four_mul_two, oddMean_four_mul_two, evenMean_four_mul_three,
        oddMean_four_mul_three, ha2s1, hb2s1, ha2s2, hb2s2]
      norm_num

/-- Constant mean vector $M_t = (0, 0, 1/2, -1/2, 0, 0)^T$. -/
theorem meanVec_eq (t : ℕ) :
    meanVec t = ![0, 0, 1 / 2, -1 / 2, 0, 0] := by
  obtain ⟨ha0, hb0, ha1, hb1⟩ := evenMean_and_oddMean_eq t
  obtain ⟨ha2, hb2, _, _⟩ := evenMean_and_oddMean_eq (t + 1)
  have h2 : 2 * (t + 1) = 2 * t + 2 := by omega
  rw [h2] at ha2 hb2
  ext i
  fin_cases i <;> simp [meanVec, ha0, hb0, ha1, hb1, ha2, hb2]

/-! ### Variance recurrences and Proposition `\ref{prop_moments_rec}` (variances) -/

lemma evenVar_four_mul_zero (t : ℕ) :
    evenVar (4 * t) = (evenVar (2 * t) + oddVar (2 * t)) / 2 := by
  have hm4 : evenMean (4 * t) = 0 := by
    have h := (evenMean_and_oddMean_eq (2 * t)).1; rwa [show 2 * (2 * t) = 4 * t by omega] at h
  obtain ⟨hm2a, hm2b, _, _⟩ := evenMean_and_oddMean_eq t
  rw [evenVar_eq_tsum_sq_sub, evenVar_eq_tsum_sq_sub, oddVar_eq_tsum_sq_sub, hm4, hm2a, hm2b]
  have hterm : (fun k : ℤ ↦ (k : ℝ) ^ 2 * evenDiffDensity (4 * t) k) =
      fun k : ℤ ↦ ((k : ℝ) ^ 2 * evenDiffDensity (2 * t) k +
        (k : ℝ) ^ 2 * oddDiffDensity (2 * t) k) / 2 := by
    ext k; rw [evenDiffDensity_four_mul_zero]; ring
  rw [hterm, tsum_div_const,
    (summable_sq_mul_evenDiffDensity (2 * t)).tsum_add (summable_sq_mul_oddDiffDensity (2 * t))]
  ring

lemma oddVar_four_mul_zero (t : ℕ) :
    oddVar (4 * t) = (evenVar (2 * t) + oddVar (2 * t)) / 2 := by
  have hm4 : oddMean (4 * t) = 0 := by
    have h := (evenMean_and_oddMean_eq (2 * t)).2.1; rwa [show 2 * (2 * t) = 4 * t by omega] at h
  obtain ⟨hm2a, hm2b, _, _⟩ := evenMean_and_oddMean_eq t
  rw [oddVar_eq_tsum_sq_sub, evenVar_eq_tsum_sq_sub, oddVar_eq_tsum_sq_sub, hm4, hm2a, hm2b]
  have hterm : (fun k : ℤ ↦ (k : ℝ) ^ 2 * oddDiffDensity (4 * t) k) =
      fun k : ℤ ↦ ((k : ℝ) ^ 2 * evenDiffDensity (2 * t) k +
        (k : ℝ) ^ 2 * oddDiffDensity (2 * t) k) / 2 := by
    ext k; rw [oddDiffDensity_four_mul_zero]; ring
  rw [hterm, tsum_div_const,
    (summable_sq_mul_evenDiffDensity (2 * t)).tsum_add (summable_sq_mul_oddDiffDensity (2 * t))]
  ring

lemma evenVar_four_mul_one (t : ℕ) :
    evenVar (4 * t + 1) = (evenVar (2 * t) + oddVar (2 * t)) / 2 + 1 / 4 := by
  have hm4 : evenMean (4 * t + 1) = 1 / 2 := by
    have h := (evenMean_and_oddMean_eq (2 * t)).2.2.1
    rwa [show 2 * (2 * t) + 1 = 4 * t + 1 by omega] at h
  obtain ⟨hm2a, hm2b, _, _⟩ := evenMean_and_oddMean_eq t
  rw [evenVar_eq_tsum_sq_sub, evenVar_eq_tsum_sq_sub, oddVar_eq_tsum_sq_sub, hm4, hm2a]
  have hterm : (fun k : ℤ ↦ (k : ℝ) ^ 2 * evenDiffDensity (4 * t + 1) k) =
      fun k : ℤ ↦ ((k : ℝ) ^ 2 * evenDiffDensity (2 * t) k +
        (k : ℝ) ^ 2 * oddDiffDensity (2 * t) (k - 1)) / 2 := by
    ext k; rw [evenDiffDensity_four_mul_one]; ring
  rw [hterm, tsum_div_const,
    (summable_sq_mul_evenDiffDensity (2 * t)).tsum_add
      (summable_sq_shift_sub (summable_oddDiffDensity _) (summable_int_mul_oddDiffDensity _)
        (summable_sq_mul_oddDiffDensity _)),
    tsum_sq_shift_sub (summable_oddDiffDensity _) (summable_int_mul_oddDiffDensity _)
      (summable_sq_mul_oddDiffDensity _),
    tsum_oddDiffDensity]
  change ((∑' k : ℤ, (k : ℝ) ^ 2 * evenDiffDensity (2 * t) k) +
      ((∑' k : ℤ, (k : ℝ) ^ 2 * oddDiffDensity (2 * t) k) + 2 * oddMean (2 * t) + 1)) / 2 -
      (1 / 2) ^ 2 =
    ((∑' k : ℤ, (k : ℝ) ^ 2 * evenDiffDensity (2 * t) k) - 0 ^ 2 +
      ((∑' k : ℤ, (k : ℝ) ^ 2 * oddDiffDensity (2 * t) k) - (oddMean (2 * t)) ^ 2)) / 2 + 1 / 4
  rw [hm2b]; ring

lemma oddVar_four_mul_one (t : ℕ) :
    oddVar (4 * t + 1) = (evenVar (2 * t + 1) + oddVar (2 * t + 1)) / 2 + 1 := by
  have hm4 : oddMean (4 * t + 1) = -1 / 2 := by
    have h := (evenMean_and_oddMean_eq (2 * t)).2.2.2
    rwa [show 2 * (2 * t) + 1 = 4 * t + 1 by omega] at h
  obtain ⟨_, _, hm2a, hm2b⟩ := evenMean_and_oddMean_eq t
  rw [oddVar_eq_tsum_sq_sub, evenVar_eq_tsum_sq_sub, oddVar_eq_tsum_sq_sub, hm4, hm2a]
  have hterm : (fun k : ℤ ↦ (k : ℝ) ^ 2 * oddDiffDensity (4 * t + 1) k) =
      fun k : ℤ ↦ ((k : ℝ) ^ 2 * evenDiffDensity (2 * t + 1) k +
        (k : ℝ) ^ 2 * oddDiffDensity (2 * t + 1) (k + 1)) / 2 := by
    ext k; rw [oddDiffDensity_four_mul_one]; ring
  rw [hterm, tsum_div_const,
    (summable_sq_mul_evenDiffDensity (2 * t + 1)).tsum_add
      (summable_sq_shift_add (summable_oddDiffDensity _) (summable_int_mul_oddDiffDensity _)
        (summable_sq_mul_oddDiffDensity _)),
    tsum_sq_shift_add (summable_oddDiffDensity _) (summable_int_mul_oddDiffDensity _)
      (summable_sq_mul_oddDiffDensity _),
    tsum_oddDiffDensity]
  change ((∑' k : ℤ, (k : ℝ) ^ 2 * evenDiffDensity (2 * t + 1) k) +
      ((∑' k : ℤ, (k : ℝ) ^ 2 * oddDiffDensity (2 * t + 1) k) - 2 * oddMean (2 * t + 1) + 1)) / 2 -
      (-1 / 2) ^ 2 =
    ((∑' k : ℤ, (k : ℝ) ^ 2 * evenDiffDensity (2 * t + 1) k) - (1 / 2) ^ 2 +
      ((∑' k : ℤ, (k : ℝ) ^ 2 * oddDiffDensity (2 * t + 1) k) - (oddMean (2 * t + 1)) ^ 2)) / 2 + 1
  rw [hm2b]; ring

lemma evenVar_four_mul_two (t : ℕ) :
    evenVar (4 * t + 2) = (evenVar (2 * t + 1) + oddVar (2 * t + 1)) / 2 + 1 / 4 := by
  have hm4 : evenMean (4 * t + 2) = 0 := by
    have h := (evenMean_and_oddMean_eq (2 * t + 1)).1
    rwa [show 2 * (2 * t + 1) = 4 * t + 2 by omega] at h
  obtain ⟨_, _, hm2a, hm2b⟩ := evenMean_and_oddMean_eq t
  rw [evenVar_eq_tsum_sq_sub, evenVar_eq_tsum_sq_sub, oddVar_eq_tsum_sq_sub, hm4, hm2a, hm2b]
  have hterm : (fun k : ℤ ↦ (k : ℝ) ^ 2 * evenDiffDensity (4 * t + 2) k) =
      fun k : ℤ ↦ ((k : ℝ) ^ 2 * evenDiffDensity (2 * t + 1) k +
        (k : ℝ) ^ 2 * oddDiffDensity (2 * t + 1) k) / 2 := by
    ext k; rw [evenDiffDensity_four_mul_two]; ring
  rw [hterm, tsum_div_const,
    (summable_sq_mul_evenDiffDensity (2 * t + 1)).tsum_add
      (summable_sq_mul_oddDiffDensity (2 * t + 1))]
  ring

lemma oddVar_four_mul_two (t : ℕ) :
    oddVar (4 * t + 2) = (evenVar (2 * t + 1) + oddVar (2 * t + 1)) / 2 + 9 / 4 := by
  have hm4 : oddMean (4 * t + 2) = 0 := by
    have h := (evenMean_and_oddMean_eq (2 * t + 1)).2.1
    rwa [show 2 * (2 * t + 1) = 4 * t + 2 by omega] at h
  obtain ⟨_, _, hm2a, hm2b⟩ := evenMean_and_oddMean_eq t
  rw [oddVar_eq_tsum_sq_sub, evenVar_eq_tsum_sq_sub, oddVar_eq_tsum_sq_sub, hm4]
  have hterm : (fun k : ℤ ↦ (k : ℝ) ^ 2 * oddDiffDensity (4 * t + 2) k) =
      fun k : ℤ ↦ ((k : ℝ) ^ 2 * evenDiffDensity (2 * t + 1) (k - 1) +
        (k : ℝ) ^ 2 * oddDiffDensity (2 * t + 1) (k + 1)) / 2 := by
    ext k; rw [oddDiffDensity_four_mul_two]; ring
  have hs1 := summable_sq_shift_sub (summable_evenDiffDensity (2 * t + 1))
    (summable_int_mul_evenDiffDensity (2 * t + 1)) (summable_sq_mul_evenDiffDensity (2 * t + 1))
  have hs2 := summable_sq_shift_add (summable_oddDiffDensity (2 * t + 1))
    (summable_int_mul_oddDiffDensity (2 * t + 1)) (summable_sq_mul_oddDiffDensity (2 * t + 1))
  rw [hterm, tsum_div_const, hs1.tsum_add hs2,
    tsum_sq_shift_sub (summable_evenDiffDensity _) (summable_int_mul_evenDiffDensity _)
      (summable_sq_mul_evenDiffDensity _),
    tsum_sq_shift_add (summable_oddDiffDensity _) (summable_int_mul_oddDiffDensity _)
      (summable_sq_mul_oddDiffDensity _),
    tsum_evenDiffDensity, tsum_oddDiffDensity]
  change (((∑' k : ℤ, (k : ℝ) ^ 2 * evenDiffDensity (2 * t + 1) k) +
      2 * evenMean (2 * t + 1) + 1) +
      ((∑' k : ℤ, (k : ℝ) ^ 2 * oddDiffDensity (2 * t + 1) k) -
      2 * oddMean (2 * t + 1) + 1)) / 2 - 0 ^ 2 =
    ((∑' k : ℤ, (k : ℝ) ^ 2 * evenDiffDensity (2 * t + 1) k) - (evenMean (2 * t + 1)) ^ 2 +
      ((∑' k : ℤ, (k : ℝ) ^ 2 * oddDiffDensity (2 * t + 1) k) - (oddMean (2 * t + 1)) ^ 2)) / 2 +
      9 / 4
  rw [hm2a, hm2b]; ring

lemma evenVar_four_mul_three (t : ℕ) :
    evenVar (4 * t + 3) = (evenVar (2 * t + 1) + oddVar (2 * t + 1)) / 2 + 1 := by
  have hm4 : evenMean (4 * t + 3) = 1 / 2 := by
    have h := (evenMean_and_oddMean_eq (2 * t + 1)).2.2.1
    rwa [show 2 * (2 * t + 1) + 1 = 4 * t + 3 by omega] at h
  obtain ⟨_, _, hm2a, hm2b⟩ := evenMean_and_oddMean_eq t
  rw [evenVar_eq_tsum_sq_sub, evenVar_eq_tsum_sq_sub, oddVar_eq_tsum_sq_sub, hm4, hm2b]
  have hterm : (fun k : ℤ ↦ (k : ℝ) ^ 2 * evenDiffDensity (4 * t + 3) k) =
      fun k : ℤ ↦ ((k : ℝ) ^ 2 * evenDiffDensity (2 * t + 1) (k - 1) +
        (k : ℝ) ^ 2 * oddDiffDensity (2 * t + 1) k) / 2 := by
    ext k; rw [evenDiffDensity_four_mul_three]; ring
  have hs1 := summable_sq_shift_sub (summable_evenDiffDensity (2 * t + 1))
    (summable_int_mul_evenDiffDensity (2 * t + 1)) (summable_sq_mul_evenDiffDensity (2 * t + 1))
  rw [hterm, tsum_div_const, hs1.tsum_add (summable_sq_mul_oddDiffDensity (2 * t + 1)),
    tsum_sq_shift_sub (summable_evenDiffDensity _) (summable_int_mul_evenDiffDensity _)
      (summable_sq_mul_evenDiffDensity _),
    tsum_evenDiffDensity]
  change (((∑' k : ℤ, (k : ℝ) ^ 2 * evenDiffDensity (2 * t + 1) k) +
      2 * evenMean (2 * t + 1) + 1) +
      (∑' k : ℤ, (k : ℝ) ^ 2 * oddDiffDensity (2 * t + 1) k)) / 2 - (1 / 2) ^ 2 =
    ((∑' k : ℤ, (k : ℝ) ^ 2 * evenDiffDensity (2 * t + 1) k) - (evenMean (2 * t + 1)) ^ 2 +
      ((∑' k : ℤ, (k : ℝ) ^ 2 * oddDiffDensity (2 * t + 1) k) - (-1 / 2) ^ 2)) / 2 + 1
  rw [hm2a]; ring

lemma oddVar_four_mul_three (t : ℕ) :
    oddVar (4 * t + 3) = (evenVar (2 * t + 2) + oddVar (2 * t + 2)) / 2 + 1 / 4 := by
  have hm4 : oddMean (4 * t + 3) = -1 / 2 := by
    have h := (evenMean_and_oddMean_eq (2 * t + 1)).2.2.2
    rwa [show 2 * (2 * t + 1) + 1 = 4 * t + 3 by omega] at h
  obtain ⟨hm2a, hm2b, _, _⟩ := evenMean_and_oddMean_eq (t + 1)
  have h2t2 : 2 * (t + 1) = 2 * t + 2 := by omega
  rw [h2t2] at hm2a hm2b
  rw [oddVar_eq_tsum_sq_sub, evenVar_eq_tsum_sq_sub, oddVar_eq_tsum_sq_sub, hm4, hm2a]
  have hterm : (fun k : ℤ ↦ (k : ℝ) ^ 2 * oddDiffDensity (4 * t + 3) k) =
      fun k : ℤ ↦ ((k : ℝ) ^ 2 * evenDiffDensity (2 * t + 2) k +
        (k : ℝ) ^ 2 * oddDiffDensity (2 * t + 2) (k + 1)) / 2 := by
    ext k; rw [oddDiffDensity_four_mul_three]; ring
  rw [hterm, tsum_div_const,
    (summable_sq_mul_evenDiffDensity (2 * t + 2)).tsum_add
      (summable_sq_shift_add (summable_oddDiffDensity _) (summable_int_mul_oddDiffDensity _)
        (summable_sq_mul_oddDiffDensity _)),
    tsum_sq_shift_add (summable_oddDiffDensity _) (summable_int_mul_oddDiffDensity _)
      (summable_sq_mul_oddDiffDensity _),
    tsum_oddDiffDensity]
  change ((∑' k : ℤ, (k : ℝ) ^ 2 * evenDiffDensity (2 * t + 2) k) +
      ((∑' k : ℤ, (k : ℝ) ^ 2 * oddDiffDensity (2 * t + 2) k) - 2 * oddMean (2 * t + 2) + 1)) / 2 -
      (-1 / 2) ^ 2 =
    ((∑' k : ℤ, (k : ℝ) ^ 2 * evenDiffDensity (2 * t + 2) k) - 0 ^ 2 +
      ((∑' k : ℤ, (k : ℝ) ^ 2 * oddDiffDensity (2 * t + 2) k) - (oddMean (2 * t + 2)) ^ 2)) / 2 +
      1 / 4
  rw [hm2b]; ring

private lemma evenVar_zero : evenVar 0 = 0 := by
  rw [evenVar_eq_tsum_sq_sub, evenMean_zero]
  have hfin : ∀ k : ℤ, k ∉ ({0} : Finset ℤ) → (k : ℝ) ^ 2 * evenDiffDensity 0 k = 0 := by
    intro k hk; simp only [Finset.mem_singleton] at hk; simp [evenDiffDensity_zero, hk]
  rw [tsum_eq_sum hfin, Finset.sum_singleton, evenDiffDensity_zero]; simp

private lemma oddVar_zero : oddVar 0 = 0 := by
  rw [oddVar_eq_tsum_sq_sub, oddMean_zero]
  have hfin : ∀ k : ℤ, k ∉ ({0} : Finset ℤ) → (k : ℝ) ^ 2 * oddDiffDensity 0 k = 0 := by
    intro k hk; simp only [Finset.mem_singleton] at hk; simp [oddDiffDensity_zero, hk]
  rw [tsum_eq_sum hfin, Finset.sum_singleton, oddDiffDensity_zero]; simp

private lemma evenVar_one : evenVar 1 = 1 / 4 := by
  rw [evenVar_eq_tsum_sq_sub, evenMean_one]
  have hfin : ∀ k : ℤ, k ∉ ({0, 1} : Finset ℤ) → (k : ℝ) ^ 2 * evenDiffDensity 1 k = 0 := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [evenDiffDensity_one_of_ne hk.1 hk.2]
  rw [tsum_eq_sum hfin, Finset.sum_pair (by decide),
    evenDiffDensity_one_zero, evenDiffDensity_one_one]
  norm_num

private lemma oddVar_one : oddVar 1 = 9 / 4 := by
  have h := oddVar_four_mul_one 0
  simp only [mul_zero, zero_add] at h
  rw [evenVar_one] at h
  linarith

private lemma evenVar_two : evenVar 2 = 6 / 4 := by
  have h := evenVar_four_mul_two 0
  simp only [mul_zero, zero_add] at h
  rw [evenVar_one, oddVar_one] at h
  linarith

private lemma oddVar_two : oddVar 2 = 14 / 4 := by
  have h := oddVar_four_mul_two 0
  simp only [mul_zero, zero_add] at h
  rw [evenVar_one, oddVar_one] at h
  linarith

/-- Variance recurrence $V_{2t} = D_0(0) V_t + \frac{1}{4}(0, 0, 1, 4, 1, 9)^T$. -/
theorem varVec_two_mul (t : ℕ) :
    varVec (2 * t) = Matrix.mulVec varMat0 (varVec t) +
      (1 / 4 : ℝ) • ![0, 0, 1, 4, 1, 9] := by
  have h0 : 2 * (2 * t) = 4 * t := by omega
  have h1 : 2 * (2 * t) + 1 = 4 * t + 1 := by omega
  have h2 : 2 * (2 * t) + 2 = 4 * t + 2 := by omega
  ext i
  fin_cases i
  · simp [varVec, h0, evenVar_four_mul_zero, varMat0]; ring
  · simp [varVec, h0, oddVar_four_mul_zero, varMat0]; ring
  · simp [varVec, h1, evenVar_four_mul_one, varMat0]; ring
  · simp [varVec, h1, oddVar_four_mul_one, varMat0]; ring
  · simp [varVec, h2, evenVar_four_mul_two, varMat0]; ring
  · simp [varVec, h2, oddVar_four_mul_two, varMat0]; ring

/-- Variance recurrence $V_{2t+1} = D_1(0) V_t + \frac{1}{4}(1, 9, 4, 1, 0, 0)^T$. -/
theorem varVec_two_mul_add_one (t : ℕ) :
    varVec (2 * t + 1) = Matrix.mulVec varMat1 (varVec t) +
      (1 / 4 : ℝ) • ![1, 9, 4, 1, 0, 0] := by
  have h0 : 2 * (2 * t + 1) = 4 * t + 2 := by omega
  have h1 : 2 * (2 * t + 1) + 1 = 4 * t + 3 := by omega
  have h2 : 2 * (2 * t + 1) + 2 = 4 * (t + 1) := by omega
  have h3 : 2 * (t + 1) = 2 * t + 2 := by omega
  ext i
  fin_cases i
  · simp [varVec, h0, evenVar_four_mul_two, varMat1]; ring
  · simp [varVec, h0, oddVar_four_mul_two, varMat1]; ring
  · simp [varVec, h1, evenVar_four_mul_three, varMat1]; ring
  · simp [varVec, h1, oddVar_four_mul_three, varMat1]; ring
  · simp [varVec, h2, evenVar_four_mul_zero, h3, varMat1]; ring
  · simp [varVec, h2, oddVar_four_mul_zero, h3, varMat1]; ring

/-- Initial variance vector $V_0 = \frac{1}{4}(0, 0, 1, 9, 6, 14)^T$. -/
theorem varVec_zero :
    varVec 0 = (1 / 4 : ℝ) • ![0, 0, 1, 9, 6, 14] := by
  ext i
  fin_cases i <;> simp [varVec, evenVar_zero, oddVar_zero, evenVar_one, oddVar_one,
    evenVar_two, oddVar_two] <;> norm_num

/-! ### Sequence $(v_t)_{t \in \mathbb{N}}$ and Proposition `\ref{prop_variance_v}` -/

/-- The 2-regular variance sequence $(v_t)_{t \in \mathbb{N}}$ defined by $v_0 = 0$, $v_1 = 3/2$,
$v_{4t} = v_{2t}$, $v_{4t+2} = v_{2t+1} + 1$, and $v_{2t+1} = (v_t + v_{t+1})/2 + 3/4$
(`Block_occurences.tex`, `\eqref{eqn_variance_def}`, lines 297–302). -/
noncomputable def recVar : ℕ → ℝ
  | 0 => 0
  | 1 => 3 / 2
  | n + 2 =>
    if (n + 2) % 4 = 0 then recVar ((n + 2) / 2)
    else if (n + 2) % 4 = 2 then recVar ((n + 2) / 2) + 1
    else (recVar ((n + 2) / 2) + recVar ((n + 2) / 2 + 1)) / 2 + 3 / 4

@[simp]
lemma recVar_zero : recVar 0 = 0 := by simp [recVar]

@[simp]
lemma recVar_one : recVar 1 = 3 / 2 := by simp [recVar]

lemma recVar_four_mul (t : ℕ) : recVar (4 * t) = recVar (2 * t) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · have hge : 4 * t ≥ 2 := by omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hge
    rw [hn, recVar]
    have hm4 : (n + 2) % 4 = 0 := by omega
    have hdiv : (n + 2) / 2 = 2 * t := by omega
    simp [hm4, hdiv]

lemma recVar_four_mul_add_two (t : ℕ) : recVar (4 * t + 2) = recVar (2 * t + 1) + 1 := by
  have hge : 4 * t + 2 ≥ 2 := by omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hge
  rw [hn, recVar]
  have hm4 : (n + 2) % 4 = 2 := by omega
  have hdiv : (n + 2) / 2 = 2 * t + 1 := by omega
  simp [hm4, hdiv]

lemma recVar_two_mul_add_one (t : ℕ) :
    recVar (2 * t + 1) = (recVar t + recVar (t + 1)) / 2 + 3 / 4 := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
    norm_num
  · have hge : 2 * t + 1 ≥ 2 := by omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hge
    rw [hn, recVar]
    have hm4_0 : (n + 2) % 4 ≠ 0 := by omega
    have hm4_2 : (n + 2) % 4 ≠ 2 := by omega
    have hdiv : (n + 2) / 2 = t := by omega
    simp [hm4_0, hm4_2, hdiv]

/-- Mean of the combined distribution $c_t$ is $0$ for every $t \in \mathbb{N}$. -/
theorem diffMean_eq_zero (t : ℕ) : diffMean t = 0 := by
  unfold diffMean
  have hterm : (fun k : ℤ ↦ (k : ℝ) * diffDensity t k) =
      fun k : ℤ ↦ ((k : ℝ) * evenDiffDensity t k + (k : ℝ) * oddDiffDensity t k) / 2 := by
    ext k; rw [diffDensity_eq]; ring
  rw [hterm, tsum_div_const,
    (summable_int_mul_evenDiffDensity t).tsum_add (summable_int_mul_oddDiffDensity t)]
  change (evenMean t + oddMean t) / 2 = 0
  rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · obtain ⟨ha, hb, _, _⟩ := evenMean_and_oddMean_eq s
    rw [show s + s = 2 * s by omega, ha, hb]; norm_num
  · obtain ⟨_, _, ha, hb⟩ := evenMean_and_oddMean_eq s
    rw [ha, hb]; norm_num

private lemma diffVar_eq_avg_evenVar_oddVar (t : ℕ) :
    diffVar t = (evenVar t + oddVar t) / 2 + (if Even t then 0 else 1 / 4) := by
  have hm : diffMean t = 0 := diffMean_eq_zero t
  have h1 : Summable (fun k : ℤ ↦ (k : ℝ) * diffDensity t k) := by
    have h := ((summable_int_mul_evenDiffDensity t).add
      (summable_int_mul_oddDiffDensity t)).div_const 2
    refine h.congr fun k ↦ ?_
    rw [diffDensity_eq]; ring
  have hsq : Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * diffDensity t k) := by
    have h := ((summable_sq_mul_evenDiffDensity t).add
      (summable_sq_mul_oddDiffDensity t)).div_const 2
    refine h.congr fun k ↦ ?_
    rw [diffDensity_eq]; ring
  have hvar := tsum_sub_sq_mul_eq (summable_diffDensity t) h1 hsq (tsum_diffDensity t)
  change diffVar t = (∑' k : ℤ, (k : ℝ) ^ 2 * diffDensity t k) - (diffMean t) ^ 2 at hvar
  rw [hvar, hm, evenVar_eq_tsum_sq_sub, oddVar_eq_tsum_sq_sub]
  have hterm : (fun k : ℤ ↦ (k : ℝ) ^ 2 * diffDensity t k) =
      fun k : ℤ ↦ ((k : ℝ) ^ 2 * evenDiffDensity t k + (k : ℝ) ^ 2 * oddDiffDensity t k) / 2 := by
    ext k; rw [diffDensity_eq]; ring
  rw [hterm, tsum_div_const,
    (summable_sq_mul_evenDiffDensity t).tsum_add (summable_sq_mul_oddDiffDensity t)]
  rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · obtain ⟨ha, hb, _, _⟩ := evenMean_and_oddMean_eq s
    have hev : Even (s + s) := ⟨s, rfl⟩
    split_ifs
    rw [show s + s = 2 * s by omega, ha, hb]; ring
  · obtain ⟨_, _, ha, hb⟩ := evenMean_and_oddMean_eq s
    have hodd : ¬ Even (2 * s + 1) := by rintro ⟨k, hk⟩; omega
    split_ifs
    · contradiction
    · rw [ha, hb]; ring

/-- Variance of $c_t$ equals $v_t$ (`recVar t`) for every $t \in \mathbb{N}$. -/
theorem diffVar_eq_recVar (t : ℕ) : diffVar t = recVar t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [diffVar_eq_avg_evenVar_oddVar]
      simp [evenVar_zero, oddVar_zero, recVar_zero]
    rcases eq_or_ne t 1 with rfl | ht1
    · rw [diffVar_eq_avg_evenVar_oddVar]
      simp [evenVar_one, oddVar_one, recVar_one]
      norm_num
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · obtain ⟨s, rfl⟩ : ∃ s, t = 4 * s := ⟨t / 4, by omega⟩
      have h2s : 2 * s < 4 * s := by omega
      have hev4 : Even (4 * s) := ⟨2 * s, by ring⟩
      have hev2 : Even (2 * s) := ⟨s, by ring⟩
      rw [recVar_four_mul, ← ih (2 * s) h2s, diffVar_eq_avg_evenVar_oddVar,
        diffVar_eq_avg_evenVar_oddVar]
      split_ifs
      rw [evenVar_four_mul_zero, oddVar_four_mul_zero]; ring
    · obtain ⟨s, rfl⟩ : ∃ s, t = 4 * s + 1 := ⟨t / 4, by omega⟩
      have h2s : 2 * s < 4 * s + 1 := by omega
      have h2s1 : 2 * s + 1 < 4 * s + 1 := by omega
      have h41 : 4 * s + 1 = 2 * (2 * s) + 1 := by ring
      have hodd4 : ¬ Even (4 * s + 1) := by rintro ⟨k, hk⟩; omega
      have hev2 : Even (2 * s) := ⟨s, by ring⟩
      have hodd2 : ¬ Even (2 * s + 1) := by rintro ⟨k, hk⟩; omega
      rw [h41, recVar_two_mul_add_one (2 * s), ← h41, ← ih (2 * s) h2s, ← ih (2 * s + 1) h2s1,
        diffVar_eq_avg_evenVar_oddVar, diffVar_eq_avg_evenVar_oddVar,
        diffVar_eq_avg_evenVar_oddVar]
      split_ifs
      rw [evenVar_four_mul_one, oddVar_four_mul_one]; ring
    · obtain ⟨s, rfl⟩ : ∃ s, t = 4 * s + 2 := ⟨t / 4, by omega⟩
      have h2s1 : 2 * s + 1 < 4 * s + 2 := by omega
      have hev4 : Even (4 * s + 2) := ⟨2 * s + 1, by ring⟩
      have hodd2 : ¬ Even (2 * s + 1) := by rintro ⟨k, hk⟩; omega
      rw [recVar_four_mul_add_two, ← ih (2 * s + 1) h2s1,
        diffVar_eq_avg_evenVar_oddVar, diffVar_eq_avg_evenVar_oddVar]
      split_ifs
      rw [evenVar_four_mul_two, oddVar_four_mul_two]; ring
    · obtain ⟨s, rfl⟩ : ∃ s, t = 4 * s + 3 := ⟨t / 4, by omega⟩
      have h2s1 : 2 * s + 1 < 4 * s + 3 := by omega
      have h2s2 : 2 * s + 2 < 4 * s + 3 := by omega
      have h43 : 4 * s + 3 = 2 * (2 * s + 1) + 1 := by ring
      have hodd4 : ¬ Even (4 * s + 3) := by rintro ⟨k, hk⟩; omega
      have hodd2 : ¬ Even (2 * s + 1) := by rintro ⟨k, hk⟩; omega
      have hev2 : Even (2 * s + 2) := ⟨s + 1, by ring⟩
      rw [h43, recVar_two_mul_add_one (2 * s + 1), ← h43,
        ← ih (2 * s + 1) h2s1, ← ih (2 * s + 2) h2s2,
        diffVar_eq_avg_evenVar_oddVar, diffVar_eq_avg_evenVar_oddVar,
        diffVar_eq_avg_evenVar_oddVar]
      split_ifs
      rw [evenVar_four_mul_three, oddVar_four_mul_three]; ring

/-! ### Bounded difference $|v_t^\alpha - v_t^\beta| \le 48$ -/

private lemma abs_evenVar_two_mul_succ_sub_le (s : ℕ) :
    |evenVar (2 * s + 1) - evenVar (2 * s)| ≤ 3 / 4 := by
  rcases Nat.even_or_odd s with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h4 : 2 * (r + r) = 4 * r := by ring
    rw [h4, evenVar_four_mul_one, evenVar_four_mul_zero]
    ring_nf; norm_num
  · have h42 : 2 * (2 * r + 1) = 4 * r + 2 := by ring
    rw [h42, evenVar_four_mul_three, evenVar_four_mul_two]
    ring_nf; norm_num

private lemma abs_oddVar_two_mul_add_one_succ_sub_le (s : ℕ) :
    |oddVar (2 * s + 2) - oddVar (2 * s + 1)| ≤ 5 / 4 := by
  rcases Nat.even_or_odd s with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h41 : 2 * (r + r) + 1 = 4 * r + 1 := by ring
    have h42 : 2 * (r + r) + 2 = 4 * r + 2 := by ring
    rw [h41, h42, oddVar_four_mul_two, oddVar_four_mul_one]
    ring_nf; norm_num
  · have h43 : 2 * (2 * r + 1) + 1 = 4 * r + 3 := by ring
    have h44 : 2 * (2 * r + 1) + 2 = 4 * (r + 1) := by ring
    have h2 : 2 * (r + 1) = 2 * r + 2 := by ring
    rw [h43, h44, oddVar_four_mul_zero, oddVar_four_mul_three, h2]
    ring_nf; norm_num

private lemma abs_evenVar_succ_sub_le_and_oddVar :
    ∀ t : ℕ, |evenVar (t + 1) - evenVar t| ≤ 6 ∧ |oddVar (t + 1) - oddVar t| ≤ 6 := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [evenVar_one, evenVar_zero, oddVar_one, oddVar_zero]
      norm_num
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · obtain ⟨s, rfl⟩ : ∃ s, t = 4 * s := ⟨t / 4, by omega⟩
      obtain ⟨_, ihb⟩ := ih (2 * s) (by omega)
      have ha_small := abs_evenVar_two_mul_succ_sub_le s
      have ha : evenVar (4 * s + 1) - evenVar (4 * s) = 1 / 4 := by
        rw [evenVar_four_mul_one, evenVar_four_mul_zero]; ring
      have hb : oddVar (4 * s + 1) - oddVar (4 * s) =
          ((evenVar (2 * s + 1) - evenVar (2 * s)) +
            (oddVar (2 * s + 1) - oddVar (2 * s))) / 2 + 1 := by
        rw [oddVar_four_mul_one, oddVar_four_mul_zero]; ring
      refine ⟨by rw [ha]; norm_num, ?_⟩
      rw [hb]
      have htri1 := abs_add_le
        (((evenVar (2 * s + 1) - evenVar (2 * s)) +
          (oddVar (2 * s + 1) - oddVar (2 * s))) / 2) 1
      have htri2 := abs_add_le (evenVar (2 * s + 1) - evenVar (2 * s))
        (oddVar (2 * s + 1) - oddVar (2 * s))
      simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 1)] at htri1
      linarith
    · obtain ⟨s, rfl⟩ : ∃ s, t = 4 * s + 1 := ⟨t / 4, by omega⟩
      obtain ⟨_, ihb⟩ := ih (2 * s) (by omega)
      have ha_small := abs_evenVar_two_mul_succ_sub_le s
      have ha : evenVar (4 * s + 1 + 1) - evenVar (4 * s + 1) =
          ((evenVar (2 * s + 1) - evenVar (2 * s)) +
            (oddVar (2 * s + 1) - oddVar (2 * s))) / 2 := by
        rw [show 4 * s + 1 + 1 = 4 * s + 2 by omega, evenVar_four_mul_two,
          evenVar_four_mul_one]; ring
      have hb : oddVar (4 * s + 1 + 1) - oddVar (4 * s + 1) = 5 / 4 := by
        rw [show 4 * s + 1 + 1 = 4 * s + 2 by omega, oddVar_four_mul_two,
          oddVar_four_mul_one]; ring
      refine ⟨?_, by rw [hb]; norm_num⟩
      rw [ha, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri := abs_add_le (evenVar (2 * s + 1) - evenVar (2 * s))
        (oddVar (2 * s + 1) - oddVar (2 * s))
      linarith
    · obtain ⟨s, rfl⟩ : ∃ s, t = 4 * s + 2 := ⟨t / 4, by omega⟩
      obtain ⟨iha, _⟩ := ih (2 * s + 1) (by omega)
      have hb_small := abs_oddVar_two_mul_add_one_succ_sub_le s
      have ha : evenVar (4 * s + 2 + 1) - evenVar (4 * s + 2) = 3 / 4 := by
        rw [show 4 * s + 2 + 1 = 4 * s + 3 by omega, evenVar_four_mul_three,
          evenVar_four_mul_two]; ring
      have hb : oddVar (4 * s + 2 + 1) - oddVar (4 * s + 2) =
          ((evenVar (2 * s + 2) - evenVar (2 * s + 1)) +
            (oddVar (2 * s + 2) - oddVar (2 * s + 1))) / 2 - 2 := by
        rw [show 4 * s + 2 + 1 = 4 * s + 3 by omega, oddVar_four_mul_three,
          oddVar_four_mul_two]; ring
      refine ⟨by rw [ha]; norm_num, ?_⟩
      rw [hb]
      have htri1 := abs_sub
        (((evenVar (2 * s + 2) - evenVar (2 * s + 1)) +
          (oddVar (2 * s + 2) - oddVar (2 * s + 1))) / 2) 2
      have htri2 := abs_add_le (evenVar (2 * s + 2) - evenVar (2 * s + 1))
        (oddVar (2 * s + 2) - oddVar (2 * s + 1))
      simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri1
      have h2s2 : 2 * s + 1 + 1 = 2 * s + 2 := by ring
      rw [h2s2] at iha
      linarith
    · obtain ⟨s, rfl⟩ : ∃ s, t = 4 * s + 3 := ⟨t / 4, by omega⟩
      obtain ⟨iha, _⟩ := ih (2 * s + 1) (by omega)
      have hb_small := abs_oddVar_two_mul_add_one_succ_sub_le s
      have ha : evenVar (4 * s + 3 + 1) - evenVar (4 * s + 3) =
          ((evenVar (2 * s + 2) - evenVar (2 * s + 1)) +
            (oddVar (2 * s + 2) - oddVar (2 * s + 1))) / 2 - 1 := by
        rw [show 4 * s + 3 + 1 = 4 * (s + 1) by omega, evenVar_four_mul_zero,
          evenVar_four_mul_three, show 2 * (s + 1) = 2 * s + 2 by omega]; ring
      have hb : oddVar (4 * s + 3 + 1) - oddVar (4 * s + 3) = -1 / 4 := by
        rw [show 4 * s + 3 + 1 = 4 * (s + 1) by omega, oddVar_four_mul_zero,
          oddVar_four_mul_three, show 2 * (s + 1) = 2 * s + 2 by omega]; ring
      refine ⟨?_, by rw [hb]; norm_num⟩
      rw [ha]
      have htri1 := abs_sub
        (((evenVar (2 * s + 2) - evenVar (2 * s + 1)) +
          (oddVar (2 * s + 2) - oddVar (2 * s + 1))) / 2) 1
      have htri2 := abs_add_le (evenVar (2 * s + 2) - evenVar (2 * s + 1))
        (oddVar (2 * s + 2) - oddVar (2 * s + 1))
      simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 1)] at htri1
      have h2s2 : 2 * s + 1 + 1 = 2 * s + 2 := by ring
      rw [h2s2] at iha
      linarith

/-- Uniform variance difference bound $|v_t^\alpha - v_t^\beta| \le 48$ for all $t \in
\mathbb{N}$. -/
theorem abs_evenVar_sub_oddVar_le (t : ℕ) : |evenVar t - oddVar t| ≤ 48 := by
  let s := t / 4
  have h4s : evenVar (4 * s) = oddVar (4 * s) := by
    rw [evenVar_four_mul_zero, oddVar_four_mul_zero]
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have ht : t = 4 * s := by omega
    rw [ht, h4s, sub_self, abs_zero]; norm_num
  · have ht : t = 4 * s + 1 := by omega
    obtain ⟨ha0, hb0⟩ := abs_evenVar_succ_sub_le_and_oddVar (4 * s)
    rw [ht]
    calc |evenVar (4 * s + 1) - oddVar (4 * s + 1)|
        = |(evenVar (4 * s + 1) - evenVar (4 * s)) - (oddVar (4 * s + 1) - oddVar (4 * s))| := by
            rw [h4s]; ring_nf
      _ ≤ |evenVar (4 * s + 1) - evenVar (4 * s)| + |oddVar (4 * s + 1) - oddVar (4 * s)| :=
            abs_sub _ _
      _ ≤ 48 := by linarith
  · have ht : t = 4 * s + 2 := by omega
    obtain ⟨ha0, hb0⟩ := abs_evenVar_succ_sub_le_and_oddVar (4 * s)
    obtain ⟨ha1, hb1⟩ := abs_evenVar_succ_sub_le_and_oddVar (4 * s + 1)
    rw [ht]
    calc |evenVar (4 * s + 2) - oddVar (4 * s + 2)|
        = |(evenVar (4 * s + 2) - evenVar (4 * s + 1)) +
            (evenVar (4 * s + 1) - evenVar (4 * s)) -
            ((oddVar (4 * s + 2) - oddVar (4 * s + 1)) +
              (oddVar (4 * s + 1) - oddVar (4 * s)))| := by
            rw [h4s]; ring_nf
      _ ≤ |evenVar (4 * s + 2) - evenVar (4 * s + 1)| +
            |evenVar (4 * s + 1) - evenVar (4 * s)| +
            (|oddVar (4 * s + 2) - oddVar (4 * s + 1)| +
              |oddVar (4 * s + 1) - oddVar (4 * s)|) := by
            calc _ ≤ |(evenVar (4 * s + 2) - evenVar (4 * s + 1)) +
                  (evenVar (4 * s + 1) - evenVar (4 * s))| +
                |(oddVar (4 * s + 2) - oddVar (4 * s + 1)) +
                  (oddVar (4 * s + 1) - oddVar (4 * s))| := abs_sub _ _
              _ ≤ _ := add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ ≤ 48 := by linarith
  · have ht : t = 4 * s + 3 := by omega
    obtain ⟨ha0, hb0⟩ := abs_evenVar_succ_sub_le_and_oddVar (4 * s)
    obtain ⟨ha1, hb1⟩ := abs_evenVar_succ_sub_le_and_oddVar (4 * s + 1)
    obtain ⟨ha2, hb2⟩ := abs_evenVar_succ_sub_le_and_oddVar (4 * s + 2)
    have htri_a : |(evenVar (4 * s + 3) - evenVar (4 * s + 2)) +
          (evenVar (4 * s + 2) - evenVar (4 * s + 1)) +
          (evenVar (4 * s + 1) - evenVar (4 * s))| ≤
        |evenVar (4 * s + 3) - evenVar (4 * s + 2)| +
          |evenVar (4 * s + 2) - evenVar (4 * s + 1)| +
          |evenVar (4 * s + 1) - evenVar (4 * s)| := by
      have h1 := abs_add_le
        ((evenVar (4 * s + 3) - evenVar (4 * s + 2)) +
          (evenVar (4 * s + 2) - evenVar (4 * s + 1)))
        (evenVar (4 * s + 1) - evenVar (4 * s))
      have h2 := abs_add_le
        (evenVar (4 * s + 3) - evenVar (4 * s + 2))
        (evenVar (4 * s + 2) - evenVar (4 * s + 1))
      linarith
    have htri_b : |(oddVar (4 * s + 3) - oddVar (4 * s + 2)) +
          (oddVar (4 * s + 2) - oddVar (4 * s + 1)) +
          (oddVar (4 * s + 1) - oddVar (4 * s))| ≤
        |oddVar (4 * s + 3) - oddVar (4 * s + 2)| +
          |oddVar (4 * s + 2) - oddVar (4 * s + 1)| +
          |oddVar (4 * s + 1) - oddVar (4 * s)| := by
      have h1 := abs_add_le
        ((oddVar (4 * s + 3) - oddVar (4 * s + 2)) +
          (oddVar (4 * s + 2) - oddVar (4 * s + 1)))
        (oddVar (4 * s + 1) - oddVar (4 * s))
      have h2 := abs_add_le
        (oddVar (4 * s + 3) - oddVar (4 * s + 2))
        (oddVar (4 * s + 2) - oddVar (4 * s + 1))
      linarith
    rw [ht]
    calc |evenVar (4 * s + 3) - oddVar (4 * s + 3)|
        = |(evenVar (4 * s + 3) - evenVar (4 * s + 2)) +
            (evenVar (4 * s + 2) - evenVar (4 * s + 1)) +
            (evenVar (4 * s + 1) - evenVar (4 * s)) -
            ((oddVar (4 * s + 3) - oddVar (4 * s + 2)) +
              (oddVar (4 * s + 2) - oddVar (4 * s + 1)) +
              (oddVar (4 * s + 1) - oddVar (4 * s)))| := by
            rw [h4s]; ring_nf
      _ ≤ |(evenVar (4 * s + 3) - evenVar (4 * s + 2)) +
            (evenVar (4 * s + 2) - evenVar (4 * s + 1)) +
            (evenVar (4 * s + 1) - evenVar (4 * s))| +
          |(oddVar (4 * s + 3) - oddVar (4 * s + 2)) +
            (oddVar (4 * s + 2) - oddVar (4 * s + 1)) +
            (oddVar (4 * s + 1) - oddVar (4 * s))| := abs_sub _ _
      _ ≤ 48 := by linarith

/-! ### Linear growth of $v_t$ -/

private lemma abs_recVar_succ_sub_le (t : ℕ) : |recVar (t + 1) - recVar t| ≤ 3 / 2 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [recVar_one, recVar_zero]; norm_num
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · obtain ⟨s, rfl⟩ : ∃ s, t = 4 * s := ⟨t / 4, by omega⟩
      have hs := ih (2 * s) (by omega)
      have h41 : 4 * s + 1 = 2 * (2 * s) + 1 := by ring
      have hdiff : recVar (4 * s + 1) - recVar (4 * s) =
          (recVar (2 * s + 1) - recVar (2 * s)) / 2 + 3 / 4 := by
        rw [h41, recVar_two_mul_add_one (2 * s), recVar_four_mul]; ring
      rw [hdiff]
      calc |(recVar (2 * s + 1) - recVar (2 * s)) / 2 + 3 / 4|
          ≤ |(recVar (2 * s + 1) - recVar (2 * s)) / 2| + |3 / 4| := abs_add_le _ _
        _ ≤ 3 / 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
            linarith
    · obtain ⟨s, rfl⟩ : ∃ s, t = 4 * s + 1 := ⟨t / 4, by omega⟩
      have hs := ih (2 * s) (by omega)
      have h41 : 4 * s + 1 = 2 * (2 * s) + 1 := by ring
      have hdiff : recVar (4 * s + 1 + 1) - recVar (4 * s + 1) =
          (recVar (2 * s + 1) - recVar (2 * s)) / 2 + 1 / 4 := by
        rw [show 4 * s + 1 + 1 = 4 * s + 2 by omega, recVar_four_mul_add_two,
          h41, recVar_two_mul_add_one (2 * s)]; ring
      rw [hdiff]
      calc |(recVar (2 * s + 1) - recVar (2 * s)) / 2 + 1 / 4|
          ≤ |(recVar (2 * s + 1) - recVar (2 * s)) / 2| + |1 / 4| := abs_add_le _ _
        _ ≤ 3 / 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
            linarith
    · obtain ⟨s, rfl⟩ : ∃ s, t = 4 * s + 2 := ⟨t / 4, by omega⟩
      have hs := ih (2 * s + 1) (by omega)
      have h43 : 4 * s + 3 = 2 * (2 * s + 1) + 1 := by ring
      have hdiff : recVar (4 * s + 2 + 1) - recVar (4 * s + 2) =
          (recVar (2 * s + 2) - recVar (2 * s + 1)) / 2 - 1 / 4 := by
        rw [show 4 * s + 2 + 1 = 4 * s + 3 by omega, h43, recVar_two_mul_add_one (2 * s + 1),
          recVar_four_mul_add_two]; ring
      rw [hdiff]
      calc |(recVar (2 * s + 2) - recVar (2 * s + 1)) / 2 - 1 / 4|
          ≤ |(recVar (2 * s + 2) - recVar (2 * s + 1)) / 2| + |1 / 4| := abs_sub _ _
        _ ≤ 3 / 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
            linarith
    · obtain ⟨s, rfl⟩ : ∃ s, t = 4 * s + 3 := ⟨t / 4, by omega⟩
      have hs := ih (2 * s + 1) (by omega)
      have h43 : 4 * s + 3 = 2 * (2 * s + 1) + 1 := by ring
      have hdiff : recVar (4 * s + 3 + 1) - recVar (4 * s + 3) =
          (recVar (2 * s + 2) - recVar (2 * s + 1)) / 2 - 3 / 4 := by
        rw [show 4 * s + 3 + 1 = 4 * (s + 1) by omega, recVar_four_mul,
          h43, recVar_two_mul_add_one (2 * s + 1), show 2 * (s + 1) = 2 * s + 2 by omega]; ring
      rw [hdiff]
      calc |(recVar (2 * s + 2) - recVar (2 * s + 1)) / 2 - 3 / 4|
          ≤ |(recVar (2 * s + 2) - recVar (2 * s + 1)) / 2| + |3 / 4| := abs_sub _ _
        _ ≤ 3 / 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
            linarith

private lemma recVar_le_two_mul (t : ℕ) : recVar t ≤ recVar (2 * t) := by
  rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · rw [show 2 * (s + s) = 4 * s by omega, recVar_four_mul, show s + s = 2 * s by omega]
  · rw [show 2 * (2 * s + 1) = 4 * s + 2 by omega, recVar_four_mul_add_two]; linarith

private lemma recVar_le_two_mul_add_one (t : ℕ) : recVar t ≤ recVar (2 * t + 1) := by
  have h := (abs_le.mp (abs_recVar_succ_sub_le t)).1
  rw [recVar_two_mul_add_one]
  linarith

private lemma recVar_le_two_pow_mul (k t : ℕ) : recVar t ≤ recVar (2 ^ k * t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsucc : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by rw [pow_succ']; ring
    calc recVar t ≤ recVar (2 ^ k * t) := ih
      _ ≤ recVar (2 * (2 ^ k * t)) := recVar_le_two_mul _
      _ = recVar (2 ^ (k + 1) * t) := by rw [hsucc]

private lemma recVar_le_two_pow_mul_add_pred (k t : ℕ) :
    recVar t ≤ recVar (2 ^ k * t + 2 ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hsucc : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have heq : 2 ^ (k + 1) * t + 2 ^ (k + 1) - 1 =
        2 * (2 ^ k * t + 2 ^ k - 1) + 1 := by
      calc 2 ^ (k + 1) * t + 2 ^ (k + 1) - 1
          = 2 * (2 ^ k * t) + 2 * 2 ^ k - 1 := by rw [hsucc]; ring_nf
        _ = 2 * (2 ^ k * t + 2 ^ k - 1) + 1 := by omega
    rw [heq]
    exact ih.trans (recVar_le_two_mul_add_one _)

private lemma recVar_add_three_quarters_le_four_mul_add_one (t : ℕ) :
    recVar t + 3 / 4 ≤ recVar (4 * t + 1) := by
  have h1 := (abs_le.mp (abs_recVar_succ_sub_le t)).1
  have h2t : recVar t ≤ recVar (2 * t) := recVar_le_two_mul t
  have h41 : 4 * t + 1 = 2 * (2 * t) + 1 := by ring
  rw [h41, recVar_two_mul_add_one (2 * t), recVar_two_mul_add_one t]
  linarith

private lemma recVar_two_pow_mul_le_add_one (k t : ℕ) :
    recVar (2 ^ k * t) ≤ recVar t + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [zero_add, pow_one]
      rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · rw [show 2 * (s + s) = 4 * s by omega, recVar_four_mul, show s + s = 2 * s by omega]
        linarith
      · rw [show 2 * (2 * s + 1) = 4 * s + 2 by omega, recVar_four_mul_add_two]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have heq : 2 ^ (m + 1 + 1) * t = 4 * (2 ^ m * t) := by ring
      have heq2 : 2 ^ (m + 1) * t = 2 * (2 ^ m * t) := by ring
      rw [heq, recVar_four_mul, ← heq2]
      exact ih

private lemma recVar_two_pow_mul_add_pred_le_add_four (k t : ℕ) :
    recVar (2 ^ k * t + 2 ^ k - 1) ≤ recVar t + 4 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hsucc : 2 ^ k * t + 2 ^ k - 1 + 1 = 2 ^ k * (t + 1) := by
      have : 2 ^ k * (t + 1) = 2 ^ k * t + 2 ^ k := by ring
      omega
    have h1 := (abs_le.mp (abs_recVar_succ_sub_le (2 ^ k * t + 2 ^ k - 1))).1
    rw [hsucc] at h1
    have h2 := recVar_two_pow_mul_le_add_one k (t + 1)
    have h3 := (abs_le.mp (abs_recVar_succ_sub_le t)).2
    linarith

lemma exists_odd_mul_two_pow (n : ℕ) (hn : 0 < n) :
    ∃ a u : ℕ, 0 < u ∧ u % 2 = 1 ∧ n = 2 ^ a * u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 0 < m := by omega
      obtain ⟨a, u, hu0, hu1, hmu⟩ := ih m (by omega) hm
      refine ⟨a + 1, u, hu0, hu1, ?_⟩
      rw [hmu]; ring
    · exact ⟨0, 2 * m + 1, by omega, by omega, by ring⟩

lemma exists_block_decomposition (u : ℕ) (hu0 : 0 < u) (hu1 : u % 2 = 1) :
    (∃ q : ℕ, 1 ≤ q ∧ u = 2 ^ q - 1) ∨
      (∃ p q r : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ 0 < r ∧ r % 2 = 1 ∧
        u = 2 ^ (p + q) * r + 2 ^ q - 1) := by
  obtain ⟨q, s, hs0, heq⟩ := exists_odd_mul_two_pow (u + 1) (by omega)
  have hq : 1 ≤ q := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp at heq; omega
    · omega
  have hpow : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  rcases eq_or_ne (s - 1) 0 with hs1 | hs1
  · have hs_eq : s = 1 := by omega
    left
    refine ⟨q, hq, ?_⟩
    rw [hs_eq, mul_one] at heq
    omega
  · right
    obtain ⟨p, r, hr0, hr1, hsr⟩ := exists_odd_mul_two_pow (s - 1) (by omega)
    have hp : 1 ≤ p := by
      rcases eq_or_ne p 0 with rfl | hp0
      · simp at hsr; omega
      · omega
    refine ⟨p, q, r, hp, hq, hr0, hr1, ?_⟩
    have hs_eq : s = 2 ^ p * r + 1 := by omega
    rw [hs_eq] at heq
    have hmul : 2 ^ q * (2 ^ p * r + 1) = 2 ^ (p + q) * r + 2 ^ q := by
      rw [pow_add]; ring
    omega

private lemma blockCount01_one_block {q : ℕ} (hq : 1 ≤ q) :
    blockCount01 (2 ^ q * 0 + 2 ^ q - 1) = 1 := by
  rw [blockCount01_two_pow_mul_add_pred hq 0, mul_zero, zero_add, blockCount01_one]

private lemma blockCount01_append_block {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    blockCount01 (2 ^ q * (2 ^ p * r) + 2 ^ q - 1) = blockCount01 r + 1 := by
  have hpow_p : 2 ^ p = 2 * 2 ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
  have h41 : 2 * (2 ^ p * r) + 1 = 4 * (2 ^ (p - 1) * r) + 1 := by
    rw [hpow_p]; ring
  rw [blockCount01_two_pow_mul_add_pred hq (2 ^ p * r), h41,
    blockCount01_four_mul_add_one, blockCount01_two_pow_mul]

private lemma recVar_le_five_mul_sub_one_of_odd (u : ℕ) (hu0 : 0 < u) (hu1 : u % 2 = 1) :
    recVar u ≤ 5 * (blockCount01 u : ℝ) - 1 := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    rcases exists_block_decomposition u hu0 hu1 with
      ⟨q, hq, hu_eq⟩ | ⟨p, q, r, hp, hq, hr0, hr1, hu_eq⟩
    · have hu_rep : u = 2 ^ q * 0 + 2 ^ q - 1 := by simp [hu_eq]
      have hcnt_u : (blockCount01 u : ℝ) = 1 := by
        rw [hu_rep, blockCount01_one_block hq]; norm_num
      rw [hcnt_u]
      calc recVar u = recVar (2 ^ q * 0 + 2 ^ q - 1) := by rw [hu_rep]
        _ ≤ recVar 0 + 4 := recVar_two_pow_mul_add_pred_le_add_four q 0
        _ = 5 * 1 - 1 := by rw [recVar_zero]; norm_num
    · have hu_rep : u = 2 ^ q * (2 ^ p * r) + 2 ^ q - 1 := by
        have : 2 ^ q * (2 ^ p * r) = 2 ^ (p + q) * r := by rw [pow_add]; ring
        omega
      have hcnt_u : (blockCount01 u : ℝ) = (blockCount01 r : ℝ) + 1 := by
        rw [hu_rep, blockCount01_append_block hp hq]; push_cast; ring
      have hr_lt : r < u := by
        have h1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
        have h2 : 2 ≤ 2 ^ (p + q) := by
          have : 1 ≤ p + q := by omega
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (p + q) := Nat.pow_le_pow_right (by norm_num) this
        have h3 : 2 * r ≤ 2 ^ (p + q) * r := Nat.mul_le_mul_right r h2
        omega
      have ihr := ih r hr_lt hr0 hr1
      calc recVar u = recVar (2 ^ q * (2 ^ p * r) + 2 ^ q - 1) := by rw [hu_rep]
        _ ≤ recVar (2 ^ p * r) + 4 := recVar_two_pow_mul_add_pred_le_add_four q (2 ^ p * r)
        _ ≤ (recVar r + 1) + 4 := by linarith [recVar_two_pow_mul_le_add_one p r]
        _ ≤ (5 * (blockCount01 r : ℝ) - 1) + 5 := by linarith
        _ = 5 * (blockCount01 u : ℝ) - 1 := by rw [hcnt_u]; ring

/-- Linear variance bounds $\frac{3}{4} N \le v_t \le 5 N$ for all $t \in \mathbb{N}$ where
$N = |t|_{\mathtt{01}}$. -/
theorem recVar_bounds (t : ℕ) :
    (3 / 4 : ℝ) * (blockCount01 t : ℝ) ≤ recVar t ∧
      recVar t ≤ 5 * (blockCount01 t : ℝ) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [blockCount01_zero, recVar_zero]
    obtain ⟨a, u, hu0, hu1, htu⟩ := exists_odd_mul_two_pow t (by omega)
    have hcnt_a : blockCount01 t = blockCount01 u := by
      rw [htu, blockCount01_two_pow_mul]
    have hv_high : recVar t ≤ 5 * (blockCount01 t : ℝ) := by
      calc recVar t = recVar (2 ^ a * u) := by rw [htu]
        _ ≤ recVar u + 1 := recVar_two_pow_mul_le_add_one a u
        _ ≤ (5 * (blockCount01 u : ℝ) - 1) + 1 := by
            linarith [recVar_le_five_mul_sub_one_of_odd u hu0 hu1]
        _ = 5 * (blockCount01 t : ℝ) := by rw [hcnt_a]; ring
    rcases exists_block_decomposition u hu0 hu1 with
      ⟨q, hq, hu_eq⟩ | ⟨p, q, r, hp, hq, hr0, hr1, hu_eq⟩
    · have hu_rep : u = 2 ^ q * 0 + 2 ^ q - 1 := by simp [hu_eq]
      have hcnt_u : blockCount01 u = 1 := by
        rw [hu_rep, blockCount01_one_block hq]
      have hcnt_t : (blockCount01 t : ℝ) = 1 := by rw [hcnt_a, hcnt_u]; norm_num
      have hqm1 : u = 2 ^ (q - 1) * 1 + 2 ^ (q - 1) - 1 := by
        have hpow_q : 2 ^ q = 2 * 2 ^ (q - 1) := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
        have h1 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_two_pow
        omega
      have hv_low : (3 / 4 : ℝ) * (blockCount01 t : ℝ) ≤ recVar t := by
        rw [hcnt_t]
        calc (3 / 4 : ℝ) * 1 ≤ 3 / 2 := by norm_num
          _ = recVar 1 := recVar_one.symm
          _ ≤ recVar u := by rw [hqm1]; exact recVar_le_two_pow_mul_add_pred (q - 1) 1
          _ ≤ recVar t := by rw [htu]; exact recVar_le_two_pow_mul a u
      exact ⟨hv_low, hv_high⟩
    · have hu_rep : u = 2 ^ q * (2 ^ p * r) + 2 ^ q - 1 := by
        have : 2 ^ q * (2 ^ p * r) = 2 ^ (p + q) * r := by rw [pow_add]; ring
        omega
      have hcnt_u : blockCount01 u = blockCount01 r + 1 := by
        rw [hu_rep, blockCount01_append_block hp hq]
      have hcnt_t : (blockCount01 t : ℝ) = (blockCount01 r : ℝ) + 1 := by
        rw [hcnt_a, hcnt_u]; push_cast; ring
      have hr_lt : r < t := by
        have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
        have h1q : 1 ≤ 2 ^ q := Nat.one_le_two_pow
        have h2 : 2 ≤ 2 ^ (p + q) := by
          have : 1 ≤ p + q := by omega
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (p + q) := Nat.pow_le_pow_right (by norm_num) this
        have h3 : 2 * r ≤ 2 ^ (p + q) * r := Nat.mul_le_mul_right r h2
        have h4 : u ≤ 2 ^ a * u := Nat.le_mul_of_pos_left u (by omega)
        omega
      obtain ⟨ih_low, _⟩ := ih r hr_lt
      have hu_step : u = 2 ^ (q - 1) * (4 * (2 ^ (p - 1) * r) + 1) + 2 ^ (q - 1) - 1 := by
        have hpow_q : 2 ^ q = 2 * 2 ^ (q - 1) := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
        have hpow_p : 2 ^ p = 2 * 2 ^ (p - 1) := by
          conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
        have h1 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_two_pow
        have hmul : 2 ^ (p + q) * r = 2 ^ (q - 1) * (4 * (2 ^ (p - 1) * r)) := by
          rw [pow_add, hpow_p, hpow_q]; ring
        rw [hu_eq, hmul, hpow_q, Nat.mul_add, Nat.mul_one]
        omega
      have hv_low : (3 / 4 : ℝ) * (blockCount01 t : ℝ) ≤ recVar t := by
        calc (3 / 4 : ℝ) * (blockCount01 t : ℝ)
            = (3 / 4 : ℝ) * (blockCount01 r : ℝ) + 3 / 4 := by rw [hcnt_t]; ring
          _ ≤ recVar r + 3 / 4 := by linarith
          _ ≤ recVar (2 ^ (p - 1) * r) + 3 / 4 := by
              linarith [recVar_le_two_pow_mul (p - 1) r]
          _ ≤ recVar (4 * (2 ^ (p - 1) * r) + 1) :=
              recVar_add_three_quarters_le_four_mul_add_one _
          _ ≤ recVar u := by rw [hu_step]; exact recVar_le_two_pow_mul_add_pred (q - 1) _
          _ ≤ recVar t := by rw [htu]; exact recVar_le_two_pow_mul a u
      exact ⟨hv_low, hv_high⟩

end Papers.arxiv_2309_00142
