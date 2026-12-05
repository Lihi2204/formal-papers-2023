module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Wu, Nianhua Li, "Backlund
   transformation of the Geng-Xue system", arXiv:2301.02495 (v1),
   https://arxiv.org/abs/2301.02495. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02495.DarbouxAndBacklund
public import Papers.arxiv_2301_02495.NBacklund

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bianchi Permutability Sequences and Small-`N` Base Cases (`\eqref{an1}`–`\eqref{w13}`)

This module defines the iterated Bianchi permutability hierarchy (`\eqref{an1}`–`\eqref{wn2}`)
of Section 3 of Wu and Li (`arXiv:2301.02495v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), proves its algebraic recurrences and cross-ratio laws, and
establishes the small-`N` base cases `N ≤ 3` matching `Papers.arxiv_2301_02495.NBacklund`.

## Main declarations

* `gxAbSeq`, `gxASeq`, `gxBSeq`, `gxWSeq`, `gxSigmaSeq`: Bianchi permutability sequences.
* `gxASeq_eq_wRatio`, `gxWSeq_recurrence`, `gxSigmaSeq_from_w`, `gxSigmaSeq_step_ratio`:
  algebraic and ratio recurrences (`\eqref{an2}`, `\eqref{wn2}`, `\eqref{sin2}`, `\eqref{sin+1}`).
* `gxWSeq_base_one`, `gxWSeq_base_two`, `gxWSeq_base_three`, `gxSigmaSeq_base_two`,
  `gxSigmaSeq_base_three`: small-`N` base cases (`\eqref{w13}`).

## Source correspondence

* Section 3, Eqs. `\eqref{an2}`–`\eqref{w13}`: `gxAbSeq`, `gxWSeq`, `gxSigmaSeq`,
  `gxASeq_eq_wRatio`, `gxWSeq_recurrence`, `gxSigmaSeq_from_w`, `gxSigmaSeq_step_ratio`,
  `gxWSeq_base_*`, `gxSigmaSeq_base_*`.

## Formalization Notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_2301_02495

/-! ### 1. Bianchi permutability sequences and recurrences -/

section BianchiSequence

/-- Iterated Bianchi permutability sequence `(a_{\widehat{n}(j+1)}, b_{\widehat{n}(j+1)})`
(`0`-indexed: step `n = 0` gives `(a j, b j)`; step `n + 1` updates step `n` at index `j` using
pivot `(gxAbSeq n lam a b n, lam n)` via `bianchiA12` and `bianchiB12`). -/
noncomputable def gxAbSeq : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ × ℝ
  | 0, _, a, b, j => (a j, b j)
  | n + 1, lam, a, b, j =>
    let p_n := gxAbSeq n lam a b n
    let p_j := gxAbSeq n lam a b j
    (bianchiA12 (lam n) (lam j) p_n.1 p_n.2 p_j.1 p_j.2,
      bianchiB12 (lam n) (lam j) p_n.1 p_n.2 p_j.1 p_j.2 (gxDarbouxC p_n.1))

theorem gxAbSeq_zero (lam a b : ℕ → ℝ) (j : ℕ) :
    gxAbSeq 0 lam a b j = (a j, b j) := by rfl

theorem gxAbSeq_succ (n : ℕ) (lam a b : ℕ → ℝ) (j : ℕ) :
    gxAbSeq (n + 1) lam a b j =
      let p_n := gxAbSeq n lam a b n
      let p_j := gxAbSeq n lam a b j
      (bianchiA12 (lam n) (lam j) p_n.1 p_n.2 p_j.1 p_j.2,
        bianchiB12 (lam n) (lam j) p_n.1 p_n.2 p_j.1 p_j.2 (gxDarbouxC p_n.1)) := by rfl

theorem gxAbSeq_def (n : ℕ) (lam a b : ℕ → ℝ) (j : ℕ) :
    gxAbSeq n lam a b j =
      match n with
      | 0 => (a j, b j)
      | k + 1 =>
        let p_k := gxAbSeq k lam a b k
        let p_j := gxAbSeq k lam a b j
        (bianchiA12 (lam k) (lam j) p_k.1 p_k.2 p_j.1 p_j.2,
          bianchiB12 (lam k) (lam j) p_k.1 p_k.2 p_j.1 p_j.2 (gxDarbouxC p_k.1)) := by
  cases n <;> rfl

/-- Spectral parameter `a_{\widehat{n}(j+1)}` (`\eqref{an1}`); at `j = n` this is
`a_{\widehat{n+1}}`. -/
noncomputable def gxASeq (n : ℕ) (lam a b : ℕ → ℝ) (j : ℕ) : ℝ :=
  (gxAbSeq n lam a b j).1

theorem gxASeq_def (n : ℕ) (lam a b : ℕ → ℝ) (j : ℕ) :
    gxASeq n lam a b j = (gxAbSeq n lam a b j).1 := by rfl

theorem gxASeq_zero (lam a b : ℕ → ℝ) (j : ℕ) : gxASeq 0 lam a b j = a j := by rfl

theorem gxASeq_succ (n : ℕ) (lam a b : ℕ → ℝ) (j : ℕ) :
    gxASeq (n + 1) lam a b j =
      bianchiA12 (lam n) (lam j) (gxASeq n lam a b n) (gxAbSeq n lam a b n).2
        (gxASeq n lam a b j) (gxAbSeq n lam a b j).2 := by rfl

/-- Spectral parameter `b_{\widehat{n}(j+1)}` (`\eqref{bn}`); at `j = n` this is
`b_{\widehat{n+1}}`. -/
noncomputable def gxBSeq (n : ℕ) (lam a b : ℕ → ℝ) (j : ℕ) : ℝ :=
  (gxAbSeq n lam a b j).2

theorem gxBSeq_def (n : ℕ) (lam a b : ℕ → ℝ) (j : ℕ) :
    gxBSeq n lam a b j = (gxAbSeq n lam a b j).2 := by rfl

theorem gxBSeq_zero (lam a b : ℕ → ℝ) (j : ℕ) : gxBSeq 0 lam a b j = b j := by rfl

theorem gxBSeq_succ (n : ℕ) (lam a b : ℕ → ℝ) (j : ℕ) :
    gxBSeq (n + 1) lam a b j =
      bianchiB12 (lam n) (lam j) (gxASeq n lam a b n) (gxBSeq n lam a b n)
        (gxASeq n lam a b j) (gxBSeq n lam a b j) (gxDarbouxC (gxASeq n lam a b n)) := by rfl

/-- Auxiliary sequence `w_{\widehat{n}(j+1)}` (`\eqref{254}`, `\eqref{an2}`); at `j = n` this is
`w_{\widehat{n+1}}`. -/
noncomputable def gxWSeq : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ
  | 0, _, a, _, j => a j
  | n + 1, lam, a, b, j =>
    (1 + gxASeq (n + 1) lam a b j * gxWSeq n lam a b n) /
      (gxASeq (n + 1) lam a b j + gxWSeq n lam a b n)

theorem gxWSeq_zero (lam a b : ℕ → ℝ) (j : ℕ) : gxWSeq 0 lam a b j = a j := by rfl

theorem gxWSeq_succ (n : ℕ) (lam a b : ℕ → ℝ) (j : ℕ) :
    gxWSeq (n + 1) lam a b j =
      (1 + gxASeq (n + 1) lam a b j * gxWSeq n lam a b n) /
        (gxASeq (n + 1) lam a b j + gxWSeq n lam a b n) := by rfl

theorem gxWSeq_def (n : ℕ) (lam a b : ℕ → ℝ) (j : ℕ) :
    gxWSeq n lam a b j =
      match n with
      | 0 => a j
      | k + 1 =>
        (1 + gxASeq (k + 1) lam a b j * gxWSeq k lam a b k) /
          (gxASeq (k + 1) lam a b j + gxWSeq k lam a b k) := by
  cases n <;> rfl

/-- Ratio sequence `\sigma^{j+1}_{\widehat{n+1}} = b_{\widehat{n}(j+1)} / b_{\widehat{n+1}}`
(`\eqref{sin1}`). -/
noncomputable def gxSigmaSeq (n : ℕ) (lam a b : ℕ → ℝ) (j : ℕ) : ℝ :=
  gxBSeq n lam a b j / gxBSeq n lam a b n

theorem gxSigmaSeq_def (n : ℕ) (lam a b : ℕ → ℝ) (j : ℕ) :
    gxSigmaSeq n lam a b j = gxBSeq n lam a b j / gxBSeq n lam a b n := by rfl

/-- Nonvanishing of consecutive `w`-differences `w_{\widehat{n+1}(j+1)} - w_{\widehat{n+1}}`. -/
theorem gxWSeq_succ_sub_ne_zero (n : ℕ) (lam a b : ℕ → ℝ) (j : ℕ)
    (hw_sq : gxWSeq n lam a b n ^ 2 - 1 ≠ 0)
    (hden : gxASeq (n + 1) lam a b j + gxWSeq n lam a b n ≠ 0) :
    gxWSeq (n + 1) lam a b j - gxWSeq n lam a b n ≠ 0 := by
  rw [gxWSeq_succ]
  have heq : (1 + gxASeq (n + 1) lam a b j * gxWSeq n lam a b n) /
      (gxASeq (n + 1) lam a b j + gxWSeq n lam a b n) - gxWSeq n lam a b n =
      -(gxWSeq n lam a b n ^ 2 - 1) / (gxASeq (n + 1) lam a b j + gxWSeq n lam a b n) := by
    field_simp [hden]; ring
  rw [heq]
  exact div_ne_zero (neg_ne_zero.mpr hw_sq) hden

/-- **Equation `\eqref{an2}`**: expressing `a_{\widehat{n+1}(j+1)}` in terms of
`w_{\widehat{n+1}}` and `w_{\widehat{n+1}(j+1)}`. -/
theorem gxASeq_eq_wRatio (n : ℕ) (lam a b : ℕ → ℝ) (j : ℕ)
    (hw_sq : gxWSeq n lam a b n ^ 2 - 1 ≠ 0)
    (hden : gxASeq (n + 1) lam a b j + gxWSeq n lam a b n ≠ 0) :
    gxASeq (n + 1) lam a b j =
      (1 - gxWSeq n lam a b n * gxWSeq (n + 1) lam a b j) /
        (gxWSeq (n + 1) lam a b j - gxWSeq n lam a b n) := by
  rw [gxWSeq_succ]
  set a' := gxASeq (n + 1) lam a b j
  set w0 := gxWSeq n lam a b n
  have hnum : 1 - w0 * ((1 + a' * w0) / (a' + w0)) = -(a' * (w0 ^ 2 - 1)) / (a' + w0) := by
    field_simp [hden]; ring
  have hden2 : (1 + a' * w0) / (a' + w0) - w0 = -(w0 ^ 2 - 1) / (a' + w0) := by
    field_simp [hden]; ring
  rw [hnum, hden2, div_div_div_cancel_right₀ hden, neg_div_neg_eq, mul_div_cancel_right₀ _ hw_sq]

private lemma gxASeq_succ_eq_w_formula (m j : ℕ) (lam a b : ℕ → ℝ)
    (hlam : lam (m + 1) ≠ 0) (hb1 : gxBSeq (m + 1) lam a b (m + 1) ≠ 0)
    (hw0_sq : gxWSeq m lam a b m ^ 2 - 1 ≠ 0)
    (hden1 : gxASeq (m + 1) lam a b (m + 1) + gxWSeq m lam a b m ≠ 0)
    (hden2 : gxASeq (m + 1) lam a b j + gxWSeq m lam a b m ≠ 0)
    (hdiff : gxASeq (m + 1) lam a b j - gxASeq (m + 1) lam a b (m + 1) ≠ 0) :
    let w0 := gxWSeq m lam a b m
    let w1 := gxWSeq (m + 1) lam a b (m + 1)
    let w2 := gxWSeq (m + 1) lam a b j
    let sig := gxSigmaSeq (m + 1) lam a b j
    w1 - w0 ≠ 0 ∧ w2 - w0 ≠ 0 ∧ w1 - w2 ≠ 0 ∧
      gxASeq (m + 2) lam a b j =
        (lam j * sig * (1 - w1 ^ 2) * (w2 - w0) - lam (m + 1) * (1 - w1 * w2) * (w1 - w0)) /
          (lam (m + 1) * (w1 - w2) * (w1 - w0)) := by
  intro w0 w1 w2 sig
  have hw10 : w1 - w0 ≠ 0 := gxWSeq_succ_sub_ne_zero m lam a b (m + 1) hw0_sq hden1
  have hw20 : w2 - w0 ≠ 0 := gxWSeq_succ_sub_ne_zero m lam a b j hw0_sq hden2
  have ha1 : gxASeq (m + 1) lam a b (m + 1) = (1 - w0 * w1) / (w1 - w0) :=
    gxASeq_eq_wRatio m lam a b (m + 1) hw0_sq hden1
  have ha2 : gxASeq (m + 1) lam a b j = (1 - w0 * w2) / (w2 - w0) :=
    gxASeq_eq_wRatio m lam a b j hw0_sq hden2
  have hw12 : w1 - w2 ≠ 0 := by
    intro h0
    apply hdiff
    rw [ha2, ha1, div_sub_div _ _ hw20 hw10]
    have hnum : (1 - w0 * w2) * (w1 - w0) - (w2 - w0) * (1 - w0 * w1) =
        -(w0 ^ 2 - 1) * (w1 - w2) := by ring
    rw [hnum, h0, mul_zero, zero_div]
  refine ⟨hw10, hw20, hw12, ?_⟩
  rw [gxASeq_succ, bianchiA12_def]
  change (lam j * gxBSeq (m + 1) lam a b j * (gxASeq (m + 1) lam a b (m + 1) ^ 2 - 1) +
      lam (m + 1) * gxBSeq (m + 1) lam a b (m + 1) *
        (1 - gxASeq (m + 1) lam a b (m + 1) * gxASeq (m + 1) lam a b j)) /
      (lam (m + 1) * gxBSeq (m + 1) lam a b (m + 1) *
        (gxASeq (m + 1) lam a b j - gxASeq (m + 1) lam a b (m + 1))) = _
  have hsig : gxBSeq (m + 1) lam a b j = sig * gxBSeq (m + 1) lam a b (m + 1) := by
    dsimp only [sig]; rw [gxSigmaSeq_def, div_mul_cancel₀ _ hb1]
  have hdiff_eq : (1 - w0 * w2) / (w2 - w0) - (1 - w0 * w1) / (w1 - w0) =
      (-(w0 ^ 2 - 1) * (w1 - w2)) / ((w2 - w0) * (w1 - w0)) := by
    field_simp [hw20, hw10]; ring
  have hw0_sq' : w0 ^ 2 - 1 ≠ 0 := hw0_sq
  rw [hsig, ha1, ha2, hdiff_eq]
  field_simp [hlam, hb1, hw0_sq', hw10, hw20, hw12]
  ring

/-- Nonvanishing of the step-`m + 2` denominator `a_{\widehat{m+2}(j+1)} + w_{\widehat{m+2}}`. -/
theorem gxASeq_add_gxWSeq_ne_zero_of_rec (m j : ℕ) (lam a b : ℕ → ℝ)
    (hlam : lam (m + 1) ≠ 0) (hb1 : gxBSeq (m + 1) lam a b (m + 1) ≠ 0)
    (hw0_sq : gxWSeq m lam a b m ^ 2 - 1 ≠ 0)
    (hw1_sq : gxWSeq (m + 1) lam a b (m + 1) ^ 2 - 1 ≠ 0)
    (hden1 : gxASeq (m + 1) lam a b (m + 1) + gxWSeq m lam a b m ≠ 0)
    (hden2 : gxASeq (m + 1) lam a b j + gxWSeq m lam a b m ≠ 0)
    (hdiff : gxASeq (m + 1) lam a b j - gxASeq (m + 1) lam a b (m + 1) ≠ 0)
    (hdenW : lam j * gxSigmaSeq (m + 1) lam a b j *
        (gxWSeq (m + 1) lam a b j - gxWSeq m lam a b m) +
      lam (m + 1) * (gxWSeq m lam a b m - gxWSeq (m + 1) lam a b (m + 1)) ≠ 0) :
    gxASeq (m + 2) lam a b j + gxWSeq (m + 1) lam a b (m + 1) ≠ 0 := by
  obtain ⟨hw10, _, hw12, ha_next⟩ :=
    gxASeq_succ_eq_w_formula m j lam a b hlam hb1 hw0_sq hden1 hden2 hdiff
  rw [ha_next]
  set w0 := gxWSeq m lam a b m
  set w1 := gxWSeq (m + 1) lam a b (m + 1)
  set w2 := gxWSeq (m + 1) lam a b j
  set sig := gxSigmaSeq (m + 1) lam a b j
  have heq :
      (lam j * sig * (1 - w1 ^ 2) * (w2 - w0) - lam (m + 1) * (1 - w1 * w2) * (w1 - w0)) /
          (lam (m + 1) * (w1 - w2) * (w1 - w0)) + w1 =
      -(w1 ^ 2 - 1) * (lam j * sig * (w2 - w0) + lam (m + 1) * (w0 - w1)) /
        (lam (m + 1) * (w1 - w2) * (w1 - w0)) := by
    field_simp [hlam, hw12, hw10]; ring
  rw [heq]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hw1_sq) hdenW)
    (mul_ne_zero (mul_ne_zero hlam hw12) hw10)

/-- **Equation `\eqref{wn2}`**: recurrence for `w_{\widehat{m+2}(j+1)}` in terms of
`w_{\widehat{m+1}}`, `w_{\widehat{m+2}}`, `w_{\widehat{m+1}(j+1)}`, and
`\sigma^{j+1}_{\widehat{m+2}}`. -/
theorem gxWSeq_recurrence (m j : ℕ) (lam a b : ℕ → ℝ)
    (hlam : lam (m + 1) ≠ 0) (hb1 : gxBSeq (m + 1) lam a b (m + 1) ≠ 0)
    (hw0_sq : gxWSeq m lam a b m ^ 2 - 1 ≠ 0)
    (hw1_sq : gxWSeq (m + 1) lam a b (m + 1) ^ 2 - 1 ≠ 0)
    (hden1 : gxASeq (m + 1) lam a b (m + 1) + gxWSeq m lam a b m ≠ 0)
    (hden2 : gxASeq (m + 1) lam a b j + gxWSeq m lam a b m ≠ 0)
    (hdiff : gxASeq (m + 1) lam a b j - gxASeq (m + 1) lam a b (m + 1) ≠ 0) :
    let w0 := gxWSeq m lam a b m
    let w1 := gxWSeq (m + 1) lam a b (m + 1)
    let w2 := gxWSeq (m + 1) lam a b j
    let sig := gxSigmaSeq (m + 1) lam a b j
    gxWSeq (m + 2) lam a b j =
      (lam j * sig * w1 * (w2 - w0) + lam (m + 1) * w2 * (w0 - w1)) /
        (lam j * sig * (w2 - w0) + lam (m + 1) * (w0 - w1)) := by
  obtain ⟨hw10, _, hw12, ha_next⟩ :=
    gxASeq_succ_eq_w_formula m j lam a b hlam hb1 hw0_sq hden1 hden2 hdiff
  dsimp only
  set w0 := gxWSeq m lam a b m
  set w1 := gxWSeq (m + 1) lam a b (m + 1)
  set w2 := gxWSeq (m + 1) lam a b j
  set sig := gxSigmaSeq (m + 1) lam a b j
  have hprod_ne : lam (m + 1) * (w1 - w2) * (w1 - w0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlam hw12) hw10
  have hnum : 1 + ((lam j * sig * (1 - w1 ^ 2) * (w2 - w0) -
      lam (m + 1) * (1 - w1 * w2) * (w1 - w0)) /
      (lam (m + 1) * (w1 - w2) * (w1 - w0))) * w1 =
      -(w1 ^ 2 - 1) * (lam j * sig * w1 * (w2 - w0) + lam (m + 1) * w2 * (w0 - w1)) /
        (lam (m + 1) * (w1 - w2) * (w1 - w0)) := by
    field_simp [hprod_ne]; ring
  have hden_eq : (lam j * sig * (1 - w1 ^ 2) * (w2 - w0) -
      lam (m + 1) * (1 - w1 * w2) * (w1 - w0)) /
      (lam (m + 1) * (w1 - w2) * (w1 - w0)) + w1 =
      -(w1 ^ 2 - 1) * (lam j * sig * (w2 - w0) + lam (m + 1) * (w0 - w1)) /
        (lam (m + 1) * (w1 - w2) * (w1 - w0)) := by
    field_simp [hprod_ne]; ring
  have hw1_sq' : -(w1 ^ 2 - 1) ≠ 0 := neg_ne_zero.mpr hw1_sq
  rw [gxWSeq_succ (m + 1) lam a b j, ha_next, hnum, hden_eq,
    div_div_div_cancel_right₀ hprod_ne, mul_div_mul_left _ _ hw1_sq']

/-- **Equation `\eqref{sin2}`**: expressing `\sigma^{j+1}_{\widehat{m+2}}` as a cross-ratio of
`w`-values. -/
theorem gxSigmaSeq_from_w (m j : ℕ) (lam a b : ℕ → ℝ)
    (hlam : lam (m + 1) ≠ 0) (hlamj : lam j ≠ 0)
    (hb1 : gxBSeq (m + 1) lam a b (m + 1) ≠ 0)
    (hw0_sq : gxWSeq m lam a b m ^ 2 - 1 ≠ 0)
    (hw1_sq : gxWSeq (m + 1) lam a b (m + 1) ^ 2 - 1 ≠ 0)
    (hden1 : gxASeq (m + 1) lam a b (m + 1) + gxWSeq m lam a b m ≠ 0)
    (hden2 : gxASeq (m + 1) lam a b j + gxWSeq m lam a b m ≠ 0)
    (hdiff : gxASeq (m + 1) lam a b j - gxASeq (m + 1) lam a b (m + 1) ≠ 0)
    (hdenW : lam j * gxSigmaSeq (m + 1) lam a b j *
        (gxWSeq (m + 1) lam a b j - gxWSeq m lam a b m) +
      lam (m + 1) * (gxWSeq m lam a b m - gxWSeq (m + 1) lam a b (m + 1)) ≠ 0)
    (hw02 : gxWSeq m lam a b m - gxWSeq (m + 1) lam a b j ≠ 0)
    (hw1N : gxWSeq (m + 1) lam a b (m + 1) - gxWSeq (m + 2) lam a b j ≠ 0) :
    let w0 := gxWSeq m lam a b m
    let w1 := gxWSeq (m + 1) lam a b (m + 1)
    let w2 := gxWSeq (m + 1) lam a b j
    let wN := gxWSeq (m + 2) lam a b j
    gxSigmaSeq (m + 1) lam a b j =
      (lam (m + 1) / lam j) * (((w0 - w1) * (w2 - wN)) / ((w0 - w2) * (w1 - wN))) := by
  have hrec := gxWSeq_recurrence m j lam a b hlam hb1 hw0_sq hw1_sq hden1 hden2 hdiff
  dsimp only at hrec ⊢
  field_simp [hlamj, hw02, hw1N]
  have hcross :
      gxWSeq (m + 2) lam a b j *
          (lam j * gxSigmaSeq (m + 1) lam a b j *
            (gxWSeq (m + 1) lam a b j - gxWSeq m lam a b m) +
          lam (m + 1) * (gxWSeq m lam a b m - gxWSeq (m + 1) lam a b (m + 1))) =
        lam j * gxSigmaSeq (m + 1) lam a b j * gxWSeq (m + 1) lam a b (m + 1) *
            (gxWSeq (m + 1) lam a b j - gxWSeq m lam a b m) +
          lam (m + 1) * gxWSeq (m + 1) lam a b j *
            (gxWSeq m lam a b m - gxWSeq (m + 1) lam a b (m + 1)) := by
    rw [hrec, div_mul_cancel₀ _ hdenW]
  linear_combination hcross

/-- **Equation `\eqref{sin+1}`**: one-step recurrence for
`\sigma^{j+1}_{\widehat{n+2}} = b_{\widehat{n+1}(j+1)} / b_{\widehat{n+2}}`. -/
theorem gxSigmaSeq_step_ratio (n j : ℕ) (lam a b : ℕ → ℝ)
    (hlam : lam n ≠ 0) (hc : gxASeq n lam a b n ^ 2 - 1 ≠ 0)
    (hbn : gxBSeq n lam a b n ≠ 0)
    (ha1 : gxASeq n lam a b (n + 1) - gxASeq n lam a b n ≠ 0)
    (ha2 : gxASeq n lam a b j - gxASeq n lam a b n ≠ 0)
    (hden : lam (n + 1) - lam n * gxSigmaSeq n lam a b (n + 1) ≠ 0) :
    gxSigmaSeq (n + 1) lam a b j =
      ((gxASeq n lam a b (n + 1) - gxASeq n lam a b n) /
          (gxASeq n lam a b j - gxASeq n lam a b n)) *
        ((lam j - lam n * gxSigmaSeq n lam a b j) /
          (lam (n + 1) - lam n * gxSigmaSeq n lam a b (n + 1))) := by
  rw [gxSigmaSeq_def, gxBSeq_succ, gxBSeq_succ, bianchiB12_def, bianchiB12_def]
  have hcn : gxDarbouxC (gxASeq n lam a b n) ≠ 0 := gxDarbouxC_ne_zero hc
  have hbn1 : lam (n + 1) * gxBSeq n lam a b n - lam n * gxBSeq n lam a b (n + 1) ≠ 0 := by
    intro h0
    apply hden
    rw [gxSigmaSeq_def]
    field_simp [hbn]
    linear_combination h0
  rw [gxSigmaSeq_def, gxSigmaSeq_def]
  field_simp [hlam, hcn, hbn, ha1, ha2, hbn1, hden]

/-- Base case `N = 1` (`\eqref{w13}`): `gxWSeq 0 lam a b 0 = A_1 / B_1`. -/
theorem gxWSeq_base_one (lam a b : ℕ → ℝ) :
    gxWSeq 0 lam a b 0 = gxMinorA 1 lam a b / gxMinorB 1 (by omega) lam a b := by
  rw [gxWSeq_zero, gx_nbacklund_base_w1]

/-- Explicit value of the order-1 minor `A_1 = a_0`. -/
theorem gxMinorA_one_eq (lam a b : ℕ → ℝ) : gxMinorA 1 lam a b = a 0 := by
  rw [gxMinorA_def]
  simp [gxDeltaMat_apply, gxDeltaEntry_def, Fin.succAbove]

/-- Explicit value of the order-1 minor `B_1 = 1`. -/
theorem gxMinorB_one_eq (lam a b : ℕ → ℝ) :
    gxMinorB 1 (by omega) lam a b = 1 := by
  rw [gxMinorB_def]
  simp [gxDeltaMat_apply, gxDeltaEntry_def, Fin.succAbove]

/-- Explicit value of the order-2 minor `A_2`. -/
theorem gxMinorA_two_eq (lam a b : ℕ → ℝ) :
    gxMinorA 2 lam a b = a 0 * (lam 1 * b 1) - a 1 * (lam 0 * b 0) := by
  rw [gxMinorA_def, Matrix.det_fin_two]
  simp [gxDeltaMat_apply, gxDeltaEntry_def, Fin.succAbove]
  ring

/-- Explicit value of the order-2 minor `B_2`. -/
theorem gxMinorB_two_eq (lam a b : ℕ → ℝ) :
    gxMinorB 2 (by omega) lam a b = lam 1 * b 1 - lam 0 * b 0 := by
  rw [gxMinorB_def, Matrix.det_fin_two]
  simp [gxDeltaMat_apply, gxDeltaEntry_def, Fin.succAbove]

/-- Explicit value of the shifted order-2 minor `C_2`. -/
theorem gxMinorC_two_eq (lam a b : ℕ → ℝ) :
    gxMinorC 2 (by omega) lam a b = a 0 * (lam 2 * b 2) - a 2 * (lam 0 * b 0) := by
  rw [gxMinorC_def, Matrix.det_fin_two]
  simp [gxDeltaMat_apply, gxDeltaEntry_def, Fin.succAbove]
  ring

/-- Explicit value of the shifted order-2 minor `D_2`. -/
theorem gxMinorD_two_eq (lam a b : ℕ → ℝ) :
    gxMinorD 2 (by omega) lam a b = lam 2 * b 2 - lam 0 * b 0 := by
  rw [gxMinorD_def, Matrix.det_fin_two]
  simp [gxDeltaMat_apply, gxDeltaEntry_def, Fin.succAbove]

/-- Step-1 nonvanishing and closed formula for `w_{1, j+1}`. -/
theorem gxWSeq_one_eq (lam a b : ℕ → ℝ) (j : ℕ)
    (hlam0 : lam 0 ≠ 0) (hb0 : b 0 ≠ 0) (ha0 : a 0 ^ 2 - 1 ≠ 0) (ha0j : a j - a 0 ≠ 0)
    (hden : lam j * b j - lam 0 * b 0 ≠ 0) :
    (gxASeq 1 lam a b j + gxWSeq 0 lam a b 0 ≠ 0) ∧
      gxWSeq 1 lam a b j =
        (a 0 * (lam j * b j) - a j * (lam 0 * b 0)) / (lam j * b j - lam 0 * b 0) := by
  simp only [gxWSeq_succ, gxWSeq_zero, gxASeq_succ, gxASeq_zero, gxAbSeq_zero, bianchiA12_def]
  have haj_ne : lam 0 * b 0 * (a j - a 0) ≠ 0 := mul_ne_zero (mul_ne_zero hlam0 hb0) ha0j
  have h1 : (lam j * b j * (a 0 ^ 2 - 1) + lam 0 * b 0 * (1 - a 0 * a j)) /
      (lam 0 * b 0 * (a j - a 0)) + a 0 =
      ((a 0 ^ 2 - 1) * (lam j * b j - lam 0 * b 0)) / (lam 0 * b 0 * (a j - a 0)) := by
    field_simp [haj_ne]; ring
  rw [h1]
  refine ⟨div_ne_zero (mul_ne_zero ha0 hden) haj_ne, ?_⟩
  field_simp [haj_ne, ha0, hden]; ring

/-- Base case `N = 2` (`\eqref{w13}`): `gxWSeq 1 lam a b 1 = A_2 / B_2`. -/
theorem gxWSeq_base_two (lam a b : ℕ → ℝ)
    (hlam0 : lam 0 ≠ 0) (hb0 : b 0 ≠ 0) (ha0 : a 0 ^ 2 - 1 ≠ 0) (ha01 : a 1 - a 0 ≠ 0)
    (hB2 : lam 1 * b 1 - lam 0 * b 0 ≠ 0) :
    gxWSeq 1 lam a b 1 = gxMinorA 2 lam a b / gxMinorB 2 (by omega) lam a b := by
  rw [(gxWSeq_one_eq lam a b 1 hlam0 hb0 ha0 ha01 hB2).2, gxMinorA_two_eq, gxMinorB_two_eq]

/-- Base case `N = 2` (`\eqref{w13}`): `\sigma^2_1 = b_2 / b_1`. -/
theorem gxSigmaSeq_base_two (lam a b : ℕ → ℝ) :
    gxSigmaSeq 0 lam a b 1 = b 1 / b 0 := by
  rw [gxSigmaSeq_def, gxBSeq_zero, gxBSeq_zero]

/-- Base case `N = 3` (`\eqref{w13}`): `\sigma^3_{12} = gxDetSigma 0`. -/
theorem gxSigmaSeq_base_three (lam a b : ℕ → ℝ)
    (hlam0 : lam 0 ≠ 0) (hlam1 : lam 1 ≠ 0) (hlam2 : lam 2 ≠ 0) (hb0 : b 0 ≠ 0)
    (ha0 : a 0 ^ 2 - 1 ≠ 0) (ha01 : a 1 - a 0 ≠ 0) (ha02 : a 2 - a 0 ≠ 0)
    (hd1 : lam 1 * b 0 - lam 0 * b 1 ≠ 0) (hDel3 : gxDelta 3 lam a b ≠ 0) :
    gxSigmaSeq 1 lam a b 2 = gxDetSigma 0 lam a b := by
  have hden : lam 1 - lam 0 * gxSigmaSeq 0 lam a b 1 ≠ 0 := by
    rw [gxSigmaSeq_base_two]
    intro h0; apply hd1; field_simp [hb0] at h0; linear_combination h0
  rw [gxSigmaSeq_step_ratio 0 2 lam a b hlam0 ha0 hb0 ha01 ha02 hden,
    gxSigmaSeq_def, gxSigmaSeq_def, gxASeq_zero, gxASeq_zero, gxASeq_zero, gxBSeq_zero,
    gxBSeq_zero, gxBSeq_zero,
    gx_nbacklund_base_sigma3 lam a b hlam0 hlam1 hlam2 hb0 hd1 ha02 hDel3]
  have hd2' : (lam 1 * b 0 - lam 0 * b 1) * (a 2 - a 0) ≠ 0 := mul_ne_zero hd1 ha02
  field_simp [hb0, ha02, hd1, hd2']

/-- Nonvanishing of the denominator of `\eqref{wn2}` when minors satisfy Theorem 1 hypotheses. -/
theorem theorem1_step_w_den_ne_zero (M : ℕ) (lam a b : ℕ → ℝ)
    (hlamN : lam (M + 1) ≠ 0) (hlamNp1 : lam (M + 2) ≠ 0)
    (hB_Nm1 : gxMinorB (M + 1) (by omega) lam a b ≠ 0)
    (hB_N : gxMinorB (M + 2) (by omega) lam a b ≠ 0)
    (hD_N : gxMinorD (M + 2) (by omega) lam a b ≠ 0)
    (hB_Np1 : gxMinorB (M + 3) (by omega) lam a b ≠ 0)
    (hAD_BC : gxMinorA (M + 1) lam a b * gxMinorD (M + 2) (by omega) lam a b -
      gxMinorB (M + 1) (by omega) lam a b * gxMinorC (M + 2) (by omega) lam a b ≠ 0)
    (hAB_BA : gxMinorA (M + 1) lam a b * gxMinorB (M + 2) (by omega) lam a b -
      gxMinorB (M + 1) (by omega) lam a b * gxMinorA (M + 2) lam a b ≠ 0)
    (hAB_Np1 : gxMinorA (M + 2) lam a b * gxMinorB (M + 3) (by omega) lam a b -
      gxMinorB (M + 2) (by omega) lam a b * gxMinorA (M + 3) lam a b ≠ 0)
    (hDelNp1 : gxDelta (M + 3) lam a b ≠ 0)
    (hDel22_N : gxDeltaDel22 (M + 1) lam a b ⟨M + 1, by omega⟩ (Fin.last (M + 2))
      (0 : Fin (M + 3)) ⟨1, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
      (Fin.lt_def.mpr Nat.zero_lt_one) ≠ 0) :
    let A_Nm1 := gxMinorA (M + 1) lam a b
    let B_Nm1 := gxMinorB (M + 1) (by omega) lam a b
    let A_N := gxMinorA (M + 2) lam a b
    let B_N := gxMinorB (M + 2) (by omega) lam a b
    let C_N := gxMinorC (M + 2) (by omega) lam a b
    let D_N := gxMinorD (M + 2) (by omega) lam a b
    let A_Np1 := gxMinorA (M + 3) lam a b
    let B_Np1 := gxMinorB (M + 3) (by omega) lam a b
    let sig_Np1_N :=
      (lam (M + 1) * (A_Nm1 * B_N - A_N * B_Nm1) * (C_N * B_Np1 - A_Np1 * D_N)) /
        (lam (M + 2) * (A_Nm1 * D_N - B_Nm1 * C_N) * (A_N * B_Np1 - B_N * A_Np1))
    lam (M + 2) * sig_Np1_N * (C_N / D_N - A_Nm1 / B_Nm1) +
      lam (M + 1) * (A_Nm1 / B_Nm1 - A_N / B_N) ≠ 0 := by
  intro A_Nm1 B_Nm1 A_N B_N C_N D_N A_Np1 B_Np1 sig_Np1_N
  set M_DelNp1_full := gxDelta (M + 3) lam a b
  set M_N12 := gxDeltaDel22 (M + 1) lam a b ⟨M + 1, by omega⟩ (Fin.last (M + 2))
    (0 : Fin (M + 3)) ⟨1, by omega⟩
    (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
    (Fin.lt_def.mpr Nat.zero_lt_one)
  set M_Np1_Np2_12 := gxDeltaDel22 (M + 2) lam a b ⟨M + 1, by omega⟩ (Fin.last (M + 3))
    (0 : Fin (M + 4)) ⟨1, by omega⟩
    (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
    (Fin.lt_def.mpr Nat.zero_lt_one)
  set M_Np1p2_12 := gxDeltaDel22 (M + 2) lam a b ⟨M + 2, by omega⟩ (Fin.last (M + 3))
    (0 : Fin (M + 4)) ⟨1, by omega⟩
    (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
    (Fin.lt_def.mpr Nat.zero_lt_one)
  have hplu1 : A_N * B_Np1 - A_Np1 * B_N = M_DelNp1_full * M_Np1p2_12 :=
    appendix_plu2_1_next M lam a b
  have hplu2 : C_N * B_Np1 - A_Np1 * D_N = M_DelNp1_full * M_Np1_Np2_12 :=
    appendix_plu2_2_next M lam a b
  have hjacB : M_Np1_Np2_12 * B_N - M_Np1p2_12 * D_N = B_Np1 * M_N12 :=
    appendix_jac_B_next M lam a b
  set P := (A_Nm1 * B_N - A_N * B_Nm1) * (C_N * B_Np1 - A_Np1 * D_N)
  set Q := (A_Nm1 * D_N - B_Nm1 * C_N) * (A_N * B_Np1 - B_N * A_Np1)
  set den_w := P * B_N * (C_N * B_Nm1 - A_Nm1 * D_N) +
    Q * D_N * (A_Nm1 * B_N - A_N * B_Nm1)
  set scale := -((A_Nm1 * B_N - A_N * B_Nm1) * (A_Nm1 * D_N - B_Nm1 * C_N) *
    M_DelNp1_full * M_N12)
  have hden_eq : den_w = scale * B_Np1 := by
    dsimp only [den_w, P, Q, scale]
    linear_combination
      (-((A_Nm1 * B_N - A_N * B_Nm1) * (A_Nm1 * D_N - B_Nm1 * C_N) * B_N)) * hplu2 +
      ((A_Nm1 * B_N - A_N * B_Nm1) * (A_Nm1 * D_N - B_Nm1 * C_N) * D_N) * hplu1 -
      ((A_Nm1 * B_N - A_N * B_Nm1) * (A_Nm1 * D_N - B_Nm1 * C_N) * M_DelNp1_full) * hjacB
  have hAB_BA' : A_Nm1 * B_N - A_N * B_Nm1 ≠ 0 := fun h0 ↦ hAB_BA (by linear_combination h0)
  have hscale_ne : scale ≠ 0 := by
    dsimp only [scale]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hAB_BA' hAD_BC) hDelNp1)
      hDel22_N)
  have hden_w_ne : den_w ≠ 0 := by rw [hden_eq]; exact mul_ne_zero hscale_ne hB_Np1
  have hQ_ne : Q ≠ 0 := mul_ne_zero hAD_BC hAB_Np1
  have hs : sig_Np1_N = (lam (M + 1) * P) / (lam (M + 2) * Q) := by
    dsimp only [sig_Np1_N, P, Q]; ring
  have hB_Nm1' : B_Nm1 ≠ 0 := hB_Nm1
  have hB_N' : B_N ≠ 0 := hB_N
  have hD_N' : D_N ≠ 0 := hD_N
  have hden_lhs : lam (M + 2) * sig_Np1_N * (C_N / D_N - A_Nm1 / B_Nm1) +
      lam (M + 1) * (A_Nm1 / B_Nm1 - A_N / B_N) =
      (lam (M + 1) * den_w) / (Q * B_Nm1 * B_N * D_N) := by
    rw [hs]; dsimp only [den_w]
    field_simp [hlamNp1, hQ_ne, hD_N', hB_Nm1', hB_N']
  rw [hden_lhs]
  exact div_ne_zero (mul_ne_zero hlamN hden_w_ne)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hQ_ne hB_Nm1) hB_N) hD_N)

private lemma wRatio_sub_ne_zero {w0 w1 w2 : ℝ}
    (hw0 : 1 - w0 ^ 2 ≠ 0) (hw10 : w1 - w0 ≠ 0) (hw20 : w2 - w0 ≠ 0) (hw12 : w1 - w2 ≠ 0) :
    (1 - w0 * w2) / (w2 - w0) - (1 - w0 * w1) / (w1 - w0) ≠ 0 := by
  have heq : (1 - w0 * w2) / (w2 - w0) - (1 - w0 * w1) / (w1 - w0) =
      ((1 - w0 ^ 2) * (w1 - w2)) / ((w2 - w0) * (w1 - w0)) := by
    field_simp [hw20, hw10]; ring
  rw [heq]
  exact div_ne_zero (mul_ne_zero hw0 hw12) (mul_ne_zero hw20 hw10)

private lemma div_sub_div_ne_zero' {a b c d : ℝ}
    (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d - b * c ≠ 0) : a / b - c / d ≠ 0 := by
  intro h0
  apply h
  rw [div_sub_div _ _ hb hd, div_eq_zero_iff] at h0
  linear_combination h0.resolve_right (mul_ne_zero hb hd)

/-- Base case `N = 3` (`\eqref{w13}`): `gxWSeq 2 lam a b 2 = A_3 / B_3`. -/
theorem gxWSeq_base_three (lam a b : ℕ → ℝ)
    (hlam0 : lam 0 ≠ 0) (hlam1 : lam 1 ≠ 0) (hlam2 : lam 2 ≠ 0) (hb0 : b 0 ≠ 0)
    (ha0 : a 0 ^ 2 - 1 ≠ 0) (ha01 : a 1 - a 0 ≠ 0) (ha02 : a 2 - a 0 ≠ 0)
    (hd1 : lam 1 * b 0 - lam 0 * b 1 ≠ 0) (hDel3 : gxDelta 3 lam a b ≠ 0)
    (hB2 : gxMinorB 2 (by omega) lam a b ≠ 0)
    (hD2 : gxMinorD 2 (by omega) lam a b ≠ 0)
    (hB3 : gxMinorB 3 (by omega) lam a b ≠ 0)
    (hw1_sq : gxMinorB 2 (by omega) lam a b ^ 2 - gxMinorA 2 lam a b ^ 2 ≠ 0)
    (hAB_Np1 : gxMinorA 2 lam a b * gxMinorB 3 (by omega) lam a b -
      gxMinorB 2 (by omega) lam a b * gxMinorA 3 lam a b ≠ 0) :
    gxWSeq 2 lam a b 2 = gxMinorA 3 lam a b / gxMinorB 3 (by omega) lam a b := by
  have hB2' : lam 1 * b 1 - lam 0 * b 0 ≠ 0 := by rwa [← gxMinorB_two_eq lam a b]
  have hD2' : lam 2 * b 2 - lam 0 * b 0 ≠ 0 := by rwa [← gxMinorD_two_eq lam a b]
  have hw0 : gxWSeq 0 lam a b 0 = gxMinorA 1 lam a b / gxMinorB 1 (by omega) lam a b :=
    gxWSeq_base_one lam a b
  obtain ⟨hden1, hw1_val⟩ := gxWSeq_one_eq lam a b 1 hlam0 hb0 ha0 ha01 hB2'
  obtain ⟨hden2, hw2_val⟩ := gxWSeq_one_eq lam a b 2 hlam0 hb0 ha0 ha02 hD2'
  have hw1 : gxWSeq 1 lam a b 1 = gxMinorA 2 lam a b / gxMinorB 2 (by omega) lam a b := by
    rw [hw1_val, gxMinorA_two_eq, gxMinorB_two_eq]
  have hw2 : gxWSeq 1 lam a b 2 =
      gxMinorC 2 (by omega) lam a b / gxMinorD 2 (by omega) lam a b := by
    rw [hw2_val, gxMinorC_two_eq, gxMinorD_two_eq]
  have hsig : gxSigmaSeq 1 lam a b 2 = gxDetSigma 0 lam a b :=
    gxSigmaSeq_base_three lam a b hlam0 hlam1 hlam2 hb0 ha0 ha01 ha02 hd1 hDel3
  have hb1_ne : gxBSeq 1 lam a b 1 ≠ 0 := by
    simp only [gxBSeq_succ, gxBSeq_zero, gxASeq_zero, bianchiB12_def]
    exact div_ne_zero (mul_ne_zero hd1 (gxDarbouxC_ne_zero ha0)) (mul_ne_zero hlam0 ha01)
  have hw0_sq : gxWSeq 0 lam a b 0 ^ 2 - 1 ≠ 0 := by rw [gxWSeq_zero]; exact ha0
  have hw1_sq' : gxWSeq 1 lam a b 1 ^ 2 - 1 ≠ 0 := by
    rw [hw1, div_pow, div_sub_one (pow_ne_zero 2 hB2)]
    exact div_ne_zero (fun h ↦ hw1_sq (by linear_combination -h)) (pow_ne_zero 2 hB2)
  have hB1_eq : gxMinorB 1 (by omega) lam a b = 1 := gxMinorB_one_eq lam a b
  have hB1 : gxMinorB 1 (by omega) lam a b ≠ 0 := by rw [hB1_eq]; exact one_ne_zero
  have hAD0 : gxMinorA 1 lam a b * gxMinorD 2 (by omega) lam a b -
      gxMinorB 1 (by omega) lam a b * gxMinorC 2 (by omega) lam a b ≠ 0 := by
    rw [gxMinorA_one_eq, hB1_eq, gxMinorC_two_eq, gxMinorD_two_eq]
    convert mul_ne_zero (mul_ne_zero hlam0 hb0) ha02 using 1; ring
  have hAB0 : gxMinorA 1 lam a b * gxMinorB 2 (by omega) lam a b -
      gxMinorB 1 (by omega) lam a b * gxMinorA 2 lam a b ≠ 0 := by
    rw [gxMinorA_one_eq, hB1_eq, gxMinorA_two_eq, gxMinorB_two_eq]
    convert mul_ne_zero (mul_ne_zero hlam0 hb0) ha01 using 1; ring
  have hDel22_eq : gxDeltaDel22 1 lam a b ⟨1, by omega⟩ (Fin.last 2) (0 : Fin 3) ⟨1, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
      (Fin.lt_def.mpr Nat.zero_lt_one) = lam 0 * b 0 := by
    rw [gxDeltaDel22_def, Matrix.det_fin_one, Matrix.submatrix_apply, gxDeltaMat_apply,
      gxDeltaEntry_def, del2_apply, del2_apply]
    simp [Fin.succAbove, Fin.pred]
  have hDel22_0 : gxDeltaDel22 1 lam a b ⟨1, by omega⟩ (Fin.last 2) (0 : Fin 3) ⟨1, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
      (Fin.lt_def.mpr Nat.zero_lt_one) ≠ 0 := by rw [hDel22_eq]; exact mul_ne_zero hlam0 hb0
  have ha12_diff : gxASeq 1 lam a b 2 - gxASeq 1 lam a b 1 ≠ 0 := by
    rw [gxASeq_eq_wRatio 0 lam a b 2 hw0_sq hden2, gxASeq_eq_wRatio 0 lam a b 1 hw0_sq hden1,
      hw0, hw1, hw2]
    have hCB : gxMinorC 2 (by omega) lam a b * gxMinorB 2 (by omega) lam a b -
        gxMinorA 2 lam a b * gxMinorD 2 (by omega) lam a b ≠ 0 := by
      rw [appendix_jac_1 1 lam a b, hDel22_eq]; exact mul_ne_zero hDel3 (mul_ne_zero hlam0 hb0)
    refine wRatio_sub_ne_zero ?_
      (div_sub_div_ne_zero' hB2 hB1 fun h ↦ hAB0 (by linear_combination -h))
      (div_sub_div_ne_zero' hD2 hB1 fun h ↦ hAD0 (by linear_combination -h))
      (div_sub_div_ne_zero' hB2 hD2 fun h ↦ hCB (by linear_combination -h))
    rw [gxMinorA_one_eq, hB1_eq, div_one]; exact fun h ↦ ha0 (by linear_combination -h)
  have hsig_comm : gxDetSigma 0 lam a b =
      (lam 1 * (gxMinorA 1 lam a b * gxMinorB 2 (by omega) lam a b -
          gxMinorA 2 lam a b * gxMinorB 1 (by omega) lam a b) *
        (gxMinorC 2 (by omega) lam a b * gxMinorB 3 (by omega) lam a b -
          gxMinorA 3 lam a b * gxMinorD 2 (by omega) lam a b)) /
      (lam 2 * (gxMinorA 1 lam a b * gxMinorD 2 (by omega) lam a b -
          gxMinorB 1 (by omega) lam a b * gxMinorC 2 (by omega) lam a b) *
        (gxMinorA 2 lam a b * gxMinorB 3 (by omega) lam a b -
          gxMinorB 2 (by omega) lam a b * gxMinorA 3 lam a b)) := by
    rw [gxDetSigma_def, mul_comm (gxMinorC 2 _ lam a b) (gxMinorB 1 _ lam a b)]
  rw [gxWSeq_recurrence 0 2 lam a b hlam1 hb1_ne hw0_sq hw1_sq' hden1 hden2 ha12_diff,
    hw0, hw1, hw2, hsig, hsig_comm]
  exact theorem1_step_w 0 lam a b hlam1 hlam2 hB1 hB2 hD2 hB3
    hAD0 hAB0 hAB_Np1 hDel3 hDel22_0

end BianchiSequence

end Papers.arxiv_2301_02495
