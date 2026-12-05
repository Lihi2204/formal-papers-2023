module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac M. Sonin, "Symmetric Case of Locks,
   Bombs and Testing Model", arXiv:2307.01810 (v1), https://arxiv.org/abs/2307.01810. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01810.OptimalStrategy
public import Papers.arxiv_2307_01810.RatioMonotonicity

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric LBT Model: Lemma 6 and Theorem 1

This module completes Section 4 of Isaac M. Sonin's
*"Symmetric Case of Locks, Bombs and Testing Model"* (`arXiv:2307.01810v1`):

- **Lemma 6 (`\label{Lem6}`, `main.tex:1082-1087, 1331-1343`)**:
  - Necessary bounds on optimal allocations across opposite-sign boxes:
    `lem6_optimal_diff_le_advLevel` ($i - j \le d(x)$), `lem6_optimal_diff_ge_pred_of_strict`
    ($j \ge 1 \implies i - j \ge d(x) - 1$ when $r(x)(1 - p)^{d(x) - 1} > 1$), and
    `lem6_ge_one_of_le_bombs` ($x \le m \implies 1 \le i$).
  - Case-1 literal disproofs of the unguarded edge cases: `lem6_tie_literal_disproof` (when
    $r(x)(1 - p)^{d(x) - 1} = 1$, optimal $i - j = d(x) - 2$ occurs) and
    `lem6_small_m_literal_disproof` (when $m < x$, optimal $j = 0$ allows $i = 0$).
- **Theorem 1 (`\label{th:1}`, `\ref{vm0}`, `\ref{vmx}`, `\ref{vm}`)**:
  - `symCondValue` ($v(x, m)$) and `symValue` ($v(m)$).
  - Optimality and value formulas for $x \in \{0, n\}$ (`thm1_a_optimal`, `thm1_a_value`),
    $0 < x < n$ (`thm1_b_optimal`, `thm1_b_value`), and global prior $\pi_*$
    (`thm1_c_optimal`, `thm1_c_value`).
  - Case-1 literal disproof of the extra $e^+$ factor printed in `(\ref{vmx})`
    (`thm1_b_vmx_literal_disproof`).

## Main declarations

- `Papers.arxiv_2307_01810.lem6_optimal_diff_le_advLevel`,
  `Papers.arxiv_2307_01810.lem6_optimal_diff_ge_pred_of_strict`,
  `Papers.arxiv_2307_01810.lem6_ge_one_of_le_bombs`,
  `Papers.arxiv_2307_01810.lem6_tie_literal_disproof`,
  `Papers.arxiv_2307_01810.lem6_small_m_literal_disproof`.
- `Papers.arxiv_2307_01810.symCondValue`, `Papers.arxiv_2307_01810.symValue`,
  `Papers.arxiv_2307_01810.thm1_a_optimal`, `Papers.arxiv_2307_01810.thm1_a_value`,
  `Papers.arxiv_2307_01810.thm1_b_optimal`, `Papers.arxiv_2307_01810.thm1_b_value`,
  `Papers.arxiv_2307_01810.thm1_c_optimal`, `Papers.arxiv_2307_01810.thm1_c_value`,
  `Papers.arxiv_2307_01810.thm1_b_vmx_literal_disproof`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.01810v1`):

- Lemma 6 (`\label{Lem6}`, `main.tex:1082-1087, 1331-1343`): `lem6_*`.
- Theorem 1: `symCondValue`,
  `symValue`, `thm1_a_*`, `thm1_b_*`, `thm1_c_*`.

## Formalization Notes

1. In Lemma 6 (`main.tex:1082-1087`), the claim $j \ge 1 \implies i - j \ge d - 1$ requires
   $r(x)(1 - p)^{d(x) - 1} > 1$ (noted at `main.tex:1341`, refuted without it by
   `lem6_tie_literal_disproof`), and $j = 0 \implies i \ge 1$ requires $m \ge x$
   (refuted for $m < x$ by `lem6_small_m_literal_disproof`).
2. In Theorem 1(b), `(\ref{vmx})` (`main.tex:1037`) contains a spurious factor $e^+$ in
   $e^+(n - x - e^+)p(l^+)$; the proof at `main.tex:1113` gives $(n - x - e^+)p(l^+)$, as
   verified by `thm1_b_vmx_literal_disproof`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_01810

section Lemma6AndCounterexamples

private lemma sym_transfer_posteriors {n k : ℕ} (hk : k < n) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (s : Signal n)
    (hx0 : 0 < minusCount s) (hxn : minusCount s < n)
    {r_box t_box : Fin n} (hr_s : s r_box = false) (ht_s : s t_box = true) :
    posteriorUnlocked (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) r_box s =
        keyRatio n k a b (minusCount s) * pPlus n k a b (minusCount s) ∧
      posteriorUnlocked (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) t_box s =
        pPlus n k a b (minusCount s) := by
  have ha0 : a ∈ Set.Icc 0 1 := ⟨ha.1.le, ha.2.le⟩
  have hb0 : b ∈ Set.Icc 0 1 := ⟨hb.1.le, hb.2.le⟩
  refine ⟨?_, lem2_pPlus_eq_posteriorUnlocked hk.le a b ha0 hb0 t_box s ht_s⟩
  rw [lem2_pMinus_eq_posteriorUnlocked hk.le a b ha0 hb0 r_box s hr_s,
    lem2_pMinus_eq_keyRatio_mul_pPlus hk hx0 hxn ha hb]

private lemma transfer_true_to_false_diff {n k m : ℕ} (hk : k < n) {a b : ℝ} (p : ℝ)
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (s : Signal n)
    (hx0 : 0 < minusCount s) (hxn : minusCount s < n) (u : Alloc n m)
    {r_box t_box : Fin n} (hr_s : s r_box = false) (ht_s : s t_box = true)
    (hne : t_box ≠ r_box) (ht_pos : 1 ≤ (u.1 t_box : ℕ)) :
    symSignalDamage hk.le a b p s
        (fun i ↦ ((transferAlloc u t_box r_box hne ht_pos).1 i : ℕ)) -
        symSignalDamage hk.le a b p s (fun i ↦ (u.1 i : ℕ)) =
      pPlus n k a b (minusCount s) * p *
        (keyRatio n k a b (minusCount s) * (1 - p) ^ (u.1 r_box : ℕ) -
          (1 - p) ^ ((u.1 t_box : ℕ) - 1)) := by
  have hdiff := symSignalDamage_transferAlloc_sub hk.le a b p s u t_box r_box hne ht_pos
  obtain ⟨hαr, hαt⟩ := sym_transfer_posteriors hk ha hb s hx0 hxn hr_s ht_s
  have hp_t : explosionProb p ((u.1 t_box : ℕ) - 1) - explosionProb p (u.1 t_box : ℕ) =
      -(p * (1 - p) ^ ((u.1 t_box : ℕ) - 1)) := by
    have hsub := explosionProb_diff p ((u.1 t_box : ℕ) - 1)
    rw [show (u.1 t_box : ℕ) - 1 + 1 = (u.1 t_box : ℕ) by omega] at hsub
    linarith
  have hp_r : explosionProb p ((u.1 r_box : ℕ) + 1) - explosionProb p (u.1 r_box : ℕ) =
      p * (1 - p) ^ (u.1 r_box : ℕ) := explosionProb_diff p _
  rw [hdiff, hαr, hαt, hp_t, hp_r]
  ring

/-- **Lemma 6, upper bound** (`\label{Lem6}`, `main.tex:1085-1086`):
for $1 \le k < n$, $a, b \in (0, 1)$, $a + b > 1$, $0 < p < 1$, and $0 < N(s) < n$, any optimal
allocation at $s$ satisfies $u_{r} \le u_{t} + d(N(s))$ whenever $s_r = 0$ and $s_t = 1$. -/
theorem lem6_optimal_diff_le_advLevel {n k m : ℕ} (_hk1 : 1 ≤ k) (hk : k < n) {a b p : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (_hab : 1 < a + b) (hp0 : 0 < p) (hp1 : p < 1)
    (s : Signal n) (hx0 : 0 < minusCount s) (hxn : minusCount s < n)
    (u : Alloc n m) (hopt : IsOptimalAt hk.le a b p s u)
    {r_box t_box : Fin n} (hr_s : s r_box = false) (ht_s : s t_box = true) :
    (u.1 r_box : ℕ) ≤ (u.1 t_box : ℕ) + advLevel n k a b p (minusCount s) := by
  by_contra hlt
  set d := advLevel n k a b p (minusCount s)
  have hgt : (u.1 t_box : ℕ) + d + 1 ≤ (u.1 r_box : ℕ) := by omega
  have hne : r_box ≠ t_box := fun h ↦ by subst h; simp [hr_s] at ht_s
  have hr_pos : 1 ≤ (u.1 r_box : ℕ) := by omega
  let v := transferAlloc u r_box t_box hne hr_pos
  rw [isOptimalAt_def] at hopt
  have hle := hopt v
  have hdiff := symSignalDamage_transferAlloc_sub hk.le a b p s u r_box t_box hne hr_pos
  obtain ⟨hαr, hαt⟩ := sym_transfer_posteriors hk ha hb s hx0 hxn hr_s ht_s
  have hpp_pos : 0 < pPlus n k a b (minusCount s) := pPlus_pos hk hx0 hxn ha hb
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hp_r : explosionProb p ((u.1 r_box : ℕ) - 1) - explosionProb p (u.1 r_box : ℕ) =
      -(p * (1 - p) ^ ((u.1 r_box : ℕ) - 1)) := by
    have hsub := explosionProb_diff p ((u.1 r_box : ℕ) - 1)
    rw [show (u.1 r_box : ℕ) - 1 + 1 = (u.1 r_box : ℕ) by omega] at hsub
    linarith
  have hp_t : explosionProb p ((u.1 t_box : ℕ) + 1) - explosionProb p (u.1 t_box : ℕ) =
      p * (1 - p) ^ (u.1 t_box : ℕ) := explosionProb_diff p _
  have hpow_eq : (1 - p) ^ ((u.1 r_box : ℕ) - 1) =
      (1 - p) ^ (u.1 t_box : ℕ) * (1 - p) ^ ((u.1 r_box : ℕ) - 1 - (u.1 t_box : ℕ)) := by
    rw [← pow_add]
    congr 1
    omega
  have hd_lt : keyRatio n k a b (minusCount s) *
      (1 - p) ^ ((u.1 r_box : ℕ) - 1 - (u.1 t_box : ℕ)) < 1 := by
    have hr_nn : 0 ≤ keyRatio n k a b (minusCount s) :=
      (keyRatio_pos hk hx0 hxn ha hb).le
    have hpow_le : (1 - p) ^ ((u.1 r_box : ℕ) - 1 - (u.1 t_box : ℕ)) ≤ (1 - p) ^ d :=
      pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    have hadv := advLevel_mul_pow_lt_one (n := n) (k := k) (x := minusCount s)
      (a := a) (b := b) hp0 hp1.le
    calc keyRatio n k a b (minusCount s) * (1 - p) ^ ((u.1 r_box : ℕ) - 1 - (u.1 t_box : ℕ))
        ≤ keyRatio n k a b (minusCount s) * (1 - p) ^ d :=
          mul_le_mul_of_nonneg_left hpow_le hr_nn
      _ < 1 := hadv
  have hdiff_val : symSignalDamage hk.le a b p s (fun i ↦ (v.1 i : ℕ)) -
        symSignalDamage hk.le a b p s (fun i ↦ (u.1 i : ℕ)) =
      pPlus n k a b (minusCount s) * p * (1 - p) ^ (u.1 t_box : ℕ) *
        (1 - keyRatio n k a b (minusCount s) *
          (1 - p) ^ ((u.1 r_box : ℕ) - 1 - (u.1 t_box : ℕ))) := by
    rw [hdiff, hαr, hαt, hp_r, hp_t, hpow_eq]
    ring
  have hpos : 0 < symSignalDamage hk.le a b p s (fun i ↦ (v.1 i : ℕ)) -
      symSignalDamage hk.le a b p s (fun i ↦ (u.1 i : ℕ)) := by
    rw [hdiff_val]
    exact mul_pos (mul_pos (mul_pos hpp_pos hp0) (pow_pos hq0 _)) (sub_pos.mpr hd_lt)
  linarith

/-- **Lemma 6, strict non-tie lower bound** (`\label{Lem6}`, `main.tex:1085-1086, 1340`):
when $r(x)(1 - p)^{d(x) - 1} > 1$ and a plus box receives $u_t \ge 1$ bombs in an optimal
allocation, any minus box satisfies $u_t + d(x) - 1 \le u_r$. -/
theorem lem6_optimal_diff_ge_pred_of_strict {n k m : ℕ} (hk1 : 1 ≤ k) (hk : k < n) {a b p : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hab : 1 < a + b) (hp0 : 0 < p) (hp1 : p < 1)
    (s : Signal n) (hx0 : 0 < minusCount s) (hxn : minusCount s < n)
    (hstrict : 1 < keyRatio n k a b (minusCount s) *
      (1 - p) ^ (advLevel n k a b p (minusCount s) - 1))
    (u : Alloc n m) (hopt : IsOptimalAt hk.le a b p s u)
    {r_box t_box : Fin n} (hr_s : s r_box = false) (ht_s : s t_box = true)
    (ht_pos : 1 ≤ (u.1 t_box : ℕ)) :
    (u.1 t_box : ℕ) + advLevel n k a b p (minusCount s) - 1 ≤ (u.1 r_box : ℕ) := by
  by_contra hlt
  set d := advLevel n k a b p (minusCount s)
  have hd1 : 1 ≤ d := advLevel_pos n k a b p (minusCount s)
  have hi_lt : (u.1 r_box : ℕ) + 2 ≤ (u.1 t_box : ℕ) + d := by omega
  have hne : t_box ≠ r_box := fun h ↦ by subst h; simp [ht_s] at hr_s
  let v := transferAlloc u t_box r_box hne ht_pos
  rw [isOptimalAt_def] at hopt
  have hle := hopt v
  have hdiff_val := transfer_true_to_false_diff hk p ha hb s hx0 hxn u hr_s ht_s hne ht_pos
  have hpp_pos : 0 < pPlus n k a b (minusCount s) := pPlus_pos hk hx0 hxn ha hb
  have hr_gt1 : 1 < keyRatio n k a b (minusCount s) :=
    lem2_keyRatio_gt_one_of_add_gt_one hk1 hk hx0 hxn ha hb hab
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hgap_pos : (1 - p) ^ ((u.1 t_box : ℕ) - 1) <
      keyRatio n k a b (minusCount s) * (1 - p) ^ (u.1 r_box : ℕ) := by
    rcases lt_or_ge (u.1 r_box : ℕ) ((u.1 t_box : ℕ) - 1) with hir | hir
    · have hpow_le : (1 - p) ^ ((u.1 t_box : ℕ) - 1) ≤ (1 - p) ^ (u.1 r_box : ℕ) :=
        pow_le_pow_of_le_one hq0.le hq1.le hir.le
      calc (1 - p) ^ ((u.1 t_box : ℕ) - 1)
          ≤ (1 - p) ^ (u.1 r_box : ℕ) := hpow_le
        _ < keyRatio n k a b (minusCount s) * (1 - p) ^ (u.1 r_box : ℕ) :=
            lt_mul_of_one_lt_left (pow_pos hq0 _) hr_gt1
    · have hdiff_le : (u.1 r_box : ℕ) - ((u.1 t_box : ℕ) - 1) ≤ d - 1 := by omega
      have hpow_split : (1 - p) ^ (u.1 r_box : ℕ) =
          (1 - p) ^ ((u.1 t_box : ℕ) - 1) *
            (1 - p) ^ ((u.1 r_box : ℕ) - ((u.1 t_box : ℕ) - 1)) := by
        rw [← pow_add]
        congr 1
        omega
      have hpow_ge : (1 - p) ^ (d - 1) ≤ (1 - p) ^ ((u.1 r_box : ℕ) - ((u.1 t_box : ℕ) - 1)) :=
        pow_le_pow_of_le_one hq0.le hq1.le hdiff_le
      have hmul_strict : 1 < keyRatio n k a b (minusCount s) *
          (1 - p) ^ ((u.1 r_box : ℕ) - ((u.1 t_box : ℕ) - 1)) :=
        hstrict.trans_le (mul_le_mul_of_nonneg_left hpow_ge (by linarith))
      rw [hpow_split]
      calc (1 - p) ^ ((u.1 t_box : ℕ) - 1)
          = (1 - p) ^ ((u.1 t_box : ℕ) - 1) * 1 := (mul_one _).symm
        _ < (1 - p) ^ ((u.1 t_box : ℕ) - 1) *
              (keyRatio n k a b (minusCount s) *
                (1 - p) ^ ((u.1 r_box : ℕ) - ((u.1 t_box : ℕ) - 1))) :=
            mul_lt_mul_of_pos_left hmul_strict (pow_pos hq0 _)
        _ = keyRatio n k a b (minusCount s) *
              ((1 - p) ^ ((u.1 t_box : ℕ) - 1) *
                (1 - p) ^ ((u.1 r_box : ℕ) - ((u.1 t_box : ℕ) - 1))) := by ring
  have hpos : 0 < symSignalDamage hk.le a b p s (fun i ↦ (v.1 i : ℕ)) -
      symSignalDamage hk.le a b p s (fun i ↦ (u.1 i : ℕ)) := by
    rw [hdiff_val]
    exact mul_pos (mul_pos hpp_pos hp0) (sub_pos.mpr hgap_pos)
  linarith

/-- **Lemma 6, minus-box positivity when $m \ge x$** (`\label{Lem6}`, `main.tex:1086`):
when $1 \le k < n$, $a + b > 1$, $0 < p < 1$, $0 < N(s) < n$, and $N(s) \le m$, any optimal
allocation places at least $1$ bomb in every minus box. -/
theorem lem6_ge_one_of_le_bombs {n k m : ℕ} (hk1 : 1 ≤ k) (hk : k < n) {a b p : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hab : 1 < a + b) (hp0 : 0 < p) (hp1 : p < 1)
    (s : Signal n) (hx0 : 0 < minusCount s) (hxn : minusCount s < n) (hm : minusCount s ≤ m)
    (u : Alloc n m) (hopt : IsOptimalAt hk.le a b p s u)
    {r_box : Fin n} (hr_s : s r_box = false) :
    1 ≤ (u.1 r_box : ℕ) := by
  by_contra hr0
  have hr_eq : (u.1 r_box : ℕ) = 0 := by omega
  have hplus0 : ∀ t_box : Fin n, s t_box = true → (u.1 t_box : ℕ) = 0 := by
    intro t_box ht_s
    by_contra ht_nz
    have ht_pos : 1 ≤ (u.1 t_box : ℕ) := by omega
    have hne : t_box ≠ r_box := fun h ↦ by subst h; simp [ht_s] at hr_s
    let v := transferAlloc u t_box r_box hne ht_pos
    have hle := isOptimalAt_def hk.le a b p s u |>.mp hopt v
    have hdiff_val := transfer_true_to_false_diff hk p ha hb s hx0 hxn u hr_s ht_s hne ht_pos
    have hpp_pos : 0 < pPlus n k a b (minusCount s) := pPlus_pos hk hx0 hxn ha hb
    have hr_gt1 : 1 < keyRatio n k a b (minusCount s) :=
      lem2_keyRatio_gt_one_of_add_gt_one hk1 hk hx0 hxn ha hb hab
    have hpow_le : (1 - p) ^ ((u.1 t_box : ℕ) - 1) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    rw [hr_eq, pow_zero, mul_one] at hdiff_val
    have hpos : 0 < symSignalDamage hk.le a b p s (fun i ↦ (v.1 i : ℕ)) -
        symSignalDamage hk.le a b p s (fun i ↦ (u.1 i : ℕ)) := by
      rw [hdiff_val]
      exact mul_pos (mul_pos hpp_pos hp0) (by linarith)
    linarith
  have hsum_minus : ∑ i : Fin n with s i = false, (u.1 i : ℕ) = m := by
    have htot := u.2
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ s i = false)] at htot
    have hzero : ∑ i : Fin n with ¬ s i = false, (u.1 i : ℕ) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false] at hi
      exact hplus0 i hi
    omega
  have hex_ge2 : ∃ r' : Fin n, s r' = false ∧ 2 ≤ (u.1 r' : ℕ) := by
    by_contra hno
    push Not at hno
    let Mset := Finset.univ.filter fun j : Fin n ↦ s j = false
    have hr_mem : r_box ∈ Mset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_s⟩
    have hle_sum : ∑ i ∈ Mset, (u.1 i : ℕ) ≤ ∑ _i ∈ Mset.erase r_box, 1 := by
      rw [← Finset.add_sum_erase Mset (fun i ↦ (u.1 i : ℕ)) hr_mem, hr_eq, zero_add]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact Nat.lt_succ_iff.mp (hno i (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2)
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hr_mem] at hle_sum
    have hM_card : Mset.card = minusCount s := (minusCount_def s).symm
    change ∑ i : Fin n with s i = false, (u.1 i : ℕ) ≤ Mset.card - 1 at hle_sum
    rw [hM_card] at hle_sum
    omega
  obtain ⟨r', hr's, hr'2⟩ := hex_ge2
  have hlem5 := lem5_optimal_diff_le_one hk ha hb hp0 hp1 s u hopt (hr's.trans hr_s.symm)
  omega

/-- **Lemma 6, tie-case literal disproof** (`\label{Lem6}`, `main.tex:1085-1086`):
without the strict non-tie condition $r(x)(1 - p)^{d(x) - 1} > 1$, an optimal allocation can have
$j \ge 1$ and $i - j = d(x) - 2 < d(x) - 1$. Witness: $n = 2, k = 1, a = b = 2/3, p = 1/2,
m = 3, x = 1$ ($r = 4, d = 3$), where $(i, j) = (2, 1)$ is optimal. -/
theorem lem6_tie_literal_disproof :
    ∃ (n k m : ℕ) (hk : k < n) (a b p : ℝ),
      1 ≤ k ∧ a ∈ Set.Ioo 0 1 ∧ b ∈ Set.Ioo 0 1 ∧ 1 < a + b ∧ 0 < p ∧ p < 1 ∧
      ∃ (s : Signal n) (u : Alloc n m) (r_box t_box : Fin n),
        0 < minusCount s ∧ minusCount s < n ∧ s r_box = false ∧ s t_box = true ∧
        IsOptimalAt hk.le a b p s u ∧ 1 ≤ (u.1 t_box : ℕ) ∧
        (u.1 r_box : ℕ) + 1 < (u.1 t_box : ℕ) + advLevel n k a b p (minusCount s) := by
  let s : Signal 2 := ![false, true]
  let u : Alloc 2 3 := ⟨![⟨2, by omega⟩, ⟨1, by omega⟩], by decide⟩
  have hk : (1 : ℕ) < 2 := by omega
  have ha : (2 / 3 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hs0 : s 0 = false := rfl
  have hs1 : s 1 = true := rfl
  have hmc : minusCount s = 1 := by rw [minusCount_def]; decide
  have hr_eq : keyRatio 2 1 (2 / 3) (2 / 3) 1 = 4 := by
    have h := lem2_keyRatio_eq_testQuality (n := 2) (x := 1) (by omega) zero_lt_one
      (by omega) ha ha
    rw [show (2 - 1 : ℕ) = 1 by rfl] at h
    rw [h, testQuality_def]
    norm_num
  have hd_eq : advLevel 2 1 (2 / 3) (2 / 3) (1 / 2) 1 = 3 := by
    refine advLevel_eq_of (by norm_num) (by norm_num) (by omega) ?_ ?_ <;>
      rw [hr_eq] <;> norm_num
  have hopt : IsOptimalAt hk.le (2 / 3) (2 / 3) (1 / 2) s u := by
    rw [isOptimalAt_def]
    intro v
    rw [lem4_symSignalDamage_eq hk ha ha (1 / 2) s (by omega) (by omega),
      lem4_symSignalDamage_eq hk ha ha (1 / 2) s (by omega) (by omega), hmc, hr_eq]
    refine mul_le_mul_of_nonneg_left ?_ (pPlus_pos hk (by omega) (by omega) ha ha).le
    have hsum : (v.1 0 : ℕ) + (v.1 1 : ℕ) = 3 := by simpa [Fin.sum_univ_two] using v.2
    have hflt_f : (Finset.univ.filter fun i : Fin 2 ↦ s i = false) = {0} := by decide
    have hflt_t : (Finset.univ.filter fun i : Fin 2 ↦ s i = true) = {1} := by decide
    simp only [hflt_f, hflt_t, Finset.sum_singleton, u, Matrix.cons_val_zero,
      Matrix.cons_val_one, explosionProb_def]
    have hv0_le : (v.1 0 : ℕ) ≤ 3 := by omega
    interval_cases h0 : (v.1 0 : ℕ)
    · have h1 : (v.1 1 : ℕ) = 3 := by omega
      rw [h1]; norm_num
    · have h1 : (v.1 1 : ℕ) = 2 := by omega
      rw [h1]; norm_num
    · have h1 : (v.1 1 : ℕ) = 1 := by omega
      rw [h1]
    · have h1 : (v.1 1 : ℕ) = 0 := by omega
      rw [h1]; norm_num
  refine ⟨2, 1, 3, hk, 2 / 3, 2 / 3, 1 / 2, le_rfl, ha, ha, by norm_num, by norm_num, by norm_num,
    s, u, 0, 1, by omega, by omega, hs0, hs1, hopt, by decide, ?_⟩
  rw [hmc, hd_eq]
  simp [u]

/-- **Lemma 6, small-$m$ literal disproof** (`\label{Lem6}`, `main.tex:1086`):
without $m \ge x$, an optimal allocation can satisfy $j = 0$ and $i = 0 < 1$. Witness:
$n = 3, k = 1, a = b = 2/3, p = 1/2, m = 1, x = 2$, with $u = (1, 0, 0)$. -/
theorem lem6_small_m_literal_disproof :
    ∃ (n k m : ℕ) (hk : k < n) (a b p : ℝ),
      1 ≤ k ∧ a ∈ Set.Ioo 0 1 ∧ b ∈ Set.Ioo 0 1 ∧ 1 < a + b ∧ 0 < p ∧ p < 1 ∧
      ∃ (s : Signal n) (u : Alloc n m) (r_box t_box : Fin n),
        0 < minusCount s ∧ minusCount s < n ∧ s r_box = false ∧ s t_box = true ∧
        IsOptimalAt hk.le a b p s u ∧ (u.1 t_box : ℕ) = 0 ∧ (u.1 r_box : ℕ) = 0 := by
  let s : Signal 3 := ![false, false, true]
  let u : Alloc 3 1 := ⟨![⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩], by decide⟩
  have hk : (1 : ℕ) < 3 := by omega
  have ha : (2 / 3 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hs1 : s 1 = false := rfl
  have hs2 : s 2 = true := rfl
  have hmc : minusCount s = 2 := by rw [minusCount_def]; decide
  have hr_gt1 : 1 < keyRatio 3 1 (2 / 3) (2 / 3) 2 :=
    lem2_keyRatio_gt_one_of_add_gt_one le_rfl hk (by omega) (by omega) ha ha (by norm_num)
  have hopt : IsOptimalAt hk.le (2 / 3) (2 / 3) (1 / 2) s u := by
    rw [isOptimalAt_def]
    intro v
    rw [lem4_symSignalDamage_eq hk ha ha (1 / 2) s (by omega) (by omega),
      lem4_symSignalDamage_eq hk ha ha (1 / 2) s (by omega) (by omega), hmc]
    refine mul_le_mul_of_nonneg_left ?_ (pPlus_pos hk (by omega) (by omega) ha ha).le
    have hflt_f : (Finset.univ.filter fun i : Fin 3 ↦ s i = false) = {0, 1} := by decide
    have hflt_t : (Finset.univ.filter fun i : Fin 3 ↦ s i = true) = {2} := by decide
    have hsum : (v.1 0 : ℕ) + (v.1 1 : ℕ) + (v.1 2 : ℕ) = 1 := by
      simpa [Fin.sum_univ_three, add_assoc] using v.2
    rw [hflt_f, hflt_t]
    simp only [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
      Finset.sum_singleton, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, explosionProb_zero, explosionProb_one, add_zero]
    have hcases :
        ((v.1 0 : ℕ) = 1 ∧ (v.1 1 : ℕ) = 0 ∧ (v.1 2 : ℕ) = 0) ∨
        ((v.1 0 : ℕ) = 0 ∧ (v.1 1 : ℕ) = 1 ∧ (v.1 2 : ℕ) = 0) ∨
        ((v.1 0 : ℕ) = 0 ∧ (v.1 1 : ℕ) = 0 ∧ (v.1 2 : ℕ) = 1) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · rw [h0, h1, h2]; simp [explosionProb_zero, explosionProb_one]
    · rw [h0, h1, h2]; simp [explosionProb_zero, explosionProb_one]
    · rw [h0, h1, h2]; simp [explosionProb_zero, explosionProb_one]; linarith
  refine ⟨3, 1, 1, hk, 2 / 3, 2 / 3, 1 / 2, le_rfl, ha, ha, by norm_num, by norm_num, by norm_num,
    s, u, 1, 2, by omega, by omega, hs1, hs2, hopt, by decide, by decide⟩

end Lemma6AndCounterexamples

section Theorem1OptimalityAndValues

private lemma concave_explosionProb_lagrange {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (uStar : ℕ) (hup : p * (1 - p) ^ uStar ≤ lam)
    (hdown : 1 ≤ uStar → lam ≤ p * (1 - p) ^ (uStar - 1)) :
    ∀ u : ℕ, explosionProb p u - lam * (u : ℝ) ≤
      explosionProb p uStar - lam * (uStar : ℝ) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hstep_ge : ∀ t : ℕ,
      explosionProb p (uStar + t) - lam * ((uStar + t : ℕ) : ℝ) ≤
        explosionProb p uStar - lam * (uStar : ℝ) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hdiff := explosionProb_diff p (uStar + t)
      have hpow : (1 - p) ^ (uStar + t) ≤ (1 - p) ^ uStar :=
        pow_le_pow_of_le_one hq0 hq1 (Nat.le_add_right uStar t)
      have hle_lam : p * (1 - p) ^ (uStar + t) ≤ lam :=
        (mul_le_mul_of_nonneg_left hpow hp0).trans hup
      have hcast : ((uStar + t + 1 : ℕ) : ℝ) = ((uStar + t : ℕ) : ℝ) + 1 := by
        push_cast; ring
      rw [show uStar + (t + 1) = (uStar + t) + 1 by omega, hcast]
      linarith
  have hstep_le : ∀ t : ℕ, t ≤ uStar →
      explosionProb p (uStar - t) - lam * ((uStar - t : ℕ) : ℝ) ≤
        explosionProb p uStar - lam * (uStar : ℝ) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ht1 : 1 ≤ uStar := by omega
      have hsub : uStar - (t + 1) + 1 = uStar - t := by omega
      have hdiff := explosionProb_diff p (uStar - (t + 1))
      rw [hsub] at hdiff
      have hpow : (1 - p) ^ (uStar - 1) ≤ (1 - p) ^ (uStar - (t + 1)) :=
        pow_le_pow_of_le_one hq0 hq1 (by omega)
      have hge_lam : lam ≤ p * (1 - p) ^ (uStar - (t + 1)) :=
        (hdown ht1).trans (mul_le_mul_of_nonneg_left hpow hp0)
      have hcast : ((uStar - t : ℕ) : ℝ) = ((uStar - (t + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hsub.symm
      have ih' := ih (by omega)
      rw [hcast] at ih'
      linarith
  intro u
  rcases le_or_gt uStar u with hge | hlt
  · simpa [Nat.add_sub_cancel' hge] using hstep_ge (u - uStar)
  · simpa [Nat.sub_sub_self hlt.le] using hstep_le (uStar - u) (by omega)

/-- Conditional optimal value function $v(x, m)$ (`\ref{vm0}` and repaired `\ref{vmx}`). -/
noncomputable def symCondValue (n k : ℕ) (a b p : ℝ) (x m : ℕ) : ℝ :=
  if x = 0 ∨ x = n then
    ((n - k : ℕ) : ℝ) / n *
      (((m % n : ℕ) : ℝ) * explosionProb p (m / n + 1) +
        ((n - m % n : ℕ) : ℝ) * explosionProb p (m / n))
  else
    let T := uapTuple n x (advLevel n k a b p x) m
    pMinus n k a b x *
        (((x - T.eMinus : ℕ) : ℝ) * explosionProb p T.lMinus +
          (T.eMinus : ℝ) * explosionProb p (T.lMinus + 1)) +
      pPlus n k a b x *
        (((n - x - T.ePlus : ℕ) : ℝ) * explosionProb p T.lPlus +
          (T.ePlus : ℝ) * explosionProb p (T.lPlus + 1))

lemma symCondValue_def (n k : ℕ) (a b p : ℝ) (x m : ℕ) :
    symCondValue n k a b p x m =
      if x = 0 ∨ x = n then
        ((n - k : ℕ) : ℝ) / n *
          (((m % n : ℕ) : ℝ) * explosionProb p (m / n + 1) +
            ((n - m % n : ℕ) : ℝ) * explosionProb p (m / n))
      else
        let T := uapTuple n x (advLevel n k a b p x) m
        pMinus n k a b x *
            (((x - T.eMinus : ℕ) : ℝ) * explosionProb p T.lMinus +
              (T.eMinus : ℝ) * explosionProb p (T.lMinus + 1)) +
          pPlus n k a b x *
            (((n - x - T.ePlus : ℕ) : ℝ) * explosionProb p T.lPlus +
              (T.ePlus : ℝ) * explosionProb p (T.lPlus + 1)) := by
  rw [symCondValue]

/-- Total optimal expected damage $v(m) = \sum_{x=0}^n g_{n,k}(x) v(x, m)$ (`\ref{vm}`). -/
noncomputable def symValue (n k : ℕ) (a b p : ℝ) (m : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (n + 1), poissonBinomProb n k a b x * symCondValue n k a b p x m

lemma symValue_def (n k : ℕ) (a b p : ℝ) (m : ℕ) :
    symValue n k a b p m =
      ∑ x ∈ Finset.range (n + 1), poissonBinomProb n k a b x * symCondValue n k a b p x m := by
  rw [symValue]

/-- **Theorem 1(a), optimality**: when $N(s) = 0$ or $N(s) = n$, the uniform
UAP allocation `uapStrategy` is optimal at $s$. -/
theorem thm1_a_optimal {n k m : ℕ} (hn : 0 < n) (hk : k ≤ n) {a b p : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Signal n) (hx : minusCount s = 0 ∨ minusCount s = n) :
    IsOptimalAt hk a b p s (uapStrategy n k hn a b p m s) := by
  rw [isOptimalAt_def]
  intro v
  rw [symSignalDamage_eq_zero_or_n hk ha hb p s hx,
    symSignalDamage_eq_zero_or_n hk ha hb p s hx]
  refine mul_le_mul_of_nonneg_left ?_
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  let lam : ℝ := p * (1 - p) ^ (m / n)
  have hbox : ∀ i : Fin n,
      explosionProb p (v.1 i : ℕ) - lam * ((v.1 i : ℕ) : ℝ) ≤
        explosionProb p ((uapStrategy n k hn a b p m s).1 i : ℕ) -
          lam * (((uapStrategy n k hn a b p m s).1 i : ℕ) : ℝ) := by
    intro i
    rw [uapStrategy_apply, uapCount_def]
    let rk : ℕ :=
      if s i = false then
        (Finset.univ.filter (fun j : Fin n ↦ s j = false) |>.filter (· < i)).card
      else (Finset.univ.filter (fun j : Fin n ↦ s j = true) |>.filter (· < i)).card
    have hu_eq : (if s i = false then
          if (Finset.univ.filter (fun j : Fin n ↦ s j = false) |>.filter (· < i)).card <
              (uapTuple n (minusCount s) (advLevel n k a b p (minusCount s)) m).eMinus
          then (uapTuple n (minusCount s) (advLevel n k a b p (minusCount s)) m).lMinus + 1
          else (uapTuple n (minusCount s) (advLevel n k a b p (minusCount s)) m).lMinus
        else
          if (Finset.univ.filter (fun j : Fin n ↦ s j = true) |>.filter (· < i)).card <
              (uapTuple n (minusCount s) (advLevel n k a b p (minusCount s)) m).ePlus
          then (uapTuple n (minusCount s) (advLevel n k a b p (minusCount s)) m).lPlus + 1
          else (uapTuple n (minusCount s) (advLevel n k a b p (minusCount s)) m).lPlus) =
        if rk < m % n then m / n + 1 else m / n := by
      rcases hx with h0 | hn_eq
      · have hsi : s i = true := by
          by_contra hsf
          have hsf' : s i = false := Bool.eq_false_iff.mpr hsf
          have hc : 0 < minusCount s := by
            rw [minusCount_def]
            exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsf'⟩⟩
          omega
        simp [rk, uapTuple_def, h0, hsi]
      · have hsi : s i = false := by
          by_contra hst
          have hst' : s i = true := Bool.eq_true_of_not_eq_false hst
          have hle : minusCount s ≤ n - 1 := by
            rw [minusCount_def]
            have hsub : (Finset.univ.filter fun j : Fin n ↦ s j = false) ⊆
                Finset.univ.erase i := by
              intro j hj
              rw [Finset.mem_filter] at hj
              refine Finset.mem_erase.mpr ⟨fun hij ↦ ?_, Finset.mem_univ _⟩
              subst hij; simp [hst'] at hj
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
              at hc
            exact hc
          omega
        simp [rk, uapTuple_def, hn_eq, hn.ne', hsi]
    dsimp only at hu_eq ⊢
    rw [hu_eq]
    split_ifs with hlt
    · refine concave_explosionProb_lagrange hp0 hp1 (m / n + 1) ?_ ?_ (v.1 i : ℕ)
      · exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ _)) hp0
      · intro _; simp [lam]
    · refine concave_explosionProb_lagrange hp0 hp1 (m / n) le_rfl (fun h1 ↦ ?_) (v.1 i : ℕ)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le _ _)) hp0
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hbox i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hv_sum : (∑ i : Fin n, ((v.1 i : ℕ) : ℝ)) = m := by exact_mod_cast v.2
  have hu_sum : (∑ i : Fin n, (((uapStrategy n k hn a b p m s).1 i : ℕ) : ℝ)) = m := by
    exact_mod_cast (uapStrategy n k hn a b p m s).2
  rw [hv_sum, hu_sum] at hsum
  linarith

/-- **Theorem 1(a), value formula (`\ref{vm0}`)** (`\label{th:1}`, `main.tex:1027`):
when $N(s) = 0$ or $N(s) = n$, the destruction at `uapStrategy` equals `symCondValue`. -/
theorem thm1_a_value {n k m : ℕ} (hn : 0 < n) (hk : k ≤ n) {a b p : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (s : Signal n)
    (hx : minusCount s = 0 ∨ minusCount s = n) :
    symSignalDamage hk a b p s (fun i ↦ ((uapStrategy n k hn a b p m s).1 i : ℕ)) =
      symCondValue n k a b p (minusCount s) m := by
  rw [symSignalDamage_eq_zero_or_n hk ha hb p s hx, symCondValue_def]
  have hcond : minusCount s = 0 ∨ minusCount s = n := hx
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
  congr 1
  simp_rw [uapStrategy_apply]
  let T := uapTuple n (minusCount s) (advLevel n k a b p (minusCount s)) m
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ s i = false)]
  have htrue_filt : (Finset.univ.filter fun i : Fin n ↦ ¬ s i = false) =
      (Finset.univ.filter fun i : Fin n ↦ s i = true) := by
    ext i; simp [Bool.not_eq_false]
  rw [htrue_filt]
  rcases hx with h0 | hn_eq
  · have hT : T = ⟨0, 0, m / n, m % n⟩ := by simp [T, uapTuple_def, h0]
    have hf : (Finset.univ.filter fun i : Fin n ↦ s i = false) = ∅ := by
      rw [← Finset.card_eq_zero, ← minusCount_def, h0]
    have heP : T.ePlus ≤ n - minusCount s := by
      rw [hT, h0, Nat.sub_zero]; exact (Nat.mod_lt m hn).le
    rw [hf, Finset.sum_empty, zero_add, sum_uapCount_explosionProb_true s T heP p, hT, h0,
      Nat.sub_zero]
  · have hT : T = ⟨m / n, m % n, 0, 0⟩ := by simp [T, uapTuple_def, hn_eq, hn.ne']
    have ht : (Finset.univ.filter fun i : Fin n ↦ s i = true) = ∅ := by
      rw [← Finset.card_eq_zero, card_filter_true_eq, hn_eq, Nat.sub_self]
    have heM : T.eMinus ≤ minusCount s := by rw [hT, hn_eq]; exact (Nat.mod_lt m hn).le
    rw [ht, Finset.sum_empty, add_zero, sum_uapCount_explosionProb_false s T heM p, hT, hn_eq]

/-- **Theorem 1(b), optimality** (`\label{th:1}`, `main.tex:1030-1031`):
for $k < n$, $a, b \in (0, 1)$, $a + b > 1$, $0 < p \le 1$, and $0 < N(s) < n$, the canonical
$d(N(s))$-UAP strategy `uapStrategy` is optimal at signal $s$. -/
theorem thm1_b_optimal {n k m : ℕ} (hk : k < n) {a b p : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ioo 0 1) (hab : 1 < a + b) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (s : Signal n) (hx0 : 0 < minusCount s) (hxn : minusCount s < n) :
    IsOptimalAt hk.le a b p s (uapStrategy n k hk.pos a b p m s) := by
  rw [isOptimalAt_def]
  intro v
  let x := minusCount s
  let d := advLevel n k a b p x
  let r := keyRatio n k a b x
  let T := uapTuple n x d m
  rw [lem4_symSignalDamage_eq hk ha hb p s hx0 hxn,
    lem4_symSignalDamage_eq hk ha hb p s hx0 hxn]
  refine mul_le_mul_of_nonneg_left ?_ (pPlus_pos hk hx0 hxn ha hb).le
  have hr_ge : 1 ≤ r * (1 - p) ^ (d - 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have hd1 : d = 1 := by
        refine advLevel_eq_of hp0 hp1 le_rfl ?_ ?_
        · rw [lem2_keyRatio_zero_locks hx0 hxn ha hb, pow_one]; linarith
        · rw [lem2_keyRatio_zero_locks hx0 hxn ha hb, Nat.sub_self, pow_zero, mul_one]
      rw [hd1, Nat.sub_self, pow_zero, mul_one]
      exact (lem2_keyRatio_zero_locks hx0 hxn ha hb).symm.le
    · exact one_le_advLevel_mul_pow_pred hk1 hk hx0 hxn ha hb hab hp0 hp1
  have hr_lt : r * (1 - p) ^ d < 1 := advLevel_mul_pow_lt_one hp0 hp1
  have hr_pos : 0 < r := keyRatio_pos hk hx0 hxn ha hb
  have hd1 : 1 ≤ d := advLevel_pos n k a b p x
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have htb : T.eMinus < x ∧ T.ePlus < n - x ∧ T.eMinus * T.ePlus = 0 ∧
      (m ≤ x * d → T.lPlus = 0 ∧ T.ePlus = 0 ∧
        (0 < T.eMinus → T.lMinus + 1 ≤ d) ∧ (T.eMinus = 0 → T.lMinus ≤ d)) ∧
      (x * d < m →
        (0 < T.ePlus → T.eMinus = 0 ∧ T.lMinus = T.lPlus + d) ∧
        (T.ePlus = 0 → 1 ≤ T.lPlus ∧
          (T.eMinus = 0 ∧ T.lMinus = T.lPlus + d ∨ T.lMinus + 1 = T.lPlus + d))) :=
    (uapTuple_bounds (n := n) (x := x) (d := d) (m := m) hk.pos hxn.le).2.2 hx0 hxn
  have hwith_lam : ∀ (lam : ℝ),
      (∀ i : Fin n, s i = false →
        r * p * (1 - p) ^ ((uapStrategy n k hk.pos a b p m s).1 i : ℕ) ≤ lam ∧
          (1 ≤ ((uapStrategy n k hk.pos a b p m s).1 i : ℕ) →
            lam ≤ r * p * (1 - p) ^ (((uapStrategy n k hk.pos a b p m s).1 i : ℕ) - 1))) →
      (∀ i : Fin n, s i = true →
        p * (1 - p) ^ ((uapStrategy n k hk.pos a b p m s).1 i : ℕ) ≤ lam ∧
          (1 ≤ ((uapStrategy n k hk.pos a b p m s).1 i : ℕ) →
            lam ≤ p * (1 - p) ^ (((uapStrategy n k hk.pos a b p m s).1 i : ℕ) - 1))) →
      r * ∑ i : Fin n with s i = false, explosionProb p (v.1 i : ℕ) +
          ∑ i : Fin n with s i = true, explosionProb p (v.1 i : ℕ) ≤
        r * ∑ i : Fin n with s i = false,
            explosionProb p ((uapStrategy n k hk.pos a b p m s).1 i : ℕ) +
          ∑ i : Fin n with s i = true,
            explosionProb p ((uapStrategy n k hk.pos a b p m s).1 i : ℕ) := by
    intro lam hF hT
    let uStar := uapStrategy n k hk.pos a b p m s
    have hbox : ∀ i : Fin n,
        (if s i = false then r else 1) * explosionProb p (v.1 i : ℕ) - lam * (v.1 i : ℕ) ≤
          (if s i = false then r else 1) * explosionProb p (uStar.1 i : ℕ) -
            lam * (uStar.1 i : ℕ) := by
      intro i
      cases hsi : s i
      · simp only [↓reduceIte]
        have hFi := hF i hsi
        have hup_i : p * (1 - p) ^ (uStar.1 i : ℕ) ≤ lam / r :=
          (le_div_iff₀' hr_pos).mpr (by linarith [hFi.1])
        have hdn_i : 1 ≤ (uStar.1 i : ℕ) → lam / r ≤ p * (1 - p) ^ ((uStar.1 i : ℕ) - 1) :=
          fun h1 ↦ (div_le_iff₀' hr_pos).mpr (by linarith [hFi.2 h1])
        have hlag := concave_explosionProb_lagrange hp0.le hp1 (uStar.1 i : ℕ) hup_i hdn_i
          (v.1 i : ℕ)
        have hmul := mul_le_mul_of_nonneg_left hlag hr_pos.le
        have hrne : r ≠ 0 := hr_pos.ne'
        calc r * explosionProb p (v.1 i : ℕ) - lam * (v.1 i : ℕ)
            = r * (explosionProb p (v.1 i : ℕ) - lam / r * (v.1 i : ℕ)) := by field_simp
          _ ≤ r * (explosionProb p (uStar.1 i : ℕ) - lam / r * (uStar.1 i : ℕ)) := hmul
          _ = r * explosionProb p (uStar.1 i : ℕ) - lam * (uStar.1 i : ℕ) := by field_simp
      · simp only [Bool.true_eq_false, ↓reduceIte, one_mul]
        have hTi := hT i hsi
        exact concave_explosionProb_lagrange hp0.le hp1 (uStar.1 i : ℕ) hTi.1 hTi.2 (v.1 i : ℕ)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hbox i
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hv_sum : (∑ i : Fin n, ((v.1 i : ℕ) : ℝ)) = m := by exact_mod_cast v.2
    have hu_sum : (∑ i : Fin n, ((uStar.1 i : ℕ) : ℝ)) = m := by exact_mod_cast uStar.2
    rw [hv_sum, hu_sum] at hsum
    have hsplit_sum : ∀ w : Fin n → ℕ,
        (∑ i : Fin n, (if s i = false then r else 1) * explosionProb p (w i)) =
          r * ∑ i : Fin n with s i = false, explosionProb p (w i) +
            ∑ i : Fin n with s i = true, explosionProb p (w i) := by
      intro w
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ s i = false)]
      have ht_filt : (Finset.univ.filter fun i : Fin n ↦ ¬ s i = false) =
          (Finset.univ.filter fun i : Fin n ↦ s i = true) := by
        ext i; simp [Bool.not_eq_false]
      have h1 : ∑ i : Fin n with s i = false,
            (if s i = false then r else 1) * explosionProb p (w i) =
          r * ∑ i : Fin n with s i = false, explosionProb p (w i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_filter] at hi
        simp [hi.2]
      have h2 : ∑ i : Fin n with ¬ s i = false,
            (if s i = false then r else 1) * explosionProb p (w i) =
          ∑ i : Fin n with s i = true, explosionProb p (w i) := by
        rw [ht_filt]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_filter] at hi
        simp [hi.2]
      rw [h1, h2]
    rw [hsplit_sum (fun i ↦ (v.1 i : ℕ)), hsplit_sum (fun i ↦ (uStar.1 i : ℕ))] at hsum
    linarith
  have hu_false : ∀ i : Fin n, s i = false →
      ((uapStrategy n k hk.pos a b p m s).1 i : ℕ) = T.lMinus + 1 ∨
        ((uapStrategy n k hk.pos a b p m s).1 i : ℕ) = T.lMinus := by
    intro i hsi
    rw [uapStrategy_apply, uapCount_def, ite_eq_left_iff.mpr fun h ↦ absurd hsi h]
    dsimp only
    change (if _ < T.eMinus then T.lMinus + 1 else T.lMinus) = T.lMinus + 1 ∨
      (if _ < T.eMinus then T.lMinus + 1 else T.lMinus) = T.lMinus
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hu_false_full : ∀ i : Fin n, s i = false →
      T.eMinus = 0 → ((uapStrategy n k hk.pos a b p m s).1 i : ℕ) = T.lMinus := by
    intro i hsi he0
    rw [uapStrategy_apply, uapCount_def, ite_eq_left_iff.mpr fun h ↦ absurd hsi h]
    dsimp only
    change (if _ < T.eMinus then T.lMinus + 1 else T.lMinus) = T.lMinus
    rw [he0]
    simp
  have hu_true : ∀ i : Fin n, s i = true →
      ((uapStrategy n k hk.pos a b p m s).1 i : ℕ) = T.lPlus + 1 ∨
        ((uapStrategy n k hk.pos a b p m s).1 i : ℕ) = T.lPlus := by
    intro i hsi
    rw [uapStrategy_apply, uapCount_def, ite_eq_right_iff.mpr fun h ↦ by simp [h] at hsi]
    dsimp only
    change (if _ < T.ePlus then T.lPlus + 1 else T.lPlus) = T.lPlus + 1 ∨
      (if _ < T.ePlus then T.lPlus + 1 else T.lPlus) = T.lPlus
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hu_true_full : ∀ i : Fin n, s i = true →
      T.ePlus = 0 → ((uapStrategy n k hk.pos a b p m s).1 i : ℕ) = T.lPlus := by
    intro i hsi he0
    rw [uapStrategy_apply, uapCount_def, ite_eq_right_iff.mpr fun h ↦ by simp [h] at hsi]
    dsimp only
    change (if _ < T.ePlus then T.lPlus + 1 else T.lPlus) = T.lPlus
    rw [he0]
    simp
  by_cases hm_le : m ≤ x * d
  · obtain ⟨hlp, hep, hl_pos_e, hl_zero_e⟩ := htb.2.2.2.1 hm_le
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hT0 : T = ⟨0, 0, 0, 0⟩ := by simp [T, uapTuple_def]
      refine hwith_lam (r * p) (fun i hsi ↦ ?_) (fun i hsi ↦ ?_)
      · have hui : ((uapStrategy n k hk.pos a b p 0 s).1 i : ℕ) = 0 := by
          rw [hu_false_full i hsi (by simp [hT0]), hT0]
        rw [hui, pow_zero, mul_one]
        exact ⟨le_rfl, fun h ↦ absurd h (lt_irrefl 0)⟩
      · have hui : ((uapStrategy n k hk.pos a b p 0 s).1 i : ℕ) = 0 := by
          rw [hu_true_full i hsi (by simp [hT0]), hT0]
        rw [hui, pow_zero, mul_one]
        have hpow1 : (1 - p) ^ (d - 1) ≤ 1 := pow_le_one₀ hq0 hq1
        have hr1 : 1 ≤ r := by nlinarith [hr_pos]
        exact ⟨le_mul_of_one_le_left hp0.le hr1, fun h ↦ absurd h (lt_irrefl 0)⟩
    · by_cases heM0 : T.eMinus = 0
      · have hl1 : 1 ≤ T.lMinus := by
          by_contra hl0
          have hsum : T.lMinus * x + T.eMinus + (T.lPlus * (n - x) + T.ePlus) = m :=
            uapTuple_sum (n := n) (x := x) (d := d) (m := m) hxn.le
          rw [heM0, hlp, hep] at hsum
          have : T.lMinus = 0 := by omega
          rw [this, zero_mul] at hsum
          omega
        have hl_le : T.lMinus - 1 ≤ d - 1 := by
          have := hl_zero_e heM0
          omega
        refine hwith_lam (r * p * (1 - p) ^ (T.lMinus - 1)) (fun i hsi ↦ ?_) (fun i hsi ↦ ?_)
        · rw [hu_false_full i hsi heM0]
          refine ⟨mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (by omega))
            (mul_nonneg hr_pos.le hp0.le), fun _ ↦ le_rfl⟩
        · rw [hu_true_full i hsi hep, hlp, pow_zero, mul_one]
          refine ⟨?_, fun h ↦ absurd h (lt_irrefl 0)⟩
          have hpow : (1 - p) ^ (d - 1) ≤ (1 - p) ^ (T.lMinus - 1) :=
            pow_le_pow_of_le_one hq0 hq1 hl_le
          have h1 : 1 ≤ r * (1 - p) ^ (T.lMinus - 1) :=
            hr_ge.trans (mul_le_mul_of_nonneg_left hpow hr_pos.le)
          nlinarith
      · have heM_pos : 0 < T.eMinus := Nat.pos_of_ne_zero heM0
        have hl_le : T.lMinus ≤ d - 1 := by have := hl_pos_e heM_pos; omega
        refine hwith_lam (r * p * (1 - p) ^ T.lMinus) (fun i hsi ↦ ?_) (fun i hsi ↦ ?_)
        · rcases hu_false i hsi with hui | hui <;> rw [hui]
          · refine ⟨mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hq0 hq1 (Nat.le_succ _)) (mul_nonneg hr_pos.le hp0.le),
              fun _ ↦ by simp⟩
          · refine ⟨le_rfl, fun h1 ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hq0 hq1 (Nat.sub_le _ _)) (mul_nonneg hr_pos.le hp0.le)⟩
        · rw [hu_true_full i hsi hep, hlp, pow_zero, mul_one]
          refine ⟨?_, fun h ↦ absurd h (lt_irrefl 0)⟩
          have hpow : (1 - p) ^ (d - 1) ≤ (1 - p) ^ T.lMinus :=
            pow_le_pow_of_le_one hq0 hq1 hl_le
          have h1 : 1 ≤ r * (1 - p) ^ T.lMinus :=
            hr_ge.trans (mul_le_mul_of_nonneg_left hpow hr_pos.le)
          nlinarith
  · have hm_gt : x * d < m := Nat.lt_of_not_ge hm_le
    obtain ⟨h_pos_p, h_zero_p⟩ := htb.2.2.2.2 hm_gt
    by_cases hep0 : T.ePlus = 0
    · obtain ⟨hlp1, hcases⟩ := h_zero_p hep0
      refine hwith_lam (r * p * (1 - p) ^ (T.lPlus + d - 1)) (fun i hsi ↦ ?_) (fun i hsi ↦ ?_)
      · rcases hcases with ⟨heM0, hlM_eq⟩ | hlM_eq
        · rw [hu_false_full i hsi heM0, hlM_eq]
          refine ⟨mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (by omega))
              (mul_nonneg hr_pos.le hp0.le),
            fun _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (by omega))
              (mul_nonneg hr_pos.le hp0.le)⟩
        · rcases hu_false i hsi with hui | hui <;> rw [hui]
          · rw [show T.lMinus + 1 = T.lPlus + d by omega]
            refine ⟨mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (Nat.sub_le _ _))
              (mul_nonneg hr_pos.le hp0.le), fun _ ↦ by simp⟩
          · rw [show T.lMinus = T.lPlus + d - 1 by omega]
            refine ⟨le_rfl, fun _ ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hq0 hq1 (Nat.sub_le _ _)) (mul_nonneg hr_pos.le hp0.le)⟩
      · rw [hu_true_full i hsi hep0]
        refine ⟨?_, fun _ ↦ ?_⟩
        · have h1 : (1 - p) ^ T.lPlus = (1 - p) ^ (T.lPlus - 1) * (1 - p) := by
            conv_lhs => rw [show T.lPlus = (T.lPlus - 1) + 1 by omega, pow_succ]
          have h2 : (1 - p) ^ (T.lPlus + d - 1) = (1 - p) ^ (d - 1) * (1 - p) ^ T.lPlus := by
            rw [← pow_add]; congr 1; omega
          rw [h2]
          nlinarith [mul_le_mul_of_nonneg_right hr_ge (pow_nonneg hq0 T.lPlus),
            show 0 ≤ p by exact hp0.le]
        · have h2 : (1 - p) ^ (T.lPlus + d - 1) = (1 - p) ^ d * (1 - p) ^ (T.lPlus - 1) := by
            rw [← pow_add]; congr 1; omega
          rw [h2]
          nlinarith [mul_le_mul_of_nonneg_right hr_lt.le (pow_nonneg hq0 (T.lPlus - 1)),
            show 0 ≤ p by exact hp0.le]
    · have hep_pos : 0 < T.ePlus := Nat.pos_of_ne_zero hep0
      obtain ⟨heM0, hlM_eq⟩ := h_pos_p hep_pos
      refine hwith_lam (p * (1 - p) ^ T.lPlus) (fun i hsi ↦ ?_) (fun i hsi ↦ ?_)
      · rw [hu_false_full i hsi heM0, hlM_eq]
        refine ⟨?_, fun _ ↦ ?_⟩
        · rw [show T.lPlus + d = d + T.lPlus by omega, pow_add]
          nlinarith [mul_le_mul_of_nonneg_right hr_lt.le (pow_nonneg hq0 T.lPlus)]
        · rw [show T.lPlus + d - 1 = (d - 1) + T.lPlus by omega, pow_add]
          nlinarith [mul_le_mul_of_nonneg_right hr_ge (pow_nonneg hq0 T.lPlus)]
      · rcases hu_true i hsi with hui | hui <;> rw [hui]
        · refine ⟨mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (Nat.le_succ _)) hp0.le,
            fun _ ↦ by simp⟩
        · refine ⟨le_rfl, fun _ ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (Nat.sub_le _ _)) hp0.le⟩

/-- **Theorem 1(b), value formula (repaired `\ref{vmx}`)** (`\label{th:1}`, `main.tex:1037, 1113`):
for $k < n$, $0 < N(s) < n$, and $a, b \in (0, 1)$, the destruction at `uapStrategy` equals
`symCondValue` (with coefficient $n - x - e^+$ rather than the typographical $e^+(n - x - e^+)$). -/
theorem thm1_b_value {n k m : ℕ} (hk : k < n) {a b : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ioo 0 1) (p : ℝ) (s : Signal n) (hx0 : 0 < minusCount s)
    (hxn : minusCount s < n) :
    symSignalDamage hk.le a b p s (fun i ↦ ((uapStrategy n k hk.pos a b p m s).1 i : ℕ)) =
      symCondValue n k a b p (minusCount s) m := by
  rw [lem4_symSignalDamage_eq hk ha hb p s hx0 hxn, symCondValue_def]
  have hnot : ¬ (minusCount s = 0 ∨ minusCount s = n) := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  simp_rw [uapStrategy_apply]
  have htb := (uapTuple_bounds (n := n) (x := minusCount s)
    (d := advLevel n k a b p (minusCount s)) (m := m) hk.pos hxn.le).2.2 hx0 hxn
  rw [sum_uapCount_explosionProb_false s _ htb.1.le p,
    sum_uapCount_explosionProb_true s _ htb.2.1.le p,
    mul_add, ← mul_assoc, mul_comm (pPlus n k a b (minusCount s)) _,
    ← lem2_pMinus_eq_keyRatio_mul_pPlus hk hx0 hxn ha hb]
  ring

/-- **Theorem 1(c), global optimality**:
for $k < n$, $a, b \in (0, 1)$, $a + b > 1$, and $0 < p \le 1$, `uapStrategy` maximizes total
expected damage `expectedDamage` under uniform lock prior $\pi_*$. -/
theorem thm1_c_optimal {n k m : ℕ} (hk : k < n) {a b p : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ioo 0 1) (hab : 1 < a + b) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ψ : Signal n → Alloc n m) :
    expectedDamage (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p ψ ≤
      expectedDamage (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p
        (uapStrategy n k hk.pos a b p m) := by
  refine (expectedDamage_le_iff_isOptimalAt hk.le ha hb p _).mpr (fun s ↦ ?_) ψ
  by_cases h0 : minusCount s = 0
  · exact thm1_a_optimal hk.pos hk.le ha hb hp0.le hp1 s (Or.inl h0)
  · by_cases hn_eq : minusCount s = n
    · exact thm1_a_optimal hk.pos hk.le ha hb hp0.le hp1 s (Or.inr hn_eq)
    · exact thm1_b_optimal hk ha hb hab hp0 hp1 s (Nat.pos_of_ne_zero h0)
        (lt_of_le_of_ne (minusCount_le s) hn_eq)

/-- **Theorem 1(c), value formula (`\ref{vm}`)** (`\label{th:1}`, `main.tex:1043`):
for $k < n$ and $a, b \in (0, 1)$, total expected damage of `uapStrategy` equals `symValue`. -/
theorem thm1_c_value {n k m : ℕ} (hk : k < n) {a b : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ioo 0 1) (p : ℝ) :
    expectedDamage (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p
        (uapStrategy n k hk.pos a b p m) =
      symValue n k a b p m := by
  have ha0 : a ∈ Set.Icc 0 1 := ⟨ha.1.le, ha.2.le⟩
  have hb0 : b ∈ Set.Icc 0 1 := ⟨hb.1.le, hb.2.le⟩
  have hsig_val : ∀ s : Signal n,
      symSignalDamage hk.le a b p s (fun i ↦ ((uapStrategy n k hk.pos a b p m s).1 i : ℕ)) =
        symCondValue n k a b p (minusCount s) m := by
    intro s
    by_cases h0 : minusCount s = 0
    · exact thm1_a_value hk.pos hk.le ha hb s (Or.inl h0)
    · by_cases hn_eq : minusCount s = n
      · exact thm1_a_value hk.pos hk.le ha hb s (Or.inr hn_eq)
      · exact thm1_b_value hk ha hb p s (Nat.pos_of_ne_zero h0)
          (lt_of_le_of_ne (minusCount_le s) hn_eq)
  have hprob_val : ∀ s : Signal n,
      priorSignalProb (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) s =
        poissonBinomProb n k a b (minusCount s) / (n.choose (minusCount s) : ℝ) := by
    intro s
    have h1 := prop1_priorSignalProb (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b)
      (fun _ ↦ ha0) (fun _ ↦ hb0) s
    have h2 := prop4_signal_inter_minusCount hk.le a b ha0 hb0 s
    rw [priorSignalProb_def, ← h1]
    simpa [symJointPMF_def] using h2
  rw [expectedDamage_def, symValue_def]
  have hterm : ∑ s : Signal n,
        priorSignalProb (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) s *
          signalDamage (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s
            (fun i ↦ ((uapStrategy n k hk.pos a b p m s).1 i : ℕ)) =
      ∑ s : Signal n,
        (poissonBinomProb n k a b (minusCount s) / (n.choose (minusCount s) : ℝ)) *
          symCondValue n k a b p (minusCount s) m := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsig_eq : signalDamage (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s
          (fun i ↦ ((uapStrategy n k hk.pos a b p m s).1 i : ℕ)) =
        symSignalDamage hk.le a b p s
          (fun i ↦ ((uapStrategy n k hk.pos a b p m s).1 i : ℕ)) := by
      rw [signalDamage_def, symSignalDamage_def]
      simp only [one_mul]
    rw [hsig_eq, hprob_val s, hsig_val s]
  rw [hterm, ← Finset.sum_fiberwise_of_maps_to
    (fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (minusCount_le s)))]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxn : x ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  have hcard : (Finset.univ.filter fun s : Signal n ↦ minusCount s = x).card = n.choose x := by
    let P := (Finset.univ : Finset (Fin n)).powersetCard x
    have heqv : (Finset.univ.filter fun s : Signal n ↦ minusCount s = x) ≃ P :=
      { toFun := fun s' ↦ ⟨Finset.univ.filter fun i ↦ s'.1 i = false,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [← minusCount_def]
            exact (Finset.mem_filter.mp s'.2).2⟩⟩
        invFun := fun A ↦ ⟨fun i ↦ decide (i ∉ A.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [minusCount_def]
          have hf : (Finset.univ.filter fun i ↦ decide (i ∉ A.1) = false) = A.1 := by ext i; simp
          rw [hf]
          exact (Finset.mem_powersetCard.mp A.2).2⟩⟩
        left_inv := fun s' ↦ by ext i; cases hs : s'.1 i <;> simp [hs]
        right_inv := fun A ↦ by ext i; simp }
    rw [← Fintype.card_coe, Fintype.card_congr heqv, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hconst : ∑ s ∈ Finset.univ.filter (fun s : Signal n ↦ minusCount s = x),
        (poissonBinomProb n k a b (minusCount s) / (n.choose (minusCount s) : ℝ)) *
          symCondValue n k a b p (minusCount s) m =
      ∑ _s ∈ Finset.univ.filter (fun s : Signal n ↦ minusCount s = x),
        (poissonBinomProb n k a b x / (n.choose x : ℝ)) * symCondValue n k a b p x m := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [(Finset.mem_filter.mp hs).2]
  rw [hconst, Finset.sum_const, hcard, nsmul_eq_mul]
  have hch_ne : (n.choose x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hxn).ne'
  field_simp

/-- **Theorem 1(b), literal `(\ref{vmx})` disproof** (`\label{th:1}`, `main.tex:1037`):
the printed factor $e^+(n - x - e^+)p(l^+)$ in `(\ref{vmx})` differs strictly from the true
optimal conditional value $v(x, m)$ (with $(n - x - e^+)p(l^+)$) whenever $e^+ \notin \{0, 1\}$,
$n - x - e^+ \neq 0$, and $l^+ \ge 1$. Witness: $n = 4, k = 1, x = 1, m = 7, a = b = 2/3,
p = 3/5$ ($d = 1$, $T = (2, 0, 1, 2)$, $e^+ = 2$). -/
theorem thm1_b_vmx_literal_disproof :
    ∃ (n k m : ℕ) (hk : k < n) (a b p : ℝ),
      1 ≤ k ∧ a ∈ Set.Ioo 0 1 ∧ b ∈ Set.Ioo 0 1 ∧ 1 < a + b ∧ 0 < p ∧ p < 1 ∧
      ∃ (s : Signal n), 0 < minusCount s ∧ minusCount s < n ∧
        let x := minusCount s
        let T := uapTuple n x (advLevel n k a b p x) m
        symSignalDamage hk.le a b p s (fun i ↦ ((uapStrategy n k hk.pos a b p m s).1 i : ℕ)) ≠
          pMinus n k a b x *
              (((x - T.eMinus : ℕ) : ℝ) * explosionProb p T.lMinus +
                (T.eMinus : ℝ) * explosionProb p (T.lMinus + 1)) +
            pPlus n k a b x *
              ((T.ePlus : ℝ) * ((n - x - T.ePlus : ℕ) : ℝ) * explosionProb p T.lPlus +
                (T.ePlus : ℝ) * explosionProb p (T.lPlus + 1)) := by
  let s : Signal 4 := ![false, true, true, true]
  have hk : (1 : ℕ) < 4 := by omega
  have ha : (2 / 3 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hmc : minusCount s = 1 := by rw [minusCount_def]; decide
  have hr_eq : keyRatio 4 1 (2 / 3) (2 / 3) 1 = 4 / 3 := by
    rw [lem2_keyRatio_eq_keyPoly_div hk (by omega) (by omega) ha ha]
    have hq : testQuality (2 / 3 : ℝ) (2 / 3) = 4 := by rw [testQuality_def]; norm_num
    rw [hq, show (4 - 1 - 1 : ℕ) = 2 by rfl, show (1 - 1 : ℕ) = 0 by rfl,
      keyPoly_coeff_eq_sum, keyPoly_coeff_eq_sum]
    norm_num [Finset.sum_range_succ]
  have hd_eq : advLevel 4 1 (2 / 3) (2 / 3) (3 / 5) 1 = 1 := by
    refine advLevel_eq_of (by norm_num) (by norm_num) le_rfl ?_ ?_ <;>
      rw [hr_eq] <;> norm_num
  refine ⟨4, 1, 7, hk, 2 / 3, 2 / 3, 3 / 5, le_rfl, ha, ha, by norm_num, by norm_num, by norm_num,
    s, by omega, by omega, ?_⟩
  dsimp only
  rw [thm1_b_value hk ha ha (3 / 5) s (by omega) (by omega), symCondValue_def,
    ite_eq_right_iff.mpr (by omega), hmc, hd_eq]
  have hT : uapTuple 4 1 1 7 = ⟨2, 0, 1, 2⟩ := by simp [uapTuple_def]
  rw [hT]
  dsimp only
  have hpp_pos : 0 < pPlus 4 1 (2 / 3) (2 / 3) 1 := pPlus_pos hk (by omega) (by omega) ha ha
  intro heq
  have hp1_val : explosionProb (3 / 5 : ℝ) 1 = 3 / 5 := explosionProb_one _
  rw [hp1_val] at heq
  have hcancel : pPlus 4 1 (2 / 3) (2 / 3) 1 * ((1 : ℝ) * (3 / 5)) =
      pPlus 4 1 (2 / 3) (2 / 3) 1 * ((2 : ℝ) * 1 * (3 / 5)) := by linarith
  have hzero : pPlus 4 1 (2 / 3) (2 / 3) 1 * (3 / 5 : ℝ) = 0 := by linarith
  linarith [mul_pos hpp_pos (by norm_num : (0 : ℝ) < 3 / 5)]

end Theorem1OptimalityAndValues

end Papers.arxiv_2307_01810
