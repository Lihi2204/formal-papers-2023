module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narad Rampersad, Jeffrey Shallit,
   "Rudin-Shapiro Sums Via Automata Theory and Logic", arXiv:2302.00405 (v3),
   https://arxiv.org/abs/2302.00405. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2302_00405.Automata
public import Papers.arxiv_2302_00405.PreimageCounting

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# First-Occurrence Functions `α`, `α'` and the Plane-Filling Rudin–Shapiro Curve

This module formalizes Subsection 9.1 (*The $\alpha$ function*) and Section 10 (*Plane-filling
curves*) of Narad Rampersad and Jeffrey Shallit, *Rudin-Shapiro Sums Via Automata Theory and Logic*
(`arXiv:2302.00405v3`), under standard Lean axioms:

1. **First-occurrence functions `α` and `α'`** (`rssums3.tex:1220-1278`, Figure 11, Theorems 25
   and 26): `IsLeast` characterizations, the exact $3$-live-state $(2, 4)$-synchronized automaton
   `alphaDFA` (Figure 11, `alpha.pdf`), total $(2, 4)$-synchronization of $\alpha$ and $\alpha'$,
   and closed forms $\alpha(k) = m(k)/2 - (2 \cdot 4^{\ell - 1} + 1)/3$ and $\alpha'(k) = m(k) - 1$.
2. **Plane-filling Rudin–Shapiro curve** (`rssums3.tex:1280-1333`, Theorems 27 and 28): visited
   lattice points $P_n = (s(n), t(n))$, multiplicity at most $2$, unordered lattice-edge
   non-repetition, pairwise disjointness of open Euclidean segments `openSegment ℝ`, and
   shared-endpoint subsingleton intersection of closed Euclidean segments `segment ℝ`.

## Main declarations

- `Papers.arxiv_2302_00405.one_le_pseudoSquare`,
  `Papers.arxiv_2302_00405.isLeast_rudinShapiroAlpha`,
  `Papers.arxiv_2302_00405.alphaStep`, `Papers.arxiv_2302_00405.alphaDFA`,
  `Papers.arxiv_2302_00405.alphaDFA_accepts_iff`,
  `Papers.arxiv_2302_00405.isSynchronizedBy_alphaDFA`,
  `Papers.arxiv_2302_00405.isSynchronized_rudinShapiroAlpha`,
  `Papers.arxiv_2302_00405.rudinShapiroAlpha_eq`,
  `Papers.arxiv_2302_00405.isLeast_rudinShapiroAlphaPrime`,
  `Papers.arxiv_2302_00405.isSynchronized_rudinShapiroAlphaPrime`,
  `Papers.arxiv_2302_00405.rudinShapiroAlphaPrime_eq`.
- `Papers.arxiv_2302_00405.curvePoint`, `Papers.arxiv_2302_00405.curvePointReal`,
  `Papers.arxiv_2302_00405.exists_curvePoint_eq_iff`,
  `Papers.arxiv_2302_00405.ncard_curvePoint_preimage_le_two`,
  `Papers.arxiv_2302_00405.curvePoint_edge_ne`,
  `Papers.arxiv_2302_00405.pairwise_disjoint_openSegment_curvePointReal`,
  `Papers.arxiv_2302_00405.mem_inter_segment_curvePointReal_iff`,
  `Papers.arxiv_2302_00405.inter_segment_curvePointReal_subsingleton`.

## Source correspondence

- `rssums3.tex:1224-1278` (Subsection 9.1, Figure 11 `\label{alpha}`, Theorems 25–26):
  `one_le_pseudoSquare`, `isLeast_rudinShapiroAlpha`, `alphaStep`, `alphaDFA`,
  `alphaDFA_accepts_iff`, `alphaDFA_accepts_iff_first_occurrence`, `isSynchronizedBy_alphaDFA`,
  `isSynchronized_rudinShapiroAlpha`, `rudinShapiroAlpha_eq`, `isLeast_rudinShapiroAlphaPrime`,
  `isSynchronized_rudinShapiroAlphaPrime`, `rudinShapiroAlphaPrime_eq`.
- `rssums3.tex:1283-1333` (Section 10, Theorems 27–28): `curvePoint`, `curvePointReal`,
  `exists_curvePoint_eq_iff`, `ncard_curvePoint_preimage_le_two`, `curvePoint_edge_ne`,
  `pairwise_disjoint_openSegment_curvePointReal`, `mem_inter_segment_curvePointReal_iff`,
  `inter_segment_curvePointReal_subsingleton`.

## Formalization Notes

None in Subsection 9.1 or Section 10.
-/

public section

namespace Papers.arxiv_2302_00405

/-! ### First-Occurrence Functions `α` and `α'` and `(2, 4)`-Synchronized Automaton -/

/-- Strict positivity $m(k) \ge 1$ of the pseudo-square `pseudoSquare k` for $k \ge 1$. -/
theorem one_le_pseudoSquare {k : ℕ} (hk : 1 ≤ k) : 1 ≤ pseudoSquare k := by
  have h := (pseudoSquare_bounds k).1; nlinarith

private lemma rudinShapiroSign_pseudoSquare (k : ℕ) :
    TauCeti.rudinShapiroSign (pseudoSquare k) = 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · rw [pseudoSquare_two_mul, show 4 * pseudoSquare m = 2 * (2 * pseudoSquare m) by ring,
          TauCeti.rudinShapiroSign_two_mul, TauCeti.rudinShapiroSign_two_mul, ih m (by omega)]
      · rw [pseudoSquare_two_mul_add_one,
          show 4 * pseudoSquare m + 1 = 2 * (2 * pseudoSquare m) + 1 by ring,
          TauCeti.rudinShapiroSign_two_mul_add_one, (even_two_mul (pseudoSquare m)).neg_one_pow,
          one_mul, TauCeti.rudinShapiroSign_two_mul]
        rcases eq_or_ne m 0 with rfl | hm
        · simp
        · exact ih m (by omega)

private lemma rudinShapiroS_pseudoSquare (k : ℕ) :
    rudinShapiroS (pseudoSquare k) = (k : ℤ) + 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · rw [pseudoSquare_two_mul, rudinShapiroS_four_mul, ih m (by omega),
          rudinShapiroSign_pseudoSquare]; push_cast; ring
      · rw [pseudoSquare_two_mul_add_one, rudinShapiroS_four_mul_add_one]
        have ihm : rudinShapiroS (pseudoSquare m) = (m : ℤ) + 1 := by
          rcases eq_or_ne m 0 with rfl | hm0
          · simp
          · exact ih m (by omega)
        rw [ihm]; push_cast; ring

private lemma rudinShapiroT_pseudoSquare_pred {k : ℕ} (hk : 1 ≤ k) :
    rudinShapiroT (pseudoSquare k - 1) = (k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 1 with rfl | hk1
    · simp
    · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hm1 : 1 ≤ m := by omega
        have hmpos := one_le_pseudoSquare hm1
        rw [pseudoSquare_two_mul,
          show 4 * pseudoSquare m - 1 = 4 * (pseudoSquare m - 1) + 3 by omega,
          rudinShapiroT_four_mul_add_three, ih m (by omega) hm1]; push_cast; ring
      · have hm1 : 1 ≤ m := by omega
        rw [pseudoSquare_two_mul_add_one, Nat.add_sub_cancel,
          rudinShapiroT_four_mul (one_le_pseudoSquare hm1), ih m (by omega) hm1,
          rudinShapiroSign_pseudoSquare]; push_cast; ring

private lemma rudinShapiroT_lt_of_lt_pseudoSquare_pred {k : ℕ} (hk : 1 ≤ k) :
    ∀ n < pseudoSquare k - 1, rudinShapiroT n < (k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n hn; rcases eq_or_ne k 1 with rfl | hk1
    · simp at hn
    · have ht2 : rudinShapiroT 2 = 1 := by
        have ha2 : TauCeti.rudinShapiroSign 2 = 1 := by
          simpa using TauCeti.rudinShapiroSign_two_pow 1
        rw [show (2 : ℕ) = 1 + 1 by rfl, rudinShapiroT_succ, rudinShapiroT_one, ha2]; norm_num
      have ht3 : rudinShapiroT 3 = 2 := by
        rw [show (3 : ℕ) = 4 * 0 + 3 by rfl, rudinShapiroT_four_mul_add_three]; simp
      have heven_bound : ∀ m : ℕ, 1 ≤ m → m < k →
          ∀ n' < 4 * pseudoSquare m - 1, rudinShapiroT n' < 2 * (m : ℤ) := by
        intro m hm1 hmk n' hn'; have hmpos := one_le_pseudoSquare hm1
        rcases lt_or_ge n' 4 with hn4 | hn4
        · rcases eq_or_ne m 1 with rfl | hm2
          · simp only [pseudoSquare_one] at hn'; interval_cases n' <;> simp [ht2]
          · interval_cases n' <;> simp only [rudinShapiroT_zero, rudinShapiroT_one, ht2, ht3] <;>
              omega
        · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n' = 4 * q + r :=
            ⟨n' / 4, n' % 4, by omega, by omega⟩
          have hq1 : 1 ≤ q := by omega
          have hqm1 : rudinShapiroT (q - 1) ≤ (m : ℤ) - 1 := by
            have := ih m hmk hm1 (q - 1) (by omega); omega
          have haq : TauCeti.rudinShapiroSign q ≤ 1 := by
            rcases rudinShapiroSign_eq_one_or_neg_one q with h | h <;> omega
          interval_cases r
          · rw [Nat.add_zero, rudinShapiroT_four_mul hq1]; omega
          · rw [rudinShapiroT_four_mul_add_one hq1]; omega
          · have hq_le : rudinShapiroT q ≤ (m : ℤ) := by
              rcases lt_or_eq_of_le (show q ≤ pseudoSquare m - 1 by omega) with hqlt | hqeq
              · have := ih m hmk hm1 q hqlt; omega
              · rw [hqeq, rudinShapiroT_pseudoSquare_pred hm1]
            rw [rudinShapiroT_four_mul_add_two hq1]; omega
          · have hq_lt : rudinShapiroT q ≤ (m : ℤ) - 1 := by
              have := ih m hmk hm1 q (by omega); omega
            rw [rudinShapiroT_four_mul_add_three]; omega
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · rw [pseudoSquare_two_mul] at hn; push_cast; exact heven_bound m (by omega) (by omega) n hn
      · have hm1 : 1 ≤ m := by omega
        have hmpos := one_le_pseudoSquare hm1
        rw [pseudoSquare_two_mul_add_one, Nat.add_sub_cancel] at hn; push_cast
        rcases lt_or_eq_of_le (show n ≤ 4 * pseudoSquare m - 1 by omega) with hn' | rfl
        · have := heven_bound m hm1 (by omega) n hn'; omega
        · rw [show 4 * pseudoSquare m - 1 = 4 * (pseudoSquare m - 1) + 3 by omega,
            rudinShapiroT_four_mul_add_three, rudinShapiroT_pseudoSquare_pred hm1]; omega

/-- For every $k \in \mathbb{N}$, $\alpha'(k)$ is the least index $n \in \mathbb{N}$ such that
$t(n) = k$. -/
theorem isLeast_rudinShapiroAlphaPrime (k : ℕ) :
    IsLeast {n : ℕ | rudinShapiroT n = (k : ℤ)} (rudinShapiroAlphaPrime k) := by
  have hne := (infinite_rudinShapiroT_preimage k).nonempty
  rw [rudinShapiroAlphaPrime_def]; exact ⟨Nat.sInf_mem hne, fun _ hn ↦ Nat.sInf_le hn⟩

/-- Closed-form identity $\alpha'(k) = m(k) - 1$ for every $k \ge 1$. -/
theorem rudinShapiroAlphaPrime_eq {k : ℕ} (hk : 1 ≤ k) :
    rudinShapiroAlphaPrime k = pseudoSquare k - 1 := by
  refine (isLeast_rudinShapiroAlphaPrime k).unique
    ⟨rudinShapiroT_pseudoSquare_pred hk, fun n hn ↦ ?_⟩
  by_contra hlt; have := rudinShapiroT_lt_of_lt_pseudoSquare_pred hk n (by omega)
  simp only [Set.mem_ofPred_eq] at hn; omega

private def alphaCand : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if (k + 1) % 2 = 0 then 4 * alphaCand ((k + 1) / 2) + 1 else 2 * pseudoSquare (k / 2)

private lemma alphaCand_two_mul {m : ℕ} (hm : 1 ≤ m) :
    alphaCand (2 * m) = 4 * alphaCand m + 1 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show 2 * (u + 1) = (2 * u + 1) + 1 by omega, alphaCand]
  simp [show ((2 * u + 1) + 1) % 2 = 0 by omega, show ((2 * u + 1) + 1) / 2 = u + 1 by omega]

private lemma alphaCand_two_mul_add_one (m : ℕ) :
    alphaCand (2 * m + 1) = 2 * pseudoSquare m := by
  rw [alphaCand]; simp [show (2 * m + 1) % 2 = 1 by omega, show (2 * m) / 2 = m by omega]

private lemma rudinShapiroS_alphaCand {k : ℕ} (hk : 1 ≤ k) :
    rudinShapiroS (alphaCand k) = (k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hm1 : 1 ≤ m := by omega
      rw [alphaCand_two_mul hm1, rudinShapiroS_four_mul_add_one, ih m (by omega) hm1]
      push_cast; ring
    · rw [alphaCand_two_mul_add_one]; rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hm1 : 1 ≤ m := by omega
        rw [rudinShapiroS_two_mul (one_le_pseudoSquare hm1), rudinShapiroS_pseudoSquare,
          rudinShapiroT_pseudoSquare_pred hm1]; push_cast; ring

private lemma two_mul_pseudoSquare_le_four_mul_alphaCand_succ (m : ℕ) :
    2 * pseudoSquare m ≤ 4 * alphaCand (m + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [alphaCand]
    · rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · rw [alphaCand_two_mul_add_one, pseudoSquare_two_mul]; omega
      · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, alphaCand_two_mul (by omega),
          pseudoSquare_two_mul_add_one]; have hj := ih j (by omega); omega

private lemma pred_s_eq_succ_of_sign_neg_one {r j : ℕ} (hs : rudinShapiroS r = (j : ℤ))
    (ha : TauCeti.rudinShapiroSign r = -1) :
    1 ≤ r ∧ rudinShapiroS (r - 1) = ((j + 1 : ℕ) : ℤ) := by
  have hr1 : 1 ≤ r := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp at ha
    · omega
  have hstep := rudinShapiroS_succ (r - 1); rw [show r - 1 + 1 = r by omega, hs, ha] at hstep
  exact ⟨hr1, by push_cast; omega⟩

private lemma alphaCand_le_and_aux {k : ℕ} (hk : 1 ≤ k) :
    (∀ n : ℕ, rudinShapiroS n = (k : ℤ) → alphaCand k ≤ n) ∧
      (∀ q : ℕ, rudinShapiroS q = (k : ℤ) →
        (-1 : ℤ) ^ q * TauCeti.rudinShapiroSign q = 1 → pseudoSquare k ≤ 2 * q + 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hpart1 : ∀ n : ℕ, rudinShapiroS n = (k : ℤ) → alphaCand k ≤ n := by
      intro n hsn; rcases eq_or_ne k 1 with rfl | hk1
      · rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, alphaCand_two_mul_add_one]; simp
      · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · have hm1 : 1 ≤ m := by omega
          push_cast at hsn; rw [alphaCand_two_mul hm1]; interval_cases r
          · exfalso; rw [Nat.add_zero, rudinShapiroS_four_mul] at hsn
            rcases rudinShapiroSign_eq_one_or_neg_one q with ha | ha <;> omega
          · rw [rudinShapiroS_four_mul_add_one] at hsn
            have hq := (ih m (by omega) hm1).1 q (by omega); omega
          · exfalso; rw [rudinShapiroS_four_mul_add_two] at hsn
            rcases neg_one_pow_eq_or ℤ q with hp | hp <;>
              rcases rudinShapiroSign_eq_one_or_neg_one q with ha | ha <;> rw [hp, ha] at hsn <;>
              omega
          · rw [rudinShapiroS_four_mul_add_three] at hsn
            have hq := (ih m (by omega) hm1).1 q (by omega); omega
        · have hm1 : 1 ≤ m := by omega
          push_cast at hsn; rw [alphaCand_two_mul_add_one]
          have hbound := two_mul_pseudoSquare_le_four_mul_alphaCand_succ m; interval_cases r
          · rw [Nat.add_zero, rudinShapiroS_four_mul] at hsn
            rcases rudinShapiroSign_eq_one_or_neg_one q with ha | ha
            · have hq := (ih (m + 1) (by omega) (by omega)).1 q (by push_cast; omega); omega
            · obtain ⟨hq1, hsq_pred⟩ := pred_s_eq_succ_of_sign_neg_one (j := m) (by omega) ha
              have hq := (ih (m + 1) (by omega) (by omega)).1 (q - 1) hsq_pred; omega
          · exfalso; rw [rudinShapiroS_four_mul_add_one] at hsn; omega
          · rw [rudinShapiroS_four_mul_add_two] at hsn
            have hparq : (-1 : ℤ) ^ q * TauCeti.rudinShapiroSign q = 1 ∨
                (-1 : ℤ) ^ q * TauCeti.rudinShapiroSign q = -1 := by
              rcases neg_one_pow_eq_or ℤ q with hp | hp <;>
                rcases rudinShapiroSign_eq_one_or_neg_one q with ha | ha <;> simp [hp, ha]
            rcases hparq with hp1 | hpm1
            · have hq := (ih m (by omega) hm1).2 q (by omega) hp1; omega
            · have hq := (ih (m + 1) (by omega) (by omega)).1 q (by push_cast; omega); omega
          · exfalso; rw [rudinShapiroS_four_mul_add_three] at hsn; omega
    refine ⟨hpart1, fun q hsq hparq ↦ ?_⟩
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have hj1 : 1 ≤ j := by omega
      push_cast at hsq; have hpar := (rudinShapiroS_and_T_parity q).1
      obtain ⟨r, u, hu, rfl⟩ : ∃ r u, (u = 1 ∨ u = 3) ∧ q = 4 * r + u :=
        ⟨q / 4, q % 4, by omega, by omega⟩
      rcases hu with rfl | rfl
      · rw [rudinShapiroS_four_mul_add_one] at hsq
        have hpow_neg : (-1 : ℤ) ^ (4 * r + 1) = -1 := by
          rw [show 4 * r + 1 = 2 * (2 * r) + 1 by ring, (odd_two_mul_add_one (2 * r)).neg_one_pow]
        have ha_eq : TauCeti.rudinShapiroSign (4 * r + 1) = TauCeti.rudinShapiroSign r := by
          rw [show 4 * r + 1 = 2 * (2 * r) + 1 by ring, TauCeti.rudinShapiroSign_two_mul_add_one,
            (even_two_mul r).neg_one_pow, one_mul, TauCeti.rudinShapiroSign_two_mul]
        have har : TauCeti.rudinShapiroSign r = -1 := by rw [hpow_neg, ha_eq] at hparq; linarith
        obtain ⟨hr1, hsr_pred⟩ := pred_s_eq_succ_of_sign_neg_one (j := j) (by omega) har
        have hr_bound : alphaCand (j + 1) ≤ r - 1 := by
          rcases eq_or_ne j 1 with rfl | hj_ne1
          · exact hpart1 (r - 1) hsr_pred
          · exact (ih (j + 1) (by omega) (by omega)).1 (r - 1) hsr_pred
        have hm_bound := two_mul_pseudoSquare_le_four_mul_alphaCand_succ j
        rw [pseudoSquare_two_mul]; omega
      · rw [rudinShapiroS_four_mul_add_three] at hsq
        have hpow_neg : (-1 : ℤ) ^ (4 * r + 3) = -1 := by
          rw [show 4 * r + 3 = 2 * (2 * r + 1) + 1 by ring,
            (odd_two_mul_add_one (2 * r + 1)).neg_one_pow]
        have ha_eq : TauCeti.rudinShapiroSign (4 * r + 3) =
            -((-1 : ℤ) ^ r * TauCeti.rudinShapiroSign r) := by
          rw [show 4 * r + 3 = 2 * (2 * r + 1) + 1 by ring,
            TauCeti.rudinShapiroSign_two_mul_add_one, (odd_two_mul_add_one r).neg_one_pow,
            TauCeti.rudinShapiroSign_two_mul_add_one]; ring
        have hpar_r : (-1 : ℤ) ^ r * TauCeti.rudinShapiroSign r = 1 := by
          rw [hpow_neg, ha_eq] at hparq; linarith
        have hr_bound := (ih j (by omega) hj1).2 r (by omega) hpar_r
        rw [pseudoSquare_two_mul]; omega
    · have hq := hpart1 q hsq
      rw [alphaCand_two_mul_add_one] at hq; rw [pseudoSquare_two_mul_add_one]; omega

/-- For every $k \ge 1$, $\alpha(k)$ is the least index $n \in \mathbb{N}$ such that $s(n) = k$. -/
theorem isLeast_rudinShapiroAlpha {k : ℕ} (hk : 1 ≤ k) :
    IsLeast {n : ℕ | rudinShapiroS n = (k : ℤ)} (rudinShapiroAlpha k) := by
  have hne : {n : ℕ | rudinShapiroS n = (k : ℤ)}.Nonempty :=
    ⟨alphaCand k, rudinShapiroS_alphaCand hk⟩
  rw [rudinShapiroAlpha_def]; exact ⟨Nat.sInf_mem hne, fun _ hn ↦ Nat.sInf_le hn⟩

private lemma rudinShapiroAlpha_eq_alphaCand {k : ℕ} (hk : 1 ≤ k) :
    rudinShapiroAlpha k = alphaCand k :=
  (isLeast_rudinShapiroAlpha hk).unique
    ⟨rudinShapiroS_alphaCand hk, fun n hn ↦ (alphaCand_le_and_aux hk).1 n hn⟩

/-- Transition table on live states `0, 1, 2` of the $(2, 4)$-synchronized DFA for $\alpha(k)$,
returning `none` on omitted transitions. -/
def alphaStep (q : Fin 3) (a : Fin 2 × Fin 4) : Option (Fin 3) :=
  match q.val, a.1.val, a.2.val with
  | 0, 0, 0 => some 0
  | 0, 1, 0 => some 1
  | 1, 1, 2 => some 1
  | 1, 0, 2 => some 0
  | 1, 0, 1 => some 2
  | 2, 0, 1 => some 2
  | _, _, _ => none

/-- Exact $3$-live-state $(2, 4)$-synchronized DFA (plus sink state `none`) with start state
`some 0` and accepting states `{1, 2}` recognizing $\{(k, n) \mid k \ge 1 \wedge \alpha(k) = n\}$.
-/
def alphaDFA : DFA (Fin 2 × Fin 4) (Option (Fin 3)) where
  step q a := q.bind fun s ↦ alphaStep s a
  start := some 0
  accept := {q | (q == some 1 || q == some 2) = true}

private def alphaExpectedState (k n : ℕ) : Option (Fin 3) :=
  if k % 2 = 0 ∧ 2 * n = pseudoSquare k then some 0
  else if k % 2 = 1 ∧ n = alphaCand k then some 1
  else if 1 ≤ k ∧ k % 2 = 0 ∧ n = alphaCand k then some 2
  else none

private lemma pseudoSquare_and_alphaCand_parity (k : ℕ) :
    (k % 2 = 0 → pseudoSquare k % 4 = 0) ∧
      (k % 2 = 1 → pseudoSquare k = 2 * alphaCand k + 1) ∧
      (1 ≤ k → k % 2 = 0 → alphaCand k % 4 = 1) := by
  rcases Nat.even_or_odd' k with ⟨u, rfl | rfl⟩
  · refine ⟨fun _ ↦ by rw [pseudoSquare_two_mul]; omega, by omega, fun hk _ ↦ ?_⟩
    rw [alphaCand_two_mul (by omega)]; omega
  · exact ⟨by omega,
      fun _ ↦ by rw [pseudoSquare_two_mul_add_one, alphaCand_two_mul_add_one]; omega, by omega⟩

private lemma alphaDFA_step_expected (k n : ℕ) (a : Fin 2 × Fin 4) :
    alphaDFA.step (alphaExpectedState k n) a =
      alphaExpectedState (2 * k + a.1.val) (4 * n + a.2.val) := by
  obtain ⟨hps_ev, hps_od, hac_ev⟩ := pseudoSquare_and_alphaCand_parity k
  have hps2 : pseudoSquare (2 * k + 0) = 4 * pseudoSquare k := pseudoSquare_two_mul k
  have hps21 : pseudoSquare (2 * k + 1) = 4 * pseudoSquare k + 1 := pseudoSquare_two_mul_add_one k
  have hac21 : alphaCand (2 * k + 1) = 2 * pseudoSquare k := alphaCand_two_mul_add_one k
  have hac2 : 1 ≤ k → alphaCand (2 * k + 0) = 4 * alphaCand k + 1 := fun hk ↦ alphaCand_two_mul hk
  rcases a with ⟨d₂, d₄⟩
  fin_cases d₂ <;> fin_cases d₄ <;>
    dsimp only [alphaDFA, alphaExpectedState, Fin.isValue] <;>
    split_ifs <;> first | rfl | (exfalso; omega)

private lemma alphaDFA_eval_eq (w : List (Fin 2 × Fin 4)) :
    alphaDFA.eval w =
      alphaExpectedState (msdValue 2 (w.map Prod.fst)) (msdValue 4 (w.map Prod.snd)) := by
  induction w using List.reverseRecOn with
  | nil => simp [alphaDFA, alphaExpectedState]
  | append_singleton xs a ih =>
    rw [DFA.eval_append_singleton, ih, List.map_append, List.map_singleton, msdValue_snoc,
      mul_comm _ 2, List.map_append, List.map_singleton, msdValue_snoc, mul_comm _ 4,
      alphaDFA_step_expected]

/-- Exact characterization of the language accepted by `alphaDFA`: a parallel base-$(2, 4)$ word
$w$ is accepted if and only if $[w_1]_2 \ge 1$ and $\alpha([w_1]_2) = [w_2]_4$. -/
theorem alphaDFA_accepts_iff (w : List (Fin 2 × Fin 4)) :
    w ∈ alphaDFA.accepts ↔
      1 ≤ msdValue 2 (w.map Prod.fst) ∧
        rudinShapiroAlpha (msdValue 2 (w.map Prod.fst)) = msdValue 4 (w.map Prod.snd) := by
  rw [DFA.mem_accepts, alphaDFA_eval_eq]
  set k := msdValue 2 (w.map Prod.fst)
  set n := msdValue 4 (w.map Prod.snd)
  obtain ⟨hps_ev, _, hac_ev⟩ := pseudoSquare_and_alphaCand_parity k
  dsimp only [alphaDFA, alphaExpectedState]
  simp only [Set.mem_ofPred_eq]
  split_ifs with h0 h1 h2
  · refine ⟨fun h ↦ absurd h (by decide), fun ⟨hk, hn⟩ ↦ ?_⟩
    rw [rudinShapiroAlpha_eq_alphaCand hk] at hn
    have := hps_ev h0.1; have := hac_ev hk h0.1; omega
  · refine ⟨fun _ ↦ ?_, fun _ ↦ by decide⟩
    have hk : 1 ≤ k := by omega
    exact ⟨hk, by rw [rudinShapiroAlpha_eq_alphaCand hk, h1.2]⟩
  · refine ⟨fun _ ↦ ⟨h2.1, by rw [rudinShapiroAlpha_eq_alphaCand h2.1, h2.2.2]⟩,
      fun _ ↦ by decide⟩
  · refine ⟨fun h ↦ absurd h (by decide), fun ⟨hk, hn⟩ ↦ False.elim ?_⟩
    rw [rudinShapiroAlpha_eq_alphaCand hk] at hn
    rcases Nat.mod_two_eq_zero_or_one k with hpar | hpar
    · exact h2 ⟨hk, hpar, hn.symm⟩
    · exact h1 ⟨hpar, hn.symm⟩

/-- First-order characterization of `alphaDFA`: a parallel base-$(2, 4)$ word $w$ is accepted if
and only if $s([w_2]_4) = [w_1]_2$ and $s(t) \ne [w_1]_2$ for all $t < [w_2]_4$. -/
theorem alphaDFA_accepts_iff_first_occurrence (w : List (Fin 2 × Fin 4)) :
    w ∈ alphaDFA.accepts ↔
      rudinShapiroS (msdValue 4 (w.map Prod.snd)) = (msdValue 2 (w.map Prod.fst) : ℤ) ∧
        ∀ t < msdValue 4 (w.map Prod.snd),
          rudinShapiroS t ≠ (msdValue 2 (w.map Prod.fst) : ℤ) := by
  rw [alphaDFA_accepts_iff]
  set k := msdValue 2 (w.map Prod.fst)
  set n := msdValue 4 (w.map Prod.snd)
  refine ⟨fun ⟨hk, hn⟩ ↦ ?_, fun ⟨hsn, hmin⟩ ↦ ?_⟩
  · rw [← hn]
    have hleast := isLeast_rudinShapiroAlpha hk
    exact ⟨hleast.1, fun t htn ht ↦ not_lt_of_ge (hleast.2 ht) htn⟩
  · have hk : 1 ≤ k := by have := one_le_rudinShapiroS n; omega
    exact ⟨hk, (isLeast_rudinShapiroAlpha hk).unique
      ⟨hsn, fun t ht ↦ not_lt.mp fun htn ↦ hmin t htn ht⟩⟩

/-- The $3$-live-state automaton `alphaDFA` synchronizes $\{(k, n) \mid 1 \le k \wedge
\alpha(k) = n\}$ in base $(2, 4)$. -/
theorem isSynchronizedBy_alphaDFA :
    IsSynchronizedBy alphaDFA (fun k n ↦ 1 ≤ k ∧ rudinShapiroAlpha k = n) :=
  isSynchronizedBy_iff.mpr alphaDFA_accepts_iff

/-- At $k = 0$, the preimage of $0$ under $s$ is empty and $\alpha(0) = 0$. -/
@[simp]
theorem rudinShapiroAlpha_zero : rudinShapiroAlpha 0 = 0 := by
  have hemp : {n : ℕ | rudinShapiroS n = ↑(0 : ℕ)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun n hn ↦ by
      have := one_le_rudinShapiroS n; simp only [Set.mem_ofPred_eq] at hn; omega
  rw [rudinShapiroAlpha_def, hemp]; simp

private def alphaTotalDFA : DFA (Fin 2 × Fin 4) (Bool × Option (Fin 3)) where
  step s a := (s.1 && a.1 == 0, alphaDFA.step s.2 a)
  start := (true, some 0)
  accept := {s | ((s.1 && s.2 == some 0) || s.2 == some 1 || s.2 == some 2) = true}

private lemma alphaTotalDFA_eval_eq (w : List (Fin 2 × Fin 4)) :
    alphaTotalDFA.eval w =
      (decide (msdValue 2 (w.map Prod.fst) = 0), alphaDFA.eval w) := by
  induction w using List.reverseRecOn with
  | nil => simp [alphaTotalDFA, alphaDFA]
  | append_singleton xs a ih =>
    rw [DFA.eval_append_singleton, DFA.eval_append_singleton, ih, List.map_append,
      List.map_singleton, msdValue_snoc]
    dsimp only [alphaTotalDFA]
    congr 1
    rcases a with ⟨d₂, d₄⟩
    fin_cases d₂ <;> simp

private lemma alphaExpectedState_zero (n : ℕ) :
    alphaExpectedState 0 n = if n = 0 then some 0 else none := by
  have hps0 : pseudoSquare 0 = 0 := pseudoSquare_zero
  simp [alphaExpectedState, hps0]

/-- The first-occurrence function $\alpha(k)$ is $(2, 4)$-synchronized. -/
theorem isSynchronized_rudinShapiroAlpha : IsSynchronized 2 4 rudinShapiroAlpha := by
  refine IsSynchronized.of_dfa alphaTotalDFA (isSynchronizedBy_iff.mpr fun w ↦ ?_)
  rw [DFA.mem_accepts, alphaTotalDFA_eval_eq]
  rcases eq_or_ne (msdValue 2 (w.map Prod.fst)) 0 with hk0 | hk0
  · rw [alphaDFA_eval_eq, hk0, alphaExpectedState_zero, rudinShapiroAlpha_zero]
    simp only [decide_true, Bool.true_and, alphaTotalDFA, Set.mem_ofPred_eq]
    split_ifs with hn0
    · exact ⟨fun _ ↦ hn0.symm, fun _ ↦ by decide⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h.symm hn0⟩
  · have hacc := alphaDFA_accepts_iff w
    rw [DFA.mem_accepts] at hacc
    simp only [hk0, decide_false, Bool.false_and, Bool.false_or, alphaTotalDFA, Set.mem_ofPred_eq]
    exact hacc.trans ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

/-- Since $t(0) = 1$ and $t(1) = 0$, the first occurrence of $0$ in $t$ is $\alpha'(0) = 1$. -/
@[simp]
theorem rudinShapiroAlphaPrime_zero : rudinShapiroAlphaPrime 0 = 1 :=
  (isLeast_rudinShapiroAlphaPrime 0).unique
    ⟨by simp, fun n hn ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp at hn
      · omega⟩

private def alphaPrimeStep (q : Fin 4) (a : Fin 2 × Fin 4) : Option (Fin 4) :=
  match q.val, a.1.val, a.2.val with
  | 0, 0, 0 => some 0
  | 0, 0, 1 => some 1
  | 0, 1, 0 => some 2
  | 0, 1, 1 => some 3
  | 2, 0, 3 => some 2
  | 3, 0, 0 => some 3
  | 3, 1, 0 => some 2
  | 3, 1, 1 => some 3
  | _, _, _ => none

private def alphaPrimeDFA : DFA (Fin 2 × Fin 4) (Option (Fin 4)) where
  step q a := q.bind fun s ↦ alphaPrimeStep s a
  start := some 0
  accept := {q | (q == some 1 || q == some 2) = true}

private def alphaPrimeExpectedState (k n : ℕ) : Option (Fin 4) :=
  if k = 0 ∧ n = 0 then some 0
  else if k = 0 ∧ n = 1 then some 1
  else if 1 ≤ k ∧ n + 1 = pseudoSquare k then some 2
  else if 1 ≤ k ∧ n = pseudoSquare k then some 3
  else none

private lemma alphaPrimeExpectedState_eq_none_of {k n : ℕ} (h0 : ¬(k = 0 ∧ n = 0))
    (h1 : ¬(k = 0 ∧ n = 1)) (h2 : ¬(1 ≤ k ∧ n + 1 = pseudoSquare k))
    (h3 : ¬(1 ≤ k ∧ n = pseudoSquare k)) : alphaPrimeExpectedState k n = none := by
  simp [alphaPrimeExpectedState, h0, h1, h2, h3]

private lemma alphaPrimeExpectedState_eq_some2 {k n : ℕ} (hk : 1 ≤ k)
    (hn : n + 1 = pseudoSquare k) : alphaPrimeExpectedState k n = some 2 := by
  simp only [alphaPrimeExpectedState]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hk, hn⟩]

private lemma alphaPrimeExpectedState_eq_some3 {k n : ℕ} (hk : 1 ≤ k)
    (hn : n = pseudoSquare k) : alphaPrimeExpectedState k n = some 3 := by
  simp only [alphaPrimeExpectedState]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left ⟨hk, hn⟩]

private lemma alphaPrimeDFA_step_expected (k n : ℕ) (a : Fin 2 × Fin 4) :
    alphaPrimeDFA.step (alphaPrimeExpectedState k n) a =
      alphaPrimeExpectedState (2 * k + a.1.val) (4 * n + a.2.val) := by
  have hps0 : pseudoSquare 0 = 0 := pseudoSquare_zero
  have hps1 : pseudoSquare 1 = 1 := by simp
  have hps2 : pseudoSquare (2 * k) = 4 * pseudoSquare k := pseudoSquare_two_mul k
  have hps21 : pseudoSquare (2 * k + 1) = 4 * pseudoSquare k + 1 := pseudoSquare_two_mul_add_one k
  rcases a with ⟨d₂, d₄⟩
  have hd₂ : d₂.val < 2 := d₂.isLt
  have hd₄ : d₄.val < 4 := d₄.isLt
  have hstep2 : ∀ d₂ : Fin 2, ∀ d₄ : Fin 4,
      alphaPrimeDFA.step (some 2) (d₂, d₄) = if d₂ = 0 ∧ d₄ = 3 then some 2 else none := by decide
  have hstep3 : ∀ d₂ : Fin 2, ∀ d₄ : Fin 4,
      alphaPrimeDFA.step (some 3) (d₂, d₄) =
        if d₂ = 0 ∧ d₄ = 0 then some 3
        else if d₂ = 1 ∧ d₄ = 0 then some 2
        else if d₂ = 1 ∧ d₄ = 1 then some 3
        else none := by decide
  by_cases h0 : k = 0 ∧ n = 0
  · rw [show alphaPrimeExpectedState k n = some 0 by simp [alphaPrimeExpectedState, h0], h0.1, h0.2]
    fin_cases d₂ <;> fin_cases d₄ <;>
      simp [alphaPrimeDFA, alphaPrimeStep, alphaPrimeExpectedState, hps0, hps1]
  · by_cases h1 : k = 0 ∧ n = 1
    · rw [show alphaPrimeExpectedState k n = some 1 by simp [alphaPrimeExpectedState, h1],
        h1.1, h1.2]
      fin_cases d₂ <;> fin_cases d₄ <;>
        simp [alphaPrimeDFA, alphaPrimeStep, alphaPrimeExpectedState, hps0, hps1]
    · by_cases h2 : 1 ≤ k ∧ n + 1 = pseudoSquare k
      · obtain ⟨hk1, hn⟩ := h2
        rw [alphaPrimeExpectedState_eq_some2 hk1 hn, hstep2]
        split_ifs with h03
        · obtain ⟨rfl, rfl⟩ := h03
          exact (alphaPrimeExpectedState_eq_some2 (by omega)
            (by rw [show (0 : Fin 2).val = 0 from rfl, show (3 : Fin 4).val = 3 from rfl,
              add_zero, hps2, ← hn]; omega)).symm
        · refine (alphaPrimeExpectedState_eq_none_of (by omega) (by omega) ?_ ?_).symm
          · intro ⟨_, heq⟩
            fin_cases d₂
            · simp only [add_zero, hps2, ← hn] at heq
              exact h03 ⟨rfl, Fin.ext (by omega)⟩
            · simp only [hps21, ← hn] at heq; omega
          · intro ⟨_, heq⟩
            fin_cases d₂
            · simp only [add_zero, hps2, ← hn] at heq; omega
            · simp only [hps21, ← hn] at heq; omega
      · by_cases h3 : 1 ≤ k ∧ n = pseudoSquare k
        · obtain ⟨hk1, hn⟩ := h3
          rw [alphaPrimeExpectedState_eq_some3 hk1 hn, hstep3]
          split_ifs with h00 h10 h11
          · obtain ⟨rfl, rfl⟩ := h00
            exact (alphaPrimeExpectedState_eq_some3 (by omega)
              (by simp only [Fin.val_zero, add_zero, hps2, ← hn])).symm
          · obtain ⟨rfl, rfl⟩ := h10
            exact (alphaPrimeExpectedState_eq_some2 (by omega)
              (by rw [show (1 : Fin 2).val = 1 from rfl, show (0 : Fin 4).val = 0 from rfl,
                add_zero, hps21, ← hn])).symm
          · obtain ⟨rfl, rfl⟩ := h11
            exact (alphaPrimeExpectedState_eq_some3 (by omega)
              (by rw [show (1 : Fin 2).val = 1 from rfl, show (1 : Fin 4).val = 1 from rfl,
                hps21, ← hn])).symm
          · refine (alphaPrimeExpectedState_eq_none_of (by omega) (by omega) ?_ ?_).symm
            · intro ⟨_, heq⟩
              fin_cases d₂
              · simp only [add_zero, hps2, ← hn] at heq; omega
              · simp only [hps21, ← hn] at heq
                exact h10 ⟨rfl, Fin.ext (by omega)⟩
            · intro ⟨_, heq⟩
              fin_cases d₂
              · simp only [add_zero, hps2, ← hn] at heq
                exact h00 ⟨rfl, Fin.ext (by omega)⟩
              · simp only [hps21, ← hn] at heq
                exact h11 ⟨rfl, Fin.ext (by omega)⟩
        · rw [alphaPrimeExpectedState_eq_none_of h0 h1 h2 h3]
          change none = alphaPrimeExpectedState (2 * k + d₂.val) (4 * n + d₄.val)
          symm
          rcases eq_or_ne k 0 with rfl | hk0
          · have hn2 : 2 ≤ n := by omega
            refine alphaPrimeExpectedState_eq_none_of (by omega) (by omega) ?_ ?_
            · fin_cases d₂
              · simp only [mul_zero, zero_add]; omega
              · simp only [mul_zero, zero_add, hps1]; omega
            · fin_cases d₂
              · simp only [mul_zero, zero_add]; omega
              · simp only [mul_zero, zero_add, hps1]; omega
          · have hk1 : 1 ≤ k := by omega
            have hne1 : n + 1 ≠ pseudoSquare k := fun heq ↦ h2 ⟨hk1, heq⟩
            have hne2 : n ≠ pseudoSquare k := fun heq ↦ h3 ⟨hk1, heq⟩
            refine alphaPrimeExpectedState_eq_none_of (by omega) (by omega) ?_ ?_
            · fin_cases d₂
              · simp only [add_zero, hps2]; omega
              · simp only [hps21]; omega
            · fin_cases d₂
              · simp only [add_zero, hps2]; omega
              · simp only [hps21]; omega

private lemma alphaPrimeDFA_eval_eq (w : List (Fin 2 × Fin 4)) :
    alphaPrimeDFA.eval w =
      alphaPrimeExpectedState (msdValue 2 (w.map Prod.fst)) (msdValue 4 (w.map Prod.snd)) := by
  induction w using List.reverseRecOn with
  | nil => simp [alphaPrimeDFA, alphaPrimeExpectedState]
  | append_singleton xs a ih =>
    rw [DFA.eval_append_singleton, ih, List.map_append, List.map_singleton, msdValue_snoc,
      mul_comm _ 2, List.map_append, List.map_singleton, msdValue_snoc, mul_comm _ 4,
      alphaPrimeDFA_step_expected]

/-- The first-occurrence function $\alpha'(k)$ for $t$ is $(2, 4)$-synchronized. -/
theorem isSynchronized_rudinShapiroAlphaPrime : IsSynchronized 2 4 rudinShapiroAlphaPrime := by
  refine IsSynchronized.of_dfa alphaPrimeDFA (isSynchronizedBy_iff.mpr fun w ↦ ?_)
  rw [DFA.mem_accepts, alphaPrimeDFA_eval_eq]
  set k := msdValue 2 (w.map Prod.fst)
  set n := msdValue 4 (w.map Prod.snd)
  have hps_pos : 1 ≤ k → 1 ≤ pseudoSquare k := one_le_pseudoSquare
  dsimp only [alphaPrimeDFA, alphaPrimeExpectedState]
  simp only [Set.mem_ofPred_eq]
  split_ifs with h0 h1 h2 h3
  · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ ?_⟩
    rw [h0.1, h0.2, rudinShapiroAlphaPrime_zero] at h; omega
  · exact ⟨fun _ ↦ by rw [h1.1, h1.2, rudinShapiroAlphaPrime_zero], fun _ ↦ by decide⟩
  · exact ⟨fun _ ↦ by rw [rudinShapiroAlphaPrime_eq h2.1]; omega, fun _ ↦ by decide⟩
  · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ ?_⟩
    rw [rudinShapiroAlphaPrime_eq h3.1] at h; have := hps_pos h3.1; omega
  · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ False.elim ?_⟩
    rcases eq_or_ne k 0 with hk0 | hk0
    · rw [hk0, rudinShapiroAlphaPrime_zero] at h; exact h1 ⟨hk0, h.symm⟩
    · have hk1 : 1 ≤ k := by omega
      rw [rudinShapiroAlphaPrime_eq hk1] at h
      have := hps_pos hk1
      exact h2 ⟨hk1, by omega⟩

/-- For every $k \ge 1$ written as $k = k' \cdot 2^\ell$ with $k'$ odd,
$\alpha(k) = m(k) / 2 - (2 \cdot 4^{\ell - 1} + 1) / 3$ in $\mathbb{Q}$. -/
theorem rudinShapiroAlpha_eq {k k' ℓ : ℕ} (hk : 1 ≤ k) (hdecomp : k = k' * 2 ^ ℓ)
    (hodd : Odd k') :
    (rudinShapiroAlpha k : ℚ) =
      (pseudoSquare k : ℚ) / 2 - (2 * (4 : ℚ) ^ ((ℓ : ℤ) - 1) + 1) / 3 := by
  rw [rudinShapiroAlpha_eq_alphaCand hk]; subst hdecomp; induction ℓ with
  | zero =>
    obtain ⟨m, rfl⟩ := hodd
    simp only [pow_zero, mul_one, alphaCand_two_mul_add_one, pseudoSquare_two_mul_add_one,
      Nat.cast_zero, zero_sub]; norm_num; ring
  | succ ℓ ih =>
    have hj1 : 1 ≤ k' * 2 ^ ℓ := Nat.mul_pos hodd.pos (Nat.pos_of_ne_zero (by positivity))
    rw [show k' * 2 ^ (ℓ + 1) = 2 * (k' * 2 ^ ℓ) by ring, alphaCand_two_mul hj1,
      pseudoSquare_two_mul]; push_cast
    rw [ih hj1, show (ℓ : ℤ) + 1 - 1 = ((ℓ : ℤ) - 1) + 1 by ring, zpow_add_one₀ (by norm_num)]
    ring

/-! ### The Plane-Filling Rudin–Shapiro Curve -/

/-- The $n$-th lattice vertex $P_n = (s(n), t(n)) \in \mathbb{Z} \times \mathbb{Z}$ of the
Rudin–Shapiro plane-filling curve. -/
def curvePoint (n : ℕ) : ℤ × ℤ := (rudinShapiroS n, rudinShapiroT n)

/-- Unfolded pair formula for `curvePoint`. -/
theorem curvePoint_def (n : ℕ) : curvePoint n = (rudinShapiroS n, rudinShapiroT n) := by rfl

/-- First coordinate $(P_n)_1 = s(n)$ of `curvePoint`. -/
@[simp] theorem curvePoint_fst (n : ℕ) : (curvePoint n).1 = rudinShapiroS n := by rfl

/-- Second coordinate $(P_n)_2 = t(n)$ of `curvePoint`. -/
@[simp] theorem curvePoint_snd (n : ℕ) : (curvePoint n).2 = rudinShapiroT n := by rfl

/-- Real-plane embedding $P_n = (s(n), t(n)) \in \mathbb{R} \times \mathbb{R}$ of the $n$-th vertex
of the Rudin–Shapiro curve. -/
def curvePointReal (n : ℕ) : ℝ × ℝ := ((rudinShapiroS n : ℝ), (rudinShapiroT n : ℝ))

/-- Unfolded pair formula for `curvePointReal`. -/
theorem curvePointReal_def (n : ℕ) :
    curvePointReal n = ((rudinShapiroS n : ℝ), (rudinShapiroT n : ℝ)) := by rfl

/-- First coordinate of `curvePointReal`. -/
@[simp] theorem curvePointReal_fst (n : ℕ) : (curvePointReal n).1 = (rudinShapiroS n : ℝ) := by rfl

/-- Second coordinate of `curvePointReal`. -/
@[simp] theorem curvePointReal_snd (n : ℕ) : (curvePointReal n).2 = (rudinShapiroT n : ℝ) := by rfl

/-- A lattice point $(x, y) \in \mathbb{N} \times \mathbb{N}$ lies on the Rudin–Shapiro curve
$P_n = (s(n), t(n))$ if and only if $y \le x$, $(x, y) \ne (0, 0)$, and $x \equiv y \pmod 2$. -/
theorem exists_curvePoint_eq_iff (x y : ℕ) :
    (∃ n : ℕ, curvePoint n = ((x : ℤ), (y : ℤ))) ↔
      y ≤ x ∧ (x, y) ≠ (0, 0) ∧ x % 2 = y % 2 := by
  constructor
  · rintro ⟨n, hn⟩; rw [curvePoint_def, Prod.mk.injEq] at hn
    have hv := (exists_rudinShapiroSTA_iff x y (TauCeti.rudinShapiroSign n)).mp
      ⟨n, hn.1, hn.2, rfl⟩
    refine ⟨hv.2.1, fun h00 ↦ ?_, hv.2.2.1⟩
    simp only [Prod.mk.injEq] at h00; have := hv.1; omega
  · rintro ⟨hyx, hne, hpar⟩
    have hx1 : 1 ≤ x := by
      rcases eq_or_ne x 0 with rfl | hx0
      · exact False.elim (hne (Prod.ext rfl (by omega)))
      · omega
    let ε : ℤ := if y = x then (-1 : ℤ) ^ (x - 1) else 1
    have hε : ε = 1 ∨ ε = -1 := by
      by_cases hy_eq : y = x
      · simp only [ε, hy_eq, ↓reduceIte]; exact neg_one_pow_eq_or ℤ (x - 1)
      · simp [ε, hy_eq]
    obtain ⟨n, hs, ht, _⟩ := (exists_rudinShapiroSTA_iff x y ε).mpr
      ⟨hx1, hyx, hpar, hε, fun _ ↦ by simp [ε, show y ≠ x by omega], fun hy_eq ↦ by simp [ε, hy_eq]⟩
    exact ⟨n, by rw [curvePoint_def, hs, ht]⟩

/-- Every lattice point $(x, y) \in \mathbb{N} \times \mathbb{N}$ is visited finitely many—and at
most two—times by $P_n = (s(n), t(n))$. -/
theorem ncard_curvePoint_preimage_le_two (x y : ℕ) :
    {n : ℕ | curvePoint n = ((x : ℤ), (y : ℤ))}.Finite ∧
      {n : ℕ | curvePoint n = ((x : ℤ), (y : ℤ))}.ncard ≤ 2 := by
  let S := {n : ℕ | curvePoint n = ((x : ℤ), (y : ℤ))}; let T : Set ℤ := {1, -1}
  have hmaps : Set.MapsTo TauCeti.rudinShapiroSign S T :=
    fun n _ ↦ rudinShapiroSign_eq_one_or_neg_one n
  have hinj : Set.InjOn TauCeti.rudinShapiroSign S := by
    intro n₁ hn₁ n₂ hn₂ ha
    simp only [S, Set.mem_ofPred_eq, curvePoint_def, Prod.mk.injEq] at hn₁ hn₂
    exact rudinShapiroSTA_injective
      (Prod.ext (hn₁.1.trans hn₂.1.symm) (Prod.ext (hn₁.2.trans hn₂.2.symm) ha))
  have hTfin : T.Finite := Set.toFinite T
  exact ⟨Set.Finite.of_finite_image (hTfin.subset hmaps.image_subset) hinj,
    ((Set.ncard_le_ncard_of_injOn TauCeti.rudinShapiroSign hmaps hinj hTfin).trans
      (Set.ncard_insert_le 1 {-1})).trans (by simp)⟩

/-- Distinct steps $m \ne n$ of the Rudin–Shapiro curve never traverse the same unordered lattice
edge $\{P_m, P_{m + 1}\}$, in either the forward or reverse direction. -/
theorem curvePoint_edge_ne {m n : ℕ} (hmn : m ≠ n) :
    ({curvePoint m, curvePoint (m + 1)} : Set (ℤ × ℤ)) ≠
      {curvePoint n, curvePoint (n + 1)} := by
  intro heq
  have hm_mem : curvePoint m ∈ ({curvePoint n, curvePoint (n + 1)} : Set (ℤ × ℤ)) := by
    rw [← heq]; simp
  have hm1_mem : curvePoint (m + 1) ∈ ({curvePoint n, curvePoint (n + 1)} : Set (ℤ × ℤ)) := by
    rw [← heq]; simp
  have hm_step_ne : curvePoint m ≠ curvePoint (m + 1) := by
    intro hc; have h1 := congrArg Prod.fst hc; simp only [curvePoint_fst, rudinShapiroS_succ] at h1
    rcases rudinShapiroSign_eq_one_or_neg_one (m + 1) with ha | ha <;> omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm_mem hm1_mem
  rcases hm_mem with h1 | h1 <;> rcases hm1_mem with h2 | h2
  · exact hm_step_ne (h1.trans h2.symm)
  · simp only [curvePoint_def, Prod.mk.injEq] at h1 h2
    have hsm := rudinShapiroS_succ m; have hsn := rudinShapiroS_succ n
    have ha : TauCeti.rudinShapiroSign (m + 1) = TauCeti.rudinShapiroSign (n + 1) := by omega
    exact hmn (Nat.succ.inj (rudinShapiroSTA_injective (Prod.ext h2.1 (Prod.ext h2.2 ha))))
  · simp only [curvePoint_def, Prod.mk.injEq] at h1 h2
    have hpm := (rudinShapiroS_and_T_parity m).1
    have hpn1 := (rudinShapiroS_and_T_parity (n + 1)).1
    have hpow_opp : (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ (m + 1)) := by
      rcases Nat.even_or_odd' (m + 1) with ⟨u, hm_par | hm_par⟩
      · obtain ⟨v, hn_par⟩ : ∃ v, n + 1 = 2 * v + 1 := ⟨(n + 1) / 2, by omega⟩
        rw [hm_par, hn_par, (even_two_mul u).neg_one_pow, (odd_two_mul_add_one v).neg_one_pow]
      · obtain ⟨v, hn_par⟩ : ∃ v, n + 1 = 2 * v := ⟨(n + 1) / 2, by omega⟩
        rw [hm_par, hn_par, (odd_two_mul_add_one u).neg_one_pow, (even_two_mul v).neg_one_pow]; ring
    have hsm := rudinShapiroS_succ m; have hsn := rudinShapiroS_succ n
    have htm := rudinShapiroT_succ m; have htn := rudinShapiroT_succ n
    have ha_opp : TauCeti.rudinShapiroSign (n + 1) = -TauCeti.rudinShapiroSign (m + 1) := by omega
    have ht_zero : (-1 : ℤ) ^ (m + 1) * TauCeti.rudinShapiroSign (m + 1) = 0 := by
      have hsum : ((-1 : ℤ) ^ (m + 1) * TauCeti.rudinShapiroSign (m + 1)) +
          ((-1 : ℤ) ^ (n + 1) * TauCeti.rudinShapiroSign (n + 1)) = 0 := by linarith
      rw [hpow_opp, ha_opp] at hsum; linarith
    rcases neg_one_pow_eq_or ℤ (m + 1) with hp | hp <;>
      rcases rudinShapiroSign_eq_one_or_neg_one (m + 1) with ha | ha <;>
      rw [hp, ha] at ht_zero <;> norm_num at ht_zero
  · exact hm_step_ne (h1.trans h2.symm)

private lemma rudinShapiroS_step_cases (k : ℕ) :
    rudinShapiroS (k + 1) = rudinShapiroS k + 1 ∨
      rudinShapiroS (k + 1) = rudinShapiroS k - 1 := by
  rw [rudinShapiroS_succ]
  rcases rudinShapiroSign_eq_one_or_neg_one (k + 1) with h | h <;> rw [h] <;> omega

private lemma rudinShapiroT_step_cases (k : ℕ) :
    rudinShapiroT (k + 1) = rudinShapiroT k + 1 ∨
      rudinShapiroT (k + 1) = rudinShapiroT k - 1 := by
  rw [rudinShapiroT_succ]
  rcases neg_one_pow_eq_or ℤ (k + 1) with hp | hp <;>
    rcases rudinShapiroSign_eq_one_or_neg_one (k + 1) with hs | hs <;> rw [hp, hs] <;> omega

private lemma unit_interval_box_of_mem_openSegment {x₁ x₂ : ℤ} {u : ℝ}
    (hstep : x₂ = x₁ + 1 ∨ x₂ = x₁ - 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hu : a * (x₁ : ℝ) + b * (x₂ : ℝ) = u) :
    ∃ I : ℤ, ((x₁ = I ∧ x₂ = I + 1) ∨ (x₁ = I + 1 ∧ x₂ = I)) ∧
      (I : ℝ) < u ∧ u < (I : ℝ) + 1 := by
  rcases hstep with rfl | rfl
  · push_cast at hu
    have hid : a * (x₁ : ℝ) + b * ((x₁ : ℝ) + 1) = (a + b) * (x₁ : ℝ) + b := by ring
    rw [hab, one_mul] at hid; exact ⟨x₁, Or.inl ⟨rfl, rfl⟩, by linarith, by linarith⟩
  · push_cast at hu
    have hid : a * (x₁ : ℝ) + b * ((x₁ : ℝ) - 1) = (a + b) * (x₁ : ℝ) - b := by ring
    rw [hab, one_mul] at hid
    exact ⟨x₁ - 1, Or.inr ⟨by omega, by omega⟩, by push_cast; linarith, by push_cast; linarith⟩

/-- The open Euclidean line segments joining consecutive vertices $P_k$ and $P_{k + 1}$ in
$\mathbb{R} \times \mathbb{R}$ are pairwise disjoint for all distinct $m \ne n$ in $\mathbb{N}$. -/
theorem pairwise_disjoint_openSegment_curvePointReal :
    Pairwise fun m n : ℕ ↦
      Disjoint (openSegment ℝ (curvePointReal m) (curvePointReal (m + 1)))
        (openSegment ℝ (curvePointReal n) (curvePointReal (n + 1))) := by
  intro m n hmn; rw [Set.disjoint_left]
  rintro ⟨u, v⟩ ⟨a₁, b₁, ha₁, hb₁, hab₁, hseg₁⟩ ⟨a₂, b₂, ha₂, hb₂, hab₂, hseg₂⟩
  simp only [curvePointReal_def, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
    at hseg₁ hseg₂
  obtain ⟨I₁, hI₁_ends, hI₁_lo, hI₁_hi⟩ :=
    unit_interval_box_of_mem_openSegment (rudinShapiroS_step_cases m) ha₁ hb₁ hab₁ hseg₁.1
  obtain ⟨I₂, hI₂_ends, hI₂_lo, hI₂_hi⟩ :=
    unit_interval_box_of_mem_openSegment (rudinShapiroS_step_cases n) ha₂ hb₂ hab₂ hseg₂.1
  obtain ⟨J₁, hJ₁_ends, hJ₁_lo, hJ₁_hi⟩ :=
    unit_interval_box_of_mem_openSegment (rudinShapiroT_step_cases m) ha₁ hb₁ hab₁ hseg₁.2
  obtain ⟨J₂, hJ₂_ends, hJ₂_lo, hJ₂_hi⟩ :=
    unit_interval_box_of_mem_openSegment (rudinShapiroT_step_cases n) ha₂ hb₂ hab₂ hseg₂.2
  have hint_eq : ∀ {A B : ℤ} {w : ℝ}, (A : ℝ) < w → w < (A : ℝ) + 1 → (B : ℝ) < w →
      w < (B : ℝ) + 1 → A = B := fun {A B w} h1 h2 h3 h4 ↦ by
    have ha : A < B + 1 := by exact_mod_cast (show (A : ℝ) < (B + 1 : ℤ) by push_cast; linarith)
    have hb : B < A + 1 := by exact_mod_cast (show (B : ℝ) < (A + 1 : ℤ) by push_cast; linarith)
    omega
  obtain rfl : I₁ = I₂ := hint_eq hI₁_lo hI₁_hi hI₂_lo hI₂_hi
  obtain rfl : J₁ = J₂ := hint_eq hJ₁_lo hJ₁_hi hJ₂_lo hJ₂_hi
  have hbox_mem : ∀ k : ℕ,
      ((rudinShapiroS k = I₁ ∧ rudinShapiroS (k + 1) = I₁ + 1) ∨
        (rudinShapiroS k = I₁ + 1 ∧ rudinShapiroS (k + 1) = I₁)) →
      ((rudinShapiroT k = J₁ ∧ rudinShapiroT (k + 1) = J₁ + 1) ∨
        (rudinShapiroT k = J₁ + 1 ∧ rudinShapiroT (k + 1) = J₁)) →
      ({curvePoint k, curvePoint (k + 1)} : Set (ℤ × ℤ)) =
        {(I₁, if (I₁ - J₁) % 2 = 0 then J₁ else J₁ + 1),
          (I₁ + 1, if (I₁ - J₁) % 2 = 0 then J₁ + 1 else J₁)} := by
    intro k hsk htk
    have hpk := (rudinShapiroS_and_T_parity k).2.2
    have hpk1 := (rudinShapiroS_and_T_parity (k + 1)).2.2
    ext ⟨x, y⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, curvePoint_def, Prod.mk.injEq]
    by_cases hpar : (I₁ - J₁) % 2 = 0 <;> simp only [hpar, ↓reduceIte] <;>
      rcases hsk with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩ <;> rcases htk with ⟨ht0, ht1⟩ | ⟨ht0, ht1⟩ <;>
      omega
  exact curvePoint_edge_ne hmn
    ((hbox_mem m hI₁_ends hJ₁_ends).trans (hbox_mem n hI₂_ends hJ₂_ends).symm)

private lemma curvePointReal_notMem_openSegment (j k : ℕ) :
    curvePointReal j ∉ openSegment ℝ (curvePointReal k) (curvePointReal (k + 1)) := by
  rintro ⟨a, b, ha, hb, hab, hseg⟩
  simp only [curvePointReal_def, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq] at hseg
  obtain ⟨I, _, hlo, hhi⟩ :=
    unit_interval_box_of_mem_openSegment (rudinShapiroS_step_cases k) ha hb hab hseg.1
  have h1 : I < rudinShapiroS j := by exact_mod_cast hlo
  have h2 : rudinShapiroS j < I + 1 := by exact_mod_cast (show (rudinShapiroS j : ℝ) < (I + 1 : ℤ)
    by push_cast; exact hhi)
  omega

private lemma mem_segment_iff_endpoints_or_openSegment {x y p : ℝ × ℝ} :
    p ∈ segment ℝ x y ↔ p = x ∨ p = y ∨ p ∈ openSegment ℝ x y := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · obtain rfl : b = 1 := by linarith
      exact Or.inr (Or.inl (by simp))
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · obtain rfl : a = 1 := by linarith
        exact Or.inl (by simp)
      · exact Or.inr (Or.inr ⟨a, b, ha_pos, hb_pos, hab, rfl⟩)
  · rintro (hp | hp | hp)
    · exact hp ▸ left_mem_segment ℝ x y
    · exact hp ▸ right_mem_segment ℝ x y
    · exact openSegment_subset_segment ℝ x y hp

/-- For any distinct steps $m \ne n$, a point in $\mathbb{R} \times \mathbb{R}$ lies in both closed
Euclidean segments $[P_m, P_{m + 1}]$ and $[P_n, P_{n + 1}]$ if and only if it is a common vertex
of the two steps. -/
theorem mem_inter_segment_curvePointReal_iff {m n : ℕ} (hmn : m ≠ n) (p : ℝ × ℝ) :
    p ∈ segment ℝ (curvePointReal m) (curvePointReal (m + 1)) ∩
        segment ℝ (curvePointReal n) (curvePointReal (n + 1)) ↔
      (p = curvePointReal m ∨ p = curvePointReal (m + 1)) ∧
        (p = curvePointReal n ∨ p = curvePointReal (n + 1)) := by
  rw [Set.mem_inter_iff, mem_segment_iff_endpoints_or_openSegment,
    mem_segment_iff_endpoints_or_openSegment]
  refine ⟨fun ⟨hm, hn⟩ ↦ ?_, fun ⟨hm, hn⟩ ↦
    ⟨hm.elim Or.inl (Or.inr ∘ Or.inl), hn.elim Or.inl (Or.inr ∘ Or.inl)⟩⟩
  rcases hm with rfl | rfl | hm_open <;> rcases hn with h1 | h2 | hn_open
  · exact ⟨Or.inl rfl, Or.inl h1⟩
  · exact ⟨Or.inl rfl, Or.inr h2⟩
  · exact absurd hn_open (curvePointReal_notMem_openSegment m n)
  · exact ⟨Or.inr rfl, Or.inl h1⟩
  · exact ⟨Or.inr rfl, Or.inr h2⟩
  · exact absurd hn_open (curvePointReal_notMem_openSegment (m + 1) n)
  · exact absurd (h1 ▸ hm_open) (curvePointReal_notMem_openSegment n m)
  · exact absurd (h2 ▸ hm_open) (curvePointReal_notMem_openSegment (n + 1) m)
  · exact absurd hn_open (Set.disjoint_left.mp
      (pairwise_disjoint_openSegment_curvePointReal hmn) hm_open)

private lemma curvePointReal_inj {i j : ℕ} (h : curvePointReal i = curvePointReal j) :
    curvePoint i = curvePoint j := by
  simp only [curvePointReal_def, curvePoint_def, Prod.mk.injEq] at h ⊢
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- Distinct closed Euclidean segments $[P_m, P_{m + 1}]$ and $[P_n, P_{n + 1}]$ ($m \ne n$) meet
in at most a single shared vertex. -/
theorem inter_segment_curvePointReal_subsingleton {m n : ℕ} (hmn : m ≠ n) :
    (segment ℝ (curvePointReal m) (curvePointReal (m + 1)) ∩
      segment ℝ (curvePointReal n) (curvePointReal (n + 1))).Subsingleton := by
  intro p₁ hp₁ p₂ hp₂
  rw [mem_inter_segment_curvePointReal_iff hmn] at hp₁ hp₂
  by_contra hne
  have hm_eq : ({curvePoint m, curvePoint (m + 1)} : Set (ℤ × ℤ)) =
      {curvePoint n, curvePoint (n + 1)} := by
    rcases hp₁.1 with rfl | rfl <;> rcases hp₂.1 with h2 | h2
    · exact absurd h2.symm hne
    · subst h2
      rcases hp₁.2 with h1n | h1n <;> rcases hp₂.2 with h2n | h2n
      · exact absurd (h1n.trans h2n.symm) hne
      · rw [curvePointReal_inj h1n, curvePointReal_inj h2n]
      · rw [curvePointReal_inj h1n, curvePointReal_inj h2n, Set.pair_comm]
      · exact absurd (h1n.trans h2n.symm) hne
    · subst h2
      rcases hp₁.2 with h1n | h1n <;> rcases hp₂.2 with h2n | h2n
      · exact absurd (h1n.trans h2n.symm) hne
      · rw [curvePointReal_inj h1n, curvePointReal_inj h2n, Set.pair_comm]
      · rw [curvePointReal_inj h1n, curvePointReal_inj h2n]
      · exact absurd (h1n.trans h2n.symm) hne
    · exact absurd h2.symm hne
  exact curvePoint_edge_ne hmn hm_eq

end Papers.arxiv_2302_00405
