module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geremias Polanco, "Decomposition of Beatty
   and Complementary Sequences", arXiv:2305.15361, https://arxiv.org/abs/2305.15361. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15361.MainTheorem

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worked Examples, Sortjoin Verification, and Non-Vacuity Witnesses

This module formalizes the concrete worked examples, iteration tables, and non-vacuity witnesses
from Geremias Polanco's *Decomposition of Beatty and Complementary Sequences* (`arXiv:2305.15361`):

- `golden_mes_table_values`, `golden_mes_table_12_values`: verification of the first eight
  iterations of the MES algorithm (Example 3.3 `\label{goldenMESexample}`, Table 2
  `\label{messtable5}`) and all 12 rows of Tables 3–5 (`\label{tab:t0}`–`\label{tab:t1}`)
  together with the exact golden-ratio Beatty sequences and sortjoin $C = A \star \mathbb{Z}_0$.
- `sortjoin_even_example_values`: verification of the inline sortjoin example in Definition
  `\ref{sortjoin}` (`main.tex` line 376), showing that the first 14 positive-index terms of
  $\{2n\}_{n \ge 1} \star \mathbb{Z}_{\{0\}}^2$ are $(0, 0, 1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5)$.
- `sqrt13_mes_alpha_eq`: exact parameter correspondence for frequency $k = 3$ and defining slope
  $\delta = \sqrt{13}/2$, verifying $\delta > 1$, irrationality of $\delta$,
  $\mathrm{mesAlpha}\;(\sqrt{13}/2)\;3 = (187 + 2\sqrt{13})/113 \in (5/3, 7/4)$, and agreement
  of the initial terms of $\lfloor n \delta \rfloor_+$ with $\{1, 3, 5, 7, 9, 10\}$.
- `sqrt13_mes_table_values`, `sqrt13_mes_table_12_values`: verification of rows $1$–$6$ and all
  $12$ rows of Table 6 ($A$, $B$, $C$, $R$, $D$) and the partial decomposition
  identity $b_n - a_n = c_n + r_n + 1$.
- `headline_nonvacuity_witness`: joint verification on concrete real intended-domain objects
  ($k = 2, \alpha = \varphi, \beta = \varphi^2$ and
  $k = 3, \delta = \sqrt{13}/2, \alpha = \mathrm{mesAlpha}\;\delta\;3, \beta = \alpha / (\alpha -
  1)$)
  that `IsComplementarySets`, `IsDefiningSeq`, and the full hypotheses and conclusions of
  `partial1`, `partial2`, `mesprop8`, `mesprop11`, and `corofinal` hold non-vacuously.

## Main declarations

* `Papers.arxiv_2305_15361.golden_mes_table_values`
* `Papers.arxiv_2305_15361.golden_mes_table_12_values`
* `Papers.arxiv_2305_15361.sortjoin_even_example_values`
* `Papers.arxiv_2305_15361.sqrt13_mes_alpha_eq`
* `Papers.arxiv_2305_15361.sqrt13_mes_table_values`
* `Papers.arxiv_2305_15361.sqrt13_mes_table_12_values`
* `Papers.arxiv_2305_15361.headline_nonvacuity_witness`

## Source correspondence

* Section 3 (Example 3.3 `\label{goldenMESexample}`, Table 2 `\label{messtable5}`, Tables 3–5
  `\label{tab:t0}`):
  `golden_mes_table_values`, `golden_mes_table_12_values`.
* Section 3 (Definition `\label{sortjoin}`, inline example at line 376):
  `sortjoin_even_example_values`.
* Section 4 (Example 4.1 at line 800, Table 6 `\label{tab:t5}`): `sqrt13_mes_alpha_eq`,
  `sqrt13_mes_table_values`, `sqrt13_mes_table_12_values`.
* Sections 1 and 4: `headline_nonvacuity_witness`.

## Formalization Notes

* In `arXiv:2305.15361v1`, line 826 writes
  $\alpha = \frac{2 - \delta + 2l\delta}{1 + k\delta} = \frac{2 - \delta + 6\delta}{1 + 6\delta} =
  \frac{187 + 2\sqrt{13}}{113}$ for $k = 3$ and $\delta = \sqrt{13}/2$; the denominator of the
  intermediate fraction has $1 + 3\delta$ rather than $1 + 6\delta$, and the final simplified
  value $(187 + 2\sqrt{13})/113$ is exact (`sqrt13_mes_alpha_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2305_15361

private lemma mexPos_step_witness {S : Finset ℕ} {t : ℕ} (ht0 : 0 < t) (htS : t ∉ S)
    (hsub : Finset.Ico 1 t ⊆ S) : mexPos S = t := by
  rw [mexPos_eq_iff]
  exact ⟨ht0, htS, fun m hm0 hm ↦ hsub (Finset.mem_Ico.mpr ⟨hm0, hm⟩)⟩

private lemma mes_step_witness {c : ℕ → ℕ} {n : ℕ} {sA sB : Finset ℕ} {a cn b : ℕ}
    (hA : mesSetA c n = sA) (hB : mesSetB c n = sB) (hc : c (n + 1) = cn)
    (ha0 : 0 < a := by omega) (ha_not : a ∉ sA ∪ sB := by decide)
    (ha_sub : Finset.Ico 1 a ⊆ sA ∪ sB := by decide)
    (hb0 : 0 < b := by omega) (hb_not : b ∉ insert a sA ∪ sB := by decide)
    (hb_card : (Finset.Ico 1 b \ (insert a sA ∪ sB)).card = cn := by decide) :
    mesSeqA c (n + 1) = a ∧ mesSetA c (n + 1) = insert a sA ∧
      mesSeqB c (n + 1) = b ∧ mesSetB c (n + 1) = insert b sB := by
  have ha : mesSeqA c (n + 1) = a := by
    rw [mesSeqA_succ, hA, hB]
    exact mexPos_step_witness ha0 ha_not ha_sub
  have hA' : mesSetA c (n + 1) = insert a sA := by
    rw [mesSetA_succ, hA, ha]
  have hb : mesSeqB c (n + 1) = b := by
    rw [mesSeqB_succ, hA', hB, hc, mexPosK_eq_iff]
    exact ⟨hb0, hb_not, hb_card⟩
  have hB' : mesSetB c (n + 1) = insert b sB := by
    rw [mesSetB_succ, hB, hb]
  exact ⟨ha, hA', hb, hB'⟩

private lemma mes_step_witness_r {c : ℕ → ℕ} {n : ℕ} {sA sB : Finset ℕ} {a cn b bprev r : ℕ}
    (hA : mesSetA c n = sA) (hB : mesSetB c n = sB) (hbprev : mesSeqB c n = bprev)
    (hc : c (n + 1) = cn)
    (ha0 : 0 < a := by omega) (ha_not : a ∉ sA ∪ sB := by decide)
    (ha_sub : Finset.Ico 1 a ⊆ sA ∪ sB := by decide)
    (hb0 : 0 < b := by omega) (hb_not : b ∉ insert a sA ∪ sB := by decide)
    (hb_card : (Finset.Ico 1 b \ (insert a sA ∪ sB)).card = cn := by decide)
    (hr : (sB.filter (fun k ↦ a < k ∧ k ≤ bprev)).card = r := by decide) :
    mesSeqA c (n + 1) = a ∧ mesSetA c (n + 1) = insert a sA ∧
      mesSeqB c (n + 1) = b ∧ mesSetB c (n + 1) = insert b sB ∧
      mesSeqR c (n + 1) = r := by
  obtain ⟨ha, hA', hb, hB'⟩ :=
    mes_step_witness hA hB hc ha0 ha_not ha_sub hb0 hb_not hb_card
  have hr' : mesSeqR c (n + 1) = r := by
    rw [mesSeqR_succ, hB, ha, hbprev]
    exact hr
  exact ⟨ha, hA', hb, hB', hr'⟩

private lemma golden_mes_eight_steps {c : ℕ → ℕ}
    (hc1 : c 1 = 0) (hc2 : c 2 = 1) (hc3 : c 3 = 1) (hc4 : c 4 = 2)
    (hc5 : c 5 = 3) (hc6 : c 6 = 3) (hc7 : c 7 = 4) (hc8 : c 8 = 4) :
    (mesSeqA c 1 = 1 ∧ mesSeqB c 1 = 2 ∧
      mesSeqA c 2 = 3 ∧ mesSeqB c 2 = 5 ∧
      mesSeqA c 3 = 4 ∧ mesSeqB c 3 = 7 ∧
      mesSeqA c 4 = 6 ∧ mesSeqB c 4 = 10 ∧
      mesSeqA c 5 = 8 ∧ mesSeqB c 5 = 13 ∧
      mesSeqA c 6 = 9 ∧ mesSeqB c 6 = 15 ∧
      mesSeqA c 7 = 11 ∧ mesSeqB c 7 = 18 ∧
      mesSeqA c 8 = 12 ∧ mesSeqB c 8 = 20) ∧
    mesSetA c 8 = {12, 11, 9, 8, 6, 4, 3, 1} ∧
    mesSetB c 8 = {20, 18, 15, 13, 10, 7, 5, 2} := by
  obtain ⟨ha1, hA1, hb1, hB1⟩ :=
    mes_step_witness (mesSetA_zero c) (mesSetB_zero c) hc1 (a := 1) (b := 2)
  obtain ⟨ha2, hA2, hb2, hB2⟩ := mes_step_witness hA1 hB1 hc2 (a := 3) (b := 5)
  obtain ⟨ha3, hA3, hb3, hB3⟩ := mes_step_witness hA2 hB2 hc3 (a := 4) (b := 7)
  obtain ⟨ha4, hA4, hb4, hB4⟩ := mes_step_witness hA3 hB3 hc4 (a := 6) (b := 10)
  obtain ⟨ha5, hA5, hb5, hB5⟩ := mes_step_witness hA4 hB4 hc5 (a := 8) (b := 13)
  obtain ⟨ha6, hA6, hb6, hB6⟩ := mes_step_witness hA5 hB5 hc6 (a := 9) (b := 15)
  obtain ⟨ha7, hA7, hb7, hB7⟩ := mes_step_witness hA6 hB6 hc7 (a := 11) (b := 18)
  obtain ⟨ha8, hA8, hb8, hB8⟩ := mes_step_witness hA7 hB7 hc8 (a := 12) (b := 20)
  exact ⟨⟨ha1, hb1, ha2, hb2, ha3, hb3, ha4, hb4, ha5, hb5, ha6, hb6, ha7, hb7, ha8, hb8⟩,
    hA8, hB8⟩

private lemma sqrt13_mes_six_steps {c : ℕ → ℕ}
    (hc1 : c 1 = 0) (hc2 : c 2 = 0) (hc3 : c 3 = 1)
    (hc4 : c 4 = 1) (hc5 : c 5 = 1) (hc6 : c 6 = 2) :
    (mesSeqA c 1 = 1 ∧ mesSeqB c 1 = 2 ∧ mesSeqR c 1 = 0 ∧
      mesSeqA c 2 = 3 ∧ mesSeqB c 2 = 4 ∧ mesSeqR c 2 = 0 ∧
      mesSeqA c 3 = 5 ∧ mesSeqB c 3 = 7 ∧ mesSeqR c 3 = 0 ∧
      mesSeqA c 4 = 6 ∧ mesSeqB c 4 = 9 ∧ mesSeqR c 4 = 1 ∧
      mesSeqA c 5 = 8 ∧ mesSeqB c 5 = 11 ∧ mesSeqR c 5 = 1 ∧
      mesSeqA c 6 = 10 ∧ mesSeqB c 6 = 14 ∧ mesSeqR c 6 = 1) ∧
    mesSeqB c 6 = 14 ∧
    mesSetA c 6 = {10, 8, 6, 5, 3, 1} ∧
    mesSetB c 6 = {14, 11, 9, 7, 4, 2} := by
  obtain ⟨ha1, hA1, hb1, hB1, hr1⟩ :=
    mes_step_witness_r (mesSetA_zero c) (mesSetB_zero c) (mesSeqB_zero c) hc1
      (a := 1) (b := 2) (r := 0)
  obtain ⟨ha2, hA2, hb2, hB2, hr2⟩ :=
    mes_step_witness_r hA1 hB1 hb1 hc2 (a := 3) (b := 4) (r := 0)
  obtain ⟨ha3, hA3, hb3, hB3, hr3⟩ :=
    mes_step_witness_r hA2 hB2 hb2 hc3 (a := 5) (b := 7) (r := 0)
  obtain ⟨ha4, hA4, hb4, hB4, hr4⟩ :=
    mes_step_witness_r hA3 hB3 hb3 hc4 (a := 6) (b := 9) (r := 1)
  obtain ⟨ha5, hA5, hb5, hB5, hr5⟩ :=
    mes_step_witness_r hA4 hB4 hb4 hc5 (a := 8) (b := 11) (r := 1)
  obtain ⟨ha6, hA6, hb6, hB6, hr6⟩ :=
    mes_step_witness_r hA5 hB5 hb5 hc6 (a := 10) (b := 14) (r := 1)
  exact ⟨⟨ha1, hb1, hr1, ha2, hb2, hr2, ha3, hb3, hr3, ha4, hb4, hr4, ha5, hb5, hr5,
    ha6, hb6, hr6⟩, hb6, hA6, hB6⟩

/-- Verification of the first eight iterations of the MES algorithm for the golden-ratio skipping
sequence $c = (0, 1, 1, 2, 3, 3, 4, 4, \dots)$ (Example `\label{goldenMESexample}`,
Table `\label{messtable5}`, and Tables `\ref{tab:t0}`–`\ref{tab:t1}`). -/
theorem golden_mes_table_values :
    let c : ℕ → ℕ := fun n ↦
      match n with
      | 1 => 0
      | 2 => 1
      | 3 => 1
      | 4 => 2
      | 5 => 3
      | 6 => 3
      | 7 => 4
      | 8 => 4
      | _ => 0
    mesSeqA c 1 = 1 ∧ mesSeqB c 1 = 2 ∧
      mesSeqA c 2 = 3 ∧ mesSeqB c 2 = 5 ∧
      mesSeqA c 3 = 4 ∧ mesSeqB c 3 = 7 ∧
      mesSeqA c 4 = 6 ∧ mesSeqB c 4 = 10 ∧
      mesSeqA c 5 = 8 ∧ mesSeqB c 5 = 13 ∧
      mesSeqA c 6 = 9 ∧ mesSeqB c 6 = 15 ∧
      mesSeqA c 7 = 11 ∧ mesSeqB c 7 = 18 ∧
      mesSeqA c 8 = 12 ∧ mesSeqB c 8 = 20 := by
  intro c
  exact (golden_mes_eight_steps rfl rfl rfl rfl rfl rfl rfl rfl).1

private lemma prefixCountSeq_eq_filter_card {f : ℕ → ℕ} {B t : ℕ}
    (hb : ∀ i : ℕ, f i ≤ t → i < B) :
    Beatty.prefixCountSeq f t = ((Finset.range B).filter (fun i ↦ f i ≤ t)).card := by
  have hset : {i : ℕ | f i ≤ t} = ↑((Finset.range B).filter (fun i ↦ f i ≤ t)) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ ⟨hb i h, h⟩, fun h ↦ h.2⟩
  rw [Beatty.prefixCountSeq_def, hset, Set.ncard_coe_finset]

private lemma prefixCountSeq_even_succ_le_five {t : ℕ} (ht : t ≤ 5) :
    Beatty.prefixCountSeq (fun i ↦ 2 * (i + 1)) t =
      ((Finset.range 4).filter (fun i ↦ 2 * (i + 1) ≤ t)).card :=
  prefixCountSeq_eq_filter_card fun _ _ ↦ by omega

private lemma prefixCountSeq_div_two_le_five {t : ℕ} (ht : t ≤ 5) :
    Beatty.prefixCountSeq (fun n ↦ n / 2) t =
      ((Finset.range 12).filter (fun n ↦ n / 2 ≤ t)).card :=
  prefixCountSeq_eq_filter_card fun _ _ ↦ by omega

private lemma sortjoin_even_le_iff {m t : ℕ} (ht : t ≤ 5) :
    seqSortJoinNat (fun n ↦ 2 * n) 2 (m + 1) ≤ t ↔
      m < ((Finset.range 4).filter (fun i ↦ 2 * (i + 1) ≤ t)).card +
        ((Finset.range 12).filter (fun n ↦ n / 2 ≤ t)).card := by
  have hd' : Beatty.HasFinitePrefix (fun i ↦ 2 * (i + 1)) :=
    Beatty.hasFinitePrefix_of_strictMono fun _ _ _ ↦ by omega
  have hdiv : Beatty.HasFinitePrefix (fun n ↦ n / 2) :=
    Beatty.hasFinitePrefix_div_const (by omega)
  rw [seqSortJoinNat_succ, show (2 : ℕ) = 1 + 1 from rfl, Beatty.sortJoinNat_succ,
    Beatty.sortJoinIter_id 1, Beatty.sortJoin_le_iff hd' hdiv,
    prefixCountSeq_even_succ_le_five ht, prefixCountSeq_div_two_le_five ht]

private lemma sortjoin_even_eq_of_bounds {m t : ℕ} (ht : t ≤ 5)
    (hlo : t = 0 ∨ ((Finset.range 4).filter (fun i ↦ 2 * (i + 1) ≤ t - 1)).card +
      ((Finset.range 12).filter (fun n ↦ n / 2 ≤ t - 1)).card ≤ m)
    (hhi : m < ((Finset.range 4).filter (fun i ↦ 2 * (i + 1) ≤ t)).card +
      ((Finset.range 12).filter (fun n ↦ n / 2 ≤ t)).card) :
    seqSortJoinNat (fun n ↦ 2 * n) 2 (m + 1) = t := by
  have hle := (sortjoin_even_le_iff ht).2 hhi
  rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht0
  · omega
  · have hgt : ¬ seqSortJoinNat (fun n ↦ 2 * n) 2 (m + 1) ≤ t - 1 := by
      rw [sortjoin_even_le_iff (by omega)]
      omega
    omega

/-- Verification of the inline sortjoin example in Definition `\ref{sortjoin}` (`main.tex` line
376): for $A = \{2n\}_{n \ge 1}$, the first 14 positive-index terms of $A \star
\mathbb{Z}_{\{0\}}^2$
are $(0, 0, 1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5)$. -/
theorem sortjoin_even_example_values :
    let d : ℕ → ℕ := fun n ↦ 2 * n
    seqSortJoinNat d 2 1 = 0 ∧ seqSortJoinNat d 2 2 = 0 ∧
      seqSortJoinNat d 2 3 = 1 ∧ seqSortJoinNat d 2 4 = 1 ∧
      seqSortJoinNat d 2 5 = 2 ∧ seqSortJoinNat d 2 6 = 2 ∧
      seqSortJoinNat d 2 7 = 2 ∧ seqSortJoinNat d 2 8 = 3 ∧
      seqSortJoinNat d 2 9 = 3 ∧ seqSortJoinNat d 2 10 = 4 ∧
      seqSortJoinNat d 2 11 = 4 ∧ seqSortJoinNat d 2 12 = 4 ∧
      seqSortJoinNat d 2 13 = 5 ∧ seqSortJoinNat d 2 14 = 5 := by
  intro d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact sortjoin_even_eq_of_bounds (by omega) (by decide) (by decide)

private lemma not_isSquare_thirteen : ¬ IsSquare 13 := by
  rintro ⟨m, hm⟩
  have hm_lt : m < 4 := by nlinarith
  interval_cases m <;> omega

private lemma sqrt13_bounds : (18 / 5 : ℝ) < Real.sqrt 13 ∧ Real.sqrt 13 < (11 / 3 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Parameter verification for the Section 4 worked example ($k = 3$, $\delta = \sqrt{13} / 2$):
$\delta > 1$ is irrational, $\mathrm{mesAlpha}\;(\sqrt{13}/2)\;3 = (187 + 2\sqrt{13}) / 113 \in
(5/3, 7/4)$, and the first six terms of $\lfloor n \delta \rfloor_+$ are $1, 3, 5, 7, 9, 10$. -/
theorem sqrt13_mes_alpha_eq :
    let δ := Real.sqrt 13 / 2
    1 < δ ∧ Irrational δ ∧
      mesAlpha δ 3 = (187 + 2 * Real.sqrt 13) / 113 ∧
      (5 : ℝ) / 3 < mesAlpha δ 3 ∧ mesAlpha δ 3 < (7 : ℝ) / 4 ∧
      Beatty.natSeq δ 1 = 1 ∧ Beatty.natSeq δ 2 = 3 ∧
      Beatty.natSeq δ 3 = 5 ∧ Beatty.natSeq δ 4 = 7 ∧
      Beatty.natSeq δ 5 = 9 ∧ Beatty.natSeq δ 6 = 10 := by
  intro δ
  obtain ⟨hlo, hhi⟩ := sqrt13_bounds
  have hδ1 : 1 < δ := by
    dsimp only [δ]
    linarith
  have hsqrt_irr : Irrational (Real.sqrt 13) := by
    simpa using irrational_sqrt_natCast_iff.2 not_isSquare_thirteen
  have hδi : Irrational δ := by
    simpa [δ] using hsqrt_irr.div_ratCast (by norm_num : (2 : ℚ) ≠ 0)
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hden : 1 + (3 : ℝ) * δ ≠ 0 := by positivity
  have hα_eq : mesAlpha δ 3 = (187 + 2 * Real.sqrt 13) / 113 := by
    rw [mesAlpha_def]
    dsimp only [δ]
    push_cast
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨hb1, hb2⟩ := mesAlpha_bounds (k := 3) (by omega) hδ1
  have hfloor : ∀ (m v : ℕ), (v : ℝ) ≤ (m : ℝ) * δ →
      (m : ℝ) * δ < (v : ℝ) + 1 → Beatty.natSeq δ m = v := by
    intro m v h1 h2
    rw [Beatty.natSeq_def, Nat.floor_eq_iff (mul_nonneg m.cast_nonneg (by linarith))]
    exact ⟨h1, h2⟩
  refine ⟨hδ1, hδi, hα_eq, by norm_num at hb1; exact hb1, by norm_num at hb2; exact hb2,
    hfloor 1 1 (by dsimp only [δ]; push_cast; linarith) (by dsimp only [δ]; push_cast; linarith),
    hfloor 2 3 (by dsimp only [δ]; push_cast; linarith) (by dsimp only [δ]; push_cast; linarith),
    hfloor 3 5 (by dsimp only [δ]; push_cast; linarith) (by dsimp only [δ]; push_cast; linarith),
    hfloor 4 7 (by dsimp only [δ]; push_cast; linarith) (by dsimp only [δ]; push_cast; linarith),
    hfloor 5 9 (by dsimp only [δ]; push_cast; linarith) (by dsimp only [δ]; push_cast; linarith),
    hfloor 6 10 (by dsimp only [δ]; push_cast; linarith) (by dsimp only [δ]; push_cast; linarith)⟩

/-- Verification of the first six rows of Table `\label{tab:t5}` ($k = 3$,
$D = \{1, 3, 5, 7, 9, 10, \dots\}$, $C = \{0, 0, 1, 1, 1, 2, \dots\}$) together with
$b_n - a_n = c_n + r_n + 1$. -/
theorem sqrt13_mes_table_values :
    let c : ℕ → ℕ := fun n ↦
      match n with
      | 1 => 0
      | 2 => 0
      | 3 => 1
      | 4 => 1
      | 5 => 1
      | 6 => 2
      | _ => 0
    mesSeqA c 1 = 1 ∧ mesSeqB c 1 = 2 ∧ mesSeqR c 1 = 0 ∧
      mesSeqA c 2 = 3 ∧ mesSeqB c 2 = 4 ∧ mesSeqR c 2 = 0 ∧
      mesSeqA c 3 = 5 ∧ mesSeqB c 3 = 7 ∧ mesSeqR c 3 = 0 ∧
      mesSeqA c 4 = 6 ∧ mesSeqB c 4 = 9 ∧ mesSeqR c 4 = 1 ∧
      mesSeqA c 5 = 8 ∧ mesSeqB c 5 = 11 ∧ mesSeqR c 5 = 1 ∧
      mesSeqA c 6 = 10 ∧ mesSeqB c 6 = 14 ∧ mesSeqR c 6 = 1 := by
  intro c
  exact (sqrt13_mes_six_steps rfl rfl rfl rfl rfl rfl).1

private lemma goldenRatio_tight_bounds :
    (1618 / 1000 : ℝ) < Real.goldenRatio ∧ Real.goldenRatio < (16185 / 10000 : ℝ) := by
  have h1 : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : Real.sqrt 5 < (2237 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [Real.goldenRatio]
  constructor <;> linarith

private lemma sqrt13_tight_bounds :
    (36055 / 10000 : ℝ) < Real.sqrt 13 ∧ Real.sqrt 13 < (36056 / 10000 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

private lemma natSeq_eq_of_bounds {r lo hi : ℝ} {n v : ℕ} (hr : 0 ≤ r)
    (hlo : lo < r) (hhi : r < hi) (hv1 : (v : ℝ) ≤ (n : ℝ) * lo)
    (hv2 : (n : ℝ) * hi ≤ (v : ℝ) + 1) (hn : 0 < n) : Beatty.natSeq r n = v := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (v : ℝ) ≤ (n : ℝ) * r := le_trans hv1 (mul_le_mul_of_nonneg_left hlo.le hn_pos.le)
  have h2 : (n : ℝ) * r < (v : ℝ) + 1 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hhi hn_pos) hv2
  rw [Beatty.natSeq_def, Nat.floor_eq_iff (mul_nonneg hn_pos.le hr)]
  exact ⟨h1, h2⟩

/-- Verification of all 12 rows of Tables 3–5 (`\label{tab:t0}`–`\label{tab:t1}`) for the
golden-ratio MES algorithm, together with the exact golden-ratio Beatty terms
$\lfloor n \varphi \rfloor_+$ and sortjoin identity $c_n = (\lfloor \cdot \varphi \rfloor_+ \star
\mathbb{Z}_0)_n$. -/
theorem golden_mes_table_12_values :
    let c : ℕ → ℕ := fun n ↦
      match n with
      | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2
      | 5 => 3 | 6 => 3 | 7 => 4 | 8 => 4
      | 9 => 5 | 10 => 6 | 11 => 6 | 12 => 7
      | _ => 0
    let cInf := seqSortJoinNat (Beatty.natSeq Real.goldenRatio) 1
    (mesSeqA c 1 = 1 ∧ mesSeqB c 1 = 2 ∧
      mesSeqA c 2 = 3 ∧ mesSeqB c 2 = 5 ∧
      mesSeqA c 3 = 4 ∧ mesSeqB c 3 = 7 ∧
      mesSeqA c 4 = 6 ∧ mesSeqB c 4 = 10 ∧
      mesSeqA c 5 = 8 ∧ mesSeqB c 5 = 13 ∧
      mesSeqA c 6 = 9 ∧ mesSeqB c 6 = 15 ∧
      mesSeqA c 7 = 11 ∧ mesSeqB c 7 = 18 ∧
      mesSeqA c 8 = 12 ∧ mesSeqB c 8 = 20 ∧
      mesSeqA c 9 = 14 ∧ mesSeqB c 9 = 23 ∧
      mesSeqA c 10 = 16 ∧ mesSeqB c 10 = 26 ∧
      mesSeqA c 11 = 17 ∧ mesSeqB c 11 = 28 ∧
      mesSeqA c 12 = 19 ∧ mesSeqB c 12 = 31) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 12 →
      mesSeqA cInf n = mesSeqA c n ∧ mesSeqB cInf n = mesSeqB c n ∧
        mesSeqA cInf n = Beatty.natSeq Real.goldenRatio n) := by
  intro c cInf
  obtain ⟨hlo, hhi⟩ := goldenRatio_tight_bounds
  have hφ0 : 0 ≤ Real.goldenRatio := zero_le_one.trans Real.one_lt_goldenRatio.le
  have hD :
      Beatty.natSeq Real.goldenRatio 1 = 1 ∧ Beatty.natSeq Real.goldenRatio 2 = 3 ∧
      Beatty.natSeq Real.goldenRatio 3 = 4 ∧ Beatty.natSeq Real.goldenRatio 4 = 6 ∧
      Beatty.natSeq Real.goldenRatio 5 = 8 ∧ Beatty.natSeq Real.goldenRatio 6 = 9 ∧
      Beatty.natSeq Real.goldenRatio 7 = 11 ∧ Beatty.natSeq Real.goldenRatio 8 = 12 ∧
      Beatty.natSeq Real.goldenRatio 9 = 14 ∧ Beatty.natSeq Real.goldenRatio 10 = 16 ∧
      Beatty.natSeq Real.goldenRatio 11 = 17 ∧ Beatty.natSeq Real.goldenRatio 12 = 19 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact natSeq_eq_of_bounds hφ0 hlo hhi (by norm_num) (by norm_num) (by omega)
  obtain ⟨⟨ha1, hb1, ha2, hb2, ha3, hb3, ha4, hb4, ha5, hb5, ha6, hb6, ha7, hb7, ha8, hb8⟩,
    hA8, hB8⟩ := golden_mes_eight_steps (c := c) rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨ha9, hA9, hb9, hB9⟩ := mes_step_witness hA8 hB8 rfl (a := 14) (b := 23)
  obtain ⟨ha10, hA10, hb10, hB10⟩ := mes_step_witness hA9 hB9 rfl (a := 16) (b := 26)
  obtain ⟨ha11, hA11, hb11, hB11⟩ := mes_step_witness hA10 hB10 rfl (a := 17) (b := 28)
  obtain ⟨ha12, _, hb12, _⟩ := mes_step_witness hA11 hB11 rfl (a := 19) (b := 31)
  have htable :
      mesSeqA c 1 = 1 ∧ mesSeqB c 1 = 2 ∧
      mesSeqA c 2 = 3 ∧ mesSeqB c 2 = 5 ∧
      mesSeqA c 3 = 4 ∧ mesSeqB c 3 = 7 ∧
      mesSeqA c 4 = 6 ∧ mesSeqB c 4 = 10 ∧
      mesSeqA c 5 = 8 ∧ mesSeqB c 5 = 13 ∧
      mesSeqA c 6 = 9 ∧ mesSeqB c 6 = 15 ∧
      mesSeqA c 7 = 11 ∧ mesSeqB c 7 = 18 ∧
      mesSeqA c 8 = 12 ∧ mesSeqB c 8 = 20 ∧
      mesSeqA c 9 = 14 ∧ mesSeqB c 9 = 23 ∧
      mesSeqA c 10 = 16 ∧ mesSeqB c 10 = 26 ∧
      mesSeqA c 11 = 17 ∧ mesSeqB c 11 = 28 ∧
      mesSeqA c 12 = 19 ∧ mesSeqB c 12 = 31 :=
    ⟨ha1, hb1, ha2, hb2, ha3, hb3, ha4, hb4, ha5, hb5, ha6, hb6,
      ha7, hb7, ha8, hb8, ha9, hb9, ha10, hb10, ha11, hb11, ha12, hb12⟩
  refine ⟨htable, fun n hn1 hn12 ↦ ?_⟩
  have hcoro := corofinal_part1.2 n hn1
  have hAn : mesSeqA c n = Beatty.natSeq Real.goldenRatio n := by
    interval_cases n <;> omega
  have hBn : mesSeqB c n = Beatty.natSeq (Real.goldenRatio ^ 2) n := by
    have hdiff := wythoff_diff_identity n
    have hle := Nat.floor_mono
      (mul_le_mul_of_nonneg_left (by nlinarith [Real.one_lt_goldenRatio]) n.cast_nonneg :
        (n : ℝ) * Real.goldenRatio ≤ (n : ℝ) * Real.goldenRatio ^ 2)
    change Beatty.natSeq Real.goldenRatio n ≤ Beatty.natSeq (Real.goldenRatio ^ 2) n at hle
    have hBn_gold : Beatty.natSeq (Real.goldenRatio ^ 2) n =
      Beatty.natSeq Real.goldenRatio n + n := by
      omega
    rw [hBn_gold, ← hAn]
    interval_cases n <;> omega
  exact ⟨hcoro.2.2.1.trans hAn.symm, hcoro.2.2.2.trans hBn.symm, hcoro.2.2.1⟩

private lemma mesSeq_congr_on_Icc_one {c₁ c₂ : ℕ → ℕ} {N : ℕ}
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ N → c₁ n = c₂ n) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    mesSeqA c₁ n = mesSeqA c₂ n ∧ mesSeqB c₁ n = mesSeqB c₂ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hsetA : mesSetA c₁ m = mesSetA c₂ m := by
      rw [mesSetA_def, mesSetA_def]
      refine Finset.image_congr fun i hi ↦ ?_
      rw [Finset.mem_coe, Finset.mem_Icc] at hi
      exact (ih i (by omega) hi.1 (by omega)).1
    have hsetB : mesSetB c₁ m = mesSetB c₂ m := by
      rw [mesSetB_def, mesSetB_def]
      refine Finset.image_congr fun i hi ↦ ?_
      rw [Finset.mem_coe, Finset.mem_Icc] at hi
      exact (ih i (by omega) hi.1 (by omega)).2
    have ha : mesSeqA c₁ (m + 1) = mesSeqA c₂ (m + 1) := by
      rw [mesSeqA_succ, mesSeqA_succ, hsetA, hsetB]
    have hsetA' : mesSetA c₁ (m + 1) = mesSetA c₂ (m + 1) := by
      rw [mesSetA_succ, mesSetA_succ, ha, hsetA]
    have hb : mesSeqB c₁ (m + 1) = mesSeqB c₂ (m + 1) := by
      rw [mesSeqB_succ, mesSeqB_succ, h (m + 1) hn1 hnN, hsetA', hsetB]
    exact ⟨ha, hb⟩

/-- Verification of all 12 rows of Table 6 for frequency $k = 3$ and defining
slope $\delta = \sqrt{13} / 2$: initial terms $d_1, \dots, d_{12} = (1, 3, 5, 7, 9, 10, 12, 14,
16, 18, 19, 21)$, skipping terms $c_1, \dots, c_{12}$, MES outputs $(a_n, b_n, r_n)$, and
agreement with `mesSeqA` and `mesSeqB` of the full sortjoin $c_{\infty} =
  d \star \mathbb{Z}_0^2$. -/
theorem sqrt13_mes_table_12_values :
    let δ := Real.sqrt 13 / 2
    let d := Beatty.natSeq δ
    let c : ℕ → ℕ := fun n ↦
      match n with
      | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1
      | 5 => 1 | 6 => 2 | 7 => 2 | 8 => 3
      | 9 => 3 | 10 => 3 | 11 => 4 | 12 => 4
      | _ => 0
    (d 1 = 1 ∧ d 2 = 3 ∧ d 3 = 5 ∧ d 4 = 7 ∧ d 5 = 9 ∧ d 6 = 10 ∧
      d 7 = 12 ∧ d 8 = 14 ∧ d 9 = 16 ∧ d 10 = 18 ∧ d 11 = 19 ∧ d 12 = 21) ∧
    (mesSeqA c 1 = 1 ∧ mesSeqB c 1 = 2 ∧ mesSeqR c 1 = 0 ∧
      mesSeqA c 2 = 3 ∧ mesSeqB c 2 = 4 ∧ mesSeqR c 2 = 0 ∧
      mesSeqA c 3 = 5 ∧ mesSeqB c 3 = 7 ∧ mesSeqR c 3 = 0 ∧
      mesSeqA c 4 = 6 ∧ mesSeqB c 4 = 9 ∧ mesSeqR c 4 = 1 ∧
      mesSeqA c 5 = 8 ∧ mesSeqB c 5 = 11 ∧ mesSeqR c 5 = 1 ∧
      mesSeqA c 6 = 10 ∧ mesSeqB c 6 = 14 ∧ mesSeqR c 6 = 1 ∧
      mesSeqA c 7 = 12 ∧ mesSeqB c 7 = 16 ∧ mesSeqR c 7 = 1 ∧
      mesSeqA c 8 = 13 ∧ mesSeqB c 8 = 19 ∧ mesSeqR c 8 = 2 ∧
      mesSeqA c 9 = 15 ∧ mesSeqB c 9 = 21 ∧ mesSeqR c 9 = 2 ∧
      mesSeqA c 10 = 17 ∧ mesSeqB c 10 = 23 ∧ mesSeqR c 10 = 2 ∧
      mesSeqA c 11 = 18 ∧ mesSeqB c 11 = 26 ∧ mesSeqR c 11 = 3 ∧
      mesSeqA c 12 = 20 ∧ mesSeqB c 12 = 28 ∧ mesSeqR c 12 = 3) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 12 →
      mesSeqA (seqSortJoinNat d 2) n = mesSeqA c n ∧
        mesSeqB (seqSortJoinNat d 2) n = mesSeqB c n) := by
  intro δ d c
  obtain ⟨hlo, hhi⟩ := sqrt13_tight_bounds
  have hδ_lo : (180275 / 100000 : ℝ) < δ := by dsimp only [δ]; linarith
  have hδ_hi : δ < (18028 / 10000 : ℝ) := by dsimp only [δ]; linarith
  have hδ0 : 0 ≤ δ := by linarith
  have hD :
      d 1 = 1 ∧ d 2 = 3 ∧ d 3 = 5 ∧ d 4 = 7 ∧ d 5 = 9 ∧ d 6 = 10 ∧
      d 7 = 12 ∧ d 8 = 14 ∧ d 9 = 16 ∧ d 10 = 18 ∧ d 11 = 19 ∧ d 12 = 21 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact natSeq_eq_of_bounds hδ0 hδ_lo hδ_hi (by norm_num) (by norm_num) (by omega)
  obtain ⟨⟨ha1, hb1, hr1, ha2, hb2, hr2, ha3, hb3, hr3, ha4, hb4, hr4, ha5, hb5, hr5,
    ha6, hb6, hr6⟩, hb6', hA6, hB6⟩ := sqrt13_mes_six_steps (c := c) rfl rfl rfl rfl rfl rfl
  obtain ⟨ha7, hA7, hb7, hB7, hr7⟩ :=
    mes_step_witness_r hA6 hB6 hb6' rfl (a := 12) (b := 16) (r := 1)
  obtain ⟨ha8, hA8, hb8, hB8, hr8⟩ :=
    mes_step_witness_r hA7 hB7 hb7 rfl (a := 13) (b := 19) (r := 2)
  obtain ⟨ha9, hA9, hb9, hB9, hr9⟩ :=
    mes_step_witness_r hA8 hB8 hb8 rfl (a := 15) (b := 21) (r := 2)
  obtain ⟨ha10, hA10, hb10, hB10, hr10⟩ :=
    mes_step_witness_r hA9 hB9 hb9 rfl (a := 17) (b := 23) (r := 2)
  obtain ⟨ha11, hA11, hb11, hB11, hr11⟩ :=
    mes_step_witness_r hA10 hB10 hb10 rfl (a := 18) (b := 26) (r := 3)
  obtain ⟨ha12, _, hb12, _, hr12⟩ :=
    mes_step_witness_r hA11 hB11 hb11 rfl (a := 20) (b := 28) (r := 3)
  have htable :
      mesSeqA c 1 = 1 ∧ mesSeqB c 1 = 2 ∧ mesSeqR c 1 = 0 ∧
      mesSeqA c 2 = 3 ∧ mesSeqB c 2 = 4 ∧ mesSeqR c 2 = 0 ∧
      mesSeqA c 3 = 5 ∧ mesSeqB c 3 = 7 ∧ mesSeqR c 3 = 0 ∧
      mesSeqA c 4 = 6 ∧ mesSeqB c 4 = 9 ∧ mesSeqR c 4 = 1 ∧
      mesSeqA c 5 = 8 ∧ mesSeqB c 5 = 11 ∧ mesSeqR c 5 = 1 ∧
      mesSeqA c 6 = 10 ∧ mesSeqB c 6 = 14 ∧ mesSeqR c 6 = 1 ∧
      mesSeqA c 7 = 12 ∧ mesSeqB c 7 = 16 ∧ mesSeqR c 7 = 1 ∧
      mesSeqA c 8 = 13 ∧ mesSeqB c 8 = 19 ∧ mesSeqR c 8 = 2 ∧
      mesSeqA c 9 = 15 ∧ mesSeqB c 9 = 21 ∧ mesSeqR c 9 = 2 ∧
      mesSeqA c 10 = 17 ∧ mesSeqB c 10 = 23 ∧ mesSeqR c 10 = 2 ∧
      mesSeqA c 11 = 18 ∧ mesSeqB c 11 = 26 ∧ mesSeqR c 11 = 3 ∧
      mesSeqA c 12 = 20 ∧ mesSeqB c 12 = 28 ∧ mesSeqR c 12 = 3 :=
    ⟨ha1, hb1, hr1, ha2, hb2, hr2, ha3, hb3, hr3, ha4, hb4, hr4, ha5, hb5, hr5, ha6, hb6, hr6,
      ha7, hb7, hr7, ha8, hb8, hr8, ha9, hb9, hr9, ha10, hb10, hr10, ha11, hb11, hr11,
      ha12, hb12, hr12⟩
  refine ⟨hD, htable, ?_⟩
  obtain ⟨hδ1, hδi, hα_eq, _, _, _⟩ := sqrt13_mes_alpha_eq
  set α := mesAlpha δ 3
  obtain ⟨hαlo, hαhi⟩ := mesAlpha_bounds (k := 3) (by omega) hδ1
  have hαi : Irrational α := irrational_mesAlpha (k := 3) (by omega) hδ1 hδi
  have h8 := mesprop8 (k := 3) (by omega) hαlo hαhi hαi
  have hδ_eq : mesDelta α 3 = δ := mesDelta_mesAlpha (k := 3) (by omega) hδ1
  have hsort_eq : ∀ n : ℕ, 1 ≤ n →
      Beatty.natSeq ((2 - α) / (α - 1)) n = seqSortJoinNat d 2 n := by
    intro n hn
    have h := h8.2.2.2.2.2.2 n hn
    change Beatty.natSeq ((2 - α) / (α - 1)) n =
      seqSortJoinNat (Beatty.natSeq (mesDelta α 3)) 2 n at h
    rw [hδ_eq] at h
    exact h
  have hc_agree : ∀ n : ℕ, 1 ≤ n → n ≤ 12 → seqSortJoinNat d 2 n = c n := by
    have hα_sub : 0 < α - 1 := by
      rw [hα_eq]
      linarith
    have hc_lo : (3914 / 10000 : ℝ) < (2 - α) / (α - 1) := by
      rw [lt_div_iff₀ hα_sub, hα_eq]
      linarith
    have hc_hi : (2 - α) / (α - 1) < (3915 / 10000 : ℝ) := by
      rw [div_lt_iff₀ hα_sub, hα_eq]
      linarith
    have hc0 : 0 ≤ (2 - α) / (α - 1) := by linarith
    set cs := (2 - α) / (α - 1)
    have hC12 :
        Beatty.natSeq cs 1 = 0 ∧ Beatty.natSeq cs 2 = 0 ∧ Beatty.natSeq cs 3 = 1 ∧
        Beatty.natSeq cs 4 = 1 ∧ Beatty.natSeq cs 5 = 1 ∧ Beatty.natSeq cs 6 = 2 ∧
        Beatty.natSeq cs 7 = 2 ∧ Beatty.natSeq cs 8 = 3 ∧ Beatty.natSeq cs 9 = 3 ∧
        Beatty.natSeq cs 10 = 3 ∧ Beatty.natSeq cs 11 = 4 ∧ Beatty.natSeq cs 12 = 4 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact natSeq_eq_of_bounds hc0 hc_lo hc_hi (by norm_num) (by norm_num) (by omega)
    intro n hn1 hn12
    rw [← hsort_eq n hn1]
    interval_cases n <;> simp [cs, c, hC12]
  exact fun n hn1 hn12 ↦ mesSeq_congr_on_Icc_one hc_agree hn1 hn12

private lemma beatty_mes_instance_witness {k : ℕ} (hk : 1 ≤ k) {α β δ : ℝ}
    (hlo : (2 * (k : ℝ) - 1) / (k : ℝ) < α)
    (hhi : α < (2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) (hi : Irrational α)
    (hβ_eq : β = α / (α - 1)) (hδ_eq : δ = mesDelta α k) :
    let d := Beatty.natSeq δ
    let c := seqSortJoinNat d (k - 1)
    let cStd := Beatty.natSeq ((2 - α) / (α - 1))
    let a := Beatty.natSeq α
    let b := Beatty.natSeq β
    let A := a '' Set.Ici 1
    let B := b '' Set.Ici 1
    (1 < α ∧ α < 2 ∧ α < β ∧ Irrational α ∧ 1 / α + 1 / β = 1 ∧ 1 < δ ∧ Irrational δ ∧
        (2 ≤ k → δ = Beatty.iterCF (k - 1) (2 - α)) ∧
        (k = 1 → δ = (2 - α) / (α - 1))) ∧
      IsComplementarySets A B ∧
      (StrictMonoOn a (Set.Ici 1) ∧ StrictMonoOn b (Set.Ici 1) ∧
        ∀ n : ℕ, 1 ≤ n → a n < b n) ∧
      ((∀ n : ℕ, 1 ≤ n → 0 < d n) ∧ StrictMonoOn d (Set.Ici 1) ∧
        MonotoneOn c (Set.Ici 1)) ∧
      (IsDefiningSeq c d k ∧ IsDefiningSeq cStd d k) ∧
      (∀ n : ℕ, 1 ≤ n →
        b n - a n = countBetween A (a n) (b n) + countBetween B (a n) (b n) + 1) ∧
      (∀ n : ℕ, 1 ≤ n →
        countBetween A (a n) (b n) = Beatty.natSeq (β / α - 1) n ∧
        countBetween B (a n) (b n) = Beatty.natSeq (1 - α / β) n ∧
        b n - a n = Beatty.natSeq (β / α - 1) n + Beatty.natSeq (1 - α / β) n + 1) ∧
      (∀ n : ℕ, 1 ≤ n →
        countBetween A (a n) (b n) = Beatty.natSeq ((2 - α) / (α - 1)) n ∧
        countBetween B (a n) (b n) = Beatty.natSeq (2 - α) n ∧
        b n - a n = Beatty.natSeq ((2 - α) / (α - 1)) n + Beatty.natSeq (2 - α) n + 1) ∧
      (IsComplementarySets (mesSeqA c '' Set.Ici 1) (mesSeqB c '' Set.Ici 1) ∧
        (∀ n : ℕ, 1 ≤ n → mesSeqB c n - mesSeqA c n = c n + mesSeqROpen c n + 1) ∧
        (∀ n : ℕ, 1 ≤ n → mesSeqB c n - mesSeqA c n = c n + mesSeqR c n + 1)) ∧
      (∀ n : ℕ, 1 ≤ n →
        mesSeqA c n = a n ∧ mesSeqB c n = b n ∧
          mesSeqR c n = countBetween B (a n) (b n) ∧
          b n - a n = c n + mesSeqR c n + 1) ∧
      (∀ n : ℕ, 1 ≤ n → mesSeqA cStd n = a n ∧ mesSeqB cStd n = b n) ∧
      (∀ t : ℕ, (t ∈ d '' Set.Ici 1 → seqFiberCount c t = k) ∧
        (t ∉ d '' Set.Ici 1 → seqFiberCount c t = k - 1)) ∧
      ((∃ α' : ℝ, (2 * (k : ℝ) - 1) / (k : ℝ) < α' ∧
          α' < (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) ∧ Irrational α' ∧
          ∀ n : ℕ, 1 ≤ n → mesSeqA c n = Beatty.natSeq α' n) ∧
        (∃ δ' : ℝ, 1 < δ' ∧ Irrational δ' ∧
          ∀ n : ℕ, 1 ≤ n → d n = Beatty.natSeq δ' n)) := by
  intro d c cStd a b A B
  have h8 := mesprop8 hk hlo hhi hi
  obtain ⟨⟨hα1, hα2, hconj', hδ1', hδi'⟩, hcf, hgenStd, hfibStd, hdefStd⟩ := h8
  have hconj : 1 / α + 1 / β = 1 := hβ_eq ▸ hconj'
  have hδ1 : 1 < δ := hδ_eq ▸ hδ1'
  have hδi : Irrational δ := hδ_eq ▸ hδi'
  have hsub : 0 < α - 1 := sub_pos.2 hα1
  have hβ2 : 2 < β := by
    rw [hβ_eq, lt_div_iff₀ hsub]
    linarith
  have hαβ : α < β := lt_trans hα2 hβ2
  have hβ1 : 1 < β := one_lt_two.trans hβ2
  have hrs : α.HolderConjugate β :=
    ⟨by simpa [one_div] using hconj, zero_lt_one.trans hα1, zero_lt_one.trans hβ1⟩
  have hcomp : IsComplementarySets A B := by
    have hici : Set.Ici (1 : ℕ) = Set.Ioi (0 : ℕ) := by
      ext x
      simp only [Set.mem_Ici, Set.mem_Ioi]
      omega
    dsimp only [A, B, a, b]
    rw [hici]
    exact ⟨Beatty.disjoint_natSeq_pos hrs hi, Beatty.natSeq_pos_union hrs hi⟩
  have ha_mono : StrictMonoOn a (Set.Ici 1) := (Beatty.natSeq_strictMono hα1).strictMonoOn _
  have hb_mono : StrictMonoOn b (Set.Ici 1) := (Beatty.natSeq_strictMono hβ1).strictMonoOn _
  have hab : ∀ n : ℕ, 1 ≤ n → a n < b n := by
    intro n hn
    have hle : a n ≤ b n :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left hαβ.le n.cast_nonneg)
    have hne : a n ≠ b n := fun heq ↦
      Set.disjoint_left.1 hcomp.1 ⟨n, hn, rfl⟩ ⟨n, hn, heq.symm⟩
    omega
  have hd_pos : ∀ n : ℕ, 1 ≤ n → 0 < d n := fun n hn ↦ Beatty.natSeq_pos hδ1.le hn
  have hd_mono : StrictMonoOn d (Set.Ici 1) := (Beatty.natSeq_strictMono hδ1).strictMonoOn _
  have hc_mono : MonotoneOn c (Set.Ici 1) := by
    have hstrict : StrictMono (fun m ↦ d (m + 1)) := fun i j hij ↦
      hd_mono (by simp) (by simp) (Nat.succ_le_succ hij)
    have hsort := Beatty.sortJoinNat_monotone hstrict.monotone
      (Beatty.hasFinitePrefix_of_strictMono hstrict) (k - 1)
    intro x hx y hy hxy
    have hx1 : 1 ≤ x := Set.mem_Ici.1 hx
    have hy1 : 1 ≤ y := Set.mem_Ici.1 hy
    obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    dsimp only [c]
    rw [seqSortJoinNat_succ, seqSortJoinNat_succ]
    exact hsort (by omega)
  have hc_def : IsDefiningSeq c d k := ⟨hd_pos, hd_mono, fun _ _ ↦ rfl⟩
  have hcStd_def : IsDefiningSeq cStd d k := by
    dsimp only [d]
    rw [hδ_eq]
    exact hdefStd
  have hc_eq_cStd : ∀ n : ℕ, 1 ≤ n → c n = cStd n := fun n hn ↦
    (hcStd_def.2.2 n hn).symm
  have hfib : ∀ t : ℕ,
      (t ∈ d '' Set.Ici 1 → seqFiberCount c t = k) ∧
        (t ∉ d '' Set.Ici 1 → seqFiberCount c t = k - 1) := by
    intro t
    have hcongr : seqFiberCount c t = seqFiberCount cStd t := by
      rw [seqFiberCount_def, seqFiberCount_def]
      congr 1
      ext n
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨hn, hcn⟩ ↦ ⟨hn, (hc_eq_cStd n hn).symm.trans hcn⟩,
        fun ⟨hn, hsn⟩ ↦ ⟨hn, (hc_eq_cStd n hn).trans hsn⟩⟩
    rw [hcongr]
    have hsf := hfibStd t
    dsimp only [d]
    rwa [hδ_eq]
  have hconv := mesprop11_converse hk hδ1 hδi hc_mono hfib
  have hα_back : mesAlpha δ k = α := hδ_eq ▸ mesAlpha_mesDelta hk hlo hhi
  have hmes_ab : ∀ n : ℕ, 1 ≤ n → mesSeqA c n = a n ∧ mesSeqB c n = b n := by
    intro n hn
    have h := hconv.2 n hn
    rw [hα_back, ← hβ_eq] at h
    exact h
  have hp1_3 := partial1.2.2.1.1 c
  have hrec : ∀ n : ℕ, 1 ≤ n →
      mesSeqA c n = a n ∧ mesSeqB c n = b n ∧
        mesSeqR c n = countBetween B (a n) (b n) ∧
        b n - a n = c n + mesSeqR c n + 1 := by
    intro n hn
    obtain ⟨ha_eq, hb_eq⟩ := hmes_ab n hn
    have hB_img : mesSeqB c '' Set.Ici 1 = B :=
      Set.image_congr fun i hi ↦ (hmes_ab i hi).2
    have hr_eq : mesSeqR c n = countBetween B (a n) (b n) := by
      have h := mesSeqR_eq_countBetween_of_monotone hc_mono hn
      rwa [hB_img, ha_eq, hb_eq] at h
    have hdiff := mesSeqB_sub_mesSeqA_of_monotone hc_mono hn
    rw [ha_eq, hb_eq] at hdiff
    exact ⟨ha_eq, hb_eq, hr_eq, hdiff⟩
  refine ⟨⟨hα1, hα2, hαβ, hi, hconj, hδ1, hδi,
      fun hk2 ↦ hδ_eq.trans (hcf.1 hk2), fun hk1 ↦ hδ_eq.trans (hcf.2 hk1)⟩,
    hcomp, ⟨ha_mono, hb_mono, hab⟩, ⟨hd_pos, hd_mono, hc_mono⟩, ⟨hc_def, hcStd_def⟩,
    partial2.1 hcomp rfl rfl ha_mono hb_mono hab,
    partial2.2 hα1 hαβ hi hconj,
    partial1.2.1 hα1 hαβ hi hconj,
    ⟨hp1_3.1, hp1_3.2.1, hp1_3.2.2 hc_mono⟩,
    hrec,
    fun n hn ↦ by have h := hgenStd n hn; rwa [← hβ_eq] at h,
    hfib,
    ⟨⟨α, hlo, hhi, hi, fun n hn ↦ (hmes_ab n hn).1⟩, ⟨δ, hδ1, hδi, fun _ _ ↦ rfl⟩⟩⟩

/-- Joint non-vacuity witness on concrete real intended-domain objects:
1. Golden-ratio instance ($k = 2, \alpha = \varphi, \beta = \varphi^2, \delta = \varphi$), and
2. Section 4 worked instance ($k = 3, \delta = \sqrt{13}/2, \alpha = \mathrm{mesAlpha}\;\delta\;3,
   \beta = \alpha / (\alpha - 1)$),
verifying that `IsComplementarySets`, `IsDefiningSeq`, and the full hypotheses and conclusions of
`partial1`, `partial2`, `mesprop8`, `mesprop11`, and `corofinal` hold non-vacuously. -/
theorem headline_nonvacuity_witness :
    (let α₁ : ℝ := Real.goldenRatio
    let β₁ : ℝ := Real.goldenRatio ^ 2
    let d₁ : ℕ → ℕ := Beatty.natSeq α₁
    let c₁ : ℕ → ℕ := seqSortJoinNat d₁ 1
    let c₁' : ℕ → ℕ := Beatty.natSeq ((2 - α₁) / (α₁ - 1))
    let b₁ : ℕ → ℕ := Beatty.natSeq β₁
    let A₁ : Set ℕ := d₁ '' Set.Ici 1
    let B₁ : Set ℕ := b₁ '' Set.Ici 1
    (1 ≤ 2 ∧ (2 * (2 : ℝ) - 1) / (2 : ℝ) < α₁ ∧
        α₁ < (2 * (2 : ℝ) + 1) / ((2 : ℝ) + 1)) ∧
      (1 < α₁ ∧ α₁ < 2 ∧ α₁ < β₁ ∧ Irrational α₁ ∧ 1 / α₁ + 1 / β₁ = 1 ∧
        mesDelta α₁ 2 = α₁ ∧ α₁ = Beatty.iterCF (2 - 1) (2 - α₁)) ∧
      IsComplementarySets A₁ B₁ ∧
      (StrictMonoOn d₁ (Set.Ici 1) ∧ StrictMonoOn b₁ (Set.Ici 1) ∧
        ∀ n : ℕ, 1 ≤ n → d₁ n < b₁ n) ∧
      ((∀ n : ℕ, 1 ≤ n → 0 < d₁ n) ∧ StrictMonoOn d₁ (Set.Ici 1) ∧
        MonotoneOn c₁ (Set.Ici 1)) ∧
      (IsDefiningSeq c₁ d₁ 2 ∧ IsDefiningSeq c₁' d₁ 2) ∧
      (∀ n : ℕ, 1 ≤ n →
        b₁ n - d₁ n = countBetween A₁ (d₁ n) (b₁ n) + countBetween B₁ (d₁ n) (b₁ n) + 1) ∧
      (∀ n : ℕ, 1 ≤ n →
        countBetween A₁ (d₁ n) (b₁ n) = Beatty.natSeq (β₁ / α₁ - 1) n ∧
        countBetween B₁ (d₁ n) (b₁ n) = Beatty.natSeq (1 - α₁ / β₁) n ∧
        b₁ n - d₁ n = Beatty.natSeq (β₁ / α₁ - 1) n + Beatty.natSeq (1 - α₁ / β₁) n + 1) ∧
      (∀ n : ℕ, 1 ≤ n →
        countBetween A₁ (d₁ n) (b₁ n) = Beatty.natSeq ((2 - α₁) / (α₁ - 1)) n ∧
        countBetween B₁ (d₁ n) (b₁ n) = Beatty.natSeq (2 - α₁) n ∧
        b₁ n - d₁ n = Beatty.natSeq ((2 - α₁) / (α₁ - 1)) n + Beatty.natSeq (2 - α₁) n + 1) ∧
      (IsComplementarySets (mesSeqA c₁ '' Set.Ici 1) (mesSeqB c₁ '' Set.Ici 1) ∧
        (∀ n : ℕ, 1 ≤ n → mesSeqB c₁ n - mesSeqA c₁ n = c₁ n + mesSeqROpen c₁ n + 1) ∧
        (∀ n : ℕ, 1 ≤ n → mesSeqB c₁ n - mesSeqA c₁ n = c₁ n + mesSeqR c₁ n + 1)) ∧
      (∀ n : ℕ, 1 ≤ n →
        mesSeqA c₁ n = mexSeqA id n ∧ mesSeqB c₁ n = mexSeqB id n ∧
          mesSeqA c₁ n = d₁ n ∧ mesSeqB c₁ n = b₁ n ∧
          mesSeqR c₁ n = countBetween B₁ (d₁ n) (b₁ n) ∧
          b₁ n - d₁ n = c₁ n + mesSeqR c₁ n + 1) ∧
      (∀ n : ℕ, 1 ≤ n → mesSeqA c₁' n = d₁ n ∧ mesSeqB c₁' n = b₁ n) ∧
      (∀ t : ℕ, (t ∈ d₁ '' Set.Ici 1 → seqFiberCount c₁ t = 2) ∧
        (t ∉ d₁ '' Set.Ici 1 → seqFiberCount c₁ t = 1)) ∧
      ((∃ α' : ℝ, (2 * (2 : ℝ) - 1) / (2 : ℝ) < α' ∧
          α' < (2 * (2 : ℝ) + 1) / ((2 : ℝ) + 1) ∧ Irrational α' ∧
          ∀ n : ℕ, 1 ≤ n → mesSeqA c₁ n = Beatty.natSeq α' n) ∧
        (∃ δ' : ℝ, 1 < δ' ∧ Irrational δ' ∧
          ∀ n : ℕ, 1 ≤ n → d₁ n = Beatty.natSeq δ' n))) ∧
    (let δ₂ : ℝ := Real.sqrt 13 / 2
    let α₂ : ℝ := mesAlpha δ₂ 3
    let β₂ : ℝ := α₂ / (α₂ - 1)
    let d₂ : ℕ → ℕ := Beatty.natSeq δ₂
    let c₂ : ℕ → ℕ := seqSortJoinNat d₂ 2
    let c₂' : ℕ → ℕ := Beatty.natSeq ((2 - α₂) / (α₂ - 1))
    let a₂ : ℕ → ℕ := Beatty.natSeq α₂
    let b₂ : ℕ → ℕ := Beatty.natSeq β₂
    let A₂ : Set ℕ := a₂ '' Set.Ici 1
    let B₂ : Set ℕ := b₂ '' Set.Ici 1
    (1 ≤ 3 ∧ (2 * (3 : ℝ) - 1) / (3 : ℝ) < α₂ ∧
        α₂ < (2 * (3 : ℝ) + 1) / ((3 : ℝ) + 1)) ∧
      (1 < α₂ ∧ α₂ < 2 ∧ α₂ < β₂ ∧ Irrational α₂ ∧ 1 / α₂ + 1 / β₂ = 1 ∧
        1 < δ₂ ∧ Irrational δ₂ ∧ mesDelta α₂ 3 = δ₂ ∧
        δ₂ = Beatty.iterCF (3 - 1) (2 - α₂)) ∧
      IsComplementarySets A₂ B₂ ∧
      (StrictMonoOn a₂ (Set.Ici 1) ∧ StrictMonoOn b₂ (Set.Ici 1) ∧
        ∀ n : ℕ, 1 ≤ n → a₂ n < b₂ n) ∧
      ((∀ n : ℕ, 1 ≤ n → 0 < d₂ n) ∧ StrictMonoOn d₂ (Set.Ici 1) ∧
        MonotoneOn c₂ (Set.Ici 1)) ∧
      (IsDefiningSeq c₂ d₂ 3 ∧ IsDefiningSeq c₂' d₂ 3) ∧
      (∀ n : ℕ, 1 ≤ n →
        b₂ n - a₂ n = countBetween A₂ (a₂ n) (b₂ n) + countBetween B₂ (a₂ n) (b₂ n) + 1) ∧
      (∀ n : ℕ, 1 ≤ n →
        countBetween A₂ (a₂ n) (b₂ n) = Beatty.natSeq (β₂ / α₂ - 1) n ∧
        countBetween B₂ (a₂ n) (b₂ n) = Beatty.natSeq (1 - α₂ / β₂) n ∧
        b₂ n - a₂ n = Beatty.natSeq (β₂ / α₂ - 1) n + Beatty.natSeq (1 - α₂ / β₂) n + 1) ∧
      (∀ n : ℕ, 1 ≤ n →
        countBetween A₂ (a₂ n) (b₂ n) = Beatty.natSeq ((2 - α₂) / (α₂ - 1)) n ∧
        countBetween B₂ (a₂ n) (b₂ n) = Beatty.natSeq (2 - α₂) n ∧
        b₂ n - a₂ n = Beatty.natSeq ((2 - α₂) / (α₂ - 1)) n + Beatty.natSeq (2 - α₂) n + 1) ∧
      (IsComplementarySets (mesSeqA c₂ '' Set.Ici 1) (mesSeqB c₂ '' Set.Ici 1) ∧
        (∀ n : ℕ, 1 ≤ n → mesSeqB c₂ n - mesSeqA c₂ n = c₂ n + mesSeqROpen c₂ n + 1) ∧
        (∀ n : ℕ, 1 ≤ n → mesSeqB c₂ n - mesSeqA c₂ n = c₂ n + mesSeqR c₂ n + 1)) ∧
      (∀ n : ℕ, 1 ≤ n →
        mesSeqA c₂ n = a₂ n ∧ mesSeqB c₂ n = b₂ n ∧
          mesSeqR c₂ n = countBetween B₂ (a₂ n) (b₂ n) ∧
          b₂ n - a₂ n = c₂ n + mesSeqR c₂ n + 1) ∧
      (∀ n : ℕ, 1 ≤ n → mesSeqA c₂' n = a₂ n ∧ mesSeqB c₂' n = b₂ n) ∧
      (∀ t : ℕ, (t ∈ d₂ '' Set.Ici 1 → seqFiberCount c₂ t = 3) ∧
        (t ∉ d₂ '' Set.Ici 1 → seqFiberCount c₂ t = 2)) ∧
      ((∃ α' : ℝ, (2 * (3 : ℝ) - 1) / (3 : ℝ) < α' ∧
          α' < (2 * (3 : ℝ) + 1) / ((3 : ℝ) + 1) ∧ Irrational α' ∧
          ∀ n : ℕ, 1 ≤ n → mesSeqA c₂ n = Beatty.natSeq α' n) ∧
        (∃ δ' : ℝ, 1 < δ' ∧ Irrational δ' ∧
          ∀ n : ℕ, 1 ≤ n → d₂ n = Beatty.natSeq δ' n))) ∧
    (let α₃ : ℝ := selfGenAlpha 3
    let β₃ : ℝ := α₃ / (α₃ - 1)
    let d₃ : ℕ → ℕ := Beatty.natSeq α₃
    let c₃ : ℕ → ℕ := seqSortJoinNat d₃ 2
    1 ≤ 3 ∧ (2 * (3 : ℝ) - 1) / (3 : ℝ) < α₃ ∧
      α₃ < (2 * (3 : ℝ) + 1) / ((3 : ℝ) + 1) ∧ Irrational α₃ ∧
      (∀ t : ℕ, (t ∈ d₃ '' Set.Ici 1 → seqFiberCount c₃ t = 3) ∧
        (t ∉ d₃ '' Set.Ici 1 → seqFiberCount c₃ t = 2)) ∧
      ∀ n : ℕ, 1 ≤ n → mesSeqA c₃ n = d₃ n ∧ mesSeqB c₃ n = Beatty.natSeq β₃ n) := by
  have hβ_gold : Real.goldenRatio ^ 2 = Real.goldenRatio / (Real.goldenRatio - 1) := by
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have hsub : Real.goldenRatio - 1 ≠ 0 := by
      have := Real.one_lt_goldenRatio
      linarith
    rw [eq_div_iff hsub]
    nlinarith
  obtain ⟨hlo2, hhi2⟩ := selfGenAlpha_bounds (k := 2) (by omega)
  have hi2 := irrational_selfGenAlpha (k := 2) (by omega)
  have hdel2 := mesDelta_selfGenAlpha (k := 2) (by omega)
  rw [selfGenAlpha_two] at hlo2 hhi2 hi2 hdel2
  have hg := beatty_mes_instance_witness (k := 2) (by omega) hlo2 hhi2 hi2 hβ_gold hdel2.symm
  obtain ⟨hδ1, hδi, _, _, _, _⟩ := sqrt13_mes_alpha_eq
  set δ₂ := Real.sqrt 13 / 2
  obtain ⟨hlo3, hhi3⟩ := mesAlpha_bounds (k := 3) (by omega) hδ1
  have hi3 := irrational_mesAlpha (k := 3) (by omega) hδ1 hδi
  have hdel3 := mesDelta_mesAlpha (k := 3) (by omega) hδ1
  have hs := beatty_mes_instance_witness (k := 3) (by omega) hlo3 hhi3 hi3 rfl hdel3.symm
  have hcoro1 := corofinal.1
  have hcoro3 := corofinal.2 3 (by omega)
  refine ⟨?_, ?_, ⟨by omega, hcoro3⟩⟩
  · refine ⟨⟨by omega, hlo2, hhi2⟩,
      ⟨hg.1.1, hg.1.2.1, hg.1.2.2.1, hg.1.2.2.2.1, hg.1.2.2.2.2.1,
        hdel2, hg.1.2.2.2.2.2.2.2.1 (by omega)⟩,
      hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.1, fun n hn ↦ ?_,
      hg.2.2.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have hm1 := hcoro1.2 n hn
    have hm2 := hg.2.2.2.2.2.2.2.2.2.1 n hn
    exact ⟨hm1.1, hm1.2.1, hm2.1, hm2.2.1, hm2.2.2.1, hm2.2.2.2⟩
  · exact ⟨⟨by omega, hlo3, hhi3⟩,
      ⟨hs.1.1, hs.1.2.1, hs.1.2.2.1, hs.1.2.2.2.1, hs.1.2.2.2.2.1,
        hs.1.2.2.2.2.2.1, hs.1.2.2.2.2.2.2.1, hdel3, hs.1.2.2.2.2.2.2.2.1 (by omega)⟩,
      hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2305_15361
