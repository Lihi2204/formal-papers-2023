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

public import PaperLib.NumberTheory.Beatty.Characteristic
public import Papers.arxiv_2305_15361.Defs
public import Papers.arxiv_2305_15361.AlgebraicIdentities

import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beatty Repetition Multiplicities, Sortjoin Decompositions, and Interval Counts

This module formalizes the Beatty-sequence repetition, sortjoin, Sturmian characteristic,
interval-counting, and partial-decomposition theorems from Section 4 of Geremias Polanco's
*Decomposition of Beatty and Complementary Sequences* (`arXiv:2305.15361`), reusing the
foundations in `PaperLib.NumberTheory.Beatty` and
`Papers.arxiv_2305_15361.AlgebraicIdentities`.

## Main declarations

* `meslem9`, `meslem9_counterexample_exponent`: $\{k, k + 1\}$ multiplicity dichotomy, infinitude
  of both multiplicity sets, $k$-fold sortjoin representation for slopes
  $\alpha \in (1/(k + 1), 1/k)$, and refutation of the $(k - 1)$-fold exponent typo.
* `thbrass2_sum`, `thbrass4_indicator`, `thbrass4_counterexample`: telescoping sum for
  `Beatty.charFun`, Allouche--Shallit indicator equivalence for `Beatty.charFunInt` on positive
  integers, and counterexamples at $n = 0$ and $n = -1$.
* `mesprop2`: one-step Möbius multiplicity shift $\beta = \alpha / (1 - \alpha)$ and simultaneous
  sortjoin representation for $\alpha$ and $\beta$.
* `mesprop3`, `mesprop3_counterexample`, `mesprop3_cor`, `mesprop3_cor_zero_counterexample`,
  `corsortjoin`: continued-fraction slope $\beta = \mathrm{iterCF}(k - 1)(\alpha)$,
  complementary Beatty partition of the $(k + 1)$- and $k$-repetition loci on positive integers,
  counterexamples for the $k - 2$ count / $\beta < 2$ / $t = 0$ typos, and defining-sequence
  witness for `Beatty.natSeq α`.
* `mesprop5`, `mesprop5_sturmian`, `mescor2`, `mesprop6`, `cisBeatty`, `slopeofC`,
  `partial1_part2`: difference recurrence and Sturmian characterization for $r_n$ and $c_n$,
  identification of $R$ and $C$ as Beatty sequences of slopes $2 - \alpha$ and
  $(2 - \alpha) / (\alpha - 1)$, and Part (2) of the partial decomposition theorem.
* `mesprop6a_nat`, `mesprop6a`, `mesprop6a_int`, `mesprop6a_counterexample_zero`: natural-number
  and integer floor-difference identities for the slopes $\alpha$, $\beta$, $2 - \alpha$, and
  $(2 - \alpha) / (\alpha - 1)$, together with the $n = 0$ counterexample to Eq. `(4.10)`.

## Source correspondence

* Section 4 (Lemma 4.1 `\label{meslem9}`): `meslem9`, `meslem9_counterexample_exponent`.
* Section 4 (`\label{thbrassdef1}`, `\eqref{thbrass2}`, `\eqref{thbrass4}`):
  `thbrass2_sum`, `thbrass4_indicator`, `thbrass4_counterexample`.
* Section 4 (Lemma 4.2 `\label{mesprop2}`): `mesprop2`.
* Section 4 (Lemma 4.3 `\label{mesprop3}`, Corollary 4.2, Corollary 4.3 `\label{corsortjoin}`):
  `mesprop3`, `mesprop3_counterexample`, `mesprop3_cor`, `mesprop3_cor_zero_counterexample`,
  `corsortjoin`.
* Section 4 (Lemma 4.4 `\label{mesprop5}`, Lemma 4.5 `\label{CisBeatty}`, Corollary 4.4
  `\label{mescor2}`, Theorem 4.5 `\label{mesprop6}`, Theorem 4.6 `\label{slopeofC}`,
  Theorem 4.1 `\label{partial1}` Part (2)): `mesprop5`, `mesprop5_sturmian`, `cisBeatty`,
  `mescor2`, `mesprop6`, `slopeofC`, `partial1_part2`.
* Section 4 (Theorem 4.7 `\label{mesprop6a}`, `\eqref{mes12a}`, `\eqref{mes12b}`):
  `mesprop6a_nat`, `mesprop6a`, `mesprop6a_int`, `mesprop6a_counterexample_zero`.

## Formalization Notes

* In `arXiv:2305.15361v1` Lemma 4.1, the sortjoin exponent is written as
  $\mathbb{Z}_0^{k - 1}$; matching Corollary 4.3 (`\ref{corsortjoin}`) and the multiplicity count
  $\{k, k + 1\}$, the true exponent is $k$ (`seqSortJoinNat b k`, i.e., $k$ copies of
  $\mathbb{N}$), and $b$ takes strictly positive values since $0$ has multiplicity $k$
  (`meslem9_counterexample_exponent`).
* Identity `\eqref{thbrass4}` is stated for all integers $n$, whereas at $n = 0$ and $n = -1$ the
  sides disagree (`charFunInt (1 / β) 0 = 0` while `⌊0 * β⌋ = 0`; `charFunInt (1 / β) (-1) = 1`
  for `β > 1`). It holds for all $n > 0$ (`thbrass4_indicator`, `thbrass4_counterexample`).
* Lemma 4.3 states $k - 2$ twos in the continued fraction for $\beta$ and
  claims $1 < \beta < 2$; the expansion `Beatty.iterCF (k - 1) α` has $k - 1$ twos (e.g. one
  two at $k = 2$) and satisfies $1 < \beta$ without necessarily $\beta < 2$ (e.g.
  $\alpha = 1/\sqrt{5}$ at $k = 2$ gives $\beta = \sqrt{5} + 2 > 4$, verified in
  `mesprop3_counterexample`).
* In Corollary 4.2 (after `\ref{mesprop3}`), $t = 0$ has multiplicity $k$ in `Beatty.natSeq α` and
  is outside the positive Beatty partition, so the partition is on positive integers `0 < t`
  (`mesprop3_cor_zero_counterexample`).
* Theorem 4.7 states `\eqref{mes12a}` and `\eqref{mes12b}` for all
  integers $n$; `\eqref{mes12b}` holds for all $n \in \mathbb{Z}$, whereas `\eqref{mes12a}`
  fails at $n = 0$ for every $\beta > 2$ (LHS $= -1 \ne 0 =$ RHS, verified in
  `mesprop6a_counterexample_zero`) and holds for all nonzero $n \in \mathbb{Z}$ (`mesprop6a_int`).
-/

@[expose] public section

namespace Papers.arxiv_2305_15361

/-!
## Private helpers for slopes, complementary intervals, and Beatty bounds
-/

section Helpers

private lemma iterCF_sub_one_eq_iterStepSlope {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hi : Irrational α) :
    Beatty.iterCF (k - 1) α = Beatty.iterStepSlope α k := by
  have hne : ∀ j ≤ k - 1 + 1, (j : ℝ) * α ≠ 1 := by
    intro j _
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · norm_num
    · exact (hi.natCast_mul hj0.ne').ne_one
  have hcf := Beatty.iterCF_eq_iterStepSlope (k - 1) hne
  rwa [Nat.sub_add_cancel hk] at hcf

private lemma stepSlope_bounds {k : ℕ} (hk : 2 ≤ k) {α : ℝ}
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) :
    1 / (((k - 1 : ℕ) : ℝ) + 1) < Beatty.stepSlope α ∧
      Beatty.stepSlope α < 1 / ((k - 1 : ℕ) : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have h0 : 0 < α := lt_trans (by positivity) hlo
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have h1 : α < 1 := lt_of_lt_of_le hhi (div_le_one_of_le₀ hk_ge1 hk0.le)
  have hβ_pos : 0 < Beatty.stepSlope α := div_pos h0 (sub_pos.2 h1)
  have hinv_s : 1 / Beatty.stepSlope α = 1 / α - 1 := Beatty.inv_stepSlope h0.ne' h1.ne
  have hinv_lo : (k : ℝ) < 1 / α := (lt_div_iff₀ h0).2 (by
    rw [mul_comm]
    exact (lt_div_iff₀ hk0).1 hhi)
  have hinv_hi : 1 / α < (k : ℝ) + 1 := (div_lt_iff₀ h0).2 (by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).1 hlo)
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  refine ⟨?_, ?_⟩
  · rw [hk_cast]
    have hpos_k : (0 : ℝ) < (k : ℝ) - 1 + 1 := by linarith
    have hmul : 1 < Beatty.stepSlope α * ((k : ℝ) - 1 + 1) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hβ_pos).1 (by linarith : 1 / Beatty.stepSlope α < (k : ℝ) - 1 + 1)
    exact (div_lt_iff₀ hpos_k).2 hmul
  · rw [hk_cast]
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hmul : Beatty.stepSlope α * ((k : ℝ) - 1) < 1 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hβ_pos).1 (by linarith : (k : ℝ) - 1 < 1 / Beatty.stepSlope α)
    exact (lt_div_iff₀ hk1_pos).2 hmul

private lemma iterStepSlope_stepSlope {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (h1 : α ≠ 1) :
    Beatty.iterStepSlope (Beatty.stepSlope α) (k - 1) = Beatty.iterStepSlope α k := by
  have hsub : 1 - α ≠ 0 := sub_ne_zero.2 h1.symm
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  rw [Beatty.iterStepSlope_def, Beatty.stepSlope_def, Beatty.iterStepSlope_def, hk_cast]
  have hden : 1 - ((k : ℝ) - 1) * (α / (1 - α)) = (1 - (k : ℝ) * α) / (1 - α) := by
    field_simp [hsub]
    ring
  rw [hden, div_div_div_cancel_right₀ hsub]

private lemma holderConjugate_of_inv_add_inv {α β : ℝ} (hα1 : 1 < α)
    (hconj : 1 / α + 1 / β = 1) : α.HolderConjugate β := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hinv_lt : 1 / α < 1 := (div_lt_one hα0).2 hα1
  have hinv_pos : 0 < 1 / β := by linarith
  have hβ0 : 0 < β := one_div_pos.1 hinv_pos
  refine ⟨?_, hα0, hβ0⟩
  simpa [one_div] using hconj

private lemma alpha_lt_beta_of_two {α β : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hconj : 1 / α + 1 / β = 1) : α < β ∧ 2 < β := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hinv_pos : 0 < 1 / β := by
    have : 1 / α < 1 := (div_lt_one hα0).2 hα1
    linarith
  have hβ0 : 0 < β := one_div_pos.1 hinv_pos
  have hlt : 1 / 2 < 1 / α := one_div_lt_one_div_of_lt hα0 hα2
  have hβ_inv : 1 / β < 1 / 2 := by linarith
  have h2β : 2 < β := (one_div_lt_one_div hβ0 (by norm_num : (0 : ℝ) < 2)).1 hβ_inv
  exact ⟨hα2.trans h2β, h2β⟩

private lemma ici_one_eq_ioi_zero : Set.Ici (1 : ℕ) = Set.Ioi (0 : ℕ) := by
  ext x
  simp only [Set.mem_Ici, Set.mem_Ioi]
  omega

private lemma complementary_natSeq {α β : ℝ} (hα1 : 1 < α) (hi : Irrational α)
    (hconj : 1 / α + 1 / β = 1) :
    IsComplementarySets (Beatty.natSeq α '' Set.Ici 1) (Beatty.natSeq β '' Set.Ici 1) := by
  have hrs := holderConjugate_of_inv_add_inv hα1 hconj
  rw [ici_one_eq_ioi_zero]
  exact ⟨Beatty.disjoint_natSeq_pos hrs hi, Beatty.natSeq_pos_union hrs hi⟩

private lemma natSeq_lt_of_conj {α β : ℝ} (hα1 : 1 < α) (hαβ : α < β) (hi : Irrational α)
    (hconj : 1 / α + 1 / β = 1) {n : ℕ} (hn : 1 ≤ n) :
    Beatty.natSeq α n < Beatty.natSeq β n := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hle : Beatty.natSeq α n ≤ Beatty.natSeq β n := by
    rw [Beatty.natSeq_def, Beatty.natSeq_def]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hαβ.le n.cast_nonneg)
  have hdisj := (complementary_natSeq hα1 hi hconj).1
  have hne : Beatty.natSeq α n ≠ Beatty.natSeq β n := fun heq ↦
    Set.disjoint_left.1 hdisj ⟨n, hn, rfl⟩ ⟨n, hn, heq.symm⟩
  omega

private lemma natSeq_succ_sub_bounds {r : ℝ} (hr1 : 1 < r) (n : ℕ) :
    ⌊r⌋₊ ≤ Beatty.natSeq r (n + 1) - Beatty.natSeq r n ∧
      Beatty.natSeq r (n + 1) - Beatty.natSeq r n ≤ ⌊r⌋₊ + 1 := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr1.le
  have hnr_lo : (Beatty.natSeq r n : ℝ) ≤ (n : ℝ) * r := by
    rw [Beatty.natSeq_def]
    exact Nat.floor_le (mul_nonneg n.cast_nonneg hr0)
  have hnr_hi : (n : ℝ) * r < (Beatty.natSeq r n : ℝ) + 1 := by
    rw [Beatty.natSeq_def]
    exact Nat.lt_floor_add_one _
  have hr_lo : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr0
  have hr_hi : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
  have hmul : ((n + 1 : ℕ) : ℝ) * r = (n : ℝ) * r + r := by
    push_cast
    ring
  have hle : Beatty.natSeq r n + ⌊r⌋₊ ≤ Beatty.natSeq r (n + 1) := by
    simp only [Beatty.natSeq_def] at hnr_lo ⊢
    rw [Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg _) hr0), hmul]
    push_cast
    linarith
  have hlt : Beatty.natSeq r (n + 1) < Beatty.natSeq r n + ⌊r⌋₊ + 2 := by
    simp only [Beatty.natSeq_def] at hnr_hi ⊢
    rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hr0), hmul]
    push_cast
    linarith
  omega

private lemma natSeq_alpha_succ_sub {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (n : ℕ) :
    Beatty.natSeq α (n + 1) - Beatty.natSeq α n = 1 ∨
      Beatty.natSeq α (n + 1) - Beatty.natSeq α n = 2 := by
  have hfl : ⌊α⌋₊ = 1 := (Nat.floor_eq_iff (zero_le_one.trans hα1.le)).2
    ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hb := natSeq_succ_sub_bounds hα1 n
  rw [hfl] at hb
  omega

private lemma natSeq_alpha_one {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) : Beatty.natSeq α 1 = 1 := by
  rw [Beatty.natSeq_def, Nat.cast_one, one_mul]
  exact (Nat.floor_eq_iff (zero_le_one.trans hα1.le)).2
    ⟨by norm_num; linarith, by norm_num; linarith⟩

private lemma countHalfOpen_eq_countBetween {α β : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hconj : 1 / α + 1 / β = 1) {n : ℕ} (hn : 1 ≤ n) :
    countHalfOpen (Beatty.natSeq β '' Set.Ici 1) (Beatty.natSeq α n) (Beatty.natSeq β (n - 1)) =
      countBetween (Beatty.natSeq β '' Set.Ici 1) (Beatty.natSeq α n) (Beatty.natSeq β n) := by
  have ⟨_, hβ2⟩ := alpha_lt_beta_of_two hα1 hα2 hconj
  have hmono_b : StrictMono (Beatty.natSeq β) := Beatty.natSeq_strictMono (one_lt_two.trans hβ2)
  have hset :
      (Beatty.natSeq β '' Set.Ici 1) ∩ Set.Ioc (Beatty.natSeq α n) (Beatty.natSeq β (n - 1)) =
        (Beatty.natSeq β '' Set.Ici 1) ∩ Set.Ioo (Beatty.natSeq α n) (Beatty.natSeq β n) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Ici, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨m, hm, rfl⟩, ha_lt, hb_le⟩
      refine ⟨⟨m, hm, rfl⟩, ha_lt, ?_⟩
      rcases eq_or_lt_of_le hn with rfl | hn2
      · rw [Nat.sub_self, Beatty.natSeq_zero] at hb_le
        have hpos := Beatty.natSeq_pos (one_lt_two.trans hβ2).le hm
        omega
      · have hm_le : m ≤ n - 1 := hmono_b.le_iff_le.1 hb_le
        exact hmono_b (by omega : m < n)
    · rintro ⟨⟨m, hm, rfl⟩, ha_lt, hb_lt⟩
      refine ⟨⟨m, hm, rfl⟩, ha_lt, ?_⟩
      have hmn : m < n := hmono_b.lt_iff_lt.1 hb_lt
      exact hmono_b.monotone (by omega : m ≤ n - 1)
  rw [countHalfOpen_def, countBetween_def, hset]

private lemma card_natSeq_filter_eq_ncard_Ico {r : ℝ} (hr : 1 < r) (u v : ℕ) :
    ({k ∈ Finset.range v | 0 < k ∧ u ≤ Beatty.natSeq r k ∧
      Beatty.natSeq r k < v} : Finset ℕ).card =
      Set.ncard ((Beatty.natSeq r '' Set.Ici 1) ∩ Set.Ico u v) := by
  set S : Finset ℕ := {k ∈ Finset.range v | 0 < k ∧ u ≤ Beatty.natSeq r k ∧ Beatty.natSeq r k < v}
  have himg :
      (↑(S.image (Beatty.natSeq r)) : Set ℕ) = (Beatty.natSeq r '' Set.Ici 1) ∩ Set.Ico u v := by
    ext y
    simp only [S, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · rintro ⟨k, ⟨_, hk0, huk, hkv⟩, rfl⟩
      exact ⟨⟨k, hk0, rfl⟩, huk, hkv⟩
    · rintro ⟨⟨k, hk1, rfl⟩, huk, hkv⟩
      have hk_le : k ≤ Beatty.natSeq r k := by
        rw [Beatty.natSeq_def,
          Nat.le_floor_iff (mul_nonneg k.cast_nonneg (zero_le_one.trans hr.le))]
        exact le_mul_of_one_le_right k.cast_nonneg hr.le
      exact ⟨k, ⟨hk_le.trans_lt hkv, hk1, huk, hkv⟩, rfl⟩
  rw [← Finset.card_image_of_injective S (Beatty.natSeq_injective hr), ← Set.ncard_coe_finset, himg]

private lemma natSeq_alpha_le_natSeq_beta_pred_add_one {α β : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hi : Irrational α) (hconj : 1 / α + 1 / β = 1) {n : ℕ} (hn : 1 ≤ n) :
    Beatty.natSeq α n ≤ Beatty.natSeq β (n - 1) + 1 := by
  have ⟨hαβ, hβ2⟩ := alpha_lt_beta_of_two hα1 hα2 hconj
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [natSeq_alpha_one hα1 hα2, Nat.sub_self, Beatty.natSeq_zero]
  · have hpred : 1 ≤ n - 1 := by omega
    have hcomp := complementary_natSeq hα1 hi hconj
    have hlt_a_b : Beatty.natSeq α (n - 1) < Beatty.natSeq β (n - 1) :=
      natSeq_lt_of_conj hα1 hαβ hi hconj hpred
    have hβ_fl : 2 ≤ ⌊β⌋₊ := (Nat.le_floor_iff (by positivity)).2 (by exact_mod_cast hβ2.le)
    have hb_step := natSeq_succ_sub_bounds (one_lt_two.trans hβ2) (n - 1)
    rw [Nat.sub_add_cancel hn] at hb_step
    have hb_gap : Beatty.natSeq β (n - 1) + 2 ≤ Beatty.natSeq β n := by omega
    have hmono_b : StrictMono (Beatty.natSeq β) := Beatty.natSeq_strictMono (one_lt_two.trans hβ2)
    have hnotB : Beatty.natSeq β (n - 1) + 1 ∉ Beatty.natSeq β '' Set.Ici 1 := by
      rintro ⟨m, _, hm⟩
      rcases lt_or_ge m n with hmn | hnm
      · have hle : Beatty.natSeq β m ≤ Beatty.natSeq β (n - 1) := hmono_b.monotone (by omega)
        omega
      · have hle : Beatty.natSeq β n ≤ Beatty.natSeq β m := hmono_b.monotone hnm
        omega
    have hpos : Beatty.natSeq β (n - 1) + 1 ∈ Set.Ioi 0 := Nat.succ_pos _
    rw [← hcomp.2, Set.mem_union] at hpos
    obtain ⟨m, hm1, hm_eq⟩ := hpos.resolve_right hnotB
    have hmono_a : StrictMono (Beatty.natSeq α) := Beatty.natSeq_strictMono hα1
    have hlt_am : Beatty.natSeq α (n - 1) < Beatty.natSeq α m := by omega
    have hnm : n - 1 < m := hmono_a.lt_iff_lt.1 hlt_am
    have hle_a : Beatty.natSeq α n ≤ Beatty.natSeq α m := hmono_a.monotone (by omega)
    omega

end Helpers

/-!
## Multiplicity dichotomy, characteristic functions, and sortjoin reductions
-/

section SortJoinAndCharacteristic

/-- For $k \ge 1$ and $1 / (k + 1) < \alpha < 1 / k$, every natural number $t$ has multiplicity
$k$ or $k + 1$ in `Beatty.natSeq α`, both multiplicity sets are infinite, and the positive-index
Beatty sequence agrees with the $k$-fold sortjoin of a strictly increasing positive sequence. -/
theorem meslem9 {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) :
    (∀ t : ℕ, Beatty.multiplicity α t = k ∨ Beatty.multiplicity α t = k + 1) ∧
      ({t : ℕ | Beatty.multiplicity α t = k}.Infinite ∧
        {t : ℕ | Beatty.multiplicity α t = k + 1}.Infinite) ∧
      ∃ b : ℕ → ℕ, (∀ n : ℕ, 1 ≤ n → 0 < b n) ∧ StrictMonoOn b (Set.Ici 1) ∧
        ∀ n : ℕ, 1 ≤ n → Beatty.natSeq α n = seqSortJoinNat b k n := by
  refine ⟨fun t ↦ Beatty.multiplicity_eq_or_succ hk hlo hhi t,
    ⟨Beatty.infinite_multiplicity_eq hk hlo hhi, Beatty.infinite_multiplicity_eq_succ hk hlo hhi⟩,
    ?_⟩
  let S : Set ℕ := {t : ℕ | Beatty.multiplicity α t = k + 1}
  have hS_inf : S.Infinite := Beatty.infinite_multiplicity_eq_succ hk hlo hhi
  let b : ℕ → ℕ := fun n ↦ if n = 0 then 0 else Nat.nth (· ∈ S) (n - 1)
  have hb_mem : ∀ n : ℕ, 1 ≤ n → b n ∈ S := by
    intro n hn
    simp only [b, show n ≠ 0 by omega, ↓reduceIte]
    exact Nat.nth_mem_of_infinite hS_inf (n - 1)
  have hb_pos : ∀ n : ℕ, 1 ≤ n → 0 < b n := by
    intro n hn
    by_contra h0
    have hbn0 : b n = 0 := by omega
    have hm0 : 0 ∈ S := hbn0 ▸ hb_mem n hn
    have hz := Beatty.multiplicity_zero_eq hk hlo hhi
    change Beatty.multiplicity α 0 = k + 1 at hm0
    omega
  have hb_strict : StrictMonoOn b (Set.Ici 1) := by
    intro m hm n hn hmn
    have hm1 : 1 ≤ m := Set.mem_Ici.1 hm
    have hn1 : 1 ≤ n := Set.mem_Ici.1 hn
    simp only [b, show m ≠ 0 by omega, show n ≠ 0 by omega, ↓reduceIte]
    exact Nat.nth_strictMono hS_inf (by omega)
  have hb0_strict : StrictMono (fun m ↦ b (m + 1)) := fun m₁ m₂ hm ↦
    hb_strict (by simp) (by simp) (Nat.succ_le_succ hm)
  have hfin_b : Beatty.HasFinitePrefix (fun m ↦ b (m + 1)) :=
    Beatty.hasFinitePrefix_of_strictMono hb0_strict
  have hα0 : 0 < α := lt_trans (by positivity) hlo
  have hfin_a : Beatty.HasFinitePrefix (fun m ↦ Beatty.natSeq α (m + 1)) :=
    Beatty.hasFinitePrefix_natSeq_succ hα0
  have hmon_a : Monotone (fun m ↦ Beatty.natSeq α (m + 1)) := fun m₁ m₂ hm ↦
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hm) hα0.le)
  have hfin_s : Beatty.HasFinitePrefix (Beatty.sortJoinNat (fun m ↦ b (m + 1)) k) :=
    Beatty.hasFinitePrefix_sortJoinNat hfin_b k
  have hmon_s : Monotone (Beatty.sortJoinNat (fun m ↦ b (m + 1)) k) :=
    Beatty.sortJoinNat_monotone hb0_strict.monotone hfin_b k
  have hfib_b : ∀ t : ℕ,
      Beatty.fiberCountSeq (fun m ↦ b (m + 1)) t = if t ∈ S then 1 else 0 := by
    intro t
    split_ifs with htS
    · let m := Nat.count (· ∈ S) t
      have hbm : b (m + 1) = t := by
        simpa [b, m] using Nat.nth_count htS
      have hset : {i : ℕ | b (i + 1) = t} = {m} := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ hb0_strict.injective (h.trans hbm.symm), fun h ↦ h ▸ hbm⟩
      rw [Beatty.fiberCountSeq_def, hset, Set.ncard_singleton]
    · have hset : {i : ℕ | b (i + 1) = t} = ∅ := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro heq
        exact htS (heq ▸ hb_mem (i + 1) (by omega))
      rw [Beatty.fiberCountSeq_def, hset, Set.ncard_empty]
  have hseq_eq :
      (fun m ↦ Beatty.natSeq α (m + 1)) = Beatty.sortJoinNat (fun m ↦ b (m + 1)) k := by
    refine Beatty.eq_of_monotone_of_fiberCountSeq_eq hmon_a hfin_a hmon_s hfin_s fun t ↦ ?_
    rw [Beatty.fiberCountSeq_natSeq_succ hα0 t,
      Beatty.fiberCountSeq_sortJoinNat hfin_b k t, hfib_b t]
    rcases Beatty.multiplicity_eq_or_succ hk hlo hhi t with hk_eq | hk1_eq
    · have htS : t ∉ S := by
        intro hmem
        change Beatty.multiplicity α t = k + 1 at hmem
        omega
      simp [htS, hk_eq]
    · have htS : t ∈ S := hk1_eq
      simp [htS, hk1_eq, Nat.add_comm]
  refine ⟨b, hb_pos, hb_strict, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [seqSortJoinNat_succ]
  exact congrFun hseq_eq m

/-- Refutation of the $(k - 1)$-fold sortjoin exponent typo in Lemma 4.1:
for any $k \ge 1$ and $1 / (k + 1) < \alpha < 1 / k$, no strictly increasing sequence $b$ satisfies
$\lfloor n \alpha \rfloor_+ = (b \star \mathbb{Z}_0^{k - 1})_n$ for all $n \ge 1$ (since $0$ has
multiplicity $k$ in `Beatty.natSeq α`, whereas $b \star \mathbb{Z}_0^{k - 1}$ assigns $0$
multiplicity at most $k - 1$ when $0 \notin b '' [1, \infty)$, or $k$ while forcing positive
values outside $b$ to have multiplicity $k - 1$). In particular, this fails at $k = 2$,
$\alpha = 1 / \sqrt{5}$. -/
theorem meslem9_counterexample_exponent {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) :
    ¬ ∃ b : ℕ → ℕ, StrictMonoOn b (Set.Ici 1) ∧
      ∀ n : ℕ, 1 ≤ n → Beatty.natSeq α n = seqSortJoinNat b (k - 1) n := by
  classical
  rintro ⟨b, hb_mono, hseq⟩
  have hα0 : 0 < α := lt_trans (by positivity) hlo
  have hb0_strict : StrictMono (fun m ↦ b (m + 1)) := fun m₁ m₂ hm ↦
    hb_mono (by simp) (by simp) (Nat.succ_le_succ hm)
  have hfin_b : Beatty.HasFinitePrefix (fun m ↦ b (m + 1)) :=
    Beatty.hasFinitePrefix_of_strictMono hb0_strict
  have hshift : (fun m ↦ Beatty.natSeq α (m + 1)) =
      Beatty.sortJoinNat (fun m ↦ b (m + 1)) (k - 1) := by
    ext m
    rw [← seqSortJoinNat_succ]
    exact hseq (m + 1) (by omega)
  have hfib_eq : ∀ t : ℕ,
      Beatty.multiplicity α t = Beatty.fiberCountSeq (fun m ↦ b (m + 1)) t + (k - 1) := by
    intro t
    rw [← Beatty.fiberCountSeq_natSeq_succ hα0 t, hshift]
    exact Beatty.fiberCountSeq_sortJoinNat hfin_b (k - 1) t
  have hfib_le : ∀ t : ℕ, Beatty.fiberCountSeq (fun m ↦ b (m + 1)) t ≤ 1 := by
    intro t
    by_cases hex : ∃ i : ℕ, b (i + 1) = t
    · obtain ⟨i, hi⟩ := hex
      have hset : {j : ℕ | b (j + 1) = t} = {i} := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ hb0_strict.injective (h.trans hi.symm), fun h ↦ h ▸ hi⟩
      rw [Beatty.fiberCountSeq_def, hset, Set.ncard_singleton]
    · push Not at hex
      rw [Beatty.fiberCountSeq_eq_zero_of_forall_ne hex]
      exact Nat.zero_le 1
  obtain ⟨t, ht_eq⟩ := (Beatty.infinite_multiplicity_eq_succ hk hlo hhi).nonempty
  change Beatty.multiplicity α t = k + 1 at ht_eq
  have h1 : Beatty.multiplicity α t =
      Beatty.fiberCountSeq (fun m ↦ b (m + 1)) t + (k - 1) := hfib_eq t
  have h2 : Beatty.fiberCountSeq (fun m ↦ b (m + 1)) t ≤ 1 := hfib_le t
  omega

/-- Concrete specialization of `meslem9_counterexample_exponent` at $k = 2$ and
$\alpha = 1 / \sqrt{5}$. -/
theorem meslem9_counterexample_sqrt5 :
    1 / ((2 : ℝ) + 1) < 1 / Real.sqrt 5 ∧ 1 / Real.sqrt 5 < 1 / (2 : ℝ) ∧
      ¬ ∃ b : ℕ → ℕ, StrictMonoOn b (Set.Ici 1) ∧
        ∀ n : ℕ, 1 ≤ n → Beatty.natSeq (1 / Real.sqrt 5) n = seqSortJoinNat b (2 - 1) n := by
  obtain ⟨hlo, hhi⟩ := Beatty.inv_sqrt_five_bounds
  exact ⟨hlo, hhi, meslem9_counterexample_exponent (by omega) hlo hhi⟩

/-- Telescoping summation formula for the Beatty characteristic function on $[1, m]$ when
$0 \le \alpha < 1$. -/
theorem thbrass2_sum {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 m, Beatty.charFun α n = Beatty.natSeq α (m + 1) :=
  Beatty.sum_charFun_Icc h0 h1 m

/-- Allouche--Shallit indicator equivalence for the integer Beatty characteristic function on
positive integers $n > 0$ when $\beta > 1$ is irrational. -/
theorem thbrass4_indicator {β : ℝ} (hβ : 1 < β) (hβi : Irrational β) {n : ℤ} (hn : 0 < n) :
    Beatty.charFunInt (1 / β) n = 1 ↔ ∃ k : ℤ, ⌊(k : ℝ) * β⌋ = n :=
  Beatty.charFunInt_inv_eq_one_iff hβ hβi hn

/-- Counterexamples showing that Eq. `(4.5)` (`\eqref{thbrass4}`) fails at $n = 0$ and $n = -1$
for $\beta = \varphi$: $f_{1/\varphi}(0) = 0$ while $\lfloor 0 \cdot \varphi \rfloor = 0$, and
$f_{1/\varphi}(-1) = 1$ while $-1 \notin \{\lfloor k \varphi \rfloor : k \in \mathbb{Z}\}$. -/
theorem thbrass4_counterexample :
    Beatty.charFunInt (1 / Real.goldenRatio) 0 = 0 ∧
      (∃ k : ℤ, ⌊(k : ℝ) * Real.goldenRatio⌋ = 0) ∧
      Beatty.charFunInt (1 / Real.goldenRatio) (-1) = 1 ∧
      ¬ ∃ k : ℤ, ⌊(k : ℝ) * Real.goldenRatio⌋ = -1 := by
  have h0 := Beatty.charFunInt_goldenRatio_zero_counterexample
  have hlt1 : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  have hlt2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hcf_neg1 : Beatty.charFunInt (1 / Real.goldenRatio) (-1) = 1 := by
    rw [Beatty.charFunInt_def]
    simp only [Int.reduceAdd, Int.cast_zero, zero_mul, Int.floor_zero, zero_sub, Int.cast_neg,
      Int.cast_one, neg_mul, one_mul]
    have hneg_lt : -(1 / Real.goldenRatio) < 0 := neg_neg_of_pos (one_div_pos.2 (by linarith))
    have hneg_ge : (-1 : ℝ) ≤ -(1 / Real.goldenRatio) := by
      have hle : 1 / Real.goldenRatio ≤ 1 := div_le_one_of_le₀ hlt1.le (by linarith)
      linarith
    have hfl : ⌊-(1 / Real.goldenRatio)⌋ = -1 := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨hneg_ge, by linarith⟩
    rw [hfl]
    norm_num
  have hnot_neg1 : ¬ ∃ k : ℤ, ⌊(k : ℝ) * Real.goldenRatio⌋ = -1 := by
    rintro ⟨k, hk⟩
    rw [Int.floor_eq_iff] at hk
    push_cast at hk
    rcases le_or_gt 0 k with hk0 | hk0
    · have hk_real : (0 : ℝ) ≤ (k : ℝ) := Int.cast_nonneg hk0
      have hmul : 0 ≤ (k : ℝ) * Real.goldenRatio := mul_nonneg hk_real (by linarith)
      linarith
    · have hk_le : k ≤ -1 := by omega
      have hk_real : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le
      have hmul : (k : ℝ) * Real.goldenRatio ≤ -Real.goldenRatio := by nlinarith
      linarith
  exact ⟨h0.1, h0.2.1, hcf_neg1, hnot_neg1⟩

/-- For $k \ge 1$, irrational $\alpha \in (1 / (k + 1), 1 / k)$, and
$\beta = \alpha / (1 - \alpha)$, $t$ has multiplicity $k + 1$ in `Beatty.natSeq α` if and only if
$t$ has multiplicity $k$ in `Beatty.natSeq β`, and both sequences arise as sortjoins of a common
positive strictly increasing sequence $d$ with $k$ and $k - 1$ copies of $\mathbb{N}$,
respectively. -/
theorem mesprop2 {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) (hi : Irrational α) :
    (∀ t : ℕ, Beatty.multiplicity α t = k + 1 ↔ Beatty.multiplicity (α / (1 - α)) t = k) ∧
      ∃ d : ℕ → ℕ, (∀ n : ℕ, 1 ≤ n → 0 < d n) ∧ StrictMonoOn d (Set.Ici 1) ∧
        (∀ n : ℕ, 1 ≤ n → Beatty.natSeq α n = seqSortJoinNat d k n) ∧
        (∀ n : ℕ, 1 ≤ n → Beatty.natSeq (α / (1 - α)) n = seqSortJoinNat d (k - 1) n) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have h0 : 0 < α := lt_trans (by positivity) hlo
  have h1 : α < 1 := lt_of_lt_of_le hhi (div_le_one_of_le₀ (by exact_mod_cast hk) hk0.le)
  constructor
  · intro t
    change Beatty.multiplicity α t = k + 1 ↔ Beatty.multiplicity (Beatty.stepSlope α) t = k
    rw [Beatty.multiplicity_eq_multiplicity_stepSlope_add_one h0 h1 hi t]
    omega
  · let δ := Beatty.iterStepSlope α k
    have hδ1 : 1 < δ := Beatty.one_lt_iterStepSlope hk hlo hhi
    refine ⟨Beatty.natSeq δ, fun n hn ↦ Beatty.natSeq_pos hδ1.le hn,
      (Beatty.natSeq_strictMono hδ1).strictMonoOn _, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · have hsort := Beatty.natSeq_succ_eq_sortJoinNat hk hlo hhi hi
      have heval := congrFun hsort (n - 1)
      rw [← Nat.sub_add_cancel hn, seqSortJoinNat_succ]
      exact heval
    · change Beatty.natSeq (Beatty.stepSlope α) n = seqSortJoinNat (Beatty.natSeq δ) (k - 1) n
      rcases eq_or_lt_of_le hk with rfl | hk2
      · have hδ_eq : δ = Beatty.stepSlope α := Beatty.iterStepSlope_one α
        rw [Nat.sub_self, ← Nat.sub_add_cancel hn, seqSortJoinNat_succ, Beatty.sortJoinNat_zero,
          hδ_eq]
      · have hkm1 : 1 ≤ k - 1 := by omega
        obtain ⟨hlo', hhi'⟩ := stepSlope_bounds hk2 hlo hhi
        have hβ_irr : Irrational (Beatty.stepSlope α) := Beatty.irrational_stepSlope hi
        have hstep_eq : Beatty.iterStepSlope (Beatty.stepSlope α) (k - 1) = δ :=
          iterStepSlope_stepSlope hk h1.ne
        have hsort := Beatty.natSeq_succ_eq_sortJoinNat hkm1 hlo' hhi' hβ_irr
        rw [hstep_eq] at hsort
        have heval := congrFun hsort (n - 1)
        rw [← Nat.sub_add_cancel hn, seqSortJoinNat_succ]
        exact heval

/-- For $k \ge 1$ and irrational $\alpha \in (1 / (k + 1), 1 / k)$, the continued fraction
$\beta = \mathrm{iterCF}(k - 1)(\alpha)$ satisfies $\beta > 1$ and $\beta$ is irrational, and
a natural number $t$ has multiplicity $k + 1$ in `Beatty.natSeq α` if and only if $t$ lies in
the positive-index Beatty sequence `Beatty.natSeq β`. -/
theorem mesprop3 {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) (hi : Irrational α) :
    1 < Beatty.iterCF (k - 1) α ∧ Irrational (Beatty.iterCF (k - 1) α) ∧
      ∀ t : ℕ, Beatty.multiplicity α t = k + 1 ↔
        ∃ n : ℕ, 1 ≤ n ∧ Beatty.natSeq (Beatty.iterCF (k - 1) α) n = t := by
  rw [iterCF_sub_one_eq_iterStepSlope hk hi]
  refine ⟨Beatty.one_lt_iterStepSlope hk hlo hhi, Beatty.irrational_iterStepSlope k hi, fun t ↦ ?_⟩
  simpa only [Nat.pos_iff_ne_zero, Nat.one_le_iff_ne_zero] using
    Beatty.multiplicity_eq_succ_iff_mem_natSeq hk hlo hhi hi t

/-- Counterexample refuting both the $\beta < 2$ upper bound and the $k - 2$ twos count in Lemma
4.3 at $k = 2$, $\alpha = 1 / \sqrt{5}$: `Beatty.iterCF 1 (1 / √5) = √5 + 2 > 4`
(with $1 = k - 1$ two), whereas `Beatty.iterCF 0 (1 / √5) < 1` (with $0 = k - 2$ twos). -/
theorem mesprop3_counterexample :
    1 / ((2 : ℝ) + 1) < 1 / Real.sqrt 5 ∧ 1 / Real.sqrt 5 < 1 / (2 : ℝ) ∧
      Irrational (1 / Real.sqrt 5) ∧
      Beatty.iterCF 1 (1 / Real.sqrt 5) = Real.sqrt 5 + 2 ∧
      ¬ (Beatty.iterCF 1 (1 / Real.sqrt 5) < 2) ∧
      Beatty.iterCF 0 (1 / Real.sqrt 5) < 1 := by
  obtain ⟨hlo, hhi⟩ := Beatty.inv_sqrt_five_bounds
  have hi := Beatty.irrational_inv_sqrt_five
  have hcf := Beatty.iterCF_inv_sqrt_five_one
  have hstep := Beatty.iterStepSlope_inv_sqrt_five_two
  have hcf0 : Beatty.iterCF 0 (1 / Real.sqrt 5) = Beatty.iterStepSlope (1 / Real.sqrt 5) 1 :=
    iterCF_sub_one_eq_iterStepSlope (k := 1) (by omega) hi
  have hstep0 : Beatty.iterStepSlope (1 / Real.sqrt 5) 1 < 1 := by
    rw [Beatty.iterStepSlope_one, Beatty.stepSlope_def]
    have hpos : 0 < 1 - 1 / Real.sqrt 5 := by linarith
    rw [div_lt_one hpos]
    linarith
  refine ⟨hlo, hhi, hi, hcf.trans hstep.1, by linarith [hcf.trans hstep.1, hstep.2],
    hcf0 ▸ hstep0⟩

/-- Under the hypotheses of `mesprop3`, the positive integers of multiplicity $k + 1$ and $k$ in
`Beatty.natSeq α` form complementary sets of positive integers realized by the Beatty sequences of
$\beta = \mathrm{iterCF}(k - 1)(\alpha)$ and $\gamma = \beta / (\beta - 1)$. -/
theorem mesprop3_cor {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) (hi : Irrational α) :
    let β := Beatty.iterCF (k - 1) α
    let γ := β / (β - 1)
    IsComplementarySets {t : ℕ | 0 < t ∧ Beatty.multiplicity α t = k + 1}
        {t : ℕ | 0 < t ∧ Beatty.multiplicity α t = k} ∧
      {t : ℕ | 0 < t ∧ Beatty.multiplicity α t = k + 1} = Beatty.natSeq β '' Set.Ici 1 ∧
      {t : ℕ | 0 < t ∧ Beatty.multiplicity α t = k} = Beatty.natSeq γ '' Set.Ici 1 := by
  have hcf : Beatty.iterCF (k - 1) α = Beatty.iterStepSlope α k :=
    iterCF_sub_one_eq_iterStepSlope hk hi
  have hβ1 : 1 < Beatty.iterStepSlope α k := Beatty.one_lt_iterStepSlope hk hlo hhi
  have hβi : Irrational (Beatty.iterStepSlope α k) := Beatty.irrational_iterStepSlope k hi
  have hconj := Beatty.holderConjugate_iterStepSlope hk hlo hhi
  have hA : {t : ℕ | 0 < t ∧ Beatty.multiplicity α t = k + 1} =
      Beatty.natSeq (Beatty.iterCF (k - 1) α) '' Set.Ici 1 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ici]
    rw [hcf]
    constructor
    · rintro ⟨_, ht⟩
      obtain ⟨n, hn, rfl⟩ := (Beatty.multiplicity_eq_succ_iff_mem_natSeq hk hlo hhi hi t).1 ht
      exact ⟨n, hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨Beatty.natSeq_pos hβ1.le hn,
        (Beatty.multiplicity_eq_succ_iff_mem_natSeq hk hlo hhi hi _).2 ⟨n, hn, rfl⟩⟩
  have hB : {t : ℕ | 0 < t ∧ Beatty.multiplicity α t = k} =
      Beatty.natSeq (Beatty.iterCF (k - 1) α / (Beatty.iterCF (k - 1) α - 1)) '' Set.Ici 1 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ici]
    rw [hcf]
    constructor
    · rintro ⟨ht0, ht⟩
      exact (Beatty.compl_multiplicity_eq_natSeq hk hlo hhi hi ht0).1 ht
    · rintro ⟨n, hn, rfl⟩
      have ht0 : 0 < Beatty.natSeq (Beatty.iterStepSlope α k / (Beatty.iterStepSlope α k - 1)) n :=
        Beatty.natSeq_pos hconj.symm.lt.le hn
      exact ⟨ht0, (Beatty.compl_multiplicity_eq_natSeq hk hlo hhi hi ht0).2 ⟨n, hn, rfl⟩⟩
  refine ⟨?_, hA, hB⟩
  rw [hA, hB, hcf, ici_one_eq_ioi_zero]
  exact ⟨Beatty.disjoint_natSeq_pos hconj hβi, Beatty.natSeq_pos_union hconj hβi⟩

/-- Witness showing why Corollary 4.2 (after `\ref{mesprop3}`) restricts to positive integers: at
$k = 2$, $\alpha = 1 / \sqrt{5}$, $t = 0$ has multiplicity $2$ in `Beatty.natSeq α` yet belongs to
neither positive Beatty sequence `Beatty.natSeq β '' Set.Ici 1` nor
`Beatty.natSeq γ '' Set.Ici 1`. -/
theorem mesprop3_cor_zero_counterexample :
    let α : ℝ := 1 / Real.sqrt 5
    let β := Beatty.iterCF 1 α
    let γ := β / (β - 1)
    Beatty.multiplicity α 0 = 2 ∧
      0 ∉ Beatty.natSeq β '' Set.Ici 1 ∧
      0 ∉ Beatty.natSeq γ '' Set.Ici 1 := by
  intro α β γ
  obtain ⟨hlo, hhi⟩ := Beatty.inv_sqrt_five_bounds
  have hi := Beatty.irrational_inv_sqrt_five
  have hcf : β = Beatty.iterStepSlope α 2 := iterCF_sub_one_eq_iterStepSlope (k := 2) (by omega) hi
  have hβ1 : 1 < β := hcf ▸ Beatty.one_lt_iterStepSlope (k := 2) (by omega) hlo hhi
  have hconj := Beatty.holderConjugate_iterStepSlope (k := 2) (by omega) hlo hhi
  have hγ1 : 1 < γ := by
    change 1 < β / (β - 1)
    rw [hcf]
    exact hconj.symm.lt
  refine ⟨Beatty.multiplicity_zero_one_witness, ?_, ?_⟩
  · rintro ⟨n, hn, h0⟩
    have hpos := Beatty.natSeq_pos hβ1.le hn
    omega
  · rintro ⟨n, hn, h0⟩
    have hpos := Beatty.natSeq_pos hγ1.le hn
    omega

/-- Under the hypotheses of `mesprop3`, `Beatty.natSeq (Beatty.iterCF (k - 1) α)` is a defining
sequence for `Beatty.natSeq α` of frequency $k + 1$, meaning `Beatty.natSeq α` agrees on positive
indices with the $k$-fold sortjoin with $\mathbb{N}$. -/
theorem corsortjoin {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) (hi : Irrational α) :
    IsDefiningSeq (Beatty.natSeq α) (Beatty.natSeq (Beatty.iterCF (k - 1) α)) (k + 1) := by
  have hcf : Beatty.iterCF (k - 1) α = Beatty.iterStepSlope α k :=
    iterCF_sub_one_eq_iterStepSlope hk hi
  have hβ1 : 1 < Beatty.iterStepSlope α k := Beatty.one_lt_iterStepSlope hk hlo hhi
  rw [hcf, isDefiningSeq_iff, Nat.add_sub_cancel]
  refine ⟨fun n hn ↦ Beatty.natSeq_pos hβ1.le hn, (Beatty.natSeq_strictMono hβ1).strictMonoOn _,
    fun n hn ↦ ?_⟩
  have hsort := Beatty.natSeq_succ_eq_sortJoinNat hk hlo hhi hi
  have heval := congrFun hsort (n - 1)
  rw [← Nat.sub_add_cancel hn, seqSortJoinNat_succ]
  exact heval

end SortJoinAndCharacteristic

/-!
## Interval-count recurrences and partial decomposition of complementary Beatty sequences
-/

section IntervalCounts

/-- For complementary Beatty sequences $A, B$ with irrational slope $\alpha \in (1, 2)$, the count
$r_n$ of elements of $B$ in $(a_n, b_{n - 1}]$ increases by $1$ from $n$ to $n + 1$ if and only if
$a_{n + 1} - a_n = 1$, increases by $0$ otherwise, and satisfies
$r_{n + 1} + a_{n + 1} = r_n + a_n + 2$ for all $n \ge 1$. -/
theorem mesprop5 {α β : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hi : Irrational α)
    (hconj : 1 / α + 1 / β = 1) :
    let a := Beatty.natSeq α
    let b := Beatty.natSeq β
    let r := fun n ↦ countHalfOpen (b '' Set.Ici 1) (a n) (b (n - 1))
    ∀ n : ℕ, 1 ≤ n →
      (r (n + 1) = r n ∨ r (n + 1) = r n + 1) ∧
        (r (n + 1) = r n + 1 ↔ a (n + 1) - a n = 1) ∧
        r (n + 1) + a (n + 1) = r n + a n + 2 := by
  intro a b r n hn
  have ⟨hαβ, hβ2⟩ := alpha_lt_beta_of_two hα1 hα2 hconj
  have hcomp := complementary_natSeq hα1 hi hconj
  have hmono_a : StrictMono a := Beatty.natSeq_strictMono hα1
  have hmono_b : StrictMono b := Beatty.natSeq_strictMono (one_lt_two.trans hβ2)
  have hr_n : r n = Set.ncard ((b '' Set.Ici 1) ∩ Set.Ioo (a n) (b n)) := by
    rw [← countBetween_def, ← countHalfOpen_eq_countBetween hα1 hα2 hconj hn]
  have hr_succ : r (n + 1) = Set.ncard ((b '' Set.Ici 1) ∩ Set.Ioc (a (n + 1)) (b n)) := by
    dsimp only [r]
    rw [countHalfOpen_def, Nat.add_sub_cancel]
  have hab_n : a n < b n := natSeq_lt_of_conj hα1 hαβ hi hconj hn
  have hstep : r (n + 1) = r n + 1 ∧ a (n + 1) - a n = 1 ∨
      r (n + 1) = r n ∧ a (n + 1) - a n = 2 := by
    rcases natSeq_alpha_succ_sub hα1 hα2 n with hd | hd
    · left
      change a (n + 1) - a n = 1 at hd
      have ha_eq : a (n + 1) = a n + 1 := by
        have hlt := hmono_a (by omega : n < n + 1)
        omega
      have ha_notB : a (n + 1) ∉ b '' Set.Ici 1 :=
        Set.disjoint_left.1 hcomp.1 ⟨n + 1, by simp, rfl⟩
      have hab_succ : a (n + 1) < b n := by
        have hne : a (n + 1) ≠ b n := fun h ↦ ha_notB ⟨n, hn, h.symm⟩
        omega
      have hset : (b '' Set.Ici 1) ∩ Set.Ioc (a (n + 1)) (b n) =
          insert (b n) ((b '' Set.Ici 1) ∩ Set.Ioo (a n) (b n)) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_insert_iff, Set.mem_Ioo]
        constructor
        · rintro ⟨hxB, hax, hxb⟩
          rcases eq_or_lt_of_le hxb with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hxB, by omega, hlt⟩
        · rintro (rfl | ⟨hxB, hax, hxb⟩)
          · exact ⟨⟨n, hn, rfl⟩, hab_succ, le_rfl⟩
          · have hne : x ≠ a (n + 1) := fun h ↦ ha_notB (h ▸ hxB)
            exact ⟨hxB, by omega, hxb.le⟩
      have hnotMem : b n ∉ (b '' Set.Ici 1) ∩ Set.Ioo (a n) (b n) := by
        simp [Set.mem_Ioo]
      have hfin : ((b '' Set.Ici 1) ∩ Set.Ioo (a n) (b n)).Finite :=
        (Set.finite_Ioo _ _).subset Set.inter_subset_right
      rw [hr_succ, hr_n, hset, Set.ncard_insert_of_notMem hnotMem hfin]
      exact ⟨rfl, hd⟩
    · right
      change a (n + 1) - a n = 2 at hd
      have ha_eq : a (n + 1) = a n + 2 := by
        have hlt := hmono_a (by omega : n < n + 1)
        omega
      have ha_notB : a (n + 1) ∉ b '' Set.Ici 1 :=
        Set.disjoint_left.1 hcomp.1 ⟨n + 1, by simp, rfl⟩
      have ha1_notA : a n + 1 ∉ a '' Set.Ici 1 := by
        rintro ⟨m, _, hm⟩
        rcases le_or_gt m n with hmn | hnm
        · have hle : a m ≤ a n := hmono_a.monotone hmn
          omega
        · have hle : a (n + 1) ≤ a m := hmono_a.monotone hnm
          omega
      have ha1_inB : a n + 1 ∈ b '' Set.Ici 1 := by
        have hmem : a n + 1 ∈ Set.Ioi 0 := Nat.succ_pos _
        rw [← hcomp.2, Set.mem_union] at hmem
        exact hmem.resolve_left ha1_notA
      have hset : insert (a n + 1) ((b '' Set.Ici 1) ∩ Set.Ioc (a (n + 1)) (b n)) =
          insert (b n) ((b '' Set.Ici 1) ∩ Set.Ioo (a n) (b n)) := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
        constructor
        · rintro (rfl | ⟨hxB, hax, hxb⟩)
          · rcases eq_or_lt_of_le (by omega : a n + 1 ≤ b n) with h_eq | h_lt
            · exact Or.inl h_eq
            · exact Or.inr ⟨ha1_inB, by omega, h_lt⟩
          · rcases eq_or_lt_of_le hxb with rfl | h_lt
            · exact Or.inl rfl
            · exact Or.inr ⟨hxB, by omega, h_lt⟩
        · rintro (rfl | ⟨hxB, hax, hxb⟩)
          · rcases eq_or_lt_of_le (by omega : a n + 1 ≤ b n) with h_eq | h_lt
            · exact Or.inl h_eq.symm
            · have hne : a (n + 1) ≠ b n := fun h ↦ ha_notB ⟨n, hn, h.symm⟩
              exact Or.inr ⟨⟨n, hn, rfl⟩, by omega, le_rfl⟩
          · have hne2 : x ≠ a (n + 1) := fun h ↦ ha_notB (h ▸ hxB)
            by_cases hne1 : x = a n + 1
            · exact Or.inl hne1
            · exact Or.inr ⟨hxB, by omega, hxb.le⟩
      have hnot1 : a n + 1 ∉ (b '' Set.Ici 1) ∩ Set.Ioc (a (n + 1)) (b n) := by
        simp only [Set.mem_inter_iff, Set.mem_Ioc, not_and]
        intro _ hlt _
        omega
      have hnot2 : b n ∉ (b '' Set.Ici 1) ∩ Set.Ioo (a n) (b n) := by
        simp [Set.mem_Ioo]
      have hfin1 : ((b '' Set.Ici 1) ∩ Set.Ioc (a (n + 1)) (b n)).Finite :=
        (Set.finite_Ioc _ _).subset Set.inter_subset_right
      have hfin2 : ((b '' Set.Ici 1) ∩ Set.Ioo (a n) (b n)).Finite :=
        (Set.finite_Ioo _ _).subset Set.inter_subset_right
      have hcard := congrArg Set.ncard hset
      rw [Set.ncard_insert_of_notMem hnot1 hfin1, Set.ncard_insert_of_notMem hnot2 hfin2] at hcard
      rw [hr_succ, hr_n]
      exact ⟨by omega, hd⟩
  rcases hstep with ⟨hr_eq, hd_eq⟩ | ⟨hr_eq, hd_eq⟩
  · have ha_eq : a (n + 1) = a n + 1 := by
      have hlt := hmono_a (by omega : n < n + 1)
      omega
    refine ⟨Or.inr hr_eq, ⟨fun _ ↦ hd_eq, fun _ ↦ hr_eq⟩, by omega⟩
  · have ha_eq : a (n + 1) = a n + 2 := by
      have hlt := hmono_a (by omega : n < n + 1)
      omega
    refine ⟨Or.inl hr_eq, ⟨fun h ↦ by omega, fun h ↦ by omega⟩, by omega⟩

/-- For complementary Beatty sequences $A, B$ with irrational slope $\alpha \in (1, 2)$, the count
$r_n$ agrees for all $n \ge 1$ with the Beatty sequence `Beatty.natSeq (2 - α)` and equals the
open-interval count `countBetween (B) (a n) (b n)`. -/
theorem mesprop6 {α β : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hi : Irrational α)
    (hconj : 1 / α + 1 / β = 1) (n : ℕ) (hn : 1 ≤ n) :
    countHalfOpen (Beatty.natSeq β '' Set.Ici 1) (Beatty.natSeq α n) (Beatty.natSeq β (n - 1)) =
        Beatty.natSeq (2 - α) n ∧
      countBetween (Beatty.natSeq β '' Set.Ici 1) (Beatty.natSeq α n) (Beatty.natSeq β n) =
        Beatty.natSeq (2 - α) n := by
  let r := fun m ↦
    countHalfOpen (Beatty.natSeq β '' Set.Ici 1) (Beatty.natSeq α m) (Beatty.natSeq β (m - 1))
  have hsum : ∀ m : ℕ, 1 ≤ m → r m + Beatty.natSeq α m = 2 * m - 1 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have ha1 : Beatty.natSeq α 1 = 1 := natSeq_alpha_one hα1 hα2
      have hr1 : r 1 = 0 := by
        dsimp only [r]
        rw [Nat.sub_self, Beatty.natSeq_zero, ha1]
        exact countHalfOpen_eq_zero_of_ge (by omega)
      omega
    | succ m hm ih =>
      have h5 := (mesprop5 hα1 hα2 hi hconj m hm).2.2
      change r (m + 1) + Beatty.natSeq α (m + 1) = r m + Beatty.natSeq α m + 2 at h5
      omega
  have hr_eq : r n = 2 * n - 1 - Beatty.natSeq α n := by
    have := hsum n hn
    omega
  have ha_lt : Beatty.natSeq α n < 2 * n := by
    rw [Beatty.natSeq_def, Nat.floor_lt (mul_nonneg n.cast_nonneg (zero_le_one.trans hα1.le))]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    push_cast
    nlinarith
  have hfl_eq : ⌊(n : ℝ) * (2 - α)⌋₊ = 2 * n - 1 - Beatty.natSeq α n := by
    rw [Nat.floor_eq_iff (mul_nonneg n.cast_nonneg (sub_nonneg.2 hα2.le))]
    have hfl_le : (Beatty.natSeq α n : ℝ) ≤ (n : ℝ) * α := by
      rw [Beatty.natSeq_def]
      exact Nat.floor_le (mul_nonneg n.cast_nonneg (zero_le_one.trans hα1.le))
    have hfl_ne : (Beatty.natSeq α n : ℝ) ≠ (n : ℝ) * α := by
      intro h
      exact (hi.natCast_mul (by omega : n ≠ 0)).ne_nat (Beatty.natSeq α n) h.symm
    have hfl_lt : (Beatty.natSeq α n : ℝ) < (n : ℝ) * α := lt_of_le_of_ne hfl_le hfl_ne
    have hlt_fl : (n : ℝ) * α < (Beatty.natSeq α n : ℝ) + 1 := by
      rw [Beatty.natSeq_def]
      exact Nat.lt_floor_add_one _
    have hcast : ((2 * n - 1 - Beatty.natSeq α n : ℕ) : ℝ) =
        2 * (n : ℝ) - 1 - (Beatty.natSeq α n : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast]
    constructor <;> linarith
  have h1 : r n = Beatty.natSeq (2 - α) n := by
    rw [hr_eq, ← hfl_eq]
    rfl
  refine ⟨h1, ?_⟩
  rw [← countHalfOpen_eq_countBetween hα1 hα2 hconj hn]
  exact h1

/-- Sturmian characterization of $r_{n + 1} - r_n$ in Lemma 4.4: for
complementary Beatty sequences with irrational slope $\alpha \in (1, 2)$, the forward difference
$r_{n + 1} - r_n$ equals the Beatty characteristic value `Beatty.charFun (2 - α) n` for all
$n \ge 1$, and equals $1$ if and only if the lower Sturmian word `List.lowerSturmian (2 - α) n`
is `true`. -/
theorem mesprop5_sturmian {α β : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hi : Irrational α)
    (hconj : 1 / α + 1 / β = 1) :
    let a := Beatty.natSeq α
    let b := Beatty.natSeq β
    let r := fun n ↦ countHalfOpen (b '' Set.Ici 1) (a n) (b (n - 1))
    ∀ n : ℕ, 1 ≤ n →
      r (n + 1) - r n = Beatty.charFun (2 - α) n ∧
        (r (n + 1) - r n = 1 ↔ List.lowerSturmian (2 - α) n = true) := by
  intro a b r n hn
  have h0 : 0 ≤ 2 - α := sub_nonneg.2 hα2.le
  have h1 : 2 - α < 1 := by linarith
  have hrn : r n = Beatty.natSeq (2 - α) n := by
    have := (mesprop6 hα1 hα2 hi hconj n hn).1
    simpa [r, a, b] using this
  have hrn1 : r (n + 1) = Beatty.natSeq (2 - α) (n + 1) := by
    have := (mesprop6 hα1 hα2 hi hconj (n + 1) (by omega)).1
    simpa [r, a, b] using this
  have hdiff : r (n + 1) - r n = Beatty.charFun (2 - α) n := by
    rw [hrn1, hrn, Beatty.charFun_eq_natSeq_sub]
  refine ⟨hdiff, ?_⟩
  rw [hdiff]
  exact Beatty.charFun_eq_one_iff_lowerSturmian h0 h1 n

/-- For complementary Beatty sequences $A, B$ with irrational slope $\alpha \in (1, 2)$, the
sequence $r_n$ is a Beatty sequence of slope $\rho \in (0, 1)$. -/
theorem mescor2 {α β : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hi : Irrational α)
    (hconj : 1 / α + 1 / β = 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ n : ℕ, 1 ≤ n →
      countHalfOpen (Beatty.natSeq β '' Set.Ici 1) (Beatty.natSeq α n)
        (Beatty.natSeq β (n - 1)) = Beatty.natSeq ρ n :=
  ⟨2 - α, sub_pos.2 hα2, by linarith, fun n hn ↦ (mesprop6 hα1 hα2 hi hconj n hn).1⟩

/-- For complementary Beatty sequences $A, B$ with irrational slope $\alpha \in (1, 2)$, the count
$c_n$ of elements of $A$ strictly between $a_n$ and $b_n$ equals
`Beatty.natSeq ((2 - α) / (α - 1)) n` for all $n \ge 1$. -/
theorem slopeofC {α β : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hi : Irrational α)
    (hconj : 1 / α + 1 / β = 1) (n : ℕ) (hn : 1 ≤ n) :
    countBetween (Beatty.natSeq α '' Set.Ici 1) (Beatty.natSeq α n) (Beatty.natSeq β n) =
      Beatty.natSeq ((2 - α) / (α - 1)) n := by
  have ⟨hαβ, _⟩ := alpha_lt_beta_of_two hα1 hα2 hconj
  have hcomp := complementary_natSeq hα1 hi hconj
  have hlt := natSeq_lt_of_conj hα1 hαβ hi hconj hn
  have hsum := countBetween_add_compl hcomp hlt
  have hcor := corollary1 hα1 hαβ hi hconj hn
  have h1 := (beta_div_alpha_sub_one_eq hα1 hαβ hconj).1
  have h2 := one_sub_alpha_div_beta_eq hα1 hαβ hconj
  rw [h1, h2] at hcor
  have hr := (mesprop6 hα1 hα2 hi hconj n hn).2
  omega

/-- For complementary Beatty sequences $A, B$ with irrational slope $\alpha < \beta$ and
$1 < \alpha$, setting $q = \lfloor \beta \rfloor_+$ and
$c_n = \mathrm{countBetween}\;A\;a_n\;b_n$, we have $\beta > 2$, $q \ge 2$, and for all $n \ge 1$:
$c_{n + 1} + 2 = c_n + (b_{n + 1} - b_n)$, $c_{n + 1} - c_n \in \{q - 2, q - 1\}$, and
$c_{n + 1} = c_n + (q - 2)$ iff $b_{n + 1} - b_n = q$. -/
theorem cisBeatty {α β : ℝ} (hα1 : 1 < α) (hαβ : α < β) (hi : Irrational α)
    (hconj : 1 / α + 1 / β = 1) :
    let a := Beatty.natSeq α
    let b := Beatty.natSeq β
    let c := fun n ↦ countBetween (a '' Set.Ici 1) (a n) (b n)
    let q := ⌊β⌋₊
    2 < β ∧ 2 ≤ q ∧ ∀ n : ℕ, 1 ≤ n →
      c (n + 1) + 2 = c n + (b (n + 1) - b n) ∧
        (c (n + 1) = c n + (q - 2) ∨ c (n + 1) = c n + (q - 1)) ∧
        (c (n + 1) = c n + (q - 2) ↔ b (n + 1) - b n = q) := by
  intro a b c q
  have hα2 : α < 2 := alpha_lt_two_of_conj hα1 hαβ hconj
  have hβ2 : 2 < β := (beta_eq_of_conj hα1 hαβ hconj).2
  have hq2 : 2 ≤ q := (Nat.le_floor_iff (by positivity)).2 (by exact_mod_cast hβ2.le)
  refine ⟨hβ2, hq2, fun n hn ↦ ?_⟩
  have hcomp := complementary_natSeq hα1 hi hconj
  have hlt_n : a n < b n := natSeq_lt_of_conj hα1 hαβ hi hconj hn
  have hlt_succ : a (n + 1) < b (n + 1) := natSeq_lt_of_conj hα1 hαβ hi hconj (by omega)
  have hadd_n := countBetween_add_compl hcomp hlt_n
  have hadd_succ := countBetween_add_compl hcomp hlt_succ
  have hr_n : countBetween (b '' Set.Ici 1) (a n) (b n) =
      countHalfOpen (b '' Set.Ici 1) (a n) (b (n - 1)) :=
    (countHalfOpen_eq_countBetween hα1 hα2 hconj hn).symm
  have hr_succ : countBetween (b '' Set.Ici 1) (a (n + 1)) (b (n + 1)) =
      countHalfOpen (b '' Set.Ici 1) (a (n + 1)) (b n) := by
    have h := (countHalfOpen_eq_countBetween hα1 hα2 hconj (by omega : 1 ≤ n + 1)).symm
    simpa only [Nat.add_sub_cancel] using h
  have hr_step := (mesprop5 hα1 hα2 hi hconj n hn).2.2
  dsimp only at hr_step
  rw [Nat.add_sub_cancel] at hr_step
  have hmono_b : StrictMono b := Beatty.natSeq_strictMono (one_lt_two.trans hβ2)
  have hlt_bb : b n < b (n + 1) := hmono_b (by omega : n < n + 1)
  have hb_step := natSeq_succ_sub_bounds (one_lt_two.trans hβ2) n
  dsimp only [a, b, c, q] at *
  have hrec : countBetween (Beatty.natSeq α '' Set.Ici 1) (Beatty.natSeq α (n + 1))
      (Beatty.natSeq β (n + 1)) + 2 =
      countBetween (Beatty.natSeq α '' Set.Ici 1) (Beatty.natSeq α n) (Beatty.natSeq β n) +
        (Beatty.natSeq β (n + 1) - Beatty.natSeq β n) := by omega
  have hdisj : Beatty.natSeq β (n + 1) - Beatty.natSeq β n = ⌊β⌋₊ ∨
      Beatty.natSeq β (n + 1) - Beatty.natSeq β n = ⌊β⌋₊ + 1 := by omega
  rcases hdisj with hb_eq | hb_eq
  · have hc_eq : countBetween (Beatty.natSeq α '' Set.Ici 1) (Beatty.natSeq α (n + 1))
        (Beatty.natSeq β (n + 1)) =
        countBetween (Beatty.natSeq α '' Set.Ici 1) (Beatty.natSeq α n) (Beatty.natSeq β n) +
          (⌊β⌋₊ - 2) := by omega
    refine ⟨hrec, Or.inl hc_eq, ⟨fun _ ↦ hb_eq, fun _ ↦ hc_eq⟩⟩
  · have hc_eq : countBetween (Beatty.natSeq α '' Set.Ici 1) (Beatty.natSeq α (n + 1))
        (Beatty.natSeq β (n + 1)) =
        countBetween (Beatty.natSeq α '' Set.Ici 1) (Beatty.natSeq α n) (Beatty.natSeq β n) +
          (⌊β⌋₊ - 1) := by omega
    refine ⟨hrec, Or.inr hc_eq, ⟨fun h ↦ by omega, fun h ↦ by omega⟩⟩

/-- Part (2) of the Partial Decomposition Theorem for complementary Beatty sequences with
irrational slope $\alpha \in (1, 2)$: for all $n \ge 1$, the strict-between counts in $A$ and $B$
are given by the Beatty sequences of slopes $(2 - \alpha) / (\alpha - 1)$ and $2 - \alpha$, and
$b_n - a_n$ decomposes as their sum plus $1$. -/
theorem partial1_part2 {α β : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hi : Irrational α)
    (hconj : 1 / α + 1 / β = 1) (n : ℕ) (hn : 1 ≤ n) :
    countBetween (Beatty.natSeq α '' Set.Ici 1) (Beatty.natSeq α n) (Beatty.natSeq β n) =
        Beatty.natSeq ((2 - α) / (α - 1)) n ∧
      countBetween (Beatty.natSeq β '' Set.Ici 1) (Beatty.natSeq α n) (Beatty.natSeq β n) =
        Beatty.natSeq (2 - α) n ∧
      Beatty.natSeq β n - Beatty.natSeq α n =
        Beatty.natSeq ((2 - α) / (α - 1)) n + Beatty.natSeq (2 - α) n + 1 := by
  have hc := slopeofC hα1 hα2 hi hconj n hn
  have hr := (mesprop6 hα1 hα2 hi hconj n hn).2
  have ⟨hαβ, _⟩ := alpha_lt_beta_of_two hα1 hα2 hconj
  have hcomp := complementary_natSeq hα1 hi hconj
  have hlt := natSeq_lt_of_conj hα1 hαβ hi hconj hn
  have hsum := countBetween_add_compl hcomp hlt
  refine ⟨hc, hr, by omega⟩

end IntervalCounts

/-!
## Explicit floor-difference identities via the Allouche--Shallit indicator
-/

section FloorDifferenceFormulas

/-- Natural-number floor-difference identities for complementary Beatty sequences with irrational
slope $\alpha \in (1, 2)$ and $n \ge 1$. -/
theorem mesprop6a_nat {α β : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hi : Irrational α)
    (hconj : 1 / α + 1 / β = 1) {n : ℕ} (hn : 1 ≤ n) :
    ⌊β⁻¹ * ((Beatty.natSeq β (n - 1) : ℝ) + 1)⌋₊ - ⌊β⁻¹ * (Beatty.natSeq α n : ℝ)⌋₊ =
        ⌊(2 - α) * (n : ℝ)⌋₊ ∧
      ⌊α⁻¹ * (Beatty.natSeq β n : ℝ)⌋₊ - ⌊α⁻¹ * ((Beatty.natSeq α n : ℝ) + 1)⌋₊ =
        ⌊((2 - α) / (α - 1)) * (n : ℝ)⌋₊ := by
  have ⟨hαβ, hβ2⟩ := alpha_lt_beta_of_two hα1 hα2 hconj
  have hrs := holderConjugate_of_inv_add_inv hα1 hconj
  have hβ1 : 1 < β := one_lt_two.trans hβ2
  have hβi : Irrational β := Beatty.irrational_of_holderConjugate hrs hi
  have hcomp := complementary_natSeq hα1 hi hconj
  constructor
  · have hle : Beatty.natSeq α n ≤ Beatty.natSeq β (n - 1) + 1 :=
      natSeq_alpha_le_natSeq_beta_pred_add_one hα1 hα2 hi hconj hn
    have ha_pos : 0 < Beatty.natSeq α n := Beatty.natSeq_pos hα1.le hn
    have hcard := Beatty.card_natSeq_Ico_eq hβ1 hβi ha_pos hle
    rw [card_natSeq_filter_eq_ncard_Ico hβ1] at hcard
    have hset : (Beatty.natSeq β '' Set.Ici 1) ∩
        Set.Ico (Beatty.natSeq α n) (Beatty.natSeq β (n - 1) + 1) =
        (Beatty.natSeq β '' Set.Ici 1) ∩
          Set.Ioc (Beatty.natSeq α n) (Beatty.natSeq β (n - 1)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioc]
      constructor
      · rintro ⟨hxB, hax, hxb⟩
        have hne : Beatty.natSeq α n ≠ x := fun h ↦
          Set.disjoint_left.1 hcomp.1 ⟨n, hn, rfl⟩ (h ▸ hxB)
        exact ⟨hxB, by omega, by omega⟩
      · rintro ⟨hxB, hax, hxb⟩
        exact ⟨hxB, hax.le, Nat.lt_succ_of_le hxb⟩
    rw [hset, ← countHalfOpen_def, (mesprop6 hα1 hα2 hi hconj n hn).1] at hcard
    have h1 : Beatty.natSeq (1 / β) (Beatty.natSeq β (n - 1) + 1) =
        ⌊β⁻¹ * ((Beatty.natSeq β (n - 1) : ℝ) + 1)⌋₊ := by
      rw [Beatty.natSeq_def]
      congr 1
      push_cast
      rw [one_div, mul_comm]
    have h2 : Beatty.natSeq (1 / β) (Beatty.natSeq α n) =
        ⌊β⁻¹ * (Beatty.natSeq α n : ℝ)⌋₊ := by
      rw [Beatty.natSeq_def]
      congr 1
      rw [one_div, mul_comm]
    have h3 : Beatty.natSeq (2 - α) n = ⌊(2 - α) * (n : ℝ)⌋₊ := by
      rw [Beatty.natSeq_def, mul_comm]
    rw [← h1, ← h2, ← h3]
    exact hcard.symm
  · have hlt : Beatty.natSeq α n < Beatty.natSeq β n := natSeq_lt_of_conj hα1 hαβ hi hconj hn
    have ha1_pos : 0 < Beatty.natSeq α n + 1 := by omega
    have hcard := Beatty.card_natSeq_Ico_eq hα1 hi ha1_pos hlt
    rw [card_natSeq_filter_eq_ncard_Ico hα1] at hcard
    have hset : (Beatty.natSeq α '' Set.Ici 1) ∩
        Set.Ico (Beatty.natSeq α n + 1) (Beatty.natSeq β n) =
        (Beatty.natSeq α '' Set.Ici 1) ∩
          Set.Ioo (Beatty.natSeq α n) (Beatty.natSeq β n) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioo]
      exact ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨hx, by omega, h2⟩, fun ⟨hx, h1, h2⟩ ↦ ⟨hx, by omega, h2⟩⟩
    rw [hset, ← countBetween_def, slopeofC hα1 hα2 hi hconj n hn] at hcard
    have h1 : Beatty.natSeq (1 / α) (Beatty.natSeq β n) =
        ⌊α⁻¹ * (Beatty.natSeq β n : ℝ)⌋₊ := by
      rw [Beatty.natSeq_def]
      congr 1
      rw [one_div, mul_comm]
    have h2 : Beatty.natSeq (1 / α) (Beatty.natSeq α n + 1) =
        ⌊α⁻¹ * ((Beatty.natSeq α n : ℝ) + 1)⌋₊ := by
      rw [Beatty.natSeq_def]
      congr 1
      push_cast
      rw [one_div, mul_comm]
    have h3 : Beatty.natSeq ((2 - α) / (α - 1)) n = ⌊((2 - α) / (α - 1)) * (n : ℝ)⌋₊ := by
      rw [Beatty.natSeq_def, mul_comm]
    rw [← h1, ← h2, ← h3]
    exact hcard.symm

/-- Integer floor-difference identities for complementary Beatty sequences with irrational slope
$\alpha \in (1, 2)$ and $n \ge 1$. -/
theorem mesprop6a {α β : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hi : Irrational α)
    (hconj : 1 / α + 1 / β = 1) {n : ℕ} (hn : 1 ≤ n) :
    ⌊β⁻¹ * ((Beatty.natSeq β (n - 1) : ℝ) + 1)⌋ - ⌊β⁻¹ * (Beatty.natSeq α n : ℝ)⌋ =
        ⌊(2 - α) * (n : ℝ)⌋ ∧
      ⌊α⁻¹ * (Beatty.natSeq β n : ℝ)⌋ - ⌊α⁻¹ * ((Beatty.natSeq α n : ℝ) + 1)⌋ =
        ⌊((2 - α) / (α - 1)) * (n : ℝ)⌋ := by
  have ⟨_, hβ2⟩ := alpha_lt_beta_of_two hα1 hα2 hconj
  have hβ0 : 0 < β := by linarith
  have hα0 : 0 < α := zero_lt_one.trans hα1
  obtain ⟨hnat1, hnat2⟩ := mesprop6a_nat hα1 hα2 hi hconj hn
  have hle1 : ⌊β⁻¹ * (Beatty.natSeq α n : ℝ)⌋₊ ≤
      ⌊β⁻¹ * ((Beatty.natSeq β (n - 1) : ℝ) + 1)⌋₊ := by
    refine Nat.floor_mono ?_
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hβ0.le)
    have := natSeq_alpha_le_natSeq_beta_pred_add_one hα1 hα2 hi hconj hn
    exact_mod_cast this
  have hle2 : ⌊α⁻¹ * ((Beatty.natSeq α n : ℝ) + 1)⌋₊ ≤
      ⌊α⁻¹ * (Beatty.natSeq β n : ℝ)⌋₊ := by
    refine Nat.floor_mono ?_
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hα0.le)
    have hlt := natSeq_lt_of_conj hα1 (alpha_lt_beta_of_two hα1 hα2 hconj).1 hi hconj hn
    exact_mod_cast hlt
  have hsub1 : (2 : ℝ) - α ≥ 0 := sub_nonneg.2 hα2.le
  have hsub2 : (2 - α) / (α - 1) ≥ 0 := div_nonneg hsub1 (sub_nonneg.2 hα1.le)
  constructor
  · have hcast := congrArg (Nat.cast (R := ℤ)) hnat1
    rw [Int.ofNat_sub hle1,
      Int.natCast_floor_eq_floor (mul_nonneg (inv_nonneg.2 hβ0.le) (by positivity)),
      Int.natCast_floor_eq_floor (mul_nonneg (inv_nonneg.2 hβ0.le) (by positivity)),
      Int.natCast_floor_eq_floor (mul_nonneg hsub1 n.cast_nonneg)] at hcast
    exact hcast
  · have hcast := congrArg (Nat.cast (R := ℤ)) hnat2
    rw [Int.ofNat_sub hle2,
      Int.natCast_floor_eq_floor (mul_nonneg (inv_nonneg.2 hα0.le) (by positivity)),
      Int.natCast_floor_eq_floor (mul_nonneg (inv_nonneg.2 hα0.le) (by positivity)),
      Int.natCast_floor_eq_floor (mul_nonneg hsub2 n.cast_nonneg)] at hcast
    exact hcast

private lemma floor_inv_mul_floor_pred_add_one {r : ℝ} (hr : 1 < r) (m : ℤ) :
    ⌊r⁻¹ * ((⌊(m : ℝ) * r⌋ : ℝ) + 1)⌋ = m := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have h1 : (m : ℝ) * r < (⌊(m : ℝ) * r⌋ : ℝ) + 1 := Int.lt_floor_add_one ((m : ℝ) * r)
  have h2 : (⌊(m : ℝ) * r⌋ : ℝ) + 1 < ((m : ℝ) + 1) * r := by
    have hle : (⌊(m : ℝ) * r⌋ : ℝ) ≤ (m : ℝ) * r := Int.floor_le ((m : ℝ) * r)
    linarith
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · calc (m : ℝ) = r⁻¹ * ((m : ℝ) * r) := by field_simp [hr0.ne']
      _ ≤ r⁻¹ * ((⌊(m : ℝ) * r⌋ : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left h1.le (inv_nonneg.2 hr0.le)
  · calc r⁻¹ * ((⌊(m : ℝ) * r⌋ : ℝ) + 1) < r⁻¹ * (((m : ℝ) + 1) * r) :=
        mul_lt_mul_of_pos_left h2 (inv_pos.2 hr0)
      _ = (m : ℝ) + 1 := by field_simp [hr0.ne']

private lemma floor_conj_inv_mul_floor {p q : ℝ} (hp1 : 1 < p) (hq1 : 1 < q)
    (hpq : 1 / p + 1 / q = 1) (hpi : Irrational p) {n : ℤ} (hn : n ≠ 0) :
    ⌊q⁻¹ * (⌊(n : ℝ) * p⌋ : ℝ)⌋ = ⌊(n : ℝ) * p⌋ - n := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hp_lt1 : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hne : (n : ℝ) * p ≠ (⌊(n : ℝ) * p⌋ : ℝ) := (hpi.intCast_mul hn).ne_int _
  have hlo : (⌊(n : ℝ) * p⌋ : ℝ) < (n : ℝ) * p :=
    lt_of_le_of_ne (Int.floor_le ((n : ℝ) * p)) hne.symm
  have hhi : (n : ℝ) * p < (⌊(n : ℝ) * p⌋ : ℝ) + 1 := Int.lt_floor_add_one ((n : ℝ) * p)
  have hmul1 : p⁻¹ * (⌊(n : ℝ) * p⌋ : ℝ) < (n : ℝ) := by
    calc p⁻¹ * (⌊(n : ℝ) * p⌋ : ℝ) < p⁻¹ * ((n : ℝ) * p) :=
        mul_lt_mul_of_pos_left hlo (inv_pos.2 hp0)
      _ = (n : ℝ) := by field_simp [hp0.ne']
  have hmul2 : (n : ℝ) - 1 < p⁻¹ * (⌊(n : ℝ) * p⌋ : ℝ) := by
    calc (n : ℝ) - 1 < (n : ℝ) - p⁻¹ := by linarith
      _ = p⁻¹ * ((n : ℝ) * p - 1) := by field_simp [hp0.ne']
      _ < p⁻¹ * (⌊(n : ℝ) * p⌋ : ℝ) :=
        mul_lt_mul_of_pos_left (by linarith) (inv_pos.2 hp0)
  have hq_eq : q⁻¹ = 1 - p⁻¹ := by
    rw [← one_div, ← one_div]
    linarith
  have hrew : q⁻¹ * (⌊(n : ℝ) * p⌋ : ℝ) =
      (⌊(n : ℝ) * p⌋ : ℝ) - p⁻¹ * (⌊(n : ℝ) * p⌋ : ℝ) := by
    rw [hq_eq]
    ring
  rw [hrew, Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- Complete integer-domain statement of Theorem 4.7:
1. Identity `\eqref{mes12a}` holds for all nonzero integers $n \in \mathbb{Z} \setminus \{0\}$
   (both positive and negative, failing only at $n = 0$).
2. Identity `\eqref{mes12b}` holds for all integers $n \in \mathbb{Z}$ (including $n = 0$ and
   negative $n$). -/
theorem mesprop6a_int {α β : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hi : Irrational α)
    (hconj : 1 / α + 1 / β = 1) :
    (∀ n : ℤ, n ≠ 0 →
      ⌊β⁻¹ * ((⌊((n - 1 : ℤ) : ℝ) * β⌋ : ℝ) + 1)⌋ - ⌊β⁻¹ * (⌊(n : ℝ) * α⌋ : ℝ)⌋ =
        ⌊(2 - α) * (n : ℝ)⌋) ∧
    (∀ n : ℤ,
      ⌊α⁻¹ * (⌊(n : ℝ) * β⌋ : ℝ)⌋ - ⌊α⁻¹ * ((⌊(n : ℝ) * α⌋ : ℝ) + 1)⌋ =
        ⌊((2 - α) / (α - 1)) * (n : ℝ)⌋) := by
  have ⟨hαβ, hβ2⟩ := alpha_lt_beta_of_two hα1 hα2 hconj
  have hβ1 : 1 < β := one_lt_two.trans hβ2
  have hrs := holderConjugate_of_inv_add_inv hα1 hconj
  have hβi : Irrational β := Beatty.irrational_of_holderConjugate hrs hi
  have hconj' : 1 / β + 1 / α = 1 := by linarith
  have hsub := beta_div_alpha_sub_one_eq hα1 hαβ hconj
  have hβ_sub : β - 2 = (2 - α) / (α - 1) := hsub.2.symm.trans hsub.1
  constructor
  · intro n hn
    have h1 := floor_inv_mul_floor_pred_add_one hβ1 (n - 1)
    have h2 := floor_conj_inv_mul_floor hα1 hβ1 hconj hi hn
    have hneg : ⌊-((n : ℝ) * α)⌋ = -⌊(n : ℝ) * α⌋ - 1 := by
      have hne : (n : ℝ) * α ≠ (⌊(n : ℝ) * α⌋ : ℝ) := (hi.intCast_mul hn).ne_int _
      have hlt1 : (⌊(n : ℝ) * α⌋ : ℝ) < (n : ℝ) * α :=
        lt_of_le_of_ne (Int.floor_le _) hne.symm
      have hlt2 : (n : ℝ) * α < (⌊(n : ℝ) * α⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hrhs : (2 - α) * (n : ℝ) = ((2 * n : ℤ) : ℝ) + -((n : ℝ) * α) := by
      push_cast
      ring
    rw [h1, h2, hrhs, Int.floor_intCast_add, hneg]
    ring
  · intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have hα0 : 0 < α := zero_lt_one.trans hα1
      have hfl0 : ⌊α⁻¹ * (1 : ℝ)⌋ = 0 := by
        rw [mul_one, Int.floor_eq_iff]
        push_cast
        exact ⟨inv_nonneg.2 hα0.le, by linarith [inv_lt_one_of_one_lt₀ hα1]⟩
      simp only [Int.cast_zero, zero_mul, Int.floor_zero, mul_zero, zero_add, hfl0, sub_self]
    · have h1 := floor_conj_inv_mul_floor hβ1 hα1 hconj' hβi hn
      have h2 := floor_inv_mul_floor_pred_add_one hα1 n
      have hrhs : ((2 - α) / (α - 1)) * (n : ℝ) =
          (n : ℝ) * β + ((-2 * n : ℤ) : ℝ) := by
        rw [← hβ_sub]
        push_cast
        ring
      rw [h1, h2, hrhs, Int.floor_add_intCast]
      ring

/-- Refutation of Eq. `(4.10)` (`\eqref{mes12a}` in Theorem 4.7 `\label{mesprop6a}`) at $n = 0$:
for every complementary pair with $1 < \alpha < 2$ and $1/\alpha + 1/\beta = 1$, evaluating
`\eqref{mes12a}` at $n = 0$ gives LHS $= -1 \ne 0 =$ RHS (witnessed explicitly for
$\alpha = \varphi$, $\beta = \varphi^2$). -/
theorem mesprop6a_counterexample_zero :
    (∀ {α β : ℝ}, 1 < α → α < 2 → 1 / α + 1 / β = 1 →
      ⌊β⁻¹ * ((⌊((-1 : ℤ) : ℝ) * β⌋ : ℝ) + 1)⌋ - ⌊β⁻¹ * (⌊(0 : ℝ) * α⌋ : ℝ)⌋ = -1 ∧
      ⌊(2 - α) * (0 : ℝ)⌋ = 0) ∧
    (⌊(Real.goldenRatio ^ 2)⁻¹ * ((⌊((-1 : ℤ) : ℝ) * Real.goldenRatio ^ 2⌋ : ℝ) + 1)⌋ -
      ⌊(Real.goldenRatio ^ 2)⁻¹ * (⌊(0 : ℝ) * Real.goldenRatio⌋ : ℝ)⌋ ≠
      ⌊(2 - Real.goldenRatio) * (0 : ℝ)⌋) := by
  have hgen : ∀ {α β : ℝ}, 1 < α → α < 2 → 1 / α + 1 / β = 1 →
      ⌊β⁻¹ * ((⌊((-1 : ℤ) : ℝ) * β⌋ : ℝ) + 1)⌋ - ⌊β⁻¹ * (⌊(0 : ℝ) * α⌋ : ℝ)⌋ = -1 ∧
      ⌊(2 - α) * (0 : ℝ)⌋ = 0 := by
    intro α β hα1 hα2 hconj
    have ⟨_, hβ2⟩ := alpha_lt_beta_of_two hα1 hα2 hconj
    have h1 := floor_inv_mul_floor_pred_add_one (one_lt_two.trans hβ2) (-1)
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, Int.floor_zero, mul_zero,
      sub_zero] at h1 ⊢
    exact ⟨h1, by norm_num⟩
  refine ⟨fun hα1 hα2 hconj ↦ hgen hα1 hα2 hconj, ?_⟩
  have hconj : 1 / Real.goldenRatio + 1 / Real.goldenRatio ^ 2 = 1 := by
    have hrs := Beatty.holderConjugate_fraenkel 1
    rw [Beatty.fraenkelAlpha_one, Beatty.fraenkelBeta_one] at hrs
    have hinv := hrs.inv_add_inv_eq_one
    rw [one_div, one_div]
    exact hinv
  obtain ⟨hL, hR⟩ := hgen Real.one_lt_goldenRatio Real.goldenRatio_lt_two hconj
  omega

end FloorDifferenceFormulas

end Papers.arxiv_2305_15361
