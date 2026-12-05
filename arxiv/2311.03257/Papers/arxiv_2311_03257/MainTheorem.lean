module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "GM-rule
   and its applications to impartial games", arXiv:2311.03257, https://arxiv.org/abs/2311.03257.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.OfFn
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2311_03257.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Left Shift Lemma and Main Periodicity Theorem for GM-Sequences

This module formalizes under standard Lean axioms the Left Shift Lemma, the infinite `{s, r}`
pivot table and column words `W_i`, the periodicity and equivalence structure of GM-sequences in
the absorbing regime `vecRange x ≤ ℓ`, the return-time divisibility law for pivots, and concrete
examples and counterexamples.

## Main declarations

- `Papers.«arxiv-2311.03257».gmPivot_gmSeq_ell`, `Papers.«arxiv-2311.03257».gmPivot_gmSeq_add_ell`,
  `Papers.«arxiv-2311.03257».gmPivot_gmSeq_add_period`: Left Shift Lemma and pivot periodicity.
- `Papers.«arxiv-2311.03257».GMLetter`, `Papers.«arxiv-2311.03257».gmWord`,
  `Papers.«arxiv-2311.03257».IsWordPeriodicWith`, `Papers.«arxiv-2311.03257».minWordPeriod`,
  `Papers.«arxiv-2311.03257».wordWindow`, `Papers.«arxiv-2311.03257».AreWordsEquivalentAt`:
  infinite column words, minimal period, and period-window equivalence.
- `Papers.«arxiv-2311.03257».isWordPeriodicWith_gmWord`,
  `Papers.«arxiv-2311.03257».areWordsEquivalentAt_gmWord`,
  `Papers.«arxiv-2311.03257».minWordPeriod_gmWord_dvd`,
  `Papers.«arxiv-2311.03257».count_s_wordWindow_gmWord`,
  `Papers.«arxiv-2311.03257».gmSeq_sub_gmSeq_add_period`,
  `Papers.«arxiv-2311.03257».gmSeq_eq_mod_period_sub`: word periodicity, equivalence, symbol
  counts, coordinatewise shift `(n - 1) * ℓ`, and quotient-remainder reduction.
- `Papers.«arxiv-2311.03257».exists_c_eq_add_mul_ell_add_one_of_first_return`,
  `Papers.«arxiv-2311.03257».ell_dvd_internalRRun_gmWord`,
  `Papers.«arxiv-2311.03257».s_run_length_le_ell_of_two_le`: pivot return-step formula, internal
  `.r`-run divisibility by `ℓ`, and sharp `.s`-run upper bound `ℓ` for `2 ≤ n`.
- `Papers.«arxiv-2311.03257».theorem1_part4_n_eq_one_counterexample`,
  `Papers.«arxiv-2311.03257».theorem1_part3_initial_r_run_counterexample`,
  `Papers.«arxiv-2311.03257».theorem1_part2_minWordPeriod_lt_period_counterexample`,
  `Papers.«arxiv-2311.03257».lemma3_row_off_by_one_counterexample`,
  `Papers.«arxiv-2311.03257».benchmarkVec_period_and_word`,
  `Papers.«arxiv-2311.03257».subtable2Vec_period_and_word`,
  `Papers.«arxiv-2311.03257».subtable3Vec_period_and_word`,
  `Papers.«arxiv-2311.03257».subtable4Vec_period_and_word`: verified counterexamples and complete
  Table 1 and Section 2.5 trajectories and period words `W(P)`.

## Source correspondence

- `main.tex`, Section 2.2 Theorem 1 (`\label{t-main}`,
  lines 373–443), Section 2.3 Lemma 2 (`\label{l-main}`, lines 444–689) and Table 1
  (`\label{tab:4subt}`, lines 484–599), Section 2.4 (`\label{ss-main-proof}`, lines 690–764) and
  Lemma 3 (`\label{l3}`, lines 728–764), and Section 2.5 (lines 765–841).

## Formalization notes

- In Theorem 1(2) (`\label{t-main}`), `n * ℓ` is always a common period of the column words `W_i`,
  while their common minimal period divides `n * ℓ` and can be strictly smaller (e.g. `5 < 10` on
  `![14, 14, 15, 15, 16]` for `n = 5, ℓ = 2`).
- In Theorem 1(3), divisibility of maximal `.r`-run lengths by `ℓ` holds for every `.r`-run
  bounded on both sides by `.s` (and cyclically across any period window starting at `.s`), whereas
  an initial prefix `.r`-run at row `0` can have length not divisible by `ℓ` (e.g. length `2` for
  `ℓ = 3` at column `2 : Fin 4` of `![15, 15, 17, 18]`).
- In Theorem 1(4), the bound `≤ ℓ` on consecutive `.s` symbols requires `2 ≤ n`; for `n = 1` the
  unique entry is pivotal at every step, producing an infinite word of all `.s` symbols.
- In Table 1 (`\label{tab:4subt}`), subtable 2 (`\label{tab:sub2}`, `main.tex` line 532) prints
  row `7` (`x^7`) as `(10, 10, 12, 13)` rather than `(10, 10, 12, 12)`
  (`subtable2Vec_period_and_word`), and subtable 3 (`\label{tab:sub3}`, `main.tex` line 563) prints
  row `10` (`x^{10}`) as `(9, 9, 10, 10)` rather than `(8, 9, 10, 10)`
  (`subtable3Vec_period_and_word`).
- In Lemma 3 (`\label{l3}`), when `i` is pivotal in row `j` and non-pivotal in row `j + 1`, its
  first return as pivot occurs in row `j + c * ℓ + 1` with `c ≥ 1` (as shown by the proof in lines
  759–762 and the paper's own `n = 5, ℓ = 7` example returning at row `8 = 0 + 1 * 7 + 1`), rather
  than row `j + c * ℓ`.
- In Section 2.5 (`sec25Vec = ![16, 17, 20, 20, 21]`), for `ℓ = 2` line 783 writes `x^{17}` in
  place of `x^{5 + 10} = x^{15} = ![6, 6, 7, 7, 8]`; for `ℓ = 3` line 793 lists `range(x^1)` as `4`
  rather than `6`; and for `ℓ = 4` lines 802–804 state `range(x^1) = 5 > 4`, whereas
  `x^1 = ![16, 16, 19, 19, 20]` already has `vecRange = 4 ≤ 4`.
-/

@[expose] public section

namespace Papers.arxiv_2311_03257

/-! ### Left Shift Lemma and iterated pivot periodicity -/

private theorem le_mul_of_dvd_of_gt {ℓ b y : ℤ} (hℓ : 0 < ℓ) (hdvd : ℓ ∣ y)
    (hgt : (b - 1) * ℓ < y) : b * ℓ ≤ y := by
  rcases hdvd with ⟨k, rfl⟩
  have hbk : b - 1 < k := lt_of_mul_lt_mul_left (by linarith : ℓ * (b - 1) < ℓ * k) hℓ.le
  have hle : b ≤ k := by omega
  linarith [mul_le_mul_of_nonneg_left hle hℓ.le]

private theorem not_dvd_of_between_mul {ℓ b y : ℤ} (h1 : b * ℓ < y) (h2 : y < (b + 1) * ℓ) :
    ¬ (ℓ ∣ y) := by
  have hpos : 0 < ℓ := by linarith
  rintro ⟨k, rfl⟩
  have hbk : b < k := lt_of_mul_lt_mul_left (by linarith : ℓ * b < ℓ * k) hpos.le
  have hkb : k < b + 1 := lt_of_mul_lt_mul_left (by linarith : ℓ * k < ℓ * (b + 1)) hpos.le
  omega

private theorem gmPivot_eq_of_watch_target {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    {p : Fin n} {b : ℤ} (hℓ : 2 ≤ ℓ) (hmult : HasMultipleOf ℓ x)
    (hp1 : b * (ℓ : ℤ) < x p) (hp2 : x p ≤ (b + 1) * (ℓ : ℤ)) (hne0 : gmPivot ℓ x ≠ p)
    (hall : ∀ t : ℕ, 1 ≤ t → t ≤ ℓ → ∀ q : Fin n, (b - 1) * (ℓ : ℤ) < gmSeq ℓ x t q)
    (hright : ∀ t : ℕ, 1 ≤ t → t ≤ ℓ → ∀ q : Fin n, p < q → b * (ℓ : ℤ) < gmSeq ℓ x t q) :
    gmPivot ℓ (gmSeq ℓ x ℓ) = p := by
  have hℓ_pos : (0 : ℤ) < (ℓ : ℤ) := by omega
  have hpiv_at : ∀ t : ℕ, 1 ≤ t → t ≤ ℓ → gmSeq ℓ x t p = b * (ℓ : ℤ) →
      gmPivot ℓ (gmSeq ℓ x t) = p := by
    intro t ht1 htℓ hval
    apply gmPivot_eq_of_isPivot
    · exact ⟨b, by rw [hval]; ring⟩
    · intro q hq_dvd
      rw [hval]
      exact le_mul_of_dvd_of_gt hℓ_pos hq_dvd (hall t ht1 htℓ q)
    · intro q _ hq_eq
      by_contra hnotle
      have hpq : p < q := lt_of_not_ge hnotle
      linarith [hright t ht1 htℓ q hpq, hq_eq, hval]
  have htrack : ∀ m : ℕ, m + 1 ≤ ℓ →
      gmSeq ℓ x (m + 1) p = max (x p - ((m + 1 : ℕ) : ℤ)) (b * (ℓ : ℤ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [gmSeq_one, gmMove_of_ne ℓ x hne0.symm]
      exact (max_eq_left (by omega)).symm
    | succ m ih =>
      intro hm2
      have hm1 : m + 1 ≤ ℓ := by omega
      have hih := ih hm1
      rcases le_or_gt (x p - ((m + 1 : ℕ) : ℤ)) (b * (ℓ : ℤ)) with hle | hgt
      · have hval : gmSeq ℓ x (m + 1) p = b * (ℓ : ℤ) := by rw [hih, max_eq_right hle]
        have hpiv : gmPivot ℓ (gmSeq ℓ x (m + 1)) = p := hpiv_at (m + 1) (by omega) hm1 hval
        rw [gmSeq_succ, ← hpiv, gmMove_gmPivot, hpiv, hval]
        exact (max_eq_right (by push_cast at hle ⊢; omega)).symm
      · have hval : gmSeq ℓ x (m + 1) p = x p - ((m + 1 : ℕ) : ℤ) := by
          rw [hih, max_eq_left hgt.le]
        have hlt_upper : gmSeq ℓ x (m + 1) p < (b + 1) * (ℓ : ℤ) := by
          rw [hval]; push_cast; linarith
        have hndvd : ¬ ((ℓ : ℤ) ∣ gmSeq ℓ x (m + 1) p) :=
          not_dvd_of_between_mul (hval.symm ▸ hgt) hlt_upper
        have hne_piv : p ≠ gmPivot ℓ (gmSeq ℓ x (m + 1)) := fun heq ↦
          hndvd (heq ▸ gmPivot_dvd (hasMultipleOf_gmSeq hmult (m + 1)))
        rw [gmSeq_succ, gmMove_of_ne ℓ _ hne_piv, hval,
          (by push_cast; ring : x p - ((m + 1 : ℕ) : ℤ) - 1 = x p - ((m + 1 + 1 : ℕ) : ℤ))]
        exact (max_eq_left (by push_cast at hgt ⊢; omega)).symm
  have hℓ_eq : (ℓ - 1) + 1 = ℓ := by omega
  have hval_ell : gmSeq ℓ x ℓ p = b * (ℓ : ℤ) := by
    have h := htrack (ℓ - 1) (by omega); rw [hℓ_eq] at h; rw [h]; exact max_eq_right (by linarith)
  exact hpiv_at ℓ (by omega) le_rfl hval_ell

/-- After `ℓ` GM-moves from a monotone vector `x : Fin n → ℤ` having a multiple of `ℓ` and
satisfying `vecRange x ≤ ℓ` (with `2 ≤ ℓ`), the GM-pivot shifts cyclically left by `1`. -/
theorem gmPivot_gmSeq_ell {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ) :
    gmPivot ℓ (gmSeq ℓ x ℓ) = cyclicPred (gmPivot ℓ x) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos n)) with hn1 | hn
  · ext; omega
  · let i : Fin n := gmPivot ℓ x
    rcases gmPivot_dvd hmult with ⟨a, ha_mul⟩
    have ha : x i = a * (ℓ : ℤ) := by change x (gmPivot ℓ x) = a * (ℓ : ℤ); linarith
    have hfact_i : ∀ t : ℕ, 1 ≤ t → t ≤ ℓ → (a - 1) * (ℓ : ℤ) < gmSeq ℓ x t i := by
      intro t ht1 htℓ
      rw [(by omega : t = 1 + (t - 1)), gmSeq_add]
      have h1 : gmSeq ℓ x 1 i = a * (ℓ : ℤ) := by
        rw [gmSeq_one]; change gmMove ℓ x (gmPivot ℓ x) = a * (ℓ : ℤ); rw [gmMove_gmPivot, ← ha]
      have hsub := sub_le_gmSeq ℓ (gmSeq ℓ x 1) (t - 1) i
      have hcast : ((t - 1 : ℕ) : ℤ) ≤ (ℓ : ℤ) - 1 := by omega
      linarith [(by ring : (a - 1) * (ℓ : ℤ) = a * (ℓ : ℤ) - (ℓ : ℤ))]
    have hfact_gt : ∀ t : ℕ, t ≤ ℓ → ∀ q : Fin n, i < q →
        (a - 1) * (ℓ : ℤ) < gmSeq ℓ x t q := by
      intro t htℓ q hiq
      have ht_cast : (t : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast htℓ
      linarith [(le_gmPivot_add_of_lt hmono hmult hrange hiq).1, sub_le_gmSeq ℓ x t q, ha,
        (by ring : (a - 1) * (ℓ : ℤ) = a * (ℓ : ℤ) - (ℓ : ℤ))]
    have hfact_le : ∀ t : ℕ, t ≤ ℓ → ∀ q : Fin n, q ≤ i →
        (a - 2) * (ℓ : ℤ) < gmSeq ℓ x t q := by
      intro t htℓ q hqi
      have ht_cast : (t : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast htℓ
      linarith [(gmPivot_sub_lt_of_le hℓ hmono hmult hrange hqi).1, sub_le_gmSeq ℓ x t q, ha,
        (by ring : (a - 2) * (ℓ : ℤ) = a * (ℓ : ℤ) - 2 * (ℓ : ℤ))]
    by_cases hi : i = firstIdx n
    · have hi' : gmPivot ℓ x = firstIdx n := hi
      rw [hi', cyclicPred_firstIdx]
      have hbounds := le_gmPivot_add_of_lt hmono hmult hrange (hi ▸ firstIdx_lt_lastIdx hn)
      have hp1 : a * (ℓ : ℤ) < x (lastIdx n) := by linarith [hbounds.1, ha]
      have hp2 : x (lastIdx n) ≤ (a + 1) * (ℓ : ℤ) := by
        linarith [hbounds.2, ha, (by ring : (a + 1) * (ℓ : ℤ) = a * (ℓ : ℤ) + (ℓ : ℤ))]
      apply gmPivot_eq_of_watch_target hℓ hmult hp1 hp2 (hi' ▸ firstIdx_ne_lastIdx hn)
      · intro t ht1 htℓ q
        rcases eq_or_lt_of_le (firstIdx_le q) with hq0 | hqpos
        · rw [← hq0, ← hi]; exact hfact_i t ht1 htℓ
        · exact hfact_gt t htℓ q (hi ▸ hqpos)
      · intro _ _ _ q hqlast; exact (not_le_of_gt hqlast (le_lastIdx q)).elim
    · let p : Fin n := cyclicPred i
      have hpi : p < i := cyclicPred_lt_of_ne_firstIdx hi
      have hbounds := gmPivot_sub_lt_of_le hℓ hmono hmult hrange hpi.le
      have hp1 : (a - 1) * (ℓ : ℤ) < x p := by
        linarith [hbounds.1, ha, (by ring : (a - 1) * (ℓ : ℤ) = a * (ℓ : ℤ) - (ℓ : ℤ))]
      have hp2 : x p ≤ (a - 1 + 1) * (ℓ : ℤ) := by
        linarith [hbounds.2, ha, (by ring : (a - 1 + 1) * (ℓ : ℤ) = a * (ℓ : ℤ))]
      apply gmPivot_eq_of_watch_target hℓ hmult hp1 hp2 hpi.ne'
      · intro t _ htℓ q
        rw [(by ring : (a - 1 - 1) * (ℓ : ℤ) = (a - 2) * (ℓ : ℤ))]
        rcases le_or_gt q i with hqi | hiq
        · exact hfact_le t htℓ q hqi
        · have hℓ_pos : (0 : ℤ) < (ℓ : ℤ) := by omega
          linarith [hfact_gt t htℓ q hiq,
            (by ring : (a - 1) * (ℓ : ℤ) - (a - 2) * (ℓ : ℤ) = (ℓ : ℤ))]
      · intro t ht1 htℓ q hpq
        have hp_val : p.1 = i.1 - 1 := val_cyclicPred_of_ne_firstIdx hi
        have hiq_le : i ≤ q := by change i.1 ≤ q.1; have : p.1 < q.1 := hpq; omega
        rcases eq_or_lt_of_le hiq_le with rfl | hiq
        · exact hfact_i t ht1 htℓ
        · exact hfact_gt t htℓ q hiq

/-- Left Shift Lemma: along any GM-sequence starting at a monotone `x : Fin n → ℤ` with
`2 ≤ ℓ`, `HasMultipleOf ℓ x`, and `vecRange x ≤ ℓ`, advancing by `ℓ` moves applies `cyclicPred`
to the GM-pivot at every step `j`. -/
theorem gmPivot_gmSeq_add_ell {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (j : ℕ) :
    gmPivot ℓ (gmSeq ℓ x (j + ℓ)) = cyclicPred (gmPivot ℓ (gmSeq ℓ x j)) := by
  rw [gmSeq_add]
  exact gmPivot_gmSeq_ell hℓ (monotone_gmSeq ℓ hmono j) (hasMultipleOf_gmSeq hmult j)
    (vecRange_gmSeq_le_of_le hℓ hmult hrange j)

/-- Modulo `n`, the GM-pivot at step `j` minus the GM-pivot at step `j + ℓ` equals `1` in
`ZMod n` whenever `2 ≤ ℓ`, `Monotone x`, `HasMultipleOf ℓ x`, and `vecRange x ≤ ℓ`. -/
theorem zmod_gmPivot_sub_gmPivot_add_ell {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (j : ℕ) :
    ((gmPivot ℓ (gmSeq ℓ x j)).1 : ZMod n) -
      ((gmPivot ℓ (gmSeq ℓ x (j + ℓ))).1 : ZMod n) = 1 := by
  rw [gmPivot_gmSeq_add_ell hℓ hmono hmult hrange j, sub_coe_val_cyclicPred]

/-- Advancing by `k * ℓ` moves along `gmSeq ℓ x` (when `2 ≤ ℓ`, `Monotone x`, `HasMultipleOf ℓ x`,
and `vecRange x ≤ ℓ`) iterates `cyclicPred` `k` times on the GM-pivot. -/
theorem gmPivot_gmSeq_add_mul_ell {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (j k : ℕ) :
    gmPivot ℓ (gmSeq ℓ x (j + k * ℓ)) = (cyclicPred (n := n))^[k] (gmPivot ℓ (gmSeq ℓ x j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : j + (k + 1) * ℓ = (j + k * ℓ) + ℓ := by ring
    rw [hsplit, gmPivot_gmSeq_add_ell hℓ hmono hmult hrange (j + k * ℓ), ih,
      Function.iterate_succ_apply']

/-- Every `n * ℓ` moves, the GM-pivot returns to its value at step `j` whenever `2 ≤ ℓ`,
`Monotone x`, `HasMultipleOf ℓ x`, and `vecRange x ≤ ℓ`. -/
theorem gmPivot_gmSeq_add_period {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (j : ℕ) :
    gmPivot ℓ (gmSeq ℓ x (j + n * ℓ)) = gmPivot ℓ (gmSeq ℓ x j) := by
  rw [gmPivot_gmSeq_add_mul_ell hℓ hmono hmult hrange j n, cyclicPred_iterate_n]

/-! ### Infinite `{s, r}` table, column words `W_i`, and general word-periodicity API -/

/-- The two-letter alphabet `{s, r}` recording whether a coordinate is selected (`s`) or reduced
(`r`) at a given step of a GM-sequence. -/
inductive GMLetter : Type
  /-- The coordinate is the GM-pivot and remains unchanged in this move. -/
  | s
  /-- The coordinate is non-pivotal and is reduced by `1` in this move. -/
  | r
  deriving DecidableEq, Repr

/-- Finite enumeration of the two-letter alphabet `GMLetter`. -/
instance instFintypeGMLetter : Fintype GMLetter where
  elems := {.s, .r}
  complete c := by cases c <;> simp

/-- A letter in `GMLetter` equals `.r` if and only if it is distinct from `.s`. -/
theorem GMLetter.eq_r_iff_ne_s (c : GMLetter) : c = .r ↔ c ≠ .s := by cases c <;> decide

/-- A letter in `GMLetter` equals `.s` if and only if it is distinct from `.r`. -/
theorem GMLetter.eq_s_iff_ne_r (c : GMLetter) : c = .s ↔ c ≠ .r := by cases c <;> decide

/-- For any list over `GMLetter`, the counts of `.s` and `.r` sum to the list length. -/
theorem GMLetter.count_s_add_count_r (L : List GMLetter) :
    L.count .s + L.count .r = L.length := by
  induction L with
  | nil => simp
  | cons c tl ih =>
    cases c
    · rw [List.count_cons_self, List.count_cons_of_ne (by decide), List.length_cons]; omega
    · rw [List.count_cons_of_ne (by decide), List.count_cons_self, List.length_cons]; omega

/-- The infinite column word `W_i : ℕ → GMLetter` associated to coordinate `i : Fin n` of
`gmSeq ℓ x`: row `j` carries `.s` if `gmPivot ℓ (gmSeq ℓ x j) = i`, and `.r` otherwise. -/
def gmWord {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (i : Fin n) (j : ℕ) : GMLetter :=
  if gmPivot ℓ (gmSeq ℓ x j) = i then .s else .r

/-- Definitional unfolding of `gmWord`. -/
theorem gmWord_def {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (i : Fin n) (j : ℕ) :
    gmWord ℓ x i j = if gmPivot ℓ (gmSeq ℓ x j) = i then .s else .r := rfl

/-- `gmWord ℓ x i j` equals `.s` if and only if `i` is the GM-pivot at step `j`. -/
@[simp, grind =] theorem gmWord_eq_s_iff {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ)
    (i : Fin n) (j : ℕ) : gmWord ℓ x i j = .s ↔ gmPivot ℓ (gmSeq ℓ x j) = i := by
  rw [gmWord_def]; split_ifs with h <;> simp [h]

/-- `gmWord ℓ x i j` equals `.r` if and only if `i` is not the GM-pivot at step `j`. -/
@[simp, grind =] theorem gmWord_eq_r_iff {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ)
    (i : Fin n) (j : ℕ) : gmWord ℓ x i j = .r ↔ gmPivot ℓ (gmSeq ℓ x j) ≠ i := by
  rw [gmWord_def]; split_ifs with h <;> simp [h]

/-- Shifting a column word `gmWord ℓ x i` by `a` rows agrees with `gmWord` starting at
`gmSeq ℓ x a`. -/
theorem gmWord_add {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (i : Fin n) (a b : ℕ) :
    gmWord ℓ x i (a + b) = gmWord ℓ (gmSeq ℓ x a) i b := by
  rw [gmWord_def, gmWord_def, gmSeq_add]

/-- In every row `j`, `.s` appears in `gmWord ℓ x i j` for a unique column `i : Fin n`. -/
theorem existsUnique_gmWord_eq_s {n : ℕ} [NeZero n] (ℓ : ℕ) (x : Fin n → ℤ) (j : ℕ) :
    ∃! i : Fin n, gmWord ℓ x i j = .s :=
  ⟨gmPivot ℓ (gmSeq ℓ x j), by simp, fun i hi ↦ ((gmWord_eq_s_iff ℓ x i j).mp hi).symm⟩

/-- Predicate asserting that an infinite word `W : ℕ → α` is periodic with positive period `p`. -/
def IsWordPeriodicWith {α : Type*} (W : ℕ → α) (p : ℕ) : Prop := 0 < p ∧ ∀ j : ℕ, W (j + p) = W j

/-- Definitional unfolding of `IsWordPeriodicWith`. -/
theorem isWordPeriodicWith_def {α : Type*} (W : ℕ → α) (p : ℕ) :
    IsWordPeriodicWith W p = (0 < p ∧ ∀ j : ℕ, W (j + p) = W j) := rfl

/-- Characterization of `IsWordPeriodicWith W p`. -/
@[grind =] theorem isWordPeriodicWith_iff {α : Type*} (W : ℕ → α) (p : ℕ) :
    IsWordPeriodicWith W p ↔ 0 < p ∧ ∀ j : ℕ, W (j + p) = W j := Iff.rfl

/-- Iterating a period `p` of `W` preserves `W (j + m * p) = W j` for every `m : ℕ`. -/
theorem IsWordPeriodicWith.add_mul {α : Type*} {W : ℕ → α} {p : ℕ}
    (hp : IsWordPeriodicWith W p) (j m : ℕ) : W (j + m * p) = W j := by
  induction m with
  | zero => simp
  | succ m ih => rw [(by ring : j + (m + 1) * p = (j + m * p) + p), hp.2, ih]

/-- Periodicity with period `p` is preserved on replacing `p` by any positive multiple `k * p`. -/
theorem IsWordPeriodicWith.mul_left {α : Type*} {W : ℕ → α} {p : ℕ}
    (hp : IsWordPeriodicWith W p) {k : ℕ} (hk : 0 < k) : IsWordPeriodicWith W (k * p) :=
  ⟨Nat.mul_pos hk hp.1, fun j ↦ hp.add_mul j k⟩

/-- Predicate asserting that an infinite word `W : ℕ → α` has at least one positive period. -/
def IsWordPeriodic {α : Type*} (W : ℕ → α) : Prop := ∃ p : ℕ, IsWordPeriodicWith W p

/-- Definitional unfolding of `IsWordPeriodic`. -/
theorem isWordPeriodic_def {α : Type*} (W : ℕ → α) :
    IsWordPeriodic W = (∃ p : ℕ, IsWordPeriodicWith W p) := rfl

/-- Characterization of `IsWordPeriodic W`. -/
@[grind =] theorem isWordPeriodic_iff {α : Type*} (W : ℕ → α) :
    IsWordPeriodic W ↔ ∃ p : ℕ, IsWordPeriodicWith W p := Iff.rfl

/-- The minimal positive period of an infinite word `W : ℕ → α`, defined as the greatest lower
bound of `{p : ℕ | IsWordPeriodicWith W p}`. -/
noncomputable def minWordPeriod {α : Type*} (W : ℕ → α) : ℕ := sInf {p : ℕ | IsWordPeriodicWith W p}

/-- Definitional unfolding of `minWordPeriod`. -/
theorem minWordPeriod_def {α : Type*} (W : ℕ → α) :
    minWordPeriod W = sInf {p : ℕ | IsWordPeriodicWith W p} := rfl

/-- Every periodic word `W` is periodic with its minimal period `minWordPeriod W`. -/
theorem isWordPeriodicWith_minWordPeriod {α : Type*} {W : ℕ → α} (h : IsWordPeriodic W) :
    IsWordPeriodicWith W (minWordPeriod W) :=
  have hne : {p : ℕ | IsWordPeriodicWith W p}.Nonempty := h
  Nat.sInf_mem hne

/-- The minimal period `minWordPeriod W` is positive whenever `W` is periodic. -/
theorem minWordPeriod_pos {α : Type*} {W : ℕ → α} (h : IsWordPeriodic W) : 0 < minWordPeriod W :=
  (isWordPeriodicWith_minWordPeriod h).1

/-- Any positive period `p` of `W` is at least `minWordPeriod W`. -/
theorem minWordPeriod_le_of_isWordPeriodicWith {α : Type*} {W : ℕ → α} {p : ℕ}
    (hp : IsWordPeriodicWith W p) : minWordPeriod W ≤ p := Nat.sInf_le hp

/-- The minimal period `minWordPeriod W` divides every positive period `p` of `W`. -/
theorem minWordPeriod_dvd_of_isWordPeriodicWith {α : Type*} {W : ℕ → α} {p : ℕ}
    (hp : IsWordPeriodicWith W p) : minWordPeriod W ∣ p := by
  let q : ℕ := minWordPeriod W
  have hq : IsWordPeriodicWith W q := isWordPeriodicWith_minWordPeriod ⟨p, hp⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hmod
  let r : ℕ := p % q
  have hr_lt : r < q := Nat.mod_lt p hq.1
  have hr_per : IsWordPeriodicWith W r := by
    refine ⟨Nat.pos_of_ne_zero hmod, fun j ↦ ?_⟩
    have hp_decomp : p = r + (p / q) * q := by
      dsimp [r]; linarith [Nat.div_add_mod p q, Nat.mul_comm q (p / q)]
    calc W (j + r) = W ((j + r) + (p / q) * q) := (hq.add_mul (j + r) (p / q)).symm
      _ = W (j + (r + (p / q) * q)) := by rw [Nat.add_assoc]
      _ = W (j + p) := by rw [← hp_decomp]
      _ = W j := hp.2 j
  exact not_le_of_gt hr_lt (minWordPeriod_le_of_isWordPeriodicWith hr_per)

/-- Sufficient criterion for `minWordPeriod W = p`: `p` is a positive period of `W` and no proper
divisor `d < p` of `p` is a positive period of `W`. -/
theorem minWordPeriod_eq_of_isWordPeriodicWith {α : Type*} {W : ℕ → α} {p : ℕ}
    (hp : IsWordPeriodicWith W p) (hmin : ∀ d : ℕ, d ∣ p → d < p → ¬ IsWordPeriodicWith W d) :
    minWordPeriod W = p := by
  rcases lt_or_eq_of_le (minWordPeriod_le_of_isWordPeriodicWith hp) with hlt | heq
  · exact (hmin _ (minWordPeriod_dvd_of_isWordPeriodicWith hp) hlt
      (isWordPeriodicWith_minWordPeriod ⟨p, hp⟩)).elim
  · exact heq

/-- Finite window `[W start, W (start + 1), …, W (start + len - 1)]` of `len` successive symbols
extracted from an infinite word `W : ℕ → α`. -/
def wordWindow {α : Type*} (W : ℕ → α) (start len : ℕ) : List α :=
  List.ofFn (fun k : Fin len ↦ W (start + k.1))

/-- Definitional unfolding of `wordWindow`. -/
theorem wordWindow_def {α : Type*} (W : ℕ → α) (start len : ℕ) :
    wordWindow W start len = List.ofFn (fun k : Fin len ↦ W (start + k.1)) := rfl

/-- The length of `wordWindow W start len` equals `len`. -/
@[simp] theorem length_wordWindow {α : Type*} (W : ℕ → α) (start len : ℕ) :
    (wordWindow W start len).length = len := by simp [wordWindow_def]

/-- Two windows of the same length `len` are equal if and only if their entries agree at every
offset `k < len`. -/
theorem wordWindow_eq_iff {α : Type*} (W₁ W₂ : ℕ → α) (j₁ j₂ len : ℕ) :
    wordWindow W₁ j₁ len = wordWindow W₂ j₂ len ↔ ∀ k < len, W₁ (j₁ + k) = W₂ (j₂ + k) := by
  rw [wordWindow_def, wordWindow_def, List.ofFn_inj, funext_iff]
  exact ⟨fun h k hk ↦ h ⟨k, hk⟩, fun h ⟨k, hk⟩ ↦ h k hk⟩

/-- Two infinite words `W₁, W₂ : ℕ → α` are equivalent at period length `p` if both are periodic
with positive period `p` and admit matching windows of length `p`. -/
def AreWordsEquivalentAt {α : Type*} (W₁ W₂ : ℕ → α) (p : ℕ) : Prop :=
  IsWordPeriodicWith W₁ p ∧ IsWordPeriodicWith W₂ p ∧
    ∃ j₁ j₂ : ℕ, wordWindow W₁ j₁ p = wordWindow W₂ j₂ p

/-- Definitional unfolding of `AreWordsEquivalentAt`. -/
theorem areWordsEquivalentAt_def {α : Type*} (W₁ W₂ : ℕ → α) (p : ℕ) :
    AreWordsEquivalentAt W₁ W₂ p = (IsWordPeriodicWith W₁ p ∧ IsWordPeriodicWith W₂ p ∧
      ∃ j₁ j₂ : ℕ, wordWindow W₁ j₁ p = wordWindow W₂ j₂ p) := rfl

/-- Characterization of `AreWordsEquivalentAt W₁ W₂ p`. -/
@[grind =] theorem areWordsEquivalentAt_iff {α : Type*} (W₁ W₂ : ℕ → α) (p : ℕ) :
    AreWordsEquivalentAt W₁ W₂ p ↔ IsWordPeriodicWith W₁ p ∧ IsWordPeriodicWith W₂ p ∧
      ∃ j₁ j₂ : ℕ, wordWindow W₁ j₁ p = wordWindow W₂ j₂ p := Iff.rfl

/-! ### Periodicity, equivalence, symbol counts, and coordinate shift in the absorbing regime -/

private theorem exists_cyclicPred_iterate_eq {n : ℕ} [NeZero n] (i i' : Fin n) :
    ∃ k < n, (cyclicPred (n := n))^[k] i = i' := by
  let k : ℕ := ((i.1 : ZMod n) - (i'.1 : ZMod n)).val
  refine ⟨k, ZMod.val_lt _, ?_⟩
  ext
  have hz : (((cyclicPred (n := n))^[k] i).1 : ZMod n) = (i'.1 : ZMod n) := by
    rw [coe_val_cyclicPred_iterate, ZMod.natCast_zmod_val]; ring
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (_ : Fin n).2, Nat.mod_eq_of_lt i'.2] using
    congrArg ZMod.val hz

/-- When `2 ≤ ℓ`, `Monotone x`, `HasMultipleOf ℓ x`, and `vecRange x ≤ ℓ`, shifting the column
index by `(cyclicPred)^[k]` and the row index by `k * ℓ` leaves `gmWord ℓ x` invariant. -/
theorem gmWord_cyclicPred_iterate_add {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (i : Fin n) (j k : ℕ) :
    gmWord ℓ x ((cyclicPred (n := n))^[k] i) (j + k * ℓ) = gmWord ℓ x i j := by
  have hinj : Function.Injective ((cyclicPred (n := n))^[k]) :=
    (cyclicPred_bijective n).1.iterate k
  rw [gmWord_def, gmWord_def, gmPivot_gmSeq_add_mul_ell hℓ hmono hmult hrange j k]
  simp only [hinj.eq_iff]

/-- Every column word `gmWord ℓ x i` is periodic with positive period `n * ℓ` when `2 ≤ ℓ`,
`Monotone x`, `HasMultipleOf ℓ x`, and `vecRange x ≤ ℓ`. -/
theorem isWordPeriodicWith_gmWord {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (i : Fin n) :
    IsWordPeriodicWith (gmWord ℓ x i) (n * ℓ) := by
  refine ⟨Nat.mul_pos (NeZero.pos n) (by omega), fun j ↦ ?_⟩
  rw [gmWord_def, gmWord_def, gmPivot_gmSeq_add_period hℓ hmono hmult hrange j]

/-- Every column word `gmWord ℓ x i` is periodic when `2 ≤ ℓ`, `Monotone x`, `HasMultipleOf ℓ x`,
and `vecRange x ≤ ℓ`. -/
theorem isWordPeriodic_gmWord {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (i : Fin n) :
    IsWordPeriodic (gmWord ℓ x i) :=
  ⟨n * ℓ, isWordPeriodicWith_gmWord hℓ hmono hmult hrange i⟩

private theorem isWordPeriodicWith_gmWord_transfer {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    {i i' : Fin n} {q : ℕ} (hq : IsWordPeriodicWith (gmWord ℓ x i) q) :
    IsWordPeriodicWith (gmWord ℓ x i') q ∧
      ∃ s : ℕ, wordWindow (gmWord ℓ x i) s q = wordWindow (gmWord ℓ x i') 0 q := by
  rcases exists_cyclicPred_iterate_eq i' i with ⟨k, _, hk⟩
  have hshift : ∀ m : ℕ, gmWord ℓ x i (m + k * ℓ) = gmWord ℓ x i' m := fun m ↦ by
    simpa [hk] using gmWord_cyclicPred_iterate_add hℓ hmono hmult hrange i' m k
  refine ⟨⟨hq.1, fun j ↦ ?_⟩, ⟨k * ℓ, ?_⟩⟩
  · calc
      gmWord ℓ x i' (j + q) = gmWord ℓ x i ((j + q) + k * ℓ) := (hshift (j + q)).symm
      _ = gmWord ℓ x i ((j + k * ℓ) + q) := by rw [Nat.add_right_comm]
      _ = gmWord ℓ x i (j + k * ℓ) := hq.2 (j + k * ℓ)
      _ = gmWord ℓ x i' j := hshift j
  · rw [wordWindow_eq_iff]
    intro t _
    simpa [Nat.add_comm] using hshift t

/-- All column words `gmWord ℓ x i` and `gmWord ℓ x i'` are equivalent at common period `n * ℓ`
when `2 ≤ ℓ`, `Monotone x`, `HasMultipleOf ℓ x`, and `vecRange x ≤ ℓ`. -/
theorem areWordsEquivalentAt_gmWord {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (i i' : Fin n) :
    AreWordsEquivalentAt (gmWord ℓ x i) (gmWord ℓ x i') (n * ℓ) := by
  have hi := isWordPeriodicWith_gmWord hℓ hmono hmult hrange i
  rcases isWordPeriodicWith_gmWord_transfer hℓ hmono hmult hrange hi (i' := i') with
    ⟨hi', s, hwin⟩
  exact ⟨hi, hi', s, 0, hwin⟩

/-- All column words `gmWord ℓ x i` share the same minimal period `minWordPeriod` when `2 ≤ ℓ`,
`Monotone x`, `HasMultipleOf ℓ x`, and `vecRange x ≤ ℓ`. -/
theorem minWordPeriod_gmWord_eq {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (i i' : Fin n) :
    minWordPeriod (gmWord ℓ x i) = minWordPeriod (gmWord ℓ x i') := by
  rw [minWordPeriod_def, minWordPeriod_def]
  congr 1
  ext q
  exact ⟨fun hq ↦ (isWordPeriodicWith_gmWord_transfer hℓ hmono hmult hrange hq).1,
    fun hq ↦ (isWordPeriodicWith_gmWord_transfer hℓ hmono hmult hrange hq).1⟩

/-- For every `i : Fin n`, `minWordPeriod (gmWord ℓ x i)` divides `n * ℓ` when `2 ≤ ℓ`,
`Monotone x`, `HasMultipleOf ℓ x`, and `vecRange x ≤ ℓ`. -/
theorem minWordPeriod_gmWord_dvd {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (i : Fin n) :
    minWordPeriod (gmWord ℓ x i) ∣ n * ℓ :=
  minWordPeriod_dvd_of_isWordPeriodicWith (isWordPeriodicWith_gmWord hℓ hmono hmult hrange i)

/-- All column words `gmWord ℓ x i` and `gmWord ℓ x i'` are equivalent at their common minimal
period `minWordPeriod (gmWord ℓ x i)` when `2 ≤ ℓ`, `Monotone x`, `HasMultipleOf ℓ x`, and
`vecRange x ≤ ℓ`. -/
theorem areWordsEquivalentAt_minWordPeriod_gmWord {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (i i' : Fin n) :
    AreWordsEquivalentAt (gmWord ℓ x i) (gmWord ℓ x i') (minWordPeriod (gmWord ℓ x i)) := by
  have hi := isWordPeriodicWith_minWordPeriod (isWordPeriodic_gmWord hℓ hmono hmult hrange i)
  rcases isWordPeriodicWith_gmWord_transfer hℓ hmono hmult hrange hi (i' := i') with
    ⟨hi', s, hwin⟩
  exact ⟨hi, hi', s, 0, hwin⟩

private theorem count_ofFn_eq_card {α : Type*} [DecidableEq α] {m : ℕ} (f : Fin m → α) (a : α) :
    (List.ofFn f).count a = (Finset.univ.filter (fun k : Fin m ↦ f k = a)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Fin.univ_succ, Finset.cons_eq_insert,
      Finset.filter_insert]
    simp only [beq_iff_eq]
    have hnotmem : (0 : Fin (m + 1)) ∉
        (Finset.univ.map ⟨Fin.succ, Fin.succ_injective m⟩).filter (fun k ↦ f k = a) := by
      simp
    have hmap : ((Finset.univ.map ⟨Fin.succ, Fin.succ_injective m⟩).filter
        (fun k ↦ f k = a)).card =
        (Finset.univ.filter (fun k : Fin m ↦ f k.succ = a)).card := by
      rw [Finset.filter_map, Finset.card_map]; rfl
    split_ifs with h0
    · rw [Finset.card_insert_of_notMem hnotmem, hmap]
    · rw [hmap, Nat.add_zero]

private def blockFinEquiv (n ℓ : ℕ) (hℓ : 0 < ℓ) : Fin n × Fin ℓ ≃ Fin (n * ℓ) where
  toFun p := ⟨p.1.1 * ℓ + p.2.1, by
    have h1 : (p.1.1 + 1) * ℓ ≤ n * ℓ := Nat.mul_le_mul_right ℓ p.1.2
    have h2 : p.1.1 * ℓ + ℓ = (p.1.1 + 1) * ℓ := by ring
    have h3 := p.2.2; omega⟩
  invFun k :=
    (⟨k.1 / ℓ, Nat.div_lt_of_lt_mul (by linarith [k.2, Nat.mul_comm n ℓ])⟩,
     ⟨k.1 % ℓ, Nat.mod_lt k.1 hℓ⟩)
  left_inv p := by
    ext <;> dsimp
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hℓ, Nat.div_eq_of_lt p.2.2, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2]
  right_inv k := by ext; dsimp; linarith [Nat.div_add_mod k.1 ℓ, Nat.mul_comm ℓ (k.1 / ℓ)]

/-- Every window of length `n * ℓ` in `gmWord ℓ x i` contains `ℓ` occurrences of `.s` when `2 ≤ ℓ`,
`Monotone x`, `HasMultipleOf ℓ x`, and `vecRange x ≤ ℓ`. -/
theorem count_s_wordWindow_gmWord {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (i : Fin n) (start : ℕ) :
    (wordWindow (gmWord ℓ x i) start (n * ℓ)).count .s = ℓ := by
  rw [wordWindow_def, count_ofFn_eq_card]
  let e := blockFinEquiv n ℓ (by omega)
  let P : Fin (n * ℓ) → Prop := fun k ↦ gmWord ℓ x i (start + k.1) = .s
  let Q : Fin n × Fin ℓ → Prop := fun p ↦ P (e p)
  have hbij : (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ e p)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ e.injective h) (fun k hk ↦ ⟨e.symm k, ?_, e.apply_symm_apply k⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change P (e (e.symm k)); rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hk).2
  rw [hbij, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have hfiber : ∀ r : Fin ℓ, (Finset.univ.filter (fun q : Fin n ↦ Q (q, r))).card = 1 := by
    intro r
    let p₀ : Fin n := gmPivot ℓ (gmSeq ℓ x (start + r.1))
    rcases exists_cyclicPred_iterate_eq p₀ i with ⟨q₀, hq₀_lt, hq₀_eq⟩
    rw [Finset.card_eq_one]; refine ⟨⟨q₀, hq₀_lt⟩, ?_⟩; ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hQ : Q (q, r) ↔ (cyclicPred (n := n))^[q.1] p₀ = i := by
      change gmWord ℓ x i (start + (q.1 * ℓ + r.1)) = .s ↔ _
      rw [gmWord_eq_s_iff, (by omega : start + (q.1 * ℓ + r.1) = (start + r.1) + q.1 * ℓ),
        gmPivot_gmSeq_add_mul_ell hℓ hmono hmult hrange (start + r.1) q.1]
    rw [hQ]
    exact ⟨fun hq ↦ Fin.ext (cyclicPred_iterate_inj_of_lt p₀ q.2 hq₀_lt (hq.trans hq₀_eq.symm)),
      fun hq ↦ hq ▸ hq₀_eq⟩
  calc ∑ r : Fin ℓ, ∑ q : Fin n, (if Q (q, r) then 1 else 0)
      = ∑ r : Fin ℓ, (Finset.univ.filter (fun q : Fin n ↦ Q (q, r))).card :=
          Finset.sum_congr rfl fun r _ ↦ (Finset.card_filter _ _).symm
    _ = ∑ _ : Fin ℓ, 1 := Finset.sum_congr rfl fun r _ ↦ hfiber r
    _ = ℓ := by simp

/-- Every window of length `n * ℓ` in `gmWord ℓ x i` contains `(n - 1) * ℓ` occurrences of `.r`
when `2 ≤ ℓ`, `Monotone x`, `HasMultipleOf ℓ x`, and `vecRange x ≤ ℓ`. -/
theorem count_r_wordWindow_gmWord {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (i : Fin n) (start : ℕ) :
    (wordWindow (gmWord ℓ x i) start (n * ℓ)).count .r = (n - 1) * ℓ := by
  have hsum := GMLetter.count_s_add_count_r (wordWindow (gmWord ℓ x i) start (n * ℓ))
  rw [count_s_wordWindow_gmWord hℓ hmono hmult hrange i start, length_wordWindow] at hsum
  have hn : 1 ≤ n := NeZero.pos n
  have hmul : n * ℓ = ℓ + (n - 1) * ℓ := by
    calc n * ℓ = (1 + (n - 1)) * ℓ := by rw [Nat.add_sub_of_le hn]
      _ = ℓ + (n - 1) * ℓ := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Over any period of `n * ℓ` GM-moves in the absorbing regime `vecRange x ≤ ℓ` (with `2 ≤ ℓ`,
`Monotone x`, `HasMultipleOf ℓ x`), every coordinate `i : Fin n` decreases by `(n - 1) * ℓ`. -/
theorem gmSeq_sub_gmSeq_add_period {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (i : Fin n) (j : ℕ) :
    gmSeq ℓ x j i - gmSeq ℓ x (j + n * ℓ) i = ((n - 1 : ℕ) : ℤ) * (ℓ : ℤ) := by
  rw [gmSeq_add, gmSeq_apply_eq_sub_card ℓ (gmSeq ℓ x j) (n * ℓ) i]
  have hcard_eq :
      ((Finset.range (n * ℓ)).filter
        (fun t ↦ gmPivot ℓ (gmSeq ℓ (gmSeq ℓ x j) t) ≠ i)).card =
      (wordWindow (gmWord ℓ x i) j (n * ℓ)).count .r := by
    rw [wordWindow_def, count_ofFn_eq_card]
    refine Finset.card_bij (fun t ht ↦ ⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩)
      (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun k hk ↦ ⟨k.1, ?_, rfl⟩)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [gmWord_eq_r_iff, gmSeq_add]; exact (Finset.mem_filter.mp ht).2
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.2, ?_⟩
      have hk' : gmWord ℓ x i (j + k.1) = .r := (Finset.mem_filter.mp hk).2
      rwa [gmWord_eq_r_iff, gmSeq_add] at hk'
  rw [hcard_eq, count_r_wordWindow_gmWord hℓ hmono hmult hrange i j]; push_cast; ring

/-- Iterating `m` full periods of length `n * ℓ` subtracts `m * (n - 1) * ℓ` from every coordinate
of `gmSeq ℓ x j` when `2 ≤ ℓ`, `Monotone x`, `HasMultipleOf ℓ x`, and `vecRange x ≤ ℓ`. -/
theorem gmSeq_add_mul_period {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (i : Fin n) (j m : ℕ) :
    gmSeq ℓ x (j + m * (n * ℓ)) i =
      gmSeq ℓ x j i - (m : ℤ) * ((n - 1 : ℕ) : ℤ) * (ℓ : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := gmSeq_sub_gmSeq_add_period hℓ hmono hmult hrange i (j + m * (n * ℓ))
    rw [(by ring : j + (m + 1) * (n * ℓ) = (j + m * (n * ℓ)) + n * ℓ)]; push_cast; linarith

/-- Quotient-remainder reduction of `gmSeq ℓ x j`: when `2 ≤ ℓ`, `Monotone x`, `HasMultipleOf ℓ x`,
and `vecRange x ≤ ℓ`, step `j` is determined by step `j % (n * ℓ)` and quotient `j / (n * ℓ)`. -/
theorem gmSeq_eq_mod_period_sub {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (i : Fin n) (j : ℕ) :
    gmSeq ℓ x j i =
      gmSeq ℓ x (j % (n * ℓ)) i - ((j / (n * ℓ) : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) * (ℓ : ℤ) := by
  have hdiv : j = j % (n * ℓ) + (j / (n * ℓ)) * (n * ℓ) := by
    linarith [Nat.div_add_mod j (n * ℓ), Nat.mul_comm (n * ℓ) (j / (n * ℓ))]
  conv_lhs => rw [hdiv]
  exact gmSeq_add_mul_period hℓ hmono hmult hrange i (j % (n * ℓ)) (j / (n * ℓ))

/-! ### Pivot return-step divisibility and run-length bounds in `W_i` -/

/-- If `x` has a multiple of `ℓ`, `i` is the GM-pivot at step `j` and not at step `j + 1`, and
`j' > j` is the first step strictly after `j` at which `i` becomes the GM-pivot again, then
`j' = j + c * ℓ + 1` for some `c ≥ 1`. -/
theorem exists_c_eq_add_mul_ell_add_one_of_first_return {n : ℕ} [NeZero n] {ℓ : ℕ}
    {x : Fin n → ℤ} {i : Fin n} {j j' : ℕ} (hmult : HasMultipleOf ℓ x)
    (hpiv_j : gmPivot ℓ (gmSeq ℓ x j) = i)
    (hpiv_succ : gmPivot ℓ (gmSeq ℓ x (j + 1)) ≠ i)
    (hlt : j < j') (hpiv_j' : gmPivot ℓ (gmSeq ℓ x j') = i)
    (hfirst : ∀ t : ℕ, j < t → t < j' → gmPivot ℓ (gmSeq ℓ x t) ≠ i) :
    ∃ c : ℕ, 1 ≤ c ∧ j' = j + c * ℓ + 1 := by
  have hj1_lt : j + 1 < j' := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hgt
    · exact (hpiv_succ hpiv_j').elim
    · exact hgt
  let m : ℕ := j' - (j + 1)
  have hm_pos : 1 ≤ m := by omega
  have hdvd_succ : (ℓ : ℤ) ∣ gmSeq ℓ x (j + 1) i := by
    rw [gmSeq_succ, ← hpiv_j, gmMove_gmPivot]
    exact gmPivot_dvd (hasMultipleOf_gmSeq hmult j)
  have hdvd_j' : (ℓ : ℤ) ∣ gmSeq ℓ x j' i :=
    hpiv_j' ▸ gmPivot_dvd (hasMultipleOf_gmSeq hmult j')
  have hdec : gmSeq ℓ x j' i = gmSeq ℓ x (j + 1) i - (m : ℤ) := by
    rw [(by omega : j' = (j + 1) + m), gmSeq_add]
    refine gmSeq_of_forall_ne_gmPivot ℓ (gmSeq ℓ x (j + 1)) m i fun s hs ↦ ?_
    rw [← gmSeq_add]; exact hfirst ((j + 1) + s) (by omega) (by omega)
  have hdvd_m_int : (ℓ : ℤ) ∣ (m : ℤ) :=
    (by linarith : (m : ℤ) = gmSeq ℓ x (j + 1) i - gmSeq ℓ x j' i) ▸ dvd_sub hdvd_succ hdvd_j'
  rcases Int.ofNat_dvd.mp hdvd_m_int with ⟨c, hm_eq⟩
  have hc_pos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · rw [Nat.mul_zero] at hm_eq; omega
    · exact hpos
  exact ⟨c, hc_pos, by rw [Nat.mul_comm]; omega⟩

/-- When `2 ≤ ℓ`, `Monotone x`, `HasMultipleOf ℓ x`, `vecRange x ≤ ℓ`, and `i` is pivotal at step
`j` but non-pivotal at step `j + 1`, there exists a least return step `j' > j` with
`gmPivot ℓ (gmSeq ℓ x j') = i`, and `j' = j + c * ℓ + 1` for some `1 ≤ c < n`. -/
theorem exists_first_return_gmPivot_of_le {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    {i : Fin n} {j : ℕ} (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x)
    (hrange : vecRange x ≤ ℓ) (hpiv_j : gmPivot ℓ (gmSeq ℓ x j) = i)
    (hpiv_succ : gmPivot ℓ (gmSeq ℓ x (j + 1)) ≠ i) :
    ∃ j' : ℕ, j < j' ∧ gmPivot ℓ (gmSeq ℓ x j') = i ∧
      (∀ t : ℕ, j < t → t < j' → gmPivot ℓ (gmSeq ℓ x t) ≠ i) ∧
      ∃ c : ℕ, 1 ≤ c ∧ c < n ∧ j' = j + c * ℓ + 1 := by
  let S : Set ℕ := {t : ℕ | j < t ∧ gmPivot ℓ (gmSeq ℓ x t) = i}
  have hmem_per : j + n * ℓ ∈ S :=
    ⟨by have := Nat.mul_pos (NeZero.pos n) (by omega : 0 < ℓ); omega,
     by rw [gmPivot_gmSeq_add_period hℓ hmono hmult hrange j, hpiv_j]⟩
  let j' : ℕ := sInf S
  have hj'_mem : j' ∈ S := Nat.sInf_mem ⟨j + n * ℓ, hmem_per⟩
  have hj'_le : j' ≤ j + n * ℓ := Nat.sInf_le hmem_per
  have hfirst : ∀ t : ℕ, j < t → t < j' → gmPivot ℓ (gmSeq ℓ x t) ≠ i := fun t hjt htj' hpiv_t ↦
    not_le_of_gt htj' (Nat.sInf_le ⟨hjt, hpiv_t⟩)
  rcases exists_c_eq_add_mul_ell_add_one_of_first_return hmult hpiv_j hpiv_succ hj'_mem.1
    hj'_mem.2 hfirst with ⟨c, hc1, hj'_eq⟩
  have hc_lt : c < n := by
    by_contra hge
    have hmul_le : n * ℓ ≤ c * ℓ := Nat.mul_le_mul_right ℓ (by omega)
    omega
  exact ⟨j', hj'_mem.1, hj'_mem.2, hfirst, c, hc1, hc_lt, hj'_eq⟩

/-- Predicate asserting that the open interval `(a, b)` is a maximal internal `.r`-run of a word
`W : ℕ → GMLetter`, bounded by `W a = .s` and `W b = .s` with `a + 1 < b`. -/
def IsInternalRRun (W : ℕ → GMLetter) (a b : ℕ) : Prop :=
  W a = .s ∧ W b = .s ∧ a + 1 < b ∧ ∀ t : ℕ, a < t → t < b → W t = .r

/-- Definitional unfolding of `IsInternalRRun`. -/
theorem isInternalRRun_def (W : ℕ → GMLetter) (a b : ℕ) :
    IsInternalRRun W a b =
      (W a = .s ∧ W b = .s ∧ a + 1 < b ∧ ∀ t : ℕ, a < t → t < b → W t = .r) := rfl

/-- Characterization of `IsInternalRRun W a b`. -/
@[grind =] theorem isInternalRRun_iff (W : ℕ → GMLetter) (a b : ℕ) :
    IsInternalRRun W a b ↔
      W a = .s ∧ W b = .s ∧ a + 1 < b ∧ ∀ t : ℕ, a < t → t < b → W t = .r := Iff.rfl

/-- Every internal `.r`-run `(a, b)` of `gmWord ℓ x i` (when `2 ≤ ℓ` and `HasMultipleOf ℓ x`) has
positive length `b - a - 1` divisible by `ℓ`. -/
theorem ell_dvd_internalRRun_gmWord {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    {i : Fin n} {a b : ℕ} (hℓ : 2 ≤ ℓ) (hmult : HasMultipleOf ℓ x)
    (hrun : IsInternalRRun (gmWord ℓ x i) a b) :
    ℓ ∣ (b - a - 1) ∧ 1 ≤ (b - a - 1) / ℓ := by
  rcases hrun with ⟨ha, hb, hab, hmid⟩
  rcases exists_c_eq_add_mul_ell_add_one_of_first_return hmult
    ((gmWord_eq_s_iff ℓ x i a).mp ha)
    ((gmWord_eq_r_iff ℓ x i (a + 1)).mp (hmid (a + 1) (by omega) hab))
    (by omega) ((gmWord_eq_s_iff ℓ x i b).mp hb)
    (fun t hat htb ↦ (gmWord_eq_r_iff ℓ x i t).mp (hmid t hat htb)) with ⟨c, hc1, hb_eq⟩
  rw [(by omega : b - a - 1 = c * ℓ)]
  exact ⟨⟨c, Nat.mul_comm c ℓ⟩, by rw [Nat.mul_div_cancel c (by omega)]; exact hc1⟩

/-- In any period window `wordWindow (gmWord ℓ x i) start (n * ℓ)` anchored at
`gmWord ℓ x i start = .s` (under `2 ≤ ℓ`, `Monotone x`, `HasMultipleOf ℓ x`, `vecRange x ≤ ℓ`),
every maximal contiguous `.r`-subinterval `[u, v)` has length `v - u` a positive multiple of `ℓ`. -/
theorem ell_dvd_rRun_in_anchored_periodWindow {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    {i : Fin n} {start u v : ℕ} (hℓ : 2 ≤ ℓ) (hmono : Monotone x)
    (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (hstart : gmWord ℓ x i start = .s) (huv : u < v) (hv : v ≤ n * ℓ)
    (hr : ∀ k : ℕ, u ≤ k → k < v → gmWord ℓ x i (start + k) = .r)
    (hleft : u = 0 ∨ gmWord ℓ x i (start + (u - 1)) = .s)
    (hright : v = n * ℓ ∨ gmWord ℓ x i (start + v) = .s) :
    ℓ ∣ (v - u) ∧ 1 ≤ (v - u) / ℓ := by
  have hu_ne : u ≠ 0 := by
    rintro rfl; have h0 := hr 0 le_rfl huv; rw [Nat.add_zero, hstart] at h0
    exact absurd h0 (by decide)
  have hright_s : gmWord ℓ x i (start + v) = .s := by
    rcases hright with rfl | hs
    · rwa [(isWordPeriodicWith_gmWord hℓ hmono hmult hrange i).2 start]
    · exact hs
  have hrun : IsInternalRRun (gmWord ℓ x i) (start + (u - 1)) (start + v) := by
    refine ⟨hleft.resolve_left hu_ne, hright_s, by omega, fun t hat htb ↦ ?_⟩
    rw [(by omega : t = start + (t - start))]; exact hr (t - start) (by omega) (by omega)
  have hdvd := ell_dvd_internalRRun_gmWord hℓ hmult hrun
  rwa [(by omega : (start + v) - (start + (u - 1)) - 1 = v - u)] at hdvd

/-- For every `i : Fin n`, there exists `start < n * ℓ` with `gmWord ℓ x i start = .s` whenever
`2 ≤ ℓ`, `Monotone x`, `HasMultipleOf ℓ x`, and `vecRange x ≤ ℓ`. -/
theorem exists_lt_period_gmWord_eq_s {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x) (hrange : vecRange x ≤ ℓ)
    (i : Fin n) :
    ∃ start < n * ℓ, gmWord ℓ x i start = .s := by
  have hpos : 0 < (wordWindow (gmWord ℓ x i) 0 (n * ℓ)).count .s := by
    rw [count_s_wordWindow_gmWord hℓ hmono hmult hrange i 0]; omega
  rcases List.mem_ofFn.mp (List.count_pos_iff.mp hpos) with ⟨k, hk⟩
  exact ⟨k.1, k.2, by simpa using hk⟩

/-- When `2 ≤ n`, `2 ≤ ℓ`, `Monotone x`, `HasMultipleOf ℓ x`, and `vecRange x ≤ ℓ`, no `ℓ + 1`
successive letters of `gmWord ℓ x i` can all equal `.s`. -/
theorem not_forall_gmWord_eq_s_of_two_le {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hn : 2 ≤ n) (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x)
    (hrange : vecRange x ≤ ℓ) (i : Fin n) (start : ℕ) :
    ¬ (∀ k ≤ ℓ, gmWord ℓ x i (start + k) = .s) := by
  intro hall
  have h0 : gmPivot ℓ (gmSeq ℓ x start) = i := by
    simpa using (gmWord_eq_s_iff ℓ x i (start + 0)).mp (hall 0 (Nat.zero_le ℓ))
  have hℓ_piv : gmPivot ℓ (gmSeq ℓ x (start + ℓ)) = i :=
    (gmWord_eq_s_iff ℓ x i (start + ℓ)).mp (hall ℓ le_rfl)
  rw [gmPivot_gmSeq_add_ell hℓ hmono hmult hrange start, h0] at hℓ_piv
  exact cyclicPred_ne_self hn i hℓ_piv

/-- Sharp upper bound on `.s`-runs: when `2 ≤ n`, `2 ≤ ℓ`, `Monotone x`, `HasMultipleOf ℓ x`, and
`vecRange x ≤ ℓ`, any contiguous run of `.s` symbols in `gmWord ℓ x i` has length at most `ℓ`. -/
theorem s_run_length_le_ell_of_two_le {n : ℕ} [NeZero n] {ℓ : ℕ} {x : Fin n → ℤ}
    (hn : 2 ≤ n) (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x)
    (hrange : vecRange x ≤ ℓ) {i : Fin n} {a len : ℕ}
    (hrun : ∀ k < len, gmWord ℓ x i (a + k) = .s) :
    len ≤ ℓ := by
  by_contra hgt
  exact not_forall_gmWord_eq_s_of_two_le hn hℓ hmono hmult hrange i a
    (fun k hk ↦ hrun k (by omega))

/-! ### Statement-discrepancy counterexamples and concrete trajectories -/

private theorem step_helper_gen {n : ℕ} [NeZero n] (ℓ : ℕ) (x y : Fin n → ℤ) (p : Fin n)
    (h : (ℓ : ℤ) ∣ x p ∧ (∀ j : Fin n, (ℓ : ℤ) ∣ x j → x p ≤ x j) ∧
      (∀ j : Fin n, (ℓ : ℤ) ∣ x j → x j = x p → j ≤ p) ∧
      (∀ i : Fin n, (if i = p then x i else x i - 1) = y i)) :
    gmPivot ℓ x = p ∧ gmMove ℓ x = y :=
  have hp : gmPivot ℓ x = p := gmPivot_eq_of_isPivot h.1 h.2.1 h.2.2.1
  ⟨hp, funext fun i ↦ by rw [gmMove_apply, hp, h.2.2.2 i]⟩

private theorem gmSeq_add_period_eq {n : ℕ} [NeZero n] {ℓ : ℕ} {x y z : Fin n → ℤ} (j : ℕ)
    {m : ℕ} (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x)
    (hj : gmSeq ℓ x j = y) (hrange : vecRange y ≤ ℓ) (hm : m = j + n * ℓ)
    (hz : ∀ i : Fin n, y i - ((n - 1 : ℕ) : ℤ) * (ℓ : ℤ) = z i) :
    gmSeq ℓ x m = z := by
  subst hm; ext i
  have hper := gmSeq_sub_gmSeq_add_period hℓ (monotone_gmSeq ℓ hmono j)
    (hasMultipleOf_gmSeq hmult j) (by rwa [hj]) i 0
  rw [gmSeq_zero, Nat.zero_add, ← gmSeq_add, hj] at hper
  linarith [hz i]

/-- At `n = 1` and `ℓ = 2`, the constant vector `![0] : Fin 1 → ℤ` is monotone, has a multiple of
`2`, and satisfies `vecRange ![0] = 0 ≤ 2`, yet `gmWord 2 ![0] 0 j = .s` for every `j : ℕ` (so
contiguous `.s`-runs exceed `ℓ`). -/
theorem theorem1_part4_n_eq_one_counterexample :
    Monotone (![0] : Fin 1 → ℤ) ∧ HasMultipleOf 2 (![0] : Fin 1 → ℤ) ∧
    vecRange (![0] : Fin 1 → ℤ) ≤ 2 ∧ (∀ j : ℕ, gmWord 2 (![0] : Fin 1 → ℤ) 0 j = .s) ∧
    (∀ k < 3, gmWord 2 (![0] : Fin 1 → ℤ) 0 (0 + k) = .s) :=
  ⟨fun i j _ ↦ by fin_cases i; fin_cases j; rfl, ⟨0, ⟨0, rfl⟩⟩,
   by rw [vecRange_eq_zero_of_eq_one rfl]; omega,
   fun _ ↦ by rw [gmWord_eq_s_iff]; exact Subsingleton.elim _ _,
   fun _ _ ↦ by rw [gmWord_eq_s_iff]; exact Subsingleton.elim _ _⟩

/-- On `benchmarkVec = ![15, 15, 17, 18]` (`n = 4, ℓ = 3`), which satisfies `Monotone`,
`HasMultipleOf 3`, and `vecRange = 3 ≤ 3`, column `2 : Fin 4` begins with the maximal initial
`.r`-run `[0, 2)` of length `2` (not divisible by `3`) followed by `.s` at row `2`. -/
theorem theorem1_part3_initial_r_run_counterexample :
    Monotone benchmarkVec ∧ HasMultipleOf 3 benchmarkVec ∧ vecRange benchmarkVec ≤ 3 ∧
    gmWord 3 benchmarkVec 2 0 = .r ∧ gmWord 3 benchmarkVec 2 1 = .r ∧
    gmWord 3 benchmarkVec 2 2 = .s ∧ ¬ (3 ∣ 2) := by
  rcases benchmarkVec_props with ⟨hmono, hmult, hrange⟩
  have s1 := step_helper_gen 3 ![14, 15, 16, 17] ![13, 15, 15, 16] 1 (by decide)
  have s2 := step_helper_gen 3 ![13, 15, 15, 16] ![12, 14, 15, 15] 2 (by decide)
  refine ⟨hmono, hmult, by omega, ?_, ?_, ?_, by decide⟩
  · rw [gmWord_eq_r_iff, gmSeq_zero, gmPivot_benchmarkVec]; decide
  · rw [gmWord_eq_r_iff, gmSeq_one, gmMove_benchmarkVec, s1.1]; decide
  · rw [gmWord_eq_s_iff, gmSeq_succ, gmSeq_one, gmMove_benchmarkVec, s1.2, s2.1]

/-- Vector `![14, 14, 15, 15, 16]` for `n = 5` and `ℓ = 2`, whose column words have minimal period
`5` strictly dividing `n * ℓ = 10`. -/
def halfPeriodVec : Fin 5 → ℤ := ![14, 14, 15, 15, 16]

/-- On `halfPeriodVec = ![14, 14, 15, 15, 16]` (`n = 5, ℓ = 2`), `Monotone`, `HasMultipleOf 2`,
and `vecRange = 2 ≤ 2` all hold, and `minWordPeriod (gmWord 2 halfPeriodVec 0) = 5 < 5 * 2`. -/
theorem theorem1_part2_minWordPeriod_lt_period_counterexample :
    Monotone halfPeriodVec ∧ HasMultipleOf 2 halfPeriodVec ∧ vecRange halfPeriodVec ≤ 2 ∧
    minWordPeriod (gmWord 2 halfPeriodVec 0) = 5 ∧ 5 < 5 * 2 := by
  have hmono : Monotone halfPeriodVec := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [halfPeriodVec] at hij ⊢
  have hmult : HasMultipleOf 2 halfPeriodVec := ⟨0, ⟨7, rfl⟩⟩
  have hrange : vecRange halfPeriodVec ≤ 2 := by rw [vecRange_apply]; decide
  have hs0 := step_helper_gen 2 halfPeriodVec ![13, 14, 14, 14, 15] 1 (by decide)
  have hs1 := step_helper_gen 2 ![13, 14, 14, 14, 15] ![12, 13, 13, 14, 14] 3 (by decide)
  have hp0 : gmPivot 2 (gmSeq 2 halfPeriodVec 0) = 1 := hs0.1
  have hp1 : gmPivot 2 (gmSeq 2 halfPeriodVec 1) = 3 := by rw [gmSeq_one, hs0.2]; exact hs1.1
  have hcyc3 : (cyclicPred (n := 5))^[3] (1 : Fin 5) = 3 := by decide
  have hper5 : IsWordPeriodicWith (gmWord 2 halfPeriodVec 0) 5 := by
    refine ⟨by omega, fun j ↦ ?_⟩
    rw [gmWord_def, gmWord_def]
    suffices gmPivot 2 (gmSeq 2 halfPeriodVec (j + 5)) = gmPivot 2 (gmSeq 2 halfPeriodVec j) by
      rw [this]
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [(by omega : m + m + 5 = 1 + (m + 2) * 2), (by omega : m + m = 0 + m * 2),
        gmPivot_gmSeq_add_mul_ell (by omega) hmono hmult hrange 0 m,
        gmPivot_gmSeq_add_mul_ell (by omega) hmono hmult hrange 1 (m + 2), hp0, hp1, ← hcyc3,
        ← Function.iterate_add_apply, (by omega : m + 2 + 3 = m + 5),
        Function.iterate_add_apply, cyclicPred_iterate_n]
    · rw [(by omega : 2 * m + 1 + 5 = 0 + (m + 3) * 2), (by omega : 2 * m + 1 = 1 + m * 2),
        gmPivot_gmSeq_add_mul_ell (by omega) hmono hmult hrange 1 m,
        gmPivot_gmSeq_add_mul_ell (by omega) hmono hmult hrange 0 (m + 3), hp0, hp1,
        Function.iterate_add_apply, hcyc3]
  have hnot1 : ¬ IsWordPeriodicWith (gmWord 2 halfPeriodVec 0) 1 := by
    intro h1; have heq := h1.2 1
    have hw1 : gmWord 2 halfPeriodVec 0 1 = .r := by rw [gmWord_eq_r_iff, hp1]; decide
    have hw2 : gmWord 2 halfPeriodVec 0 2 = .s := by
      rw [gmWord_eq_s_iff, (rfl : (2 : ℕ) = 0 + 2),
        gmPivot_gmSeq_add_ell (by omega) hmono hmult hrange 0, hp0]; decide
    rw [hw1, hw2] at heq; exact absurd heq (by decide)
  have hmin5 : minWordPeriod (gmWord 2 halfPeriodVec 0) = 5 := by
    refine minWordPeriod_eq_of_isWordPeriodicWith hper5 fun d hdvd hlt hd ↦ ?_
    have hd1 : d = 1 := (by decide : ∀ d < 5, d ∣ 5 → 0 < d → d = 1) d hlt hdvd hd.1
    subst hd1; exact hnot1 hd
  exact ⟨hmono, hmult, hrange, hmin5, by omega⟩

/-- Example vector `![5, 5, 7, 8, 9]` for `n = 5` and `ℓ = 7` illustrating the `j + c * ℓ + 1`
pivot-return index. -/
def returnExampleVec : Fin 5 → ℤ := ![5, 5, 7, 8, 9]

/-- On `returnExampleVec = ![5, 5, 7, 8, 9]` (`n = 5, ℓ = 7`), coordinate `2 : Fin 5` is the
GM-pivot at row `0`, non-pivotal throughout rows `1, …, 7` (in particular at row `7 = 0 + 1 * 7`),
and first returns as GM-pivot at row `8 = 0 + 1 * 7 + 1` (which equals `0 + c * 7` for no `c`). -/
theorem lemma3_row_off_by_one_counterexample :
    Monotone returnExampleVec ∧ HasMultipleOf 7 returnExampleVec ∧
    gmPivot 7 (gmSeq 7 returnExampleVec 0) = 2 ∧
    (∀ t : ℕ, 0 < t → t < 8 → gmPivot 7 (gmSeq 7 returnExampleVec t) ≠ 2) ∧
    gmPivot 7 (gmSeq 7 returnExampleVec 8) = 2 ∧ (∀ c : ℕ, 8 ≠ 0 + c * 7) := by
  have hmono : Monotone returnExampleVec := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [returnExampleVec] at hij ⊢
  have s0 := step_helper_gen 7 returnExampleVec ![4, 4, 7, 7, 8] 2 (by decide)
  have s1 := step_helper_gen 7 ![4, 4, 7, 7, 8] ![3, 3, 6, 7, 7] 3 (by decide)
  have s2 := step_helper_gen 7 ![3, 3, 6, 7, 7] ![2, 2, 5, 6, 7] 4 (by decide)
  have s3 := step_helper_gen 7 ![2, 2, 5, 6, 7] ![1, 1, 4, 5, 7] 4 (by decide)
  have s4 := step_helper_gen 7 ![1, 1, 4, 5, 7] ![0, 0, 3, 4, 7] 4 (by decide)
  have s5 := step_helper_gen 7 ![0, 0, 3, 4, 7] ![-1, 0, 2, 3, 6] 1 (by decide)
  have s6 := step_helper_gen 7 ![-1, 0, 2, 3, 6] ![-2, 0, 1, 2, 5] 1 (by decide)
  have s7 := step_helper_gen 7 ![-2, 0, 1, 2, 5] ![-3, 0, 0, 1, 4] 1 (by decide)
  have s8 := step_helper_gen 7 ![-3, 0, 0, 1, 4] ![-4, -1, 0, 0, 3] 2 (by decide)
  have h1 := s0.2; have h2 := (gmSeq_succ 7 returnExampleVec 1).trans (h1.symm ▸ s1.2)
  have h3 := (gmSeq_succ 7 returnExampleVec 2).trans (h2.symm ▸ s2.2)
  have h4 := (gmSeq_succ 7 returnExampleVec 3).trans (h3.symm ▸ s3.2)
  have h5 := (gmSeq_succ 7 returnExampleVec 4).trans (h4.symm ▸ s4.2)
  have h6 := (gmSeq_succ 7 returnExampleVec 5).trans (h5.symm ▸ s5.2)
  have h7 := (gmSeq_succ 7 returnExampleVec 6).trans (h6.symm ▸ s6.2)
  have h8 := (gmSeq_succ 7 returnExampleVec 7).trans (h7.symm ▸ s7.2)
  refine ⟨hmono, ⟨2, ⟨1, rfl⟩⟩, s0.1, fun t ht0 ht8 ↦ ?_, by rw [h8, s8.1], fun _ ↦ by omega⟩
  rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [gmSeq_one, h1, s1.1]; decide
  · rw [h2, s2.1]; decide
  · rw [h3, s3.1]; decide
  · rw [h4, s4.1]; decide
  · rw [h5, s5.1]; decide
  · rw [h6, s6.1]; decide
  · rw [h7, s7.1]; decide

private theorem gmSeq_step_piv_eq {n : ℕ} [NeZero n] (ℓ j : ℕ) (x y z : Fin n → ℤ)
    (p : Fin n) (hj : gmSeq ℓ x j = y)
    (h : (ℓ : ℤ) ∣ y p ∧ (∀ q : Fin n, (ℓ : ℤ) ∣ y q → y p ≤ y q) ∧
      (∀ q : Fin n, (ℓ : ℤ) ∣ y q → y q = y p → q ≤ p) ∧
      (∀ i : Fin n, (if i = p then y i else y i - 1) = z i)) :
    gmPivot ℓ (gmSeq ℓ x j) = p ∧ gmSeq ℓ x (j + 1) = z := by
  rcases step_helper_gen ℓ y z p h with ⟨hp, hm⟩
  exact ⟨by rw [hj]; exact hp, by rw [gmSeq_succ, hj, hm]⟩

private theorem wordWindow_gmWord_eq_of_pivots {n ℓ : ℕ} [NeZero n] {x y : Fin n → ℤ}
    {start : ℕ} (hℓ : 2 ≤ ℓ) (hmono : Monotone x) (hmult : HasMultipleOf ℓ x)
    (hy : gmSeq ℓ x start = y) (hy_range : vecRange y ≤ ℓ) (col : Fin n) (pivs : Fin ℓ → Fin n)
    (hpivs : ∀ r : Fin ℓ, gmPivot ℓ (gmSeq ℓ x (start + r.1)) = pivs r) (w : List GMLetter)
    (hw : List.ofFn (fun k : Fin (n * ℓ) ↦
      if (cyclicPred (n := n))^[k.1 / ℓ] (pivs ⟨k.1 % ℓ, Nat.mod_lt k.1 (by omega)⟩) = col
        then GMLetter.s else GMLetter.r) = w) :
    wordWindow (gmWord ℓ x col) start (n * ℓ) = w := by
  rw [← hw, wordWindow_def, List.ofFn_inj]
  funext k
  rw [gmWord_def, gmSeq_add, hy]
  have hdiv : k.1 = k.1 % ℓ + (k.1 / ℓ) * ℓ := by
    rw [Nat.mul_comm (k.1 / ℓ) ℓ, Nat.add_comm (k.1 % ℓ), Nat.div_add_mod]
  conv_lhs => rw [hdiv]
  have hp_rem : gmPivot ℓ (gmSeq ℓ y (k.1 % ℓ)) = pivs ⟨k.1 % ℓ, Nat.mod_lt k.1 (by omega)⟩ := by
    rw [← hy, ← gmSeq_add]
    exact hpivs ⟨k.1 % ℓ, Nat.mod_lt k.1 (by omega)⟩
  rw [gmPivot_gmSeq_add_mul_ell hℓ (hy ▸ monotone_gmSeq ℓ hmono start)
    (hy ▸ hasMultipleOf_gmSeq hmult start) hy_range (k.1 % ℓ) (k.1 / ℓ), hp_rem]

/-- Table 1, subtable 1 (`benchmarkVec = ![15, 15, 17, 18]`, `n = 4, ℓ = 3`): after `12` GM-moves
the vector equals `![6, 6, 8, 9]` and the period window at column `1` is `s^2 r^3 s r^6`. -/
theorem benchmarkVec_period_and_word :
    gmSeq 3 benchmarkVec 12 = ![6, 6, 8, 9] ∧
    wordWindow (gmWord 3 benchmarkVec 1) 0 12 =
      List.replicate 2 .s ++ List.replicate 3 .r ++ [.s] ++ List.replicate 6 .r := by
  rcases benchmarkVec_props with ⟨hmono, hmult, hrange⟩
  have s0 := gmSeq_step_piv_eq 3 0 benchmarkVec benchmarkVec ![14, 15, 16, 17] 1 rfl (by decide)
  have s1 := gmSeq_step_piv_eq 3 1 benchmarkVec ![14, 15, 16, 17] ![13, 15, 15, 16] 1 s0.2
    (by decide)
  have s2 := gmSeq_step_piv_eq 3 2 benchmarkVec ![13, 15, 15, 16] ![12, 14, 15, 15] 2 s1.2
    (by decide)
  refine ⟨gmSeq_add_period_eq 0 (by omega) hmono hmult (gmSeq_zero 3 benchmarkVec) hrange.le rfl
      (by decide),
    wordWindow_gmWord_eq_of_pivots (by omega) hmono hmult (gmSeq_zero 3 benchmarkVec) hrange.le 1
      ![1, 1, 2] (fun r ↦ ?_) _ (by decide)⟩
  fin_cases r
  · exact s0.1
  · exact s1.1
  · exact s2.1

/-- Initial vector `![15, 16, 17, 17]` of Table 1, subtable 2 (`n = 4, ℓ = 3`). -/
def subtable2Vec : Fin 4 → ℤ := ![15, 16, 17, 17]

/-- Table 1, subtable 2 (`subtable2Vec = ![15, 16, 17, 17]`, `n = 4, ℓ = 3`): row `7` is
`![10, 10, 12, 12]`, row `12` is `![6, 7, 8, 8]`, and the `12`-step period window at column `3`
starting at row `2` is `s^2 r^3 s r^6`. -/
theorem subtable2Vec_period_and_word :
    gmSeq 3 subtable2Vec 7 = ![10, 10, 12, 12] ∧
    gmSeq 3 subtable2Vec 12 = ![6, 7, 8, 8] ∧
    wordWindow (gmWord 3 subtable2Vec 3) 2 12 =
      List.replicate 2 .s ++ List.replicate 3 .r ++ [.s] ++ List.replicate 6 .r := by
  have hmono : Monotone subtable2Vec := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [subtable2Vec] at hij ⊢
  have hmult : HasMultipleOf 3 subtable2Vec := ⟨0, ⟨5, rfl⟩⟩
  have s0 := gmSeq_step_piv_eq 3 0 subtable2Vec subtable2Vec ![15, 15, 16, 16] 0 rfl (by decide)
  have s1 := gmSeq_step_piv_eq 3 1 subtable2Vec ![15, 15, 16, 16] ![14, 15, 15, 15] 1 s0.2
    (by decide)
  have s2 := gmSeq_step_piv_eq 3 2 subtable2Vec ![14, 15, 15, 15] ![13, 14, 14, 15] 3 s1.2
    (by decide)
  have s3 := gmSeq_step_piv_eq 3 3 subtable2Vec ![13, 14, 14, 15] ![12, 13, 13, 15] 3 s2.2
    (by decide)
  have s4 := gmSeq_step_piv_eq 3 4 subtable2Vec ![12, 13, 13, 15] ![12, 12, 12, 14] 0 s3.2
    (by decide)
  have s5 := gmSeq_step_piv_eq 3 5 subtable2Vec ![12, 12, 12, 14] ![11, 11, 12, 13] 2 s4.2
    (by decide)
  have s6 := gmSeq_step_piv_eq 3 6 subtable2Vec ![11, 11, 12, 13] ![10, 10, 12, 12] 2 s5.2
    (by decide)
  refine ⟨s6.2,
    gmSeq_add_period_eq 0 (by omega) hmono hmult rfl (by rw [vecRange_apply]; decide) rfl
      (by decide),
    wordWindow_gmWord_eq_of_pivots (by omega) hmono hmult s1.2 (by rw [vecRange_apply]; decide) 3
      ![3, 3, 0] (fun r ↦ ?_) _ (by decide)⟩
  fin_cases r
  · exact s2.1
  · exact s3.1
  · exact s4.1

/-- Initial vector `![15, 17, 17, 18]` of Table 1, subtable 3 (`n = 4, ℓ = 3`). -/
def subtable3Vec : Fin 4 → ℤ := ![15, 17, 17, 18]

/-- Table 1, subtable 3 (`subtable3Vec = ![15, 17, 17, 18]`, `n = 4, ℓ = 3`): row `10` is
`![8, 9, 10, 10]`, row `12` is `![6, 8, 8, 9]`, and the `12`-step period window at column `0` is
`s^2 r^6 s r^3`. -/
theorem subtable3Vec_period_and_word :
    gmSeq 3 subtable3Vec 10 = ![8, 9, 10, 10] ∧
    gmSeq 3 subtable3Vec 12 = ![6, 8, 8, 9] ∧
    wordWindow (gmWord 3 subtable3Vec 0) 0 12 =
      List.replicate 2 .s ++ List.replicate 6 .r ++ [.s] ++ List.replicate 3 .r := by
  have hmono : Monotone subtable3Vec := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [subtable3Vec] at hij ⊢
  have hmult : HasMultipleOf 3 subtable3Vec := ⟨0, ⟨5, rfl⟩⟩
  have s0 := gmSeq_step_piv_eq 3 0 subtable3Vec subtable3Vec ![15, 16, 16, 17] 0 rfl (by decide)
  have s1 := gmSeq_step_piv_eq 3 1 subtable3Vec ![15, 16, 16, 17] ![15, 15, 15, 16] 0 s0.2
    (by decide)
  have s2 := gmSeq_step_piv_eq 3 2 subtable3Vec ![15, 15, 15, 16] ![14, 14, 15, 15] 2 s1.2
    (by decide)
  have s3 := gmSeq_step_piv_eq 3 3 subtable3Vec ![14, 14, 15, 15] ![13, 13, 14, 15] 3 s2.2
    (by decide)
  have s4 := gmSeq_step_piv_eq 3 4 subtable3Vec ![13, 13, 14, 15] ![12, 12, 13, 15] 3 s3.2
    (by decide)
  have s5 := gmSeq_step_piv_eq 3 5 subtable3Vec ![12, 12, 13, 15] ![11, 12, 12, 14] 1 s4.2
    (by decide)
  have s6 := gmSeq_step_piv_eq 3 6 subtable3Vec ![11, 12, 12, 14] ![10, 11, 12, 13] 2 s5.2
    (by decide)
  have s7 := gmSeq_step_piv_eq 3 7 subtable3Vec ![10, 11, 12, 13] ![9, 10, 12, 12] 2 s6.2
    (by decide)
  have s8 := gmSeq_step_piv_eq 3 8 subtable3Vec ![9, 10, 12, 12] ![9, 9, 11, 11] 0 s7.2
    (by decide)
  have s9 := gmSeq_step_piv_eq 3 9 subtable3Vec ![9, 9, 11, 11] ![8, 9, 10, 10] 1 s8.2
    (by decide)
  refine ⟨s9.2,
    gmSeq_add_period_eq 0 (by omega) hmono hmult rfl (by rw [vecRange_apply]; decide) rfl
      (by decide),
    wordWindow_gmWord_eq_of_pivots (by omega) hmono hmult rfl (by rw [vecRange_apply]; decide) 0
      ![0, 0, 2] (fun r ↦ ?_) _ (by decide)⟩
  fin_cases r
  · exact s0.1
  · exact s1.1
  · exact s2.1

/-- Extreme `.s`-run vector `![15, 18, 18, 18]` of Table 1, subtable 4 (`n = 4, ℓ = 3`). -/
def subtable4Vec : Fin 4 → ℤ := ![15, 18, 18, 18]

/-- On `subtable4Vec = ![15, 18, 18, 18]` (`n = 4, ℓ = 3`), after one full period of `12` GM-moves
the vector equals `![6, 9, 9, 9]` and the period window at column `0` is `s^3 r^9`. -/
theorem subtable4Vec_period_and_word :
    gmSeq 3 subtable4Vec 12 = ![6, 9, 9, 9] ∧
    wordWindow (gmWord 3 subtable4Vec 0) 0 12 =
      List.replicate 3 .s ++ List.replicate 9 .r := by
  have hmono : Monotone subtable4Vec := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [subtable4Vec] at hij ⊢
  have hmult : HasMultipleOf 3 subtable4Vec := ⟨0, ⟨5, rfl⟩⟩
  have hrange : vecRange subtable4Vec ≤ 3 := by rw [vecRange_apply]; decide
  have s0 := gmSeq_step_piv_eq 3 0 subtable4Vec subtable4Vec ![15, 17, 17, 17] 0 rfl (by decide)
  have s1 := gmSeq_step_piv_eq 3 1 subtable4Vec ![15, 17, 17, 17] ![15, 16, 16, 16] 0 s0.2
    (by decide)
  have s2 := gmSeq_step_piv_eq 3 2 subtable4Vec ![15, 16, 16, 16] ![15, 15, 15, 15] 0 s1.2
    (by decide)
  refine ⟨gmSeq_add_period_eq 0 (by omega) hmono hmult (gmSeq_zero 3 subtable4Vec) hrange rfl
      (by decide),
    wordWindow_gmWord_eq_of_pivots (by omega) hmono hmult (gmSeq_zero 3 subtable4Vec) hrange 0
      ![0, 0, 0] (fun r ↦ ?_) _ (by decide)⟩
  fin_cases r
  · exact s0.1
  · exact s1.1
  · exact s2.1

/-- Common initial vector `![16, 17, 20, 20, 21]` (`n = 5`, `vecRange = 5`) for varying moduli
`ℓ ∈ {2, 3, 4, 5, 7}`. -/
def sec25Vec : Fin 5 → ℤ := ![16, 17, 20, 20, 21]

/-- Monotonicity and initial range `5` of `sec25Vec = ![16, 17, 20, 20, 21]`. -/
theorem sec25Vec_monotone_and_range : Monotone sec25Vec ∧ vecRange sec25Vec = 5 :=
  ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [sec25Vec] at hij ⊢,
   by rw [vecRange_apply]; decide⟩

/-- Trajectory and period word `W(P) = (s, r^4, s, r^4)` of `sec25Vec` for `ℓ = 2`:
`gmSeq 2 sec25Vec 5 = ![14, 14, 15, 15, 16]` is the first term of range at most `2`,
`gmSeq 2 sec25Vec 15 = ![6, 6, 7, 7, 8]`, `gmSeq 2 sec25Vec 17 = ![4, 5, 5, 6, 6]`, and the
`10`-step period window at column `1` starting at step `5` is `s r^4 s r^4`. -/
theorem sec25Vec_ell_two :
    (∀ j < 5, 2 < vecRange (gmSeq 2 sec25Vec j)) ∧
    gmSeq 2 sec25Vec 5 = ![14, 14, 15, 15, 16] ∧ vecRange (gmSeq 2 sec25Vec 5) = 2 ∧
    gmSeq 2 sec25Vec 15 = ![6, 6, 7, 7, 8] ∧ gmSeq 2 sec25Vec 17 = ![4, 5, 5, 6, 6] ∧
    wordWindow (gmWord 2 sec25Vec 1) 5 10 =
      [.s] ++ List.replicate 4 .r ++ [.s] ++ List.replicate 4 .r := by
  have s0 := gmSeq_step_piv_eq 2 0 sec25Vec sec25Vec ![16, 16, 19, 19, 20] 0 rfl (by decide)
  have s1 := gmSeq_step_piv_eq 2 1 sec25Vec ![16, 16, 19, 19, 20] ![15, 16, 18, 18, 19] 1 s0.2
    (by decide)
  have s2 := gmSeq_step_piv_eq 2 2 sec25Vec ![15, 16, 18, 18, 19] ![14, 16, 17, 17, 18] 1 s1.2
    (by decide)
  have s3 := gmSeq_step_piv_eq 2 3 sec25Vec ![14, 16, 17, 17, 18] ![14, 15, 16, 16, 17] 0 s2.2
    (by decide)
  have s4 := gmSeq_step_piv_eq 2 4 sec25Vec ![14, 15, 16, 16, 17] ![14, 14, 15, 15, 16] 0 s3.2
    (by decide)
  have s5 := gmSeq_step_piv_eq 2 5 sec25Vec ![14, 14, 15, 15, 16] ![13, 14, 14, 14, 15] 1 s4.2
    (by decide)
  have s6 := gmSeq_step_piv_eq 2 6 sec25Vec ![13, 14, 14, 14, 15] ![12, 13, 13, 14, 14] 3 s5.2
    (by decide)
  have hmult : HasMultipleOf 2 sec25Vec := ⟨0, ⟨8, rfl⟩⟩
  have hr5 : vecRange (gmSeq 2 sec25Vec 5) = 2 := by rw [s4.2, vecRange_apply]; decide
  refine ⟨fun j hj ↦ ?_, s4.2, hr5,
    gmSeq_add_period_eq 5 (by omega) sec25Vec_monotone_and_range.1 hmult s4.2
      (by rw [vecRange_apply]; decide) rfl (by decide),
    gmSeq_add_period_eq 7 (by omega) sec25Vec_monotone_and_range.1 hmult s6.2
      (by rw [vecRange_apply]; decide) rfl (by decide),
    wordWindow_gmWord_eq_of_pivots (by omega) sec25Vec_monotone_and_range.1 hmult s4.2
      (by rw [vecRange_apply]; decide) 1 ![1, 3] (fun r ↦ ?_) _ (by decide)⟩
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · rw [gmSeq_zero, sec25Vec_monotone_and_range.2]; omega
    · rw [s0.2, vecRange_apply]; decide
    · rw [s1.2, vecRange_apply]; decide
    · rw [s2.2, vecRange_apply]; decide
    · rw [s3.2, vecRange_apply]; decide
  · fin_cases r
    · exact s5.1
    · exact s6.1

/-- Trajectory and period word `W(P) = (s^2, r^3, s, r^9)` of `sec25Vec` for `ℓ = 3`:
`gmSeq 3 sec25Vec 7 = ![12, 13, 13, 13, 15]` is the first term of range at most `3` (with
`vecRange (gmSeq 3 sec25Vec 1) = 6`), `gmSeq 3 sec25Vec 22 = ![0, 1, 1, 1, 3]`, and the `15`-step
period window at column `3` starting at step `8` is `s^2 r^3 s r^9`. -/
theorem sec25Vec_ell_three :
    vecRange (gmSeq 3 sec25Vec 1) = 6 ∧ (∀ j < 7, 3 < vecRange (gmSeq 3 sec25Vec j)) ∧
    gmSeq 3 sec25Vec 7 = ![12, 13, 13, 13, 15] ∧ vecRange (gmSeq 3 sec25Vec 7) = 3 ∧
    gmSeq 3 sec25Vec 22 = ![0, 1, 1, 1, 3] ∧
    wordWindow (gmWord 3 sec25Vec 3) 8 15 =
      List.replicate 2 .s ++ List.replicate 3 .r ++ [.s] ++ List.replicate 9 .r := by
  have s0 := gmSeq_step_piv_eq 3 0 sec25Vec sec25Vec ![15, 16, 19, 19, 21] 4 rfl (by decide)
  have s1 := gmSeq_step_piv_eq 3 1 sec25Vec ![15, 16, 19, 19, 21] ![15, 15, 18, 18, 20] 0 s0.2
    (by decide)
  have s2 := gmSeq_step_piv_eq 3 2 sec25Vec ![15, 15, 18, 18, 20] ![14, 15, 17, 17, 19] 1 s1.2
    (by decide)
  have s3 := gmSeq_step_piv_eq 3 3 sec25Vec ![14, 15, 17, 17, 19] ![13, 15, 16, 16, 18] 1 s2.2
    (by decide)
  have s4 := gmSeq_step_piv_eq 3 4 sec25Vec ![13, 15, 16, 16, 18] ![12, 15, 15, 15, 17] 1 s3.2
    (by decide)
  have s5 := gmSeq_step_piv_eq 3 5 sec25Vec ![12, 15, 15, 15, 17] ![12, 14, 14, 14, 16] 0 s4.2
    (by decide)
  have s6 := gmSeq_step_piv_eq 3 6 sec25Vec ![12, 14, 14, 14, 16] ![12, 13, 13, 13, 15] 0 s5.2
    (by decide)
  have s7 := gmSeq_step_piv_eq 3 7 sec25Vec ![12, 13, 13, 13, 15] ![12, 12, 12, 12, 14] 0 s6.2
    (by decide)
  have s8 := gmSeq_step_piv_eq 3 8 sec25Vec ![12, 12, 12, 12, 14] ![11, 11, 11, 12, 13] 3 s7.2
    (by decide)
  have s9 := gmSeq_step_piv_eq 3 9 sec25Vec ![11, 11, 11, 12, 13] ![10, 10, 10, 12, 12] 3 s8.2
    (by decide)
  have s10 := gmSeq_step_piv_eq 3 10 sec25Vec ![10, 10, 10, 12, 12] ![9, 9, 9, 11, 12] 4 s9.2
    (by decide)
  have hmult : HasMultipleOf 3 sec25Vec := ⟨4, ⟨7, rfl⟩⟩
  have hr1 : vecRange (gmSeq 3 sec25Vec 1) = 6 := by rw [s0.2, vecRange_apply]; decide
  have hr7 : vecRange (gmSeq 3 sec25Vec 7) = 3 := by rw [s6.2, vecRange_apply]; decide
  refine ⟨hr1, fun j hj ↦ ?_, s6.2, hr7,
    gmSeq_add_period_eq 7 (by omega) sec25Vec_monotone_and_range.1 hmult s6.2
      (by rw [vecRange_apply]; decide) rfl (by decide),
    wordWindow_gmWord_eq_of_pivots (by omega) sec25Vec_monotone_and_range.1 hmult s7.2
      (by rw [vecRange_apply]; decide) 3 ![3, 3, 4] (fun r ↦ ?_) _ (by decide)⟩
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [gmSeq_zero, sec25Vec_monotone_and_range.2]; omega
    · rw [hr1]; omega
    · rw [s1.2, vecRange_apply]; decide
    · rw [s2.2, vecRange_apply]; decide
    · rw [s3.2, vecRange_apply]; decide
    · rw [s4.2, vecRange_apply]; decide
    · rw [s5.2, vecRange_apply]; decide
  · fin_cases r
    · exact s8.1
    · exact s9.1
    · exact s10.1

/-- Trajectory and period word `W(P) = (s^3, r^8, s, r^8)` of `sec25Vec` for `ℓ = 4`: the first
term with range at most `4` is step `1` (`![16, 16, 19, 19, 20]`, `vecRange = 4`), step `2` is
`![15, 16, 18, 18, 19]`, step `22` is `![-1, 0, 2, 2, 3]`, and the `20`-step period window at
column `1` starting at step `1` is `s^3 r^8 s r^8`. -/
theorem sec25Vec_ell_four :
    4 < vecRange (gmSeq 4 sec25Vec 0) ∧ gmSeq 4 sec25Vec 1 = ![16, 16, 19, 19, 20] ∧
    vecRange (gmSeq 4 sec25Vec 1) = 4 ∧ gmSeq 4 sec25Vec 2 = ![15, 16, 18, 18, 19] ∧
    gmSeq 4 sec25Vec 22 = ![-1, 0, 2, 2, 3] ∧
    wordWindow (gmWord 4 sec25Vec 1) 1 20 =
      List.replicate 3 .s ++ List.replicate 8 .r ++ [.s] ++ List.replicate 8 .r := by
  have hmult : HasMultipleOf 4 sec25Vec := ⟨0, ⟨4, rfl⟩⟩
  have s0 := gmSeq_step_piv_eq 4 0 sec25Vec sec25Vec ![16, 16, 19, 19, 20] 0 rfl (by decide)
  have s1 := gmSeq_step_piv_eq 4 1 sec25Vec ![16, 16, 19, 19, 20] ![15, 16, 18, 18, 19] 1 s0.2
    (by decide)
  have s2 := gmSeq_step_piv_eq 4 2 sec25Vec ![15, 16, 18, 18, 19] ![14, 16, 17, 17, 18] 1 s1.2
    (by decide)
  have s3 := gmSeq_step_piv_eq 4 3 sec25Vec ![14, 16, 17, 17, 18] ![13, 16, 16, 16, 17] 1 s2.2
    (by decide)
  have s4 := gmSeq_step_piv_eq 4 4 sec25Vec ![13, 16, 16, 16, 17] ![12, 15, 15, 16, 16] 3 s3.2
    (by decide)
  refine ⟨by rw [gmSeq_zero, sec25Vec_monotone_and_range.2]; omega, s0.2,
    by rw [s0.2, vecRange_apply]; decide, s1.2,
    gmSeq_add_period_eq 2 (by omega) sec25Vec_monotone_and_range.1 hmult s1.2
      (by rw [vecRange_apply]; decide) rfl (by decide),
    wordWindow_gmWord_eq_of_pivots (by omega) sec25Vec_monotone_and_range.1 hmult s0.2
      (by rw [vecRange_apply]; decide) 1 ![1, 1, 1, 3] (fun r ↦ ?_) _ (by decide)⟩
  fin_cases r
  · exact s1.1
  · exact s2.1
  · exact s3.1
  · exact s4.1

/-- Trajectories and period words `W(P)` of `sec25Vec` for `ℓ = 5` and `ℓ = 7`: since
`vecRange sec25Vec = 5`, periodicity applies at `j = 0`, giving `gmSeq 5 sec25Vec 25 =
![-4, -3, 0, 0, 1]` with `W(P) = s^3 r^5 s r^{10} s r^5` and `gmSeq 7 sec25Vec 35 =
![-12, -11, -8, -8, -7]` with `W(P) = s^3 r^7 s r^7 s^3 r^{14}`. -/
theorem sec25Vec_ell_five_and_seven :
    gmSeq 5 sec25Vec 25 = ![-4, -3, 0, 0, 1] ∧
    wordWindow (gmWord 5 sec25Vec 1) 2 25 =
      List.replicate 3 .s ++ List.replicate 5 .r ++ [.s] ++ List.replicate 10 .r ++
        [.s] ++ List.replicate 5 .r ∧
    gmSeq 7 sec25Vec 35 = ![-12, -11, -8, -8, -7] ∧
    wordWindow (gmWord 7 sec25Vec 3) 6 35 =
      List.replicate 3 .s ++ List.replicate 7 .r ++ [.s] ++ List.replicate 7 .r ++
        List.replicate 3 .s ++ List.replicate 14 .r := by
  rcases sec25Vec_monotone_and_range with ⟨hmono, hr⟩
  have hm5 : HasMultipleOf 5 sec25Vec := ⟨2, ⟨4, rfl⟩⟩
  have hm7 : HasMultipleOf 7 sec25Vec := ⟨4, ⟨3, rfl⟩⟩
  have a0 := gmSeq_step_piv_eq 5 0 sec25Vec sec25Vec ![15, 16, 19, 20, 20] 3 rfl (by decide)
  have a1 := gmSeq_step_piv_eq 5 1 sec25Vec ![15, 16, 19, 20, 20] ![15, 15, 18, 19, 19] 0 a0.2
    (by decide)
  have a2 := gmSeq_step_piv_eq 5 2 sec25Vec ![15, 15, 18, 19, 19] ![14, 15, 17, 18, 18] 1 a1.2
    (by decide)
  have a3 := gmSeq_step_piv_eq 5 3 sec25Vec ![14, 15, 17, 18, 18] ![13, 15, 16, 17, 17] 1 a2.2
    (by decide)
  have a4 := gmSeq_step_piv_eq 5 4 sec25Vec ![13, 15, 16, 17, 17] ![12, 15, 15, 16, 16] 1 a3.2
    (by decide)
  have a5 := gmSeq_step_piv_eq 5 5 sec25Vec ![12, 15, 15, 16, 16] ![11, 14, 15, 15, 15] 2 a4.2
    (by decide)
  have a6 := gmSeq_step_piv_eq 5 6 sec25Vec ![11, 14, 15, 15, 15] ![10, 13, 14, 14, 15] 4 a5.2
    (by decide)
  have b0 := gmSeq_step_piv_eq 7 0 sec25Vec sec25Vec ![15, 16, 19, 19, 21] 4 rfl (by decide)
  have b1 := gmSeq_step_piv_eq 7 1 sec25Vec ![15, 16, 19, 19, 21] ![14, 15, 18, 18, 21] 4 b0.2
    (by decide)
  have b2 := gmSeq_step_piv_eq 7 2 sec25Vec ![14, 15, 18, 18, 21] ![14, 14, 17, 17, 20] 0 b1.2
    (by decide)
  have b3 := gmSeq_step_piv_eq 7 3 sec25Vec ![14, 14, 17, 17, 20] ![13, 14, 16, 16, 19] 1 b2.2
    (by decide)
  have b4 := gmSeq_step_piv_eq 7 4 sec25Vec ![13, 14, 16, 16, 19] ![12, 14, 15, 15, 18] 1 b3.2
    (by decide)
  have b5 := gmSeq_step_piv_eq 7 5 sec25Vec ![12, 14, 15, 15, 18] ![11, 14, 14, 14, 17] 1 b4.2
    (by decide)
  have b6 := gmSeq_step_piv_eq 7 6 sec25Vec ![11, 14, 14, 14, 17] ![10, 13, 13, 14, 16] 3 b5.2
    (by decide)
  have b7 := gmSeq_step_piv_eq 7 7 sec25Vec ![10, 13, 13, 14, 16] ![9, 12, 12, 14, 15] 3 b6.2
    (by decide)
  have b8 := gmSeq_step_piv_eq 7 8 sec25Vec ![9, 12, 12, 14, 15] ![8, 11, 11, 14, 14] 3 b7.2
    (by decide)
  have b9 := gmSeq_step_piv_eq 7 9 sec25Vec ![8, 11, 11, 14, 14] ![7, 10, 10, 13, 14] 4 b8.2
    (by decide)
  have b10 := gmSeq_step_piv_eq 7 10 sec25Vec ![7, 10, 10, 13, 14] ![7, 9, 9, 12, 13] 0 b9.2
    (by decide)
  have b11 := gmSeq_step_piv_eq 7 11 sec25Vec ![7, 9, 9, 12, 13] ![7, 8, 8, 11, 12] 0 b10.2
    (by decide)
  have b12 := gmSeq_step_piv_eq 7 12 sec25Vec ![7, 8, 8, 11, 12] ![7, 7, 7, 10, 11] 0 b11.2
    (by decide)
  refine ⟨gmSeq_add_period_eq 0 (by omega) hmono hm5 (gmSeq_zero 5 sec25Vec) (by omega) rfl
      (by decide),
    wordWindow_gmWord_eq_of_pivots (by omega) hmono hm5 a1.2 (by rw [vecRange_apply]; decide) 1
      ![1, 1, 1, 2, 4] (fun r ↦ ?_) _ (by decide),
    gmSeq_add_period_eq 0 (by omega) hmono hm7 (gmSeq_zero 7 sec25Vec) (by omega) rfl
      (by decide),
    wordWindow_gmWord_eq_of_pivots (by omega) hmono hm7 b5.2 (by rw [vecRange_apply]; decide) 3
      ![3, 3, 3, 4, 0, 0, 0] (fun r ↦ ?_) _ (by decide)⟩
  · fin_cases r
    · exact a2.1
    · exact a3.1
    · exact a4.1
    · exact a5.1
    · exact a6.1
  · fin_cases r
    · exact b6.1
    · exact b7.1
    · exact b8.1
    · exact b9.1
    · exact b10.1
    · exact b11.1
    · exact b12.1

end Papers.arxiv_2311_03257
