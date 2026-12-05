module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Arpino, Daniil Dmitriev, Nicolo
   Grometto, "Greedy Heuristics and Linear Relaxations for the Random Hitting Set Problem",
   arXiv:2305.05565 (v1), https://arxiv.org/abs/2305.05565v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05565.GreedyDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2305_05565.VarianceConcentration

/-!
# Counterexample to the Stretched-Exponential Greedy Ratio Bound

Refutation of the stretched-exponential tail rate `1 - exp (-√n)` claimed in `\label{thm:greedy}`
(`arXiv:2305.05565v1`, Section 5) for `valGr A ≤ C * valIP A`. Under `m(n) = ⌈n^{1/4}⌉₊`,
`p(n) = 1 / 2`, and `δ = 1 / 4 < 1 / 2` (`IsBernoulliHSRegime`), for any `C > 0` we plant a
`3`-column hitting set and `L := ⌈3 * C⌉₊ + 3` ternary trap columns forcing `valIP A ≤ 3` and
`L < valGr A` on a high-probability random-column event, yielding failure probability at least
`(1 / 2) ^ ((L + 3) * m + 1) > exp (-√n)` eventually, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_05565.mQuarterCounterWitness`,
  `Papers.arxiv_2305_05565.pHalfCounterWitness`,
  `Papers.arxiv_2305_05565.isBernoulliHSRegime_counterWitness`,
  `Papers.arxiv_2305_05565.exists_bernoulliHSRegime_not_greedy_ratio_stretched_exp`

## Source correspondence & errata

- `arXiv:2305.05565v1`, Section 5 (`\label{thm:greedy}`, `main.tex:713-718`): the `1 - exp (-√n)`
  rate fails for `m(n) = ⌈n^{1/4}⌉₊`, `p(n) = 1 / 2`, `δ = 1 / 4`
  (`exists_bernoulliHSRegime_not_greedy_ratio_stretched_exp`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace Papers.arxiv_2305_05565

/-! ### Section 1: Polynomial-Aspect Counterexample Schedule -/

section CounterWitnessSchedule

/-- Row-count schedule `m(n) = ⌈n^{1/4}⌉₊` witnessing failure of the `1 - exp (-√n)` tail. -/
noncomputable def mQuarterCounterWitness (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / 4 : ℝ)⌉₊

theorem mQuarterCounterWitness_def (n : ℕ) :
    mQuarterCounterWitness n = ⌈(n : ℝ) ^ (1 / 4 : ℝ)⌉₊ := by rfl

/-- Constant edge-probability schedule `p(n) = 1 / 2` in `unitInterval`. -/
noncomputable def pHalfCounterWitness (_ : ℕ) : unitInterval :=
  ⟨1 / 2, by constructor <;> norm_num⟩

theorem pHalfCounterWitness_def :
    pHalfCounterWitness =
      fun _ : ℕ ↦ (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval) := by rfl

@[simp]
theorem pHalfCounterWitness_apply (n : ℕ) : (pHalfCounterWitness n : ℝ) = 1 / 2 := by rfl

/-- The witness `(mQuarterCounterWitness, pHalfCounterWitness, 1 / 4)` lies in
`IsBernoulliHSRegime` with `1 / 4 < 1 / 2`. -/
theorem isBernoulliHSRegime_counterWitness :
    IsBernoulliHSRegime mQuarterCounterWitness pHalfCounterWitness (1 / 4) ∧
      (1 / 4 : ℝ) < 1 / 2 := by
  rw [isBernoulliHSRegime_def]
  refine ⟨⟨⟨1 / 4, by norm_num, 2, by norm_num, ?_⟩, by norm_num [Set.mem_Ioo], ?_⟩, by norm_num⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ mQuarterCounterWitness n := Nat.le_ceil _
    have h2 : (mQuarterCounterWitness n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have h4 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    exact ⟨by nlinarith, by linarith⟩
  · filter_upwards [Filter.eventually_ge_atTop 16] with n hn
    have h16 : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have h2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      h16.le.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num))
    simp only [pHalfCounterWitness_apply, le_refl, and_true]
    exact one_div_le_one_div_of_le (by norm_num) h2

end CounterWitnessSchedule

/-! ### Section 2: Planted 3-Column Cover and `L`-Ternary Trap Combinatorics -/

section PlantedConstruction

private def plantedRowC (L q i : ℕ) : ℕ := i / (3 ^ L * q)
private def plantedRowB (L q i : ℕ) : ℕ := (i / q) % 3 ^ L
private def plantedRowR (q i : ℕ) : ℕ := i % q

private lemma plantedRowC_lt {L q i : ℕ} (hi : i < 3 * 3 ^ L * q) : plantedRowC L q i < 3 := by
  rw [plantedRowC]; exact Nat.div_lt_of_lt_mul (by linarith)

private lemma plantedRowB_lt (L : ℕ) {q : ℕ} (i : ℕ) : plantedRowB L q i < 3 ^ L :=
  Nat.mod_lt _ (pow_pos (by norm_num) L)

private lemma encodeRow_lt {L m q : ℕ} (hm : 3 * 3 ^ L * q ≤ m) (c : Fin 3)
    (b : Fin (3 ^ L)) (r : Fin q) : (c.val * 3 ^ L + b.val) * q + r.val < m := by
  have hc : c.val ≤ 2 := Nat.le_of_lt_succ c.isLt
  have hb : b.val < 3 ^ L := b.isLt
  have hmul : (c.val * 3 ^ L + b.val + 1) * q ≤ 3 * 3 ^ L * q :=
    Nat.mul_le_mul_right q (by nlinarith)
  exact (Nat.add_lt_add_left r.isLt _).trans_le (by linarith)

private def encodeRow (L m q : ℕ) (hm : 3 * 3 ^ L * q ≤ m) (c : Fin 3)
    (b : Fin (3 ^ L)) (r : Fin q) : Fin m :=
  ⟨(c.val * 3 ^ L + b.val) * q + r.val, encodeRow_lt hm c b r⟩

private lemma encodeRow_div_q {L m q : ℕ} (hm : 3 * 3 ^ L * q ≤ m) (c : Fin 3)
    (b : Fin (3 ^ L)) (r : Fin q) :
    (encodeRow L m q hm c b r).val / q = c.val * 3 ^ L + b.val := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) r.isLt
  simp only [encodeRow]
  rw [Nat.mul_comm _ q, Nat.mul_add_div hq, Nat.div_eq_of_lt r.isLt, add_zero]

private lemma plantedRowC_encodeRow {L m q : ℕ} (hm : 3 * 3 ^ L * q ≤ m) (c : Fin 3)
    (b : Fin (3 ^ L)) (r : Fin q) : plantedRowC L q (encodeRow L m q hm c b r).val = c.val := by
  rw [plantedRowC, Nat.mul_comm (3 ^ L) q, ← Nat.div_div_eq_div_mul, encodeRow_div_q hm c b r,
    Nat.mul_comm c.val (3 ^ L), Nat.mul_add_div (pow_pos (by norm_num) L),
    Nat.div_eq_of_lt b.isLt, add_zero]

private lemma plantedRowB_encodeRow {L m q : ℕ} (hm : 3 * 3 ^ L * q ≤ m) (c : Fin 3)
    (b : Fin (3 ^ L)) (r : Fin q) : plantedRowB L q (encodeRow L m q hm c b r).val = b.val := by
  rw [plantedRowB, encodeRow_div_q hm c b r, Nat.mul_comm c.val (3 ^ L), Nat.mul_add_mod,
    Nat.mod_eq_of_lt b.isLt]

private lemma encodeRow_injective {L m q : ℕ} (hm : 3 * 3 ^ L * q ≤ m) :
    Function.Injective (fun x : (Fin 3 × Fin (3 ^ L)) × Fin q ↦
      encodeRow L m q hm x.1.1 x.1.2 x.2) := by
  intro ⟨⟨c₁, b₁⟩, r₁⟩ ⟨⟨c₂, b₂⟩, r₂⟩ h
  have hc : c₁ = c₂ := Fin.ext (by
    simpa [plantedRowC_encodeRow] using congrArg (fun i : Fin m ↦ plantedRowC L q i.val) h)
  have hb : b₁ = b₂ := Fin.ext (by
    simpa [plantedRowB_encodeRow] using congrArg (fun i : Fin m ↦ plantedRowB L q i.val) h)
  have hr : r₁ = r₂ := Fin.ext (by
    have hR := congrArg (fun i : Fin m ↦ plantedRowR q i.val) h
    simpa [plantedRowR, encodeRow, Nat.mul_comm _ q, Nat.mul_add_mod, Nat.mod_eq_of_lt r₁.isLt,
      Nat.mod_eq_of_lt r₂.isLt] using hR)
  subst hc; subst hb; subst hr; rfl

private lemma eq_encodeRow_of_lt {L m q : ℕ} (hq : 0 < q) (hm : 3 * 3 ^ L * q ≤ m)
    {i : Fin m} (hi : i.val < 3 * 3 ^ L * q) :
    encodeRow L m q hm ⟨plantedRowC L q i.val, plantedRowC_lt hi⟩
      ⟨plantedRowB L q i.val, plantedRowB_lt L i.val⟩ ⟨plantedRowR q i.val, Nat.mod_lt _ hq⟩ =
      i := by
  apply Fin.ext
  change (plantedRowC L q i.val * 3 ^ L + plantedRowB L q i.val) * q + plantedRowR q i.val = i.val
  have hCB : plantedRowC L q i.val * 3 ^ L + plantedRowB L q i.val = i.val / q := by
    rw [plantedRowC, plantedRowB, Nat.mul_comm (3 ^ L) q, ← Nat.div_div_eq_div_mul,
      Nat.mul_comm (i.val / q / 3 ^ L) (3 ^ L)]
    exact Nat.div_add_mod (i.val / q) (3 ^ L)
  rw [hCB, plantedRowR, Nat.mul_comm (i.val / q) q]; exact Nat.div_add_mod i.val q

private lemma card_filter_body {L m q : ℕ} (hq : 0 < q) (hm : 3 * 3 ^ L * q ≤ m)
    (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (Finset.univ.filter fun i : Fin m ↦
        i.val < 3 * 3 ^ L * q ∧ P (plantedRowC L q i.val) (plantedRowB L q i.val)).card =
      (Finset.univ.filter fun cb : Fin 3 × Fin (3 ^ L) ↦ P cb.1.val cb.2.val).card * q := by
  classical
  let emb : (Fin 3 × Fin (3 ^ L)) × Fin q ↪ Fin m :=
    ⟨fun x ↦ encodeRow L m q hm x.1.1 x.1.2 x.2, encodeRow_injective hm⟩
  have hmap : Finset.univ.filter (fun i : Fin m ↦
      i.val < 3 * 3 ^ L * q ∧ P (plantedRowC L q i.val) (plantedRowB L q i.val)) =
      ((Finset.univ.filter fun cb : Fin 3 × Fin (3 ^ L) ↦ P cb.1.val cb.2.val) ×ˢ
        (Finset.univ : Finset (Fin q))).map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_product,
      Prod.exists, emb]
    refine ⟨fun ⟨hi, hP⟩ ↦ ⟨_, _, _, by simpa using hP, eq_encodeRow_of_lt hq hm hi⟩,
      fun ⟨c, b, r, hP, heq⟩ ↦ heq ▸ ⟨encodeRow_lt le_rfl c b r, by
        simpa [plantedRowC_encodeRow, plantedRowB_encodeRow] using hP⟩⟩
  rw [hmap, Finset.card_map, Finset.card_product, Finset.card_fin]

private lemma card_filter_body_right {L m q : ℕ} (hq : 0 < q) (hm : 3 * 3 ^ L * q ≤ m)
    (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : Fin m ↦
        i.val < 3 * 3 ^ L * q ∧ P (plantedRowB L q i.val)).card =
      3 * (Finset.univ.filter fun b : Fin (3 ^ L) ↦ P b.val).card * q := by
  rw [card_filter_body hq hm (fun _ b ↦ P b)]
  have heq : (Finset.univ.filter fun cb : Fin 3 × Fin (3 ^ L) ↦ P cb.2.val) =
      (Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ.filter fun b : Fin (3 ^ L) ↦ P b.val) := by
    ext ⟨c, b⟩; simp
  rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_body_col {L m q c₀ : ℕ} (hq : 0 < q) (hm : 3 * 3 ^ L * q ≤ m)
    (hc₀ : c₀ < 3) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : Fin m ↦
        i.val < 3 * 3 ^ L * q ∧ plantedRowC L q i.val = c₀ ∧ P (plantedRowB L q i.val)).card =
      (Finset.univ.filter fun b : Fin (3 ^ L) ↦ P b.val).card * q := by
  rw [card_filter_body hq hm (fun c b ↦ c = c₀ ∧ P b)]
  have heq : (Finset.univ.filter fun cb : Fin 3 × Fin (3 ^ L) ↦ cb.1.val = c₀ ∧ P cb.2.val) =
      ({⟨c₀, hc₀⟩} : Finset (Fin 3)) ×ˢ (Finset.univ.filter fun b : Fin (3 ^ L) ↦ P b.val) := by
    ext ⟨c, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, Fin.ext_iff]
  rw [heq, Finset.card_product, Finset.card_singleton, one_mul]

private lemma card_filter_tail {L m q : ℕ} (hq : 0 < q) (hm : 3 * 3 ^ L * q ≤ m) :
    (Finset.univ.filter fun i : Fin m ↦ 3 * 3 ^ L * q ≤ i.val).card = m - 3 * 3 ^ L * q := by
  have hbody := card_filter_body hq hm (fun _ _ ↦ True)
  simp only [and_true, Finset.filter_true, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] at hbody
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun i ↦ i.val < 3 * 3 ^ L * q)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at hpart
  omega

private lemma card_filter_dvd_pow_three {L t : ℕ} (ht : t ≤ L) :
    (Finset.univ.filter fun b : Fin (3 ^ L) ↦ 3 ^ t ∣ b.val).card = 3 ^ (L - t) := by
  have hmul_eq : 3 ^ t * 3 ^ (L - t) = 3 ^ L := by rw [← pow_add, Nat.add_sub_of_le ht]
  let emb : Fin (3 ^ (L - t)) ↪ Fin (3 ^ L) :=
    ⟨fun k ↦ ⟨3 ^ t * k.val,
        hmul_eq ▸ Nat.mul_lt_mul_of_pos_left k.isLt (pow_pos (by norm_num) t)⟩,
      fun _ _ h ↦ Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) t)
        (congrArg Fin.val h))⟩
  have hmap : (Finset.univ.filter fun b : Fin (3 ^ L) ↦ 3 ^ t ∣ b.val) =
      (Finset.univ : Finset (Fin (3 ^ (L - t)))).map emb := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k, Nat.lt_of_mul_lt_mul_left (a := 3 ^ t)
        (by rw [← hk, hmul_eq]; exact b.isLt)⟩, Fin.ext hk.symm⟩,
      fun ⟨k, h⟩ ↦ ⟨k.val, (congrArg Fin.val h).symm⟩⟩
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_trap_body {L t : ℕ} (ht : t < L) :
    3 * (Finset.univ.filter fun b : Fin (3 ^ L) ↦
        3 ^ t ∣ b.val ∧ ¬ 3 ^ (t + 1) ∣ b.val).card = 2 * 3 ^ (L - t) := by
  have hsdiff : (Finset.univ.filter fun b : Fin (3 ^ L) ↦
        3 ^ t ∣ b.val ∧ ¬ 3 ^ (t + 1) ∣ b.val) =
      (Finset.univ.filter fun b : Fin (3 ^ L) ↦ 3 ^ t ∣ b.val) \
        (Finset.univ.filter fun b : Fin (3 ^ L) ↦ 3 ^ (t + 1) ∣ b.val) := by ext b; simp
  have hsub : (Finset.univ.filter fun b : Fin (3 ^ L) ↦ 3 ^ (t + 1) ∣ b.val) ⊆
      (Finset.univ.filter fun b : Fin (3 ^ L) ↦ 3 ^ t ∣ b.val) := fun b hb ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact dvd_trans (pow_dvd_pow 3 (Nat.le_succ t)) hb
  rw [hsdiff, Finset.card_sdiff_of_subset hsub, card_filter_dvd_pow_three ht.le,
    card_filter_dvd_pow_three ht]
  have hpow : 3 ^ (L - t) = 3 * 3 ^ (L - t.succ) := by
    rw [Nat.succ_eq_add_one, show L - t = (L - (t + 1)) + 1 by omega, pow_succ']
  rw [hpow]; omega

private def plantedEntry (L q j i : ℕ) : Fin 2 :=
  if j < 3 then
    if (i < 3 * 3 ^ L * q ∧ plantedRowC L q i = j) ∨ (3 * 3 ^ L * q ≤ i ∧ j = 0) then 1 else 0
  else if j < L + 3 then
    let t := j - 3
    if (i < 3 * 3 ^ L * q ∧ 3 ^ t ∣ plantedRowB L q i ∧ ¬ 3 ^ (t + 1) ∣ plantedRowB L q i) ∨
        (t = 0 ∧ 3 * 3 ^ L * q ≤ i) then 1 else 0
  else 0

private lemma plantedEntry_cover_eq_one_iff {L q j i : ℕ} (hj : j < 3) :
    plantedEntry L q j i = 1 ↔
      (i < 3 * 3 ^ L * q ∧ plantedRowC L q i = j) ∨ (3 * 3 ^ L * q ≤ i ∧ j = 0) := by
  simp only [plantedEntry, hj, ↓reduceIte]; split_ifs with h <;> simp [h]

private lemma plantedEntry_trap_eq_one_iff {L q t i : ℕ} (ht : t < L) :
    plantedEntry L q (3 + t) i = 1 ↔
      (i < 3 * 3 ^ L * q ∧ 3 ^ t ∣ plantedRowB L q i ∧ ¬ 3 ^ (t + 1) ∣ plantedRowB L q i) ∨
        (t = 0 ∧ 3 * 3 ^ L * q ≤ i) := by
  simp only [plantedEntry, show ¬ (3 + t < 3) by omega, show 3 + t < L + 3 by omega,
    show 3 + t - 3 = t by omega, ↓reduceIte]
  split_ifs with h <;> simp [h]

private def IsPlanted (L m n q : ℕ) (A : Matrix (Fin m) (Fin n) (Fin 2)) : Prop :=
  ∀ j : Fin n, j.val < L + 3 → ∀ i : Fin m, A i j = plantedEntry L q j.val i.val

private def uTarget (L m q t : ℕ) : Finset (Fin m) :=
  if t = 0 then Finset.univ
  else Finset.univ.filter fun i : Fin m ↦
    i.val < 3 * 3 ^ L * q ∧ 3 ^ t ∣ plantedRowB L q i.val

private lemma uTarget_nonempty {L m q t : ℕ} (hq : 0 < q) (hm : 3 * 3 ^ L * q ≤ m) :
    (uTarget L m q t).Nonempty := by
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm
  refine ⟨⟨0, hm_pos⟩, ?_⟩
  by_cases ht : t = 0
  · simp [uTarget, ht]
  · rw [uTarget, ite_eq_right_iff.mpr (fun h ↦ absurd h ht), Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by positivity, by simp [plantedRowB]⟩

private lemma card_uTarget {L m q t : ℕ} (hq : 0 < q) (hm : 3 * 3 ^ L * q ≤ m) (ht : t < L) :
    (uTarget L m q t).card = if t = 0 then m else 3 * 3 ^ (L - t) * q := by
  by_cases ht0 : t = 0
  · simp [uTarget, ht0]
  · simp only [uTarget, ht0, ↓reduceIte]
    rw [card_filter_body_right hq hm (fun b ↦ 3 ^ t ∣ b), card_filter_dvd_pow_three ht.le]

private lemma uTarget_sdiff_trap {L m n q t : ℕ} (ht : t < L) (hn : L + 3 ≤ n)
    {A : Matrix (Fin m) (Fin n) (Fin 2)} (hA : IsPlanted L m n q A) :
    uTarget L m q t \ inclusionSet A ⟨3 + t, by omega⟩ = uTarget L m q (t + 1) := by
  have hcol : ∀ i : Fin m, A i ⟨3 + t, by omega⟩ = plantedEntry L q (3 + t) i.val :=
    hA ⟨3 + t, by omega⟩ (by dsimp; omega)
  ext i
  simp only [Finset.mem_sdiff, mem_inclusionSet_iff, hcol, plantedEntry_trap_eq_one_iff ht]
  by_cases ht0 : t = 0
  · subst ht0
    simp only [uTarget, ↓reduceIte, Finset.mem_univ, true_and, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, Finset.mem_filter, pow_zero, one_dvd]
    omega
  · simp only [uTarget, ht0, Nat.succ_ne_zero t, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨⟨hi, hdiv⟩, hnot⟩ ↦ ⟨hi, by_contra fun hnot1 ↦ hnot (Or.inl ⟨hi, hdiv, hnot1⟩)⟩,
      fun ⟨hi, hdiv1⟩ ↦ ⟨⟨hi, dvd_trans (pow_dvd_pow 3 (Nat.le_succ t)) hdiv1⟩, fun h ↦
        h.elim (fun h1 ↦ h1.2.2 hdiv1) (fun h2 ↦ False.elim h2.1)⟩⟩

private lemma isIPFeasible_and_valIP_le_three_of_isPlanted {L m n q : ℕ} (hn : L + 3 ≤ n)
    {A : Matrix (Fin m) (Fin n) (Fin 2)} (hA : IsPlanted L m n q A) :
    IsIPFeasible A ∧ valIP A ≤ 3 := by
  let S : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  have hhit : IsHittingSet A S := by
    rw [isHittingSet_iff]
    intro i
    by_cases hi : i.val < 3 * 3 ^ L * q
    · have hc : plantedRowC L q i.val < 3 := plantedRowC_lt hi
      let j : Fin n := ⟨plantedRowC L q i.val, by omega⟩
      have hjS : j ∈ S := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; dsimp [j]; omega
      exact ⟨j, hjS, (by
        rw [hA j (by dsimp [j]; omega) i, plantedEntry_cover_eq_one_iff hc]
        exact Or.inl ⟨hi, rfl⟩)⟩
    · exact ⟨⟨0, by omega⟩, by simp [S], (by
        rw [hA ⟨0, by omega⟩ (by dsimp; omega) i, plantedEntry_cover_eq_one_iff (by norm_num)]
        exact Or.inr ⟨not_lt.mp hi, rfl⟩)⟩
  have hcard : S.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
  exact ⟨isIPFeasible_iff_exists_isHittingSet.mpr ⟨S, hhit⟩,
    (valIP_le_card_of_isHittingSet hhit).trans (by exact_mod_cast hcard)⟩

private lemma card_inter_cover_lt {L m n q t : ℕ} (hq : 0 < q) (hm : 3 * 3 ^ L * q ≤ m)
    (ht : t < L) {j : Fin n} (hj : j.val < 3)
    {A : Matrix (Fin m) (Fin n) (Fin 2)} (hA : IsPlanted L m n q A) :
    (inclusionSet A j ∩ uTarget L m q t).card <
      2 * 3 ^ (L - t) * q + (if t = 0 then m - 3 * 3 ^ L * q else 0) := by
  have hcol : ∀ i : Fin m, A i j = plantedEntry L q j.val i.val := hA j (by omega)
  have hsub : inclusionSet A j ∩ uTarget L m q t ⊆
      (Finset.univ.filter fun i : Fin m ↦
        i.val < 3 * 3 ^ L * q ∧ plantedRowC L q i.val = j.val ∧ 3 ^ t ∣ plantedRowB L q i.val) ∪
      (if t = 0 then Finset.univ.filter fun i : Fin m ↦ 3 * 3 ^ L * q ≤ i.val else ∅) := by
    intro i hi
    simp only [Finset.mem_inter, mem_inclusionSet_iff, hcol,
      plantedEntry_cover_eq_one_iff hj] at hi
    rw [Finset.mem_union]
    by_cases ht0 : t = 0
    · subst ht0
      exact hi.1.elim
        (fun h ↦ Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.1, h.2, one_dvd _⟩))
        (fun h ↦ Or.inr (by simp [h.1]))
    · simp only [uTarget, ht0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi.1.elim
        (fun h ↦ Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.1, h.2, hi.2.2⟩))
        (fun h ↦ absurd hi.2.1 (not_lt.mpr h.1))
  have hbody : (Finset.univ.filter fun i : Fin m ↦ i.val < 3 * 3 ^ L * q ∧
      plantedRowC L q i.val = j.val ∧ 3 ^ t ∣ plantedRowB L q i.val).card = 3 ^ (L - t) * q := by
    rw [card_filter_body_col hq hm hj (fun b ↦ 3 ^ t ∣ b), card_filter_dvd_pow_three ht.le]
  have htail : (if t = 0 then Finset.univ.filter fun i : Fin m ↦ 3 * 3 ^ L * q ≤ i.val
      else (∅ : Finset (Fin m))).card = if t = 0 then m - 3 * 3 ^ L * q else 0 := by
    by_cases ht0 : t = 0 <;> simp [ht0, card_filter_tail hq hm]
  have hle := ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans_eq
    (by rw [hbody, htail])
  have : 0 < 3 ^ (L - t) * q := Nat.mul_pos (pow_pos (by norm_num) _) hq
  have : 2 * 3 ^ (L - t) * q = 2 * (3 ^ (L - t) * q) := by ring
  omega

private lemma card_inter_trap_eq {L m n q t : ℕ} (hq : 0 < q) (hm : 3 * 3 ^ L * q ≤ m)
    (ht : t < L) (hn : L + 3 ≤ n) {A : Matrix (Fin m) (Fin n) (Fin 2)}
    (hA : IsPlanted L m n q A) :
    (inclusionSet A ⟨3 + t, by omega⟩ ∩ uTarget L m q t).card =
      2 * 3 ^ (L - t) * q + (if t = 0 then m - 3 * 3 ^ L * q else 0) := by
  have hcol : ∀ i : Fin m, A i ⟨3 + t, by omega⟩ = plantedEntry L q (3 + t) i.val :=
    hA ⟨3 + t, by omega⟩ (by dsimp; omega)
  let body := Finset.univ.filter fun i : Fin m ↦
    i.val < 3 * 3 ^ L * q ∧ 3 ^ t ∣ plantedRowB L q i.val ∧ ¬ 3 ^ (t + 1) ∣ plantedRowB L q i.val
  let tail : Finset (Fin m) :=
    if t = 0 then Finset.univ.filter fun i : Fin m ↦ 3 * 3 ^ L * q ≤ i.val else ∅
  have heq : inclusionSet A ⟨3 + t, by omega⟩ ∩ uTarget L m q t = body ∪ tail := by
    ext i
    simp only [Finset.mem_inter, mem_inclusionSet_iff, hcol, plantedEntry_trap_eq_one_iff ht,
      Finset.mem_union, body, tail]
    by_cases ht0 : t = 0
    · subst ht0; simp [uTarget]
    · simp only [uTarget, ht0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, or_false, false_and]; tauto
  have hdisj : Disjoint body tail := Finset.disjoint_left.mpr fun i hib hit ↦ by
    by_cases ht0 : t = 0
    · simp only [tail, ht0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hit
      simp only [body, Finset.mem_filter, Finset.mem_univ, true_and] at hib; omega
    · simp [tail, ht0] at hit
  have hbody : body.card = 2 * 3 ^ (L - t) * q := by
    dsimp [body]
    rw [card_filter_body_right hq hm (fun b ↦ 3 ^ t ∣ b ∧ ¬ 3 ^ (t + 1) ∣ b),
      card_filter_trap_body ht]
  have htail : tail.card = if t = 0 then m - 3 * 3 ^ L * q else 0 := by
    by_cases ht0 : t = 0 <;> simp [tail, ht0, card_filter_tail hq hm]
  rw [heq, Finset.card_union_of_disjoint hdisj, hbody, htail]

private lemma card_inter_later_trap_lt {L m n q t s : ℕ} (hq : 0 < q) (hm : 3 * 3 ^ L * q ≤ m)
    (hts : t < s) (hs : s < L) (hn : L + 3 ≤ n) {A : Matrix (Fin m) (Fin n) (Fin 2)}
    (hA : IsPlanted L m n q A) :
    (inclusionSet A ⟨3 + s, by omega⟩ ∩ uTarget L m q t).card <
      2 * 3 ^ (L - t) * q + (if t = 0 then m - 3 * 3 ^ L * q else 0) := by
  have hcol : ∀ i : Fin m, A i ⟨3 + s, by omega⟩ = plantedEntry L q (3 + s) i.val :=
    hA ⟨3 + s, by omega⟩ (by dsimp; omega)
  have heq : inclusionSet A ⟨3 + s, by omega⟩ ∩ uTarget L m q t =
      Finset.univ.filter fun i : Fin m ↦
        i.val < 3 * 3 ^ L * q ∧ 3 ^ s ∣ plantedRowB L q i.val ∧
          ¬ 3 ^ (s + 1) ∣ plantedRowB L q i.val := by
    ext i
    simp only [Finset.mem_inter, mem_inclusionSet_iff, hcol, plantedEntry_trap_eq_one_iff hs,
      show s ≠ 0 by omega, false_and, or_false, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ht0 : t = 0
    · subst ht0; simp [uTarget]
    · simp only [uTarget, ht0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1, dvd_trans (pow_dvd_pow 3 hts.le) h.2.1⟩⟩
  rw [heq, card_filter_body_right hq hm (fun b ↦ 3 ^ s ∣ b ∧ ¬ 3 ^ (s + 1) ∣ b),
    card_filter_trap_body hs]
  have hpow : 3 ^ (L - s) < 3 ^ (L - t) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlt_q : 2 * 3 ^ (L - s) * q < 2 * 3 ^ (L - t) * q := by nlinarith
  omega

private def IsGoodRandCols (L m n q : ℕ) (A : Matrix (Fin m) (Fin n) (Fin 2)) : Prop :=
  ∀ j : Fin n, L + 3 ≤ j.val → ∀ t < L,
    (inclusionSet A j ∩ uTarget L m q t).card < 2 * 3 ^ (L - t) * q

private lemma greedy_trace_planted_invariant {L m n q : ℕ} (hq : 0 < q) (hm : 3 * 3 ^ L * q ≤ m)
    (hn : L + 3 ≤ n) {A : Matrix (Fin m) (Fin n) (Fin 2)} (hA : IsPlanted L m n q A)
    (hgood : IsGoodRandCols L m n q A) :
    ∀ t : ℕ, t ≤ L →
      greedyUncoveredAt A t = uTarget L m q t ∧
        greedyAvailAt A t = Finset.univ.filter fun j : Fin n ↦ ¬ (3 ≤ j.val ∧ j.val < 3 + t)
  | 0, _ => by simp [uTarget]
  | t + 1, ht => by
    have ht_lt : t < L := Nat.lt_of_succ_le ht
    obtain ⟨ih_U, ih_av⟩ := greedy_trace_planted_invariant hq hm hn hA hgood t ht_lt.le
    have hU : (greedyUncoveredAt A t).Nonempty := by rw [ih_U]; exact uTarget_nonempty hq hm
    let j₀ : Fin n := ⟨3 + t, by omega⟩
    have hj₀_mem : j₀ ∈ greedyAvailAt A t := by
      rw [ih_av, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp [j₀]; omega⟩
    have ha : (greedyAvailAt A t).Nonempty := ⟨j₀, hj₀_mem⟩
    have hstrict : ∀ j ∈ greedyAvailAt A t, j ≠ j₀ →
        (inclusionSet A j ∩ uTarget L m q t).card <
          (inclusionSet A j₀ ∩ uTarget L m q t).card := fun j hj hne ↦ by
      rw [card_inter_trap_eq hq hm ht_lt hn hA]
      rw [ih_av, Finset.mem_filter] at hj
      by_cases hj3 : j.val < 3
      · exact card_inter_cover_lt hq hm ht_lt hj3 hA
      · by_cases hjL : j.val < L + 3
        · have hj_gt : 3 + t < j.val := by
            have : j.val ≠ 3 + t := fun hval ↦ hne (Fin.ext hval); omega
          rw [show j = ⟨3 + (j.val - 3), by omega⟩ from Fin.ext (by dsimp; omega)]
          exact card_inter_later_trap_lt hq hm (by omega) (by omega) hn hA
        · have := hgood j (not_lt.mp hjL) t ht_lt; omega
    have hpick : pickGreedy A (greedyAvailAt A t) (greedyUncoveredAt A t) ha = j₀ := by
      rw [ih_U]
      refine pickGreedy_eq_of_isMax A (greedyAvailAt A t) (uTarget L m q t) ha hj₀_mem
        (fun j hj ↦ if hne : j = j₀ then hne ▸ le_rfl else (hstrict j hj hne).le)
        (fun j hj hcard ↦ by_contra fun hnot ↦
          absurd hcard (Nat.ne_of_lt (hstrict j hj fun h ↦ by subst h; exact hnot le_rfl)))
    refine ⟨(by rw [greedyUncoveredAt_succ_of_nonempty A hU ha, hpick, ih_U]
                exact uTarget_sdiff_trap ht_lt hn hA), ?_⟩
    rw [greedyAvailAt_succ_of_nonempty A hU ha, hpick, ih_av]
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    rw [Fin.ext_iff]
    change (j.val ≠ 3 + t ∧ ¬ (3 ≤ j.val ∧ j.val < 3 + t)) ↔ ¬ (3 ≤ j.val ∧ j.val < 3 + (t + 1))
    omega

private lemma valIP_and_valGr_of_planted_good {L m n q : ℕ} (hq : 0 < q) (hm : 3 * 3 ^ L * q ≤ m)
    (hn : L + 3 ≤ n) {A : Matrix (Fin m) (Fin n) (Fin 2)} (hA : IsPlanted L m n q A)
    (hgood : IsGoodRandCols L m n q A) :
    IsIPFeasible A ∧ valIP A ≤ 3 ∧ (L : ℝ≥0∞) < valGr A := by
  obtain ⟨hfeas, hvalIP⟩ := isIPFeasible_and_valIP_le_three_of_isPlanted hn hA
  have hL_lt : L < greedySteps A := by
    by_contra hle
    have hinv := (greedy_trace_planted_invariant hq hm hn hA hgood
      (greedySteps A) (not_lt.mp hle)).1
    rw [greedyUncoveredAt_greedySteps_eq_empty hfeas] at hinv
    exact (uTarget_nonempty hq hm).ne_empty hinv.symm
  exact ⟨hfeas, hvalIP, by rw [valGr_of_isIPFeasible hfeas]; exact Nat.cast_lt.mpr hL_lt⟩

end PlantedConstruction

/-! ### Section 3: Probability Lower Bound and Analytic Tail Asymptotics -/

section ProbabilityBound

private lemma isPlanted_prob_real {L m n q : ℕ} (hn : L + 3 ≤ n) :
    (bernoulliMatrixMeasure m n (pHalfCounterWitness n)).real {A | IsPlanted L m n q A} =
      (1 / 2 : ℝ) ^ ((L + 3) * m) := by
  let S_plant : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < L + 3
  let E_idx : Finset (Fin m × Fin n) := Finset.univ ×ˢ S_plant
  have hS_card : S_plant.card = L + 3 := by
    let emb : Fin (L + 3) ↪ Fin n := ⟨Fin.castLE hn, Fin.castLE_injective hn⟩
    have hmap : S_plant = Finset.univ.map emb := by
      ext j
      simp only [S_plant, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hset : {A : Matrix (Fin m) (Fin n) (Fin 2) | IsPlanted L m n q A} =
      ⋂ ij ∈ E_idx, (fun A : Matrix (Fin m) (Fin n) (Fin 2) ↦ A ij.1 ij.2) ⁻¹'
        {plantedEntry L q ij.2.val ij.1.val} := by
    ext A
    simp only [Set.mem_ofPred_eq, IsPlanted, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, E_idx, Finset.mem_product, Finset.mem_univ, true_and, S_plant,
      Finset.mem_filter, Prod.forall]
    exact ⟨fun h i j hj ↦ h j hj i, fun h j hj i ↦ h i j hj⟩
  have hprod := (iIndepFun_entry m n (pHalfCounterWitness n)).measure_inter_preimage_eq_mul
    E_idx (sets := fun ij ↦ {plantedEntry L q ij.2.val ij.1.val})
    (fun _ _ ↦ measurableSet_singleton _)
  rw [hset, measureReal_def, hprod, ENNReal.toReal_prod]
  have hfac : ∀ ij : Fin m × Fin n,
      ((bernoulliMatrixMeasure m n (pHalfCounterWitness n))
        ((fun A : Matrix (Fin m) (Fin n) (Fin 2) ↦ A ij.1 ij.2) ⁻¹'
          {plantedEntry L q ij.2.val ij.1.val})).toReal = (1 / 2 : ℝ) := fun ij ↦ by
    have hlaw := (hasLaw_entry m n (pHalfCounterWitness n) ij.1 ij.2).measureReal_eq
      (measurableSet_singleton (plantedEntry L q ij.2.val ij.1.val))
    have hpre : (fun A : Matrix (Fin m) (Fin n) (Fin 2) ↦ A ij.1 ij.2) ⁻¹'
          {plantedEntry L q ij.2.val ij.1.val} =
        {A : Matrix (Fin m) (Fin n) (Fin 2) | A ij.1 ij.2 = plantedEntry L q ij.2.val ij.1.val} :=
      by ext A; simp
    rw [← measureReal_def, hpre, hlaw]
    have hlt := (plantedEntry L q ij.2.val ij.1.val).isLt
    rcases (by omega : plantedEntry L q ij.2.val ij.1.val = 0 ∨
        plantedEntry L q ij.2.val ij.1.val = 1) with h0 | h1
    · rw [h0]
      simp only [Set.ofPred_eq_eq_singleton, bernoulliMeasure_fin_two_real_singleton_zero,
        pHalfCounterWitness_apply]; norm_num
    · rw [h1]
      simp only [Set.ofPred_eq_eq_singleton, bernoulliMeasure_fin_two_real_singleton_one,
        pHalfCounterWitness_apply]
  rw [Finset.prod_congr rfl fun ij _ ↦ hfac ij, Finset.prod_const, Finset.card_product,
    Finset.card_univ, Fintype.card_fin, hS_card, mul_comm]

private lemma indep_isPlanted_isGoodRandCols (L m n q : ℕ) :
    (bernoulliMatrixMeasure m n (pHalfCounterWitness n)).real
        ({A | IsPlanted L m n q A} ∩ {A | IsGoodRandCols L m n q A}) =
      (bernoulliMatrixMeasure m n (pHalfCounterWitness n)).real {A | IsPlanted L m n q A} *
        (bernoulliMatrixMeasure m n (pHalfCounterWitness n)).real
          {A | IsGoodRandCols L m n q A} := by
  let S_plant : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < L + 3
  let S_rand : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ L + 3 ≤ j.val
  have hdisj : Disjoint S_plant S_rand := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [S_plant, S_rand, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hind := (iIndepFun_col m n (pHalfCounterWitness n)).indepFun_finset S_plant S_rand
    hdisj (fun _ ↦ Measurable.of_discrete)
  let T_plant : Set (S_plant → Fin m → Fin 2) :=
    {g | ∀ j : S_plant, ∀ i : Fin m, g j i = plantedEntry L q j.1.val i.val}
  let T_rand : Set (S_rand → Fin m → Fin 2) := {g | ∀ j : S_rand, ∀ t < L,
    (Finset.univ.filter (fun i : Fin m ↦ g j i = 1) ∩ uTarget L m q t).card <
      2 * 3 ^ (L - t) * q}
  have hpre1 : (fun A (j : S_plant) i ↦ A i j.1) ⁻¹' T_plant = {A | IsPlanted L m n q A} := by
    ext A; simp [T_plant, IsPlanted, S_plant]
  have hpre2 : (fun A (j : S_rand) i ↦ A i j.1) ⁻¹' T_rand =
      {A | IsGoodRandCols L m n q A} := by
    ext A
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, T_rand, IsGoodRandCols, S_rand,
      Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall]
    refine forall_congr' fun j ↦ forall_congr' fun _ ↦ forall_congr' fun t ↦
      forall_congr' fun _ ↦ ?_
    rw [show (Finset.univ.filter fun i : Fin m ↦ A i j = 1) = inclusionSet A j by
      ext i; simp [mem_inclusionSet_iff]]
  have hmul := hind.measure_inter_preimage_eq_mul T_plant T_rand
    MeasurableSet.of_discrete MeasurableSet.of_discrete
  rw [hpre1, hpre2] at hmul
  rw [measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

private lemma five_div_eight_card_uTarget_le {L m q t : ℕ} (hq15 : 15 ≤ q)
    (hm : 3 * 3 ^ L * q ≤ m) (hm_lt : m < 3 * 3 ^ L * q + 3 * 3 ^ L) (ht : t < L) :
    (1 + 1 / 4 : ℝ) * (((uTarget L m q t).card : ℝ) * (1 / 2 : ℝ)) ≤
      ((2 * 3 ^ (L - t) * q : ℕ) : ℝ) := by
  rw [card_uTarget (by omega) hm ht]
  by_cases ht0 : t = 0
  · subst ht0
    simp only [↓reduceIte, Nat.sub_zero, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have hm_r : (m : ℝ) < 3 * (3 : ℝ) ^ L * (q : ℝ) + 3 * (3 : ℝ) ^ L := by exact_mod_cast hm_lt
    have hq_r : (15 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq15
    have hB_nn : (0 : ℝ) ≤ (3 : ℝ) ^ L := by positivity
    nlinarith
  · simp only [ht0, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have hnn : (0 : ℝ) ≤ (3 : ℝ) ^ (L - t) * (q : ℝ) := by positivity
    nlinarith

private lemma exp_neg_mul_le_div_pow_five {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ (5 / x) ^ 5 := by
  have hx5 : 0 < x / 5 := by positivity
  have hexp_ge : (x / 5) ^ 5 ≤ Real.exp x := by
    have h2 : (x / 5) ^ 5 ≤ (Real.exp (x / 5)) ^ 5 :=
      pow_le_pow_left₀ hx5.le (by linarith [Real.add_one_le_exp (x / 5)]) 5
    rwa [← Real.exp_nat_mul, show (5 : ℕ) * (x / 5) = x by ring] at h2
  rw [Real.exp_neg, div_pow, inv_eq_one_div, div_eq_mul_inv (1 : ℝ), one_mul]
  simpa [div_pow] using inv_anti₀ (pow_pos hx5 5) hexp_ge

private lemma goodRandCols_prob_real_ge_half {L m n q : ℕ} (hL : 1 ≤ L) (hq15 : 15 ≤ q)
    (hm : 3 * 3 ^ L * q ≤ m) (hm_lt : m < 3 * 3 ^ L * q + 3 * 3 ^ L)
    (hunion : (n : ℝ) * (L : ℝ) * Real.exp (-(q : ℝ) / 8) < 1 / 2) :
    1 / 2 ≤ (bernoulliMatrixMeasure m n (pHalfCounterWitness n)).real
      {A | IsGoodRandCols L m n q A} := by
  let P := bernoulliMatrixMeasure m n (pHalfCounterWitness n)
  have _ : IsProbabilityMeasure P :=
    inferInstanceAs (IsProbabilityMeasure (bernoulliMatrixMeasure m n (pHalfCounterWitness n)))
  have hcompl : {A : Matrix (Fin m) (Fin n) (Fin 2) | IsGoodRandCols L m n q A}ᶜ ⊆
      ⋃ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ Finset.range L,
        {A | 2 * 3 ^ (L - p.2) * q ≤ (inclusionSet A p.1 ∩ uTarget L m q p.2).card} := by
    intro A hA
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, IsGoodRandCols, not_forall, not_lt] at hA
    obtain ⟨j, _, t, ht, hcard⟩ := hA
    exact Set.mem_biUnion (x := (j, t))
      (Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_range.mpr ht⟩) hcard
  have hpair : ∀ jt ∈ (Finset.univ : Finset (Fin n)) ×ˢ Finset.range L,
      P.real {A | 2 * 3 ^ (L - jt.2) * q ≤ (inclusionSet A jt.1 ∩ uTarget L m q jt.2).card} ≤
        Real.exp (-(q : ℝ) / 8) := fun ⟨j, t⟩ hjt ↦ by
    have ht : t < L := Finset.mem_range.mp (Finset.mem_product.mp hjt).2
    have hcher := measureReal_ge_one_add_mul_le_exp_div_two_add_of_hasLaw_binomial
      (hasLaw_card_inclusionSet_inter m n (pHalfCounterWitness n) j (uTarget L m q t))
      (by norm_num : (0 : ℝ) < 1 / 4)
    simp only [pHalfCounterWitness_apply] at hcher
    have hsub : {A : Matrix (Fin m) (Fin n) (Fin 2) |
          2 * 3 ^ (L - t) * q ≤ (inclusionSet A j ∩ uTarget L m q t).card} ⊆
        {A : Matrix (Fin m) (Fin n) (Fin 2) |
          (1 + 1 / 4 : ℝ) * (((uTarget L m q t).card : ℝ) * (1 / 2 : ℝ)) ≤
            ((inclusionSet A j ∩ uTarget L m q t).card : ℝ)} := fun A hA ↦
      (five_div_eight_card_uTarget_le hq15 hm hm_lt ht).trans (by exact_mod_cast hA)
    refine ((measureReal_mono hsub (measure_ne_top P _)).trans hcher).trans
      (Real.exp_le_exp.mpr ?_)
    have h9q : 9 * q ≤ (uTarget L m q t).card := by
      rw [card_uTarget (by omega) hm ht]
      by_cases ht0 : t = 0
      · subst ht0; simp only [↓reduceIte]
        have h3L : 3 ≤ 3 ^ L :=
          (pow_one 3).symm.trans_le (Nat.pow_le_pow_right (by norm_num) hL)
        nlinarith
      · simp only [ht0, ↓reduceIte]
        have h3Lt : 3 ≤ 3 ^ (L - t) :=
          (pow_one 3).symm.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
        nlinarith
    have h9q_r : (9 : ℝ) * (q : ℝ) ≤ ((uTarget L m q t).card : ℝ) := by exact_mod_cast h9q
    rw [show -(1 / 4 : ℝ) ^ 2 * (((uTarget L m q t).card : ℝ) * (1 / 2 : ℝ)) / (2 + 1 / 4) =
      -((uTarget L m q t).card : ℝ) / 72 by ring]; linarith
  have hcompl_lt : P.real ({A | IsGoodRandCols L m n q A}ᶜ) < 1 / 2 := by
    have h2 := ((measureReal_mono hcompl (measure_ne_top P _)).trans
      (measureReal_biUnion_finset_le _ _)).trans (Finset.sum_le_sum hpair)
    rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Finset.card_range, nsmul_eq_mul, Nat.cast_mul] at h2
    exact h2.trans_lt hunion
  have h := probReal_compl_eq_one_sub (μ := P)
    (MeasurableSet.of_discrete : MeasurableSet {A | IsGoodRandCols L m n q A})
  linarith

end ProbabilityBound

/-! ### Section 4: Main Counterexample Theorem -/

section MainCounterexample

/-- For the `IsBernoulliHSRegime` witness `m(n) = ⌈n^{1/4}⌉₊`, `p(n) = 1 / 2`,
`δ = 1 / 4 < 1 / 2`, and every `C > 0`, the probability that `A` is IP-feasible with
`valGr A ≤ C * valIP A` is eventually strictly smaller than `1 - exp (-√n)`. -/
theorem exists_bernoulliHSRegime_not_greedy_ratio_stretched_exp :
    ∃ (m : ℕ → ℕ) (p : ℕ → unitInterval) (δ : ℝ),
      IsBernoulliHSRegime m p δ ∧ δ < 1 / 2 ∧
        ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in Filter.atTop,
          (bernoulliMatrixMeasure (m n) n (p n)).real
            {A | IsIPFeasible A ∧ valGr A ≤ ENNReal.ofReal C * valIP A} <
            1 - Real.exp (-Real.sqrt (n : ℝ)) := by
  refine ⟨mQuarterCounterWitness, pHalfCounterWitness, 1 / 4,
    isBernoulliHSRegime_counterWitness.1, isBernoulliHSRegime_counterWitness.2, fun C hC ↦ ?_⟩
  let L : ℕ := ⌈3 * C⌉₊ + 3
  have h3CL : 3 * C < (L : ℝ) := by
    have := Nat.le_ceil (3 * C)
    have : (L : ℝ) = (⌈3 * C⌉₊ : ℝ) + 3 := by exact_mod_cast rfl
    linarith
  let B : ℕ := 3 ^ L
  have hB_pos : 0 < B := pow_pos (by norm_num) L
  let M₀ : ℝ := max (45 * (B : ℝ))
    (max (2 * (L : ℝ) * (240 * (B : ℝ)) ^ 5 + 1) (2 * ((L : ℝ) + 3) + 2))
  let N₀ : ℕ := max (L + 3) (⌈M₀ ^ 4⌉₊ + 1)
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  have hn_L3 : L + 3 ≤ n := (le_max_left _ _).trans hn
  have hn_ceil : ⌈M₀ ^ 4⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
  have hM₀_ge1 : 1 ≤ M₀ :=
    le_trans (by exact_mod_cast (by omega : 1 ≤ 45 * B)) (le_max_left _ _)
  have hr_ge_M₀ : M₀ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hM4 : M₀ ^ 4 < (n : ℝ) := by
      have := Nat.le_ceil (M₀ ^ 4)
      have : (⌈M₀ ^ 4⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_ceil
      linarith
    rw [show M₀ = (M₀ ^ 4) ^ (1 / 4 : ℝ) by
      rw [← Real.rpow_natCast M₀ 4, ← Real.rpow_mul (by linarith)]; norm_num]
    exact Real.rpow_le_rpow (by positivity) hM4.le (by norm_num)
  let m := mQuarterCounterWitness n
  have hm_ge_r : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le_2r : (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have : (m : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    linarith
  have hm_ge_45B : 45 * B ≤ m := by
    have h2 : ((45 * B : ℕ) : ℝ) ≤ (m : ℝ) := by
      push_cast; linarith [show 45 * (B : ℝ) ≤ M₀ from le_max_left _ _]
    exact Nat.cast_le.mp h2
  let q : ℕ := m / (3 * B)
  have hq15 : 15 ≤ q := by rw [Nat.le_div_iff_mul_le (by positivity)]; nlinarith
  have hq0 : 0 < q := by omega
  have hm_ge : 3 * 3 ^ L * q ≤ m := Nat.mul_div_le m (3 * B)
  have hm_lt : m < 3 * 3 ^ L * q + 3 * 3 ^ L := by
    have hdiv : 3 * B * q + m % (3 * B) = m := Nat.div_add_mod m (3 * B)
    have hmod : m % (3 * B) < 3 * B := Nat.mod_lt m (by positivity)
    change m < 3 * B * q + 3 * B; omega
  have hunion : (n : ℝ) * (L : ℝ) * Real.exp (-(q : ℝ) / 8) < 1 / 2 := by
    have hq_lb : (n : ℝ) ^ (1 / 4 : ℝ) / (48 * (B : ℝ)) ≤ (q : ℝ) / 8 := by
      have h3B_le : 3 * 3 ^ L ≤ 3 * 3 ^ L * q := Nat.le_mul_of_pos_right _ hq0
      have hqm : m < 6 * B * q := by
        dsimp only [B]; exact hm_lt.trans_le ((Nat.add_le_add_left h3B_le _).trans_eq (by ring))
      have hqm_r : (m : ℝ) < 6 * (B : ℝ) * (q : ℝ) := by exact_mod_cast hqm
      have hB_pos_r : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hr_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have hexp_le : Real.exp (-(q : ℝ) / 8) ≤ (240 * (B : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 5 := by
      rw [neg_div]
      refine (exp_neg_mul_le_div_pow_five (lt_of_lt_of_le (by positivity) hq_lb)).trans
        (pow_le_pow_left₀ (by positivity) ((div_le_div_of_nonneg_left (by norm_num)
          (by positivity) hq_lb).trans_eq (by
            have hB_ne : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB_pos).ne'
            field_simp [hB_ne, hr_pos.ne']; ring)) 5)
    have hr_big : 2 * (L : ℝ) * (240 * (B : ℝ)) ^ 5 < (n : ℝ) ^ (1 / 4 : ℝ) := by
      linarith [show 2 * (L : ℝ) * (240 * (B : ℝ)) ^ 5 + 1 ≤ M₀ from
        (le_max_left _ _).trans (le_max_right _ _)]
    have hpow5 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 5 = (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [pow_succ, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 4,
        ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
    calc (n : ℝ) * (L : ℝ) * Real.exp (-(q : ℝ) / 8)
        ≤ (n : ℝ) * (L : ℝ) * (240 * (B : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 5 := by gcongr
      _ = (L : ℝ) * (240 * (B : ℝ)) ^ 5 / (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [div_pow, hpow5]
          field_simp [(Nat.cast_pos.mpr (by omega : 0 < n)).ne', hr_pos.ne']
      _ < 1 / 2 := by rw [div_lt_iff₀ hr_pos]; linarith
  let P := bernoulliMatrixMeasure m n (pHalfCounterWitness n)
  have _ : IsProbabilityMeasure P :=
    inferInstanceAs (IsProbabilityMeasure (bernoulliMatrixMeasure m n (pHalfCounterWitness n)))
  let E_good := {A : Matrix (Fin m) (Fin n) (Fin 2) |
    IsIPFeasible A ∧ valGr A ≤ ENNReal.ofReal C * valIP A}
  let E_bad := {A : Matrix (Fin m) (Fin n) (Fin 2) | IsPlanted L m n q A} ∩
    {A : Matrix (Fin m) (Fin n) (Fin 2) | IsGoodRandCols L m n q A}
  have hdisj : E_good ⊆ E_badᶜ := fun A ⟨_, hratio⟩ ⟨hplant, hrand⟩ ↦ by
    obtain ⟨_, hvalIP, hvalGr⟩ := valIP_and_valGr_of_planted_good hq0 hm_ge hn_L3 hplant hrand
    have h1 : ENNReal.ofReal C * valIP A ≤ ENNReal.ofReal (3 * C) := by
      refine (mul_le_mul_right hvalIP _).trans_eq ?_
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul hC.le, mul_comm]
    have h3 : ENNReal.ofReal (3 * C) < (L : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast L]
      exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (by omega))).mpr h3CL
    exact (h1.trans_lt (h3.trans hvalGr)).not_ge hratio
  have hbad_lb : (1 / 2 : ℝ) ^ ((L + 3) * m + 1) ≤ P.real E_bad := by
    rw [show E_bad = {A | IsPlanted L m n q A} ∩ {A | IsGoodRandCols L m n q A} from rfl,
      indep_isPlanted_isGoodRandCols L m n q, isPlanted_prob_real hn_L3, pow_succ]
    exact mul_le_mul_of_nonneg_left
      (goodRandCols_prob_real_ge_half (by omega) hq15 hm_ge hm_lt hunion) (by positivity)
  have hexp_lt : Real.exp (-Real.sqrt (n : ℝ)) < (1 / 2 : ℝ) ^ ((L + 3) * m + 1) := by
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    have hr_big : (2 * ((L : ℝ) + 3) + 1) < (n : ℝ) ^ (1 / 4 : ℝ) := by
      linarith [show 2 * ((L : ℝ) + 3) + 2 ≤ M₀ from (le_max_right _ _).trans (le_max_right _ _)]
    have hpow_eq : (1 / 2 : ℝ) ^ ((L + 3) * m + 1) =
        Real.exp (-((((L + 3) * m + 1 : ℕ) : ℝ) * Real.log 2)) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div], ← Real.exp_nat_mul]; congr 1; ring
    rw [hpow_eq, Real.exp_lt_exp, neg_lt_neg_iff]
    have hcast : (((L + 3) * m + 1 : ℕ) : ℝ) = ((L : ℝ) + 3) * (m : ℝ) + 1 := by push_cast; ring
    have hr1 : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have hlin :
        ((L : ℝ) + 3) * (m : ℝ) + 1 ≤ (2 * ((L : ℝ) + 3) + 1) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      nlinarith
    calc (((L + 3) * m + 1 : ℕ) : ℝ) * Real.log 2
        ≤ (2 * ((L : ℝ) + 3) + 1) * (n : ℝ) ^ (1 / 4 : ℝ) * 1 := by
          rw [hcast]
          exact mul_le_mul hlin hlog2.le (Real.log_nonneg (by norm_num)) (by positivity)
      _ < (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by nlinarith
      _ = Real.sqrt (n : ℝ) := by
          rw [← Real.rpow_add_of_nonneg (Nat.cast_nonneg n) (by norm_num) (by norm_num),
            Real.sqrt_eq_rpow]; norm_num
  have hcompl := probReal_compl_eq_one_sub (μ := P)
    (MeasurableSet.of_discrete : MeasurableSet E_bad)
  have hmono := measureReal_mono hdisj (measure_ne_top P E_badᶜ)
  linarith

end MainCounterexample

end Papers.arxiv_2305_05565
