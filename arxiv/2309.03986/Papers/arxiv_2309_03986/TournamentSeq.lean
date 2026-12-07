module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banghua Zhu, Ziao Wang, Nadim Ghaddar,
   Jiantao Jiao, Lele Wang, "Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions",
   arXiv:2309.03986 (v1), https://arxiv.org/abs/2309.03986. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03986.CheckBit

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Papers.arxiv_2309_03986.SeqCompose

/-!
# Explicit `SeqStrategy` Knockout Tournaments (`Tournament_OR` and `Tournament_Max`)

This module constructs the multi-round knockout tournament algorithms `\textsc{Tournament\_OR}`
(Algorithm 2) and `\textsc{Tournament\_Max}` (Algorithm 5) as genuine `SeqStrategy` algorithms,
proves their exact finite expected-query and error-probability guarantees (Lemmas 3.2 and 4.2),
and formalizes the Algorithm 2 literal `δ` vs. `δ/2` rescaling discrepancy with an explicit
counterexample (`n = 2, x = (1, 0), δ = p = 1/4`).

## Main declarations

- **Knockout tournament strategies**: `tournamentWinnerIdx`, `tournamentRoundWinners`,
  `tournamentMaxAux`, `tournamentMaxSeq`, `tournamentOrElimAux`, `tournamentOrSeq`,
  `tournamentOrRescaledSeq`.
- **Algorithm 5 (`Tournament_Max`) Lemma 4.2**:
  - `tournamentMaxSeq_ennrealExpectedTotalQueries_ne_top`,
    `tournamentMaxSeq_expectedTotalQueries_le`, `tournamentMaxSeq_outputProb_eq_zero_of_notMem`,
    `tournamentMaxSeq_successProb_ge`, `tournamentMaxSeq_errorProb_le`,
    `tournamentMaxSeq_lemma_tournament`.
- **Algorithm 2 (`Tournament_OR`) Lemma 3.2 & literal-`δ` counterexample**:
  - `tournamentOrSeq_ennrealExpectedTotalQueries_ne_top`,
    `tournamentOrSeq_expectedTotalQueries_le`, `tournamentOrSeq_errorProb_false`,
    `tournamentOrSeq_errorProb_true_le`, `tournamentOrRescaledSeq_lemma_tournament_or`,
    `tournamentOrSeq_literal_delta_counterexample`.

## Source correspondence

- `journal_paper.tex`:
  - Section 3.2, Algorithm 2 and Lemma 3.2.
  - Section 4.2, Algorithm 5 and Lemma 4.2.

## Formalization Notes

- **Section 3.2, Algorithm 2 (lines 360–378) and Lemma 3.2
  (lines 348–351)**:
  Running Algorithm 2 literally with parameter `δ` in both the elimination rounds and the final
  `\textsc{CheckBit}(y, δ, p)` verification fails to achieve worst-case error `≤ δ`: at
  `n = 2, x = (1, 0), δ = p = 1/4`, `tournamentOrSeq` has error probability `15/56 > 1/4 = δ`
  (`tournamentOrSeq_literal_delta_counterexample`). Rescaling the input tolerance to `δ/2`
  (`tournamentOrRescaledSeq`) yields error `≤ δ` (`tournamentOrRescaledSeq_lemma_tournament_or`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2309_03986

/-! ### Round Indexing Helpers and Knockout Tournament Strategies -/

/-- Index map for one `\textsc{Tournament\_Max}` round on `r` candidates (`r ≥ 1`): each pair
`j < r/2` selects `2*j + 1` on `outcomes j = true` (`y_{2j} < y_{2j+1}`) and `2*j` on
`outcomes j = false`, while an odd trailing element `r - 1` advances as a bye when `j = r/2`. -/
def tournamentWinnerIdx (r : ℕ) (outcomes : Fin (r / 2) → Bool)
    (j : Fin ((r + 1) / 2)) : Fin r :=
  if hj : j.val < r / 2 then
    if outcomes ⟨j.val, hj⟩ then ⟨2 * j.val + 1, by omega⟩ else ⟨2 * j.val, by omega⟩
  else
    ⟨r - 1, by omega⟩

/-- Candidate vector surviving one `\textsc{Tournament\_Max}` round on `ys : Fin r → α`. -/
def tournamentRoundWinners {α : Type*} (r : ℕ) (ys : Fin r → α)
    (outcomes : Fin (r / 2) → Bool) : Fin ((r + 1) / 2) → α :=
  fun j ↦ ys (tournamentWinnerIdx r outcomes j)

/-- Index map for one `\textsc{Tournament\_OR}` round on `r` candidates (`r ≥ 1`, Algorithm 2
Lines 5–9): testing `y_{2j}`, `outcomes j = true` (`a = 1`) selects `2*j` and `outcomes j = false`
(`a = 0`) selects `2*j + 1`, while an odd trailing element `r - 1` advances as a bye. -/
def tournamentOrWinnerIdx (r : ℕ) (outcomes : Fin (r / 2) → Bool)
    (j : Fin ((r + 1) / 2)) : Fin r :=
  if hj : j.val < r / 2 then
    if outcomes ⟨j.val, hj⟩ then ⟨2 * j.val, by omega⟩ else ⟨2 * j.val + 1, by omega⟩
  else
    ⟨r - 1, by omega⟩

/-- Candidate vector surviving one `\textsc{Tournament\_OR}` round on `ys : Fin r → α`. -/
def tournamentOrRoundWinners {α : Type*} (r : ℕ) (ys : Fin r → α)
    (outcomes : Fin (r / 2) → Bool) : Fin ((r + 1) / 2) → α :=
  fun j ↦ ys (tournamentOrWinnerIdx r outcomes j)

private lemma tournamentWinnerIdx_of_lt {r : ℕ} (outcomes : Fin (r / 2) → Bool)
    {j : Fin ((r + 1) / 2)} (hj : j.val < r / 2) :
    tournamentWinnerIdx r outcomes j =
      if outcomes ⟨j.val, hj⟩ then ⟨2 * j.val + 1, by omega⟩ else ⟨2 * j.val, by omega⟩ := by
  simp [tournamentWinnerIdx, hj]

private lemma tournamentWinnerIdx_bye {r : ℕ} (outcomes : Fin (r / 2) → Bool)
    {j : Fin ((r + 1) / 2)} (hj : ¬ j.val < r / 2) :
    tournamentWinnerIdx r outcomes j = ⟨r - 1, by omega⟩ := by
  simp [tournamentWinnerIdx, hj]

private lemma tournamentOrWinnerIdx_of_lt {r : ℕ} (outcomes : Fin (r / 2) → Bool)
    {j : Fin ((r + 1) / 2)} (hj : j.val < r / 2) :
    tournamentOrWinnerIdx r outcomes j =
      if outcomes ⟨j.val, hj⟩ then ⟨2 * j.val, by omega⟩ else ⟨2 * j.val + 1, by omega⟩ := by
  simp [tournamentOrWinnerIdx, hj]

private lemma tournamentOrWinnerIdx_bye {r : ℕ} (outcomes : Fin (r / 2) → Bool)
    {j : Fin ((r + 1) / 2)} (hj : ¬ j.val < r / 2) :
    tournamentOrWinnerIdx r outcomes j = ⟨r - 1, by omega⟩ := by
  simp [tournamentOrWinnerIdx, hj]

private lemma tournamentActive_shift (r k : ℕ) :
    tournamentActive ((r + 1) / 2) k = tournamentActive r (k + 1) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih => rw [tournamentActive_succ, ih, ← tournamentActive_succ]

private lemma tournamentPairs_shift (r k : ℕ) :
    tournamentPairs ((r + 1) / 2) k = tournamentPairs r (k + 1) := by
  simp only [tournamentPairs_def, tournamentActive_shift]

private lemma clog_two_eq_succ {r : ℕ} (hr : 2 ≤ r) :
    Nat.clog 2 r = Nat.clog 2 ((r + 1) / 2) + 1 :=
  Nat.clog_of_one_lt (by norm_num) (by omega)

/-- Recursive multi-round implementation of Algorithm 5 (`\textsc{Tournament\_Max}`) starting at
0-indexed round `i` on `r ≥ 1` active item indices
`ys : Fin r → Fin n`. -/
noncomputable def tournamentMaxAux {n : ℕ} (δ p : ℝ) (i : ℕ) :
    (r : ℕ) → 1 ≤ r → (Fin r → Fin n) → SeqStrategy (Fin n × Fin n) (Fin n)
  | r, hr, ys =>
    if h2 : 2 ≤ r then
      (SeqStrategy.seqFinM (r / 2) fun j ↦
        noisyCompareSeq (tournamentRoundTol δ i) p
          (ys ⟨2 * j.val, by omega⟩) (ys ⟨2 * j.val + 1, by omega⟩)).bind
        fun outcomes ↦
          tournamentMaxAux δ p (i + 1) ((r + 1) / 2) (by omega)
            (tournamentRoundWinners r ys outcomes)
    else
      SeqStrategy.pure (ys ⟨0, hr⟩)
termination_by r _ _ => r
decreasing_by omega

/-- Top-level Algorithm 5 (`\textsc{Tournament\_Max}`) executing on `r ≥ 1` active item indices
`ys : Fin r → Fin n`. -/
noncomputable def tournamentMaxSeq {n : ℕ} (δ p : ℝ) {r : ℕ} (hr : 1 ≤ r)
    (ys : Fin r → Fin n) : SeqStrategy (Fin n × Fin n) (Fin n) :=
  tournamentMaxAux δ p 0 r hr ys

/-- Recursive multi-round elimination loop (Lines 2–17) of Algorithm 2 (`\textsc{Tournament\_OR}`):
in each pair `(y_{2j}, y_{2j+1})`, calls `\textsc{CheckBit}` only on
`y_{2j}` with tolerance `tournamentRoundTol δ i`. -/
noncomputable def tournamentOrElimAux {n : ℕ} (δ p : ℝ) (i : ℕ) :
    (r : ℕ) → 1 ≤ r → (Fin r → Fin n) → SeqStrategy (Fin n) (Fin n)
  | r, hr, ys =>
    if h2 : 2 ≤ r then
      (SeqStrategy.seqFinM (r / 2) fun j ↦
        checkBitSeq (tournamentRoundTol δ i) p (ys ⟨2 * j.val, by omega⟩)).bind
        fun outcomes ↦
          tournamentOrElimAux δ p (i + 1) ((r + 1) / 2) (by omega)
            (tournamentOrRoundWinners r ys outcomes)
    else
      SeqStrategy.pure (ys ⟨0, hr⟩)
termination_by r _ _ => r
decreasing_by omega

/-- Literal Algorithm 2 (`\textsc{Tournament\_OR}`) using input
parameter `δ` in both the elimination rounds and the final verification `\textsc{CheckBit}(y, δ, p)`
(Line 19). Returns `false` immediately on `r = 0` empty inputs. -/
noncomputable def tournamentOrSeq {n : ℕ} (δ p : ℝ) :
    (r : ℕ) → (Fin r → Fin n) → SeqStrategy (Fin n) Bool
  | 0, _ => SeqStrategy.pure false
  | r + 1, ys =>
    (tournamentOrElimAux δ p 0 (r + 1) (by omega) ys).bind fun idx ↦ checkBitSeq δ p idx

/-- Repaired Algorithm 2 (`\textsc{Tournament\_OR}`) rescaling the subroutine tolerance to `δ / 2`
so that worst-case error probability is strictly at most `δ`. -/
noncomputable def tournamentOrRescaledSeq {n : ℕ} (δ p : ℝ) (r : ℕ)
    (ys : Fin r → Fin n) : SeqStrategy (Fin n) Bool :=
  tournamentOrSeq (δ / 2) p r ys

theorem tournamentOrRescaledSeq_def {n : ℕ} (δ p : ℝ) (r : ℕ) (ys : Fin r → Fin n) :
    tournamentOrRescaledSeq δ p r ys = tournamentOrSeq (δ / 2) p r ys := by
  unfold tournamentOrRescaledSeq; rfl

/-! ### Shared Generic Composition Helpers -/

private lemma maxQueryEnv_mem_Icc {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin n → ℝ) (q : Fin n × Fin n) : maxQueryEnv p x q ∈ Set.Icc 0 1 := by
  rw [maxQueryEnv_def]; exact bscBitParam_mem_Icc hp0 hp1 _

private lemma orQueryEnv_mem_Icc {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin n → Bool) (q : Fin n) : orQueryEnv p x q ∈ Set.Icc 0 1 := by
  rw [orQueryEnv_def]; exact bscBitParam_mem_Icc hp0 hp1 _

private lemma sum_outputProb_eq_one_of_fin {Q α : Type*} [Fintype α] [DecidableEq α]
    (s : SeqStrategy Q α) {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1)
    (hfin : s.ennrealExpectedTotalQueries ν ≠ ⊤) :
    ∑ a : α, s.outputProb ν a = 1 := by
  have hbound : ∀ n : ℕ, (n : ℝ) * (s.evalTree n).outputProb ν none ≤
      s.expectedTotalQueries ν := fun n ↦ by
    rw [SeqStrategy.evalTree_def]
    exact (s.nat_mul_outputProb_none_le_expectedTotalQueries hν n []).trans
      ((SeqStrategy.evalTree_def s n) ▸ s.evalTree_expectedTotalQueries_le ν n hfin)
  have hdiv : Tendsto (fun n : ℕ ↦ s.expectedTotalQueries ν / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnone : Tendsto (fun n : ℕ ↦ (s.evalTree n).outputProb ν none) atTop (nhds 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun n ↦ (s.evalTree n).outputProb_nonneg hν none) ?_ hdiv
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (le_div_iff₀' (Nat.cast_pos.mpr hn)).mpr (hbound n)
  have hsum := s.sum_ennrealOutputProb_eq_one_of_tendsto_none hν hnone
  simp_rw [SeqStrategy.outputProb_def]
  rw [← ENNReal.toReal_sum (fun a _ ↦ s.ennrealOutputProb_ne_top hν a), hsum, ENNReal.toReal_one]

private lemma sum_bool_outputProb_eq_one {Q : Type*} (s : SeqStrategy Q Bool) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (hfin : s.ennrealExpectedTotalQueries ν ≠ ⊤) :
    s.outputProb ν false + s.outputProb ν true = 1 := by
  have h := sum_outputProb_eq_one_of_fin s hν hfin
  rwa [Fintype.sum_bool, add_comm] at h

private lemma seqFinM_single_coord_prob_sum {Q : Type*} {m : ℕ}
    (f : Fin m → SeqStrategy Q Bool) {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1)
    (hfin : ∀ j : Fin m, (f j).ennrealExpectedTotalQueries ν ≠ ⊤)
    (j₀ : Fin m) (expected : Bool) :
    (∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool ↦ v j₀ = expected),
        (SeqStrategy.seqFinM m f).outputProb ν v) =
      (f j₀).outputProb ν expected := by
  let g : Fin m → Bool → ℝ := fun j b ↦
    if j = j₀ then (if b = expected then (f j).outputProb ν b else 0) else (f j).outputProb ν b
  have hterm : ∀ v : Fin m → Bool,
      (if v j₀ = expected then (SeqStrategy.seqFinM m f).outputProb ν v else 0) =
        ∏ j : Fin m, g j (v j) := by
    intro v
    split_ifs with hv
    · rw [SeqStrategy.outputProb_seqFinM m f hν v]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [g]
      by_cases hj : j = j₀
      · subst hj; simp [hv]
      · simp [hj]
    · symm
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp [g, hv]
  rw [Finset.sum_filter]
  simp_rw [hterm, ← Fintype.prod_sum g]
  have hcoord : ∀ j : Fin m, ∑ b : Bool, g j b =
      if j = j₀ then (f j₀).outputProb ν expected else 1 := fun j ↦ by
    rw [Fintype.sum_bool]
    dsimp only [g]
    by_cases hj : j = j₀
    · subst hj
      cases expected <;> simp
    · simp [hj, add_comm, sum_bool_outputProb_eq_one (f j) hν (hfin j)]
  simp_rw [hcoord]
  rw [Finset.prod_ite_eq']
  simp

private lemma prod_one_sub_le_one_sub_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - (a + b) ≤ (1 - a) * (1 - b) := by
  nlinarith

private lemma bind_expectedTotalQueries_round_le {Q α β : Type*} [Finite α]
    (s : SeqStrategy Q α) (k : α → SeqStrategy Q β) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1)
    (hs_fin : s.ennrealExpectedTotalQueries ν ≠ ⊤)
    (hk_fin : ∀ a : α, (k a).ennrealExpectedTotalQueries ν ≠ ⊤)
    {b₁ b₂ : ℝ} (hs_le : s.expectedTotalQueries ν ≤ b₁)
    (hk_le : ∀ a : α, (k a).expectedTotalQueries ν ≤ b₂) (hb₂_nn : 0 ≤ b₂) :
    (s.bind k).ennrealExpectedTotalQueries ν ≠ ⊤ ∧
    (s.bind k).expectedTotalQueries ν ≤ b₁ + b₂ := by
  let _ := Fintype.ofFinite α
  classical
  obtain ⟨hfin, heq⟩ := SeqStrategy.expectedTotalQueries_bind s k hν hs_fin hk_fin
  refine ⟨hfin, heq.le.trans ?_⟩
  have hsum_le1 : ∑ a : α, s.outputProb ν a ≤ 1 := by
    simp_rw [SeqStrategy.outputProb_def]
    rw [← ENNReal.toReal_sum (fun a _ ↦ s.ennrealOutputProb_ne_top hν a)]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (s.sum_ennrealOutputProb_le_one hν)
  have hprod : ∑ a : α, s.outputProb ν a * (k a).expectedTotalQueries ν ≤ b₂ := by
    calc ∑ a : α, s.outputProb ν a * (k a).expectedTotalQueries ν
      _ ≤ ∑ a : α, s.outputProb ν a * b₂ :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (hk_le a) (s.outputProb_nonneg ν a)
      _ = (∑ a : α, s.outputProb ν a) * b₂ := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * b₂ := mul_le_mul_of_nonneg_right hsum_le1 hb₂_nn
      _ = b₂ := one_mul b₂
  exact add_le_add hs_le hprod

private lemma bind_good_outputProb_ge {Q α β : Type*} [Finite α] [DecidableEq α] [Finite β]
    [DecidableEq β] (s : SeqStrategy Q α) (k : α → SeqStrategy Q β) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (goodA : Finset α) (goodB : Finset β)
    {e₁ e₂ : ℝ} (he₁_nn : 0 ≤ e₁) (he₂_nn : 0 ≤ e₂)
    (hs_good : 1 - e₁ ≤ ∑ a ∈ goodA, s.outputProb ν a)
    (hk_good : ∀ a ∈ goodA, 1 - e₂ ≤ ∑ b ∈ goodB, (k a).outputProb ν b) :
    1 - (e₁ + e₂) ≤ ∑ b ∈ goodB, (s.bind k).outputProb ν b := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  by_cases he₂_gt : 1 < e₂
  · have hnn : 0 ≤ ∑ b ∈ goodB, (s.bind k).outputProb ν b :=
      Finset.sum_nonneg fun _ _ ↦ SeqStrategy.outputProb_nonneg _ ν _
    linarith
  · have h1e₂_nn : 0 ≤ 1 - e₂ := by linarith
    have hsumA_nn : 0 ≤ ∑ a ∈ goodA, s.outputProb ν a :=
      Finset.sum_nonneg fun _ _ ↦ SeqStrategy.outputProb_nonneg _ ν _
    calc 1 - (e₁ + e₂)
      _ ≤ (1 - e₁) * (1 - e₂) := prod_one_sub_le_one_sub_add he₁_nn he₂_nn
      _ ≤ (∑ a ∈ goodA, s.outputProb ν a) * (1 - e₂) :=
          mul_le_mul_of_nonneg_right hs_good h1e₂_nn
      _ = ∑ a ∈ goodA, s.outputProb ν a * (1 - e₂) := Finset.sum_mul _ _ _
      _ ≤ ∑ a ∈ goodA, s.outputProb ν a * ∑ b ∈ goodB, (k a).outputProb ν b :=
          Finset.sum_le_sum fun a ha ↦
            mul_le_mul_of_nonneg_left (hk_good a ha) (s.outputProb_nonneg ν a)
      _ ≤ ∑ a : α, s.outputProb ν a * ∑ b ∈ goodB, (k a).outputProb ν b :=
          Finset.sum_le_univ_sum_of_nonneg fun a ↦ mul_nonneg (s.outputProb_nonneg ν a)
            (Finset.sum_nonneg fun _ _ ↦ SeqStrategy.outputProb_nonneg _ ν _)
      _ = ∑ b ∈ goodB, ∑ a : α, s.outputProb ν a * (k a).outputProb ν b := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ b ∈ goodB, (s.bind k).outputProb ν b := by
          refine Finset.sum_congr rfl fun b _ ↦ (SeqStrategy.outputProb_bind s k hν b).symm

/-! ### Algorithm 5 (`Tournament_Max`) Analysis (Lemma 4.2) -/

private noncomputable def tMaxErrFrom (δ p : ℝ) (i r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (Nat.clog 2 r), checkBitErrorProb (tournamentRoundTol δ (i + k)) p

private noncomputable def tMaxExpFrom (δ p : ℝ) (i r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (Nat.clog 2 r),
    (tournamentPairs r k : ℝ) * checkBitExpectedQueries (tournamentRoundTol δ (i + k)) p

private lemma tMaxExpFrom_nonneg {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (i r : ℕ) :
    0 ≤ tMaxExpFrom δ p i r := by
  refine Finset.sum_nonneg fun k _ ↦ ?_
  obtain ⟨htol0, _, htol12⟩ := tournamentRoundTol_bounds hδ0 hδ12 (i + k)
  obtain ⟨_, _, hcb_nn, _⟩ := checkBit_error_and_queries_bounds htol0 htol12 hp0 hp12
  exact mul_nonneg (Nat.cast_nonneg _) hcb_nn

private lemma tMaxErrFrom_nonneg {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (i r : ℕ) :
    0 ≤ tMaxErrFrom δ p i r := by
  refine Finset.sum_nonneg fun k _ ↦ ?_
  obtain ⟨htol0, _, htol12⟩ := tournamentRoundTol_bounds hδ0 hδ12 (i + k)
  exact (checkBit_error_and_queries_bounds htol0 htol12 hp0 hp12).left

private lemma tMaxExpFrom_succ {δ p : ℝ} (i : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    tMaxExpFrom δ p i r =
      ((r / 2 : ℕ) : ℝ) * checkBitExpectedQueries (tournamentRoundTol δ i) p +
        tMaxExpFrom δ p (i + 1) ((r + 1) / 2) := by
  unfold tMaxExpFrom
  rw [clog_two_eq_succ hr, Finset.sum_range_succ', tournamentPairs_def, tournamentActive_zero,
    Nat.add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tournamentPairs_def, tournamentPairs_def, tournamentActive_shift,
    show i + (k + 1) = i + 1 + k by omega]

private lemma tMaxErrFrom_succ {δ p : ℝ} (i : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    tMaxErrFrom δ p i r =
      checkBitErrorProb (tournamentRoundTol δ i) p +
        tMaxErrFrom δ p (i + 1) ((r + 1) / 2) := by
  unfold tMaxErrFrom
  rw [clog_two_eq_succ hr, Finset.sum_range_succ']
  simp only [Nat.add_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show i + (k + 1) = i + 1 + k by omega]

private lemma tournamentMaxAux_queries {n : ℕ} {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (x : Fin n → ℝ) (i : ℕ) :
    ∀ (r : ℕ) (hr : 1 ≤ r) (ys : Fin r → Fin n),
      (tournamentMaxAux δ p i r hr ys).ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ ∧
      (tournamentMaxAux δ p i r hr ys).expectedTotalQueries (maxQueryEnv p x) ≤
        tMaxExpFrom δ p i r
  | r, hr, ys => by
    have hν : ∀ q, maxQueryEnv p x q ∈ Set.Icc 0 1 :=
      maxQueryEnv_mem_Icc hp0.le (by linarith) x
    unfold tournamentMaxAux
    split_ifs with h2
    · obtain ⟨htol0, _, htol12⟩ := tournamentRoundTol_bounds hδ0 hδ12 i
      let f : Fin (r / 2) → SeqStrategy (Fin n × Fin n) Bool := fun j ↦
        noisyCompareSeq (tournamentRoundTol δ i) p
          (ys ⟨2 * j.val, by omega⟩) (ys ⟨2 * j.val + 1, by omega⟩)
      have hf_eq : ∀ j : Fin (r / 2),
          (f j).ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ ∧
          (f j).expectedTotalQueries (maxQueryEnv p x) =
            checkBitExpectedQueries (tournamentRoundTol δ i) p := fun j ↦
        noisyCompareSeq_expectedTotalQueries_eq htol0 htol12 hp0 hp12 x _ _
      obtain ⟨hseq_fin, hseq_le⟩ :=
        SeqStrategy.expectedTotalQueries_seqFinM_le (r / 2) f hν (fun j ↦ (hf_eq j).left)
      have hseq_bound : (SeqStrategy.seqFinM (r / 2) f).expectedTotalQueries (maxQueryEnv p x) ≤
          ((r / 2 : ℕ) : ℝ) * checkBitExpectedQueries (tournamentRoundTol δ i) p := by
        refine hseq_le.trans (le_of_eq ?_)
        simp_rw [fun j ↦ (hf_eq j).right]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hrec : ∀ outcomes : Fin (r / 2) → Bool,
          (tournamentMaxAux δ p (i + 1) ((r + 1) / 2) (by omega)
              (tournamentRoundWinners r ys outcomes)).ennrealExpectedTotalQueries
              (maxQueryEnv p x) ≠ ⊤ ∧
          (tournamentMaxAux δ p (i + 1) ((r + 1) / 2) (by omega)
              (tournamentRoundWinners r ys outcomes)).expectedTotalQueries (maxQueryEnv p x) ≤
            tMaxExpFrom δ p (i + 1) ((r + 1) / 2) := fun outcomes ↦
        tournamentMaxAux_queries hδ0 hδ12 hp0 hp12 x (i + 1) ((r + 1) / 2) (by omega) _
      have hres := bind_expectedTotalQueries_round_le (SeqStrategy.seqFinM (r / 2) f) _ hν
        hseq_fin (fun o ↦ (hrec o).left) hseq_bound (fun o ↦ (hrec o).right)
        (tMaxExpFrom_nonneg hδ0 hδ12 hp0 hp12 (i + 1) ((r + 1) / 2))
      rwa [← tMaxExpFrom_succ i h2] at hres
    · have hr1 : r = 1 := by omega
      subst hr1
      simp [SeqStrategy.ennrealExpectedTotalQueries_pure,
        SeqStrategy.expectedTotalQueries_pure, tMaxExpFrom]
termination_by r _ _ => r
decreasing_by omega

/-- Expected query finiteness and exact Lemma 4.2 upper bound for `tournamentMaxSeq`. -/
theorem tournamentMaxSeq_ennrealExpectedTotalQueries_ne_top {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → ℝ) {r : ℕ} (hr : 1 ≤ r) (ys : Fin r → Fin n) :
    (tournamentMaxSeq δ p hr ys).ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ :=
  (tournamentMaxAux_queries hδ0 hδ12 hp0 hp12 x 0 r hr ys).left

theorem tournamentMaxSeq_expectedTotalQueries_le {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → ℝ) {r : ℕ} (hr : 1 ≤ r) (ys : Fin r → Fin n) :
    (tournamentMaxSeq δ p hr ys).expectedTotalQueries (maxQueryEnv p x) ≤
      tournamentMaxExpectedQueries r δ p := by
  simpa [tournamentMaxSeq, tMaxExpFrom, tournamentMaxExpectedQueries_def] using
    (tournamentMaxAux_queries hδ0 hδ12 hp0 hp12 x 0 r hr ys).right

private lemma tournamentMaxAux_outputProb_eq_zero_of_notMem {n : ℕ} (δ p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → ℝ) (i : ℕ) :
    ∀ (r : ℕ) (hr : 1 ≤ r) (ys : Fin r → Fin n) (a : Fin n),
      a ∉ Set.range ys →
        (tournamentMaxAux δ p i r hr ys).outputProb (maxQueryEnv p x) a = 0
  | r, hr, ys, a, ha => by
    have hν : ∀ q, maxQueryEnv p x q ∈ Set.Icc 0 1 :=
      maxQueryEnv_mem_Icc hp0 hp1 x
    unfold tournamentMaxAux
    split_ifs with h2
    · rw [SeqStrategy.outputProb_bind _ _ hν]
      refine Finset.sum_eq_zero fun outcomes _ ↦ ?_
      have hnot : a ∉ Set.range (tournamentRoundWinners r ys outcomes) := by
        rintro ⟨j, rfl⟩
        exact ha ⟨tournamentWinnerIdx r outcomes j, rfl⟩
      rw [tournamentMaxAux_outputProb_eq_zero_of_notMem δ p hp0 hp1 x (i + 1) ((r + 1) / 2)
        (by omega) _ a hnot, mul_zero]
    · have ha_ne : ys ⟨0, hr⟩ ≠ a := fun heq ↦ ha ⟨⟨0, hr⟩, heq⟩
      simp [SeqStrategy.outputProb_pure, ha_ne]
termination_by r _ _ _ _ => r
decreasing_by omega

theorem tournamentMaxSeq_outputProb_eq_zero_of_notMem {n : ℕ} (δ p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → ℝ) {r : ℕ} (hr : 1 ≤ r) (ys : Fin r → Fin n)
    {a : Fin n} (ha : a ∉ Set.range ys) :
    (tournamentMaxSeq δ p hr ys).outputProb (maxQueryEnv p x) a = 0 :=
  tournamentMaxAux_outputProb_eq_zero_of_notMem δ p hp0 hp1 x 0 r hr ys a ha

private lemma tournamentMaxAux_successProb_ge {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) (x : Fin n → ℝ) (i : ℕ) :
    ∀ (r : ℕ) (hr : 1 ≤ r) (ys : Fin r → Fin n),
      1 - tMaxErrFrom δ p i r ≤
        ∑ a : Fin n with (a ∈ Set.range ys ∧ ∀ m : Fin r, x (ys m) ≤ x a),
          (tournamentMaxAux δ p i r hr ys).outputProb (maxQueryEnv p x) a
  | r, hr, ys => by
    have hν : ∀ q, maxQueryEnv p x q ∈ Set.Icc 0 1 :=
      maxQueryEnv_mem_Icc hp0.le (by linarith) x
    unfold tournamentMaxAux
    split_ifs with h2
    · obtain ⟨htol0, _, htol12⟩ := tournamentRoundTol_bounds hδ0 hδ12 i
      let f : Fin (r / 2) → SeqStrategy (Fin n × Fin n) Bool := fun j ↦
        noisyCompareSeq (tournamentRoundTol δ i) p
          (ys ⟨2 * j.val, by omega⟩) (ys ⟨2 * j.val + 1, by omega⟩)
      have hf_fin : ∀ j : Fin (r / 2),
          (f j).ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ := fun j ↦
        (noisyCompareSeq_expectedTotalQueries_eq htol0 htol12 hp0 hp12 x _ _).left
      have hseq_fin : (SeqStrategy.seqFinM (r / 2) f).ennrealExpectedTotalQueries
          (maxQueryEnv p x) ≠ ⊤ :=
        (SeqStrategy.expectedTotalQueries_seqFinM_le (r / 2) f hν hf_fin).left
      obtain ⟨mStar, _, hmStar_max⟩ :=
        Finset.exists_max_image Finset.univ (fun m : Fin r ↦ x (ys m))
          ⟨⟨0, hr⟩, Finset.mem_univ _⟩
      let goodA : Finset (Fin (r / 2) → Bool) :=
        if hm : mStar.val / 2 < r / 2 then
          let j₀ : Fin (r / 2) := ⟨mStar.val / 2, hm⟩
          let a₀ := ys ⟨2 * j₀.val, by omega⟩
          let a₁ := ys ⟨2 * j₀.val + 1, by omega⟩
          if x a₀ = x a₁ then Finset.univ
          else Finset.univ.filter fun v ↦ v j₀ = decide (x a₀ < x a₁)
        else Finset.univ
      have hgoodA_prob :
          1 - checkBitErrorProb (tournamentRoundTol δ i) p ≤
            ∑ v ∈ goodA, (SeqStrategy.seqFinM (r / 2) f).outputProb (maxQueryEnv p x) v := by
        dsimp only [goodA]
        split_ifs with hm hxeq
        · rw [sum_outputProb_eq_one_of_fin _ hν hseq_fin]
          linarith [(checkBit_error_and_queries_bounds htol0 htol12 hp0 hp12).left]
        · let j₀ : Fin (r / 2) := ⟨mStar.val / 2, hm⟩
          rw [seqFinM_single_coord_prob_sum f hν hf_fin j₀]
          have herr := noisyCompareSeq_errorProb_eq htol0 htol12 hp0 hp12 x
            (ys ⟨2 * j₀.val, by omega⟩) (ys ⟨2 * j₀.val + 1, by omega⟩)
          rw [SeqStrategy.errorProb_def] at herr
          linarith
        · rw [sum_outputProb_eq_one_of_fin _ hν hseq_fin]
          linarith [(checkBit_error_and_queries_bounds htol0 htol12 hp0 hp12).left]
      have hrec : ∀ v ∈ goodA,
          1 - tMaxErrFrom δ p (i + 1) ((r + 1) / 2) ≤
            ∑ a : Fin n with (a ∈ Set.range ys ∧ ∀ m : Fin r, x (ys m) ≤ x a),
              (tournamentMaxAux δ p (i + 1) ((r + 1) / 2) (by omega)
                (tournamentRoundWinners r ys v)).outputProb (maxQueryEnv p x) a := by
        intro v hv
        have ih := tournamentMaxAux_successProb_ge hδ0 hδ12 hp0 hp12 x (i + 1) ((r + 1) / 2)
          (by omega) (tournamentRoundWinners r ys v)
        refine ih.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
        · intro a ha
          rw [Finset.mem_filter] at ha ⊢
          rcases ha with ⟨_, ⟨j, rfl⟩, ha_max⟩
          refine ⟨Finset.mem_univ _, ⟨tournamentWinnerIdx r v j, rfl⟩, fun m ↦ ?_⟩
          refine le_trans (hmStar_max m (Finset.mem_univ m)) ?_
          dsimp only [goodA] at hv
          split_ifs at hv with hm hxeq
          · let j₀ : Fin ((r + 1) / 2) := ⟨mStar.val / 2, by omega⟩
            have hxeq' :
                x (ys ⟨2 * (mStar.val / 2), by omega⟩) =
                  x (ys ⟨2 * (mStar.val / 2) + 1, by omega⟩) := hxeq
            have hw : x (ys mStar) ≤ x (tournamentRoundWinners r ys v j₀) := by
              rw [tournamentRoundWinners, tournamentWinnerIdx_of_lt v (hm : j₀.val < r / 2)]
              dsimp only [j₀]
              have hchoice : mStar.val = 2 * (mStar.val / 2) ∨
                  mStar.val = 2 * (mStar.val / 2) + 1 := by omega
              rcases hchoice with hL | hR
              · have hm_eq : ys mStar = ys ⟨2 * (mStar.val / 2), by omega⟩ := by
                  congr 1; exact Fin.ext hL
                rw [hm_eq]; split_ifs <;> [exact hxeq'.le; exact le_rfl]
              · have hm_eq : ys mStar = ys ⟨2 * (mStar.val / 2) + 1, by omega⟩ := by
                  congr 1; exact Fin.ext hR
                rw [hm_eq]; split_ifs <;> [exact le_rfl; exact hxeq'.symm.le]
            exact hw.trans (ha_max j₀)
          · let j₀ : Fin ((r + 1) / 2) := ⟨mStar.val / 2, by omega⟩
            have hxeq' :
                x (ys ⟨2 * (mStar.val / 2), by omega⟩) ≠
                  x (ys ⟨2 * (mStar.val / 2) + 1, by omega⟩) := hxeq
            have hvj : v ⟨mStar.val / 2, hm⟩ =
                decide (x (ys ⟨2 * (mStar.val / 2), by omega⟩) <
                  x (ys ⟨2 * (mStar.val / 2) + 1, by omega⟩)) := by
              have := (Finset.mem_filter.mp hv).right; simpa using this
            have hw : ys (tournamentWinnerIdx r v j₀) = ys mStar := by
              rw [tournamentWinnerIdx_of_lt v (hm : j₀.val < r / 2)]
              dsimp only [j₀]
              have hchoice : mStar.val = 2 * (mStar.val / 2) ∨
                  mStar.val = 2 * (mStar.val / 2) + 1 := by omega
              rcases hchoice with hL | hR
              · have hm_eq : ys mStar = ys ⟨2 * (mStar.val / 2), by omega⟩ := by
                  congr 1; exact Fin.ext hL
                have hnotlt : ¬ x (ys ⟨2 * (mStar.val / 2), by omega⟩) <
                    x (ys ⟨2 * (mStar.val / 2) + 1, by omega⟩) := by
                  rw [← hm_eq]; exact not_lt.mpr (hmStar_max _ (Finset.mem_univ _))
                simp [hvj, hnotlt, hm_eq]
              · have hm_eq : ys mStar = ys ⟨2 * (mStar.val / 2) + 1, by omega⟩ := by
                  congr 1; exact Fin.ext hR
                have hlt' : x (ys ⟨2 * (mStar.val / 2), by omega⟩) <
                    x (ys ⟨2 * (mStar.val / 2) + 1, by omega⟩) := by
                  have hle' : x (ys ⟨2 * (mStar.val / 2), by omega⟩) ≤
                      x (ys ⟨2 * (mStar.val / 2) + 1, by omega⟩) := by
                    rw [← hm_eq]; exact hmStar_max _ (Finset.mem_univ _)
                  exact lt_of_le_of_ne hle' hxeq'
                simp [hvj, hlt', hm_eq]
            exact hw ▸ ha_max j₀
          · let j₀ : Fin ((r + 1) / 2) := ⟨r / 2, by omega⟩
            have hm_val : mStar.val = r - 1 := by have := mStar.isLt; omega
            have hm_eq : mStar = ⟨r - 1, by omega⟩ := Fin.ext hm_val
            have hnot : ¬ j₀.val < r / 2 := by dsimp only [j₀]; exact lt_irrefl _
            have hw : ys (tournamentWinnerIdx r v j₀) = ys mStar := by
              rw [tournamentWinnerIdx_bye v hnot, hm_eq]
            exact hw ▸ ha_max j₀
        · intro _ _ _; exact SeqStrategy.outputProb_nonneg _ _ _
      have hcomb := bind_good_outputProb_ge (SeqStrategy.seqFinM (r / 2) f) _ hν goodA
        (Finset.univ.filter fun a : Fin n ↦ a ∈ Set.range ys ∧ ∀ m : Fin r, x (ys m) ≤ x a)
        (checkBit_error_and_queries_bounds htol0 htol12 hp0 hp12).left
        (tMaxErrFrom_nonneg hδ0 hδ12 hp0 hp12 (i + 1) ((r + 1) / 2))
        hgoodA_prob hrec
      rwa [← tMaxErrFrom_succ i h2] at hcomb
    · have hr1 : r = 1 := by omega
      subst hr1
      have hmem : ys ⟨0, hr⟩ ∈
          Finset.univ.filter (fun a : Fin n ↦ a ∈ Set.range ys ∧ ∀ m : Fin 1, x (ys m) ≤ x a) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ⟨⟨0, hr⟩, rfl⟩, fun m ↦ by
          have : m = ⟨0, hr⟩ := Subsingleton.elim m _; rw [this]⟩
      have hge : (1 : ℝ) ≤
          ∑ a ∈ Finset.univ.filter
              (fun a : Fin n ↦ a ∈ Set.range ys ∧ ∀ m : Fin 1, x (ys m) ≤ x a),
            (SeqStrategy.pure (ys ⟨0, hr⟩) : SeqStrategy (Fin n × Fin n) (Fin n)).outputProb
              (maxQueryEnv p x) a := by
        calc (1 : ℝ) = (SeqStrategy.pure (ys ⟨0, hr⟩) :
              SeqStrategy (Fin n × Fin n) (Fin n)).outputProb (maxQueryEnv p x) (ys ⟨0, hr⟩) := by
                simp [SeqStrategy.outputProb_pure]
          _ ≤ _ := Finset.single_le_sum
              (f := fun a : Fin n ↦ (SeqStrategy.pure (ys ⟨0, hr⟩) :
                SeqStrategy (Fin n × Fin n) (Fin n)).outputProb (maxQueryEnv p x) a)
              (fun _ _ ↦ SeqStrategy.outputProb_nonneg _ _ _) hmem
      simpa [tMaxErrFrom] using hge
termination_by r _ _ => r
decreasing_by omega

/-- Probability that `tournamentMaxSeq` returns an element of `ys` achieving the maximum of `x`
on `ys` is at least `1 - tournamentMaxErrorBound r δ p`. -/
theorem tournamentMaxSeq_successProb_ge {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → ℝ) {r : ℕ} (hr : 1 ≤ r) (ys : Fin r → Fin n) :
    1 - tournamentMaxErrorBound r δ p ≤
      ∑ a : Fin n with (a ∈ Set.range ys ∧ ∀ m : Fin r, x (ys m) ≤ x a),
        (tournamentMaxSeq δ p hr ys).outputProb (maxQueryEnv p x) a := by
  simpa [tournamentMaxSeq, tMaxErrFrom, tournamentMaxErrorBound_def] using
    tournamentMaxAux_successProb_ge hδ0 hδ12 hp0 hp12 x 0 r hr ys

/-- Whenever `ys` covers `Fin n` (or contains a unique strict maximizer `u` of `x` on `ys`),
`tournamentMaxSeq` errors against `u` with probability at most `tournamentMaxErrorBound r δ p`. -/
theorem tournamentMaxSeq_errorProb_le {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {x : Fin n → ℝ} {r : ℕ} (hr : 1 ≤ r) (ys : Fin r → Fin n) {u : Fin n}
    (hu_mem : u ∈ Set.range ys)
    (hu_strict : ∀ m : Fin r, ys m ≠ u → x (ys m) < x u) :
    (tournamentMaxSeq δ p hr ys).errorProb (maxQueryEnv p x) u ≤
      tournamentMaxErrorBound r δ p := by
  have hge := tournamentMaxSeq_successProb_ge hδ0 hδ12 hp0 hp12 x hr ys
  have hsub : Finset.univ.filter (fun a : Fin n ↦ a ∈ Set.range ys ∧ ∀ m : Fin r, x (ys m) ≤ x a) ⊆
      {u} := by
    intro a ha
    obtain ⟨_, hmem_range, hle_max⟩ := Finset.mem_filter.mp ha
    rw [Finset.mem_singleton]
    by_contra hne
    rcases hu_mem with ⟨m₀, rfl⟩
    have hlt := hu_strict (Classical.choose hmem_range) (by
      rw [Classical.choose_spec hmem_range]; exact hne)
    rw [Classical.choose_spec hmem_range] at hlt
    linarith [hle_max m₀]
  have hsum_le :
      (∑ a ∈ Finset.univ.filter
          (fun a : Fin n ↦ a ∈ Set.range ys ∧ ∀ m : Fin r, x (ys m) ≤ x a),
          (tournamentMaxSeq δ p hr ys).outputProb (maxQueryEnv p x) a) ≤
        (tournamentMaxSeq δ p hr ys).outputProb (maxQueryEnv p x) u := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      SeqStrategy.outputProb_nonneg _ _ _).trans ?_
    simp
  rw [SeqStrategy.errorProb_def]
  linarith

/-- **Algorithm 5 (`Tournament_Max`) Lemma 4.2 on the actual `SeqStrategy`**. -/
theorem tournamentMaxSeq_lemma_tournament {n : ℕ} [NeZero n] {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {x : Fin n → ℝ} (hinj : Function.Injective x) :
    (tournamentMaxSeq δ p (NeZero.one_le (n := n)) id).errorProb (maxQueryEnv p x) (maxIndex x) ≤
      δ ∧
    (tournamentMaxSeq δ p (NeZero.one_le (n := n)) id).expectedTotalQueries (maxQueryEnv p x) ≤
      tournamentConst *
        ((n : ℝ) / (1 - Real.binEntropy p) + (n : ℝ) * Real.log (1 / δ) / bscKL p) := by
  obtain ⟨_, hbd_err, _, hbd_q⟩ := tournamentMax_error_and_queries_bounds n hδ0 hδ12 hp0 hp12
  have herr := tournamentMaxSeq_errorProb_le hδ0 hδ12 hp0 hp12 (NeZero.one_le (n := n)) id
    ⟨maxIndex x, rfl⟩
    (fun m hm ↦ (strictMaxIndex_def x (maxIndex x)).mp
      (strictMaxIndex_maxIndex_of_injective hinj) m hm)
  have hq := tournamentMaxSeq_expectedTotalQueries_le hδ0 hδ12 hp0 hp12 x
    (NeZero.one_le (n := n)) id
  exact ⟨herr.trans hbd_err, hq.trans hbd_q⟩

/-! ### Algorithm 2 (`Tournament_OR`) Analysis (Lemma 3.2 & Literal-`δ` Discrepancy) -/

private lemma tournamentOrElimAux_queries {n : ℕ} {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (x : Fin n → Bool) (i : ℕ) :
    ∀ (r : ℕ) (hr : 1 ≤ r) (ys : Fin r → Fin n),
      (tournamentOrElimAux δ p i r hr ys).ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ ∧
      (tournamentOrElimAux δ p i r hr ys).expectedTotalQueries (orQueryEnv p x) ≤
        tMaxExpFrom δ p i r
  | r, hr, ys => by
    have hν : ∀ q, orQueryEnv p x q ∈ Set.Icc 0 1 :=
      orQueryEnv_mem_Icc hp0.le (by linarith) x
    unfold tournamentOrElimAux
    split_ifs with h2
    · obtain ⟨htol0, _, htol12⟩ := tournamentRoundTol_bounds hδ0 hδ12 i
      let f : Fin (r / 2) → SeqStrategy (Fin n) Bool := fun j ↦
        checkBitSeq (tournamentRoundTol δ i) p (ys ⟨2 * j.val, by omega⟩)
      have hf_eq : ∀ j : Fin (r / 2),
          (f j).ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ ∧
          (f j).expectedTotalQueries (orQueryEnv p x) =
            checkBitExpectedQueries (tournamentRoundTol δ i) p := fun j ↦
        checkBitSeq_expectedTotalQueries_eq htol0 htol12 hp0 hp12 x _
      obtain ⟨hseq_fin, hseq_le⟩ :=
        SeqStrategy.expectedTotalQueries_seqFinM_le (r / 2) f hν (fun j ↦ (hf_eq j).left)
      have hseq_bound : (SeqStrategy.seqFinM (r / 2) f).expectedTotalQueries (orQueryEnv p x) ≤
          ((r / 2 : ℕ) : ℝ) * checkBitExpectedQueries (tournamentRoundTol δ i) p := by
        refine hseq_le.trans (le_of_eq ?_)
        simp_rw [fun j ↦ (hf_eq j).right]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hrec : ∀ outcomes : Fin (r / 2) → Bool,
          (tournamentOrElimAux δ p (i + 1) ((r + 1) / 2) (by omega)
              (tournamentOrRoundWinners r ys outcomes)).ennrealExpectedTotalQueries
              (orQueryEnv p x) ≠ ⊤ ∧
          (tournamentOrElimAux δ p (i + 1) ((r + 1) / 2) (by omega)
              (tournamentOrRoundWinners r ys outcomes)).expectedTotalQueries (orQueryEnv p x) ≤
            tMaxExpFrom δ p (i + 1) ((r + 1) / 2) := fun outcomes ↦
        tournamentOrElimAux_queries hδ0 hδ12 hp0 hp12 x (i + 1) ((r + 1) / 2) (by omega) _
      have hres := bind_expectedTotalQueries_round_le (SeqStrategy.seqFinM (r / 2) f) _ hν
        hseq_fin (fun o ↦ (hrec o).left) hseq_bound (fun o ↦ (hrec o).right)
        (tMaxExpFrom_nonneg hδ0 hδ12 hp0 hp12 (i + 1) ((r + 1) / 2))
      rwa [← tMaxExpFrom_succ i h2] at hres
    · have hr1 : r = 1 := by omega
      subst hr1
      simp [SeqStrategy.ennrealExpectedTotalQueries_pure,
        SeqStrategy.expectedTotalQueries_pure, tMaxExpFrom]
termination_by r _ _ => r
decreasing_by omega

theorem tournamentOrSeq_ennrealExpectedTotalQueries_ne_top {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → Bool) (r : ℕ) (ys : Fin r → Fin n) :
    (tournamentOrSeq δ p r ys).ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ := by
  have hν : ∀ q, orQueryEnv p x q ∈ Set.Icc 0 1 :=
    orQueryEnv_mem_Icc hp0.le (by linarith) x
  cases r with
  | zero => simp [tournamentOrSeq, SeqStrategy.ennrealExpectedTotalQueries_pure]
  | succ r' =>
    obtain ⟨helim_fin, helim_le⟩ :=
      tournamentOrElimAux_queries hδ0 hδ12 hp0 hp12 x 0 (r' + 1) (by omega) ys
    obtain ⟨_, _, hcb_nn, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
    exact (bind_expectedTotalQueries_round_le (tournamentOrElimAux δ p 0 (r' + 1) (by omega) ys)
      (fun idx ↦ checkBitSeq δ p idx) hν helim_fin
      (fun idx ↦ (checkBitSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x idx).left)
      helim_le
      (fun idx ↦ (checkBitSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x idx).right.le)
      hcb_nn).left

theorem tournamentOrSeq_expectedTotalQueries_le {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → Bool) (r : ℕ) (ys : Fin r → Fin n) :
    (tournamentOrSeq δ p r ys).expectedTotalQueries (orQueryEnv p x) ≤
      tournamentOrExpectedQueries r δ p := by
  have hν : ∀ q, orQueryEnv p x q ∈ Set.Icc 0 1 :=
    orQueryEnv_mem_Icc hp0.le (by linarith) x
  cases r with
  | zero =>
    simp [tournamentOrSeq, SeqStrategy.expectedTotalQueries_pure, tournamentOrExpectedQueries_def]
  | succ r' =>
    obtain ⟨helim_fin, helim_le⟩ :=
      tournamentOrElimAux_queries hδ0 hδ12 hp0 hp12 x 0 (r' + 1) (by omega) ys
    obtain ⟨_, _, hcb_nn, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
    have hres := (bind_expectedTotalQueries_round_le
      (tournamentOrElimAux δ p 0 (r' + 1) (by omega) ys)
      (fun idx ↦ checkBitSeq δ p idx) hν helim_fin
      (fun idx ↦ (checkBitSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x idx).left)
      helim_le
      (fun idx ↦ (checkBitSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x idx).right.le)
      hcb_nn).right
    simpa [tournamentOrSeq, tournamentOrExpectedQueries_def, tournamentMaxExpectedQueries_def,
      tMaxExpFrom] using hres

private lemma tournamentOrElimAux_outputProb_eq_zero_of_notMem {n : ℕ} (δ p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → Bool) (i : ℕ) :
    ∀ (r : ℕ) (hr : 1 ≤ r) (ys : Fin r → Fin n) (a : Fin n),
      a ∉ Set.range ys →
        (tournamentOrElimAux δ p i r hr ys).outputProb (orQueryEnv p x) a = 0
  | r, hr, ys, a, ha => by
    have hν : ∀ q, orQueryEnv p x q ∈ Set.Icc 0 1 :=
      orQueryEnv_mem_Icc hp0 hp1 x
    unfold tournamentOrElimAux
    split_ifs with h2
    · rw [SeqStrategy.outputProb_bind _ _ hν]
      refine Finset.sum_eq_zero fun outcomes _ ↦ ?_
      have hnot : a ∉ Set.range (tournamentOrRoundWinners r ys outcomes) := by
        rintro ⟨j, rfl⟩
        exact ha ⟨tournamentOrWinnerIdx r outcomes j, rfl⟩
      rw [tournamentOrElimAux_outputProb_eq_zero_of_notMem δ p hp0 hp1 x (i + 1) ((r + 1) / 2)
        (by omega) _ a hnot, mul_zero]
    · have ha_ne : ys ⟨0, hr⟩ ≠ a := fun heq ↦ ha ⟨⟨0, hr⟩, heq⟩
      simp [SeqStrategy.outputProb_pure, ha_ne]
termination_by r _ _ _ _ => r
decreasing_by omega

/-- On any all-zero candidate vector `ys` (`∀ m, x (ys m) = false`), literal `tournamentOrSeq`
has exact error probability `checkBitErrorProb δ p` (when `1 ≤ r`) and `0` (when `r = 0`). -/
theorem tournamentOrSeq_errorProb_false {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {x : Fin n → Bool} {r : ℕ} (ys : Fin r → Fin n)
    (hallZero : ∀ m : Fin r, x (ys m) = false) :
    (tournamentOrSeq δ p r ys).errorProb (orQueryEnv p x) false =
      if r = 0 then 0 else checkBitErrorProb δ p := by
  have hν : ∀ q, orQueryEnv p x q ∈ Set.Icc 0 1 :=
    orQueryEnv_mem_Icc hp0.le (by linarith) x
  cases r with
  | zero => simp [tournamentOrSeq, SeqStrategy.errorProb_def, SeqStrategy.outputProb_pure]
  | succ r' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, tournamentOrSeq, SeqStrategy.errorProb_def]
    rw [SeqStrategy.outputProb_bind _ _ hν]
    have helim_fin :=
      (tournamentOrElimAux_queries hδ0 hδ12 hp0 hp12 x 0 (r' + 1) (by omega) ys).left
    have hsum1 := sum_outputProb_eq_one_of_fin
      (tournamentOrElimAux δ p 0 (r' + 1) (by omega) ys) hν helim_fin
    have hval : ∀ idx : Fin n,
        (tournamentOrElimAux δ p 0 (r' + 1) (by omega) ys).outputProb (orQueryEnv p x) idx *
          (checkBitSeq δ p idx).outputProb (orQueryEnv p x) false =
        (tournamentOrElimAux δ p 0 (r' + 1) (by omega) ys).outputProb (orQueryEnv p x) idx *
          (1 - checkBitErrorProb δ p) := by
      intro idx
      by_cases hmem : idx ∈ Set.range ys
      · rcases hmem with ⟨m, rfl⟩
        have hcb := checkBitSeq_errorProb_eq hδ0 hδ12 hp0 hp12 x (ys m)
        rw [hallZero m, SeqStrategy.errorProb_def] at hcb
        rw [show (checkBitSeq δ p (ys m)).outputProb (orQueryEnv p x) false =
          1 - checkBitErrorProb δ p by linarith]
      · rw [tournamentOrElimAux_outputProb_eq_zero_of_notMem δ p hp0.le (by linarith) x 0 (r' + 1)
          (by omega) ys idx hmem, zero_mul, zero_mul]
    simp_rw [hval, ← Finset.sum_mul, hsum1, one_mul]
    ring

private lemma tournamentOrElimAux_true_prob_ge {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) (x : Fin n → Bool) (i : ℕ) :
    ∀ (r : ℕ) (hr : 1 ≤ r) (ys : Fin r → Fin n),
      (∃ m : Fin r, x (ys m) = true) →
        1 - tMaxErrFrom δ p i r ≤
          ∑ a : Fin n with x a = true,
            (tournamentOrElimAux δ p i r hr ys).outputProb (orQueryEnv p x) a
  | r, hr, ys, ⟨mStar, hmStar⟩ => by
    have hν : ∀ q, orQueryEnv p x q ∈ Set.Icc 0 1 :=
      orQueryEnv_mem_Icc hp0.le (by linarith) x
    unfold tournamentOrElimAux
    split_ifs with h2
    · obtain ⟨htol0, _, htol12⟩ := tournamentRoundTol_bounds hδ0 hδ12 i
      let f : Fin (r / 2) → SeqStrategy (Fin n) Bool := fun j ↦
        checkBitSeq (tournamentRoundTol δ i) p (ys ⟨2 * j.val, by omega⟩)
      have hf_fin : ∀ j : Fin (r / 2),
          (f j).ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ := fun j ↦
        (checkBitSeq_expectedTotalQueries_eq htol0 htol12 hp0 hp12 x _).left
      have hseq_fin : (SeqStrategy.seqFinM (r / 2) f).ennrealExpectedTotalQueries
          (orQueryEnv p x) ≠ ⊤ :=
        (SeqStrategy.expectedTotalQueries_seqFinM_le (r / 2) f hν hf_fin).left
      let goodA : Finset (Fin (r / 2) → Bool) :=
        if hm : mStar.val / 2 < r / 2 then
          let j₀ : Fin (r / 2) := ⟨mStar.val / 2, hm⟩
          if x (ys ⟨2 * j₀.val, by omega⟩) = true then
            Finset.univ.filter fun v ↦ v j₀ = true
          else
            Finset.univ.filter fun v ↦ v j₀ = false
        else Finset.univ
      have hgoodA_prob :
          1 - checkBitErrorProb (tournamentRoundTol δ i) p ≤
            ∑ v ∈ goodA, (SeqStrategy.seqFinM (r / 2) f).outputProb (orQueryEnv p x) v := by
        dsimp only [goodA]
        split_ifs with hm hxL
        · let j₀ : Fin (r / 2) := ⟨mStar.val / 2, hm⟩
          rw [seqFinM_single_coord_prob_sum f hν hf_fin j₀]
          have herr := checkBitSeq_errorProb_eq htol0 htol12 hp0 hp12 x
            (ys ⟨2 * j₀.val, by omega⟩)
          rw [hxL, SeqStrategy.errorProb_def] at herr
          linarith
        · let j₀ : Fin (r / 2) := ⟨mStar.val / 2, hm⟩
          rw [seqFinM_single_coord_prob_sum f hν hf_fin j₀]
          have hfalse : x (ys ⟨2 * j₀.val, by omega⟩) = false := Bool.eq_false_iff.mpr hxL
          have herr := checkBitSeq_errorProb_eq htol0 htol12 hp0 hp12 x
            (ys ⟨2 * j₀.val, by omega⟩)
          rw [hfalse, SeqStrategy.errorProb_def] at herr
          linarith
        · rw [sum_outputProb_eq_one_of_fin _ hν hseq_fin]
          linarith [(checkBit_error_and_queries_bounds htol0 htol12 hp0 hp12).left]
      have hrec : ∀ v ∈ goodA,
          1 - tMaxErrFrom δ p (i + 1) ((r + 1) / 2) ≤
            ∑ a : Fin n with x a = true,
              (tournamentOrElimAux δ p (i + 1) ((r + 1) / 2) (by omega)
                (tournamentOrRoundWinners r ys v)).outputProb (orQueryEnv p x) a := by
        intro v hv
        apply tournamentOrElimAux_true_prob_ge hδ0 hδ12 hp0 hp12 x (i + 1) ((r + 1) / 2) (by omega)
        dsimp only [goodA] at hv
        split_ifs at hv with hm hxL
        · let j₀ : Fin ((r + 1) / 2) := ⟨mStar.val / 2, by omega⟩
          have hvj : v ⟨mStar.val / 2, hm⟩ = true := by
            have := (Finset.mem_filter.mp hv).right; simpa using this
          refine ⟨j₀, ?_⟩
          rw [tournamentOrRoundWinners, tournamentOrWinnerIdx_of_lt v (hm : j₀.val < r / 2)]
          dsimp only [j₀]
          simp [hvj, hxL]
        · let j₀ : Fin ((r + 1) / 2) := ⟨mStar.val / 2, by omega⟩
          have hvj : v ⟨mStar.val / 2, hm⟩ = false := by
            have := (Finset.mem_filter.mp hv).right; simpa using this
          have hchoice : mStar.val = 2 * (mStar.val / 2) ∨
              mStar.val = 2 * (mStar.val / 2) + 1 := by omega
          have hmR : mStar.val = 2 * (mStar.val / 2) + 1 := by
            rcases hchoice with hL | hR
            · exfalso; apply hxL
              have : ys ⟨2 * (mStar.val / 2), by omega⟩ = ys mStar := by
                congr 1; exact Fin.ext hL.symm
              rwa [this]
            · exact hR
          refine ⟨j₀, ?_⟩
          rw [tournamentOrRoundWinners, tournamentOrWinnerIdx_of_lt v (hm : j₀.val < r / 2)]
          dsimp only [j₀]
          have hidx : ys ⟨2 * (mStar.val / 2) + 1, by omega⟩ = ys mStar := by
            congr 1; exact Fin.ext hmR.symm
          simp [hvj, hidx, hmStar]
        · let j₀ : Fin ((r + 1) / 2) := ⟨r / 2, by omega⟩
          have hm_val : mStar.val = r - 1 := by have := mStar.isLt; omega
          have hm_eq : mStar = ⟨r - 1, by omega⟩ := Fin.ext hm_val
          have hnot : ¬ j₀.val < r / 2 := by dsimp only [j₀]; exact lt_irrefl _
          refine ⟨j₀, ?_⟩
          rw [tournamentOrRoundWinners, tournamentOrWinnerIdx_bye v hnot, ← hm_eq]
          exact hmStar
      have hcomb := bind_good_outputProb_ge (SeqStrategy.seqFinM (r / 2) f) _ hν goodA
        (Finset.univ.filter fun a : Fin n ↦ x a = true)
        (checkBit_error_and_queries_bounds htol0 htol12 hp0 hp12).left
        (tMaxErrFrom_nonneg hδ0 hδ12 hp0 hp12 (i + 1) ((r + 1) / 2))
        hgoodA_prob hrec
      rwa [← tMaxErrFrom_succ i h2] at hcomb
    · have hr1 : r = 1 := by omega
      subst hr1
      have hm0 : mStar = ⟨0, hr⟩ := Subsingleton.elim mStar _
      rw [hm0] at hmStar
      have hmem : ys ⟨0, hr⟩ ∈ Finset.univ.filter (fun a : Fin n ↦ x a = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmStar⟩
      have hge : (1 : ℝ) ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ x a = true),
          (SeqStrategy.pure (ys ⟨0, hr⟩) : SeqStrategy (Fin n) (Fin n)).outputProb
            (orQueryEnv p x) a := by
        calc (1 : ℝ) = (SeqStrategy.pure (ys ⟨0, hr⟩) :
              SeqStrategy (Fin n) (Fin n)).outputProb (orQueryEnv p x) (ys ⟨0, hr⟩) := by
                simp [SeqStrategy.outputProb_pure]
          _ ≤ _ := Finset.single_le_sum
              (f := fun a : Fin n ↦ (SeqStrategy.pure (ys ⟨0, hr⟩) :
                SeqStrategy (Fin n) (Fin n)).outputProb (orQueryEnv p x) a)
              (fun _ _ ↦ SeqStrategy.outputProb_nonneg _ _ _) hmem
      simpa [tMaxErrFrom] using hge
termination_by r _ _ _ => r
decreasing_by omega

/-- On any candidate vector `ys` containing at least one `1`-bit (`∃ m, x (ys m) = true`), literal
`tournamentOrSeq δ p r ys` has error probability at most `tournamentMaxErrorBound r δ p +
checkBitErrorProb δ p`. -/
theorem tournamentOrSeq_errorProb_true_le {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {x : Fin n → Bool} {r : ℕ} (ys : Fin r → Fin n)
    (hhas : ∃ m : Fin r, x (ys m) = true) :
    (tournamentOrSeq δ p r ys).errorProb (orQueryEnv p x) true ≤
      tournamentMaxErrorBound r δ p + checkBitErrorProb δ p := by
  have hν : ∀ q, orQueryEnv p x q ∈ Set.Icc 0 1 :=
    orQueryEnv_mem_Icc hp0.le (by linarith) x
  cases r with
  | zero => rcases hhas with ⟨m, _⟩; exact Fin.elim0 m
  | succ r' =>
    have hge := tournamentOrElimAux_true_prob_ge hδ0 hδ12 hp0 hp12 x 0 (r' + 1) (by omega) ys hhas
    have hcomb := bind_good_outputProb_ge
      (tournamentOrElimAux δ p 0 (r' + 1) (by omega) ys)
      (fun idx ↦ checkBitSeq δ p idx) hν
      (Finset.univ.filter fun a : Fin n ↦ x a = true) {true}
      (tMaxErrFrom_nonneg hδ0 hδ12 hp0 hp12 0 (r' + 1))
      (checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12).left
      hge
      (fun idx hidx ↦ by
        rw [Finset.sum_singleton]
        have hx : x idx = true := (Finset.mem_filter.mp hidx).right
        have herr := checkBitSeq_errorProb_eq hδ0 hδ12 hp0 hp12 x idx
        rw [hx, SeqStrategy.errorProb_def] at herr
        linarith)
    rw [Finset.sum_singleton] at hcomb
    change 1 - (tMaxErrFrom δ p 0 (r' + 1) + checkBitErrorProb δ p) ≤
        ((tournamentOrElimAux δ p 0 (r' + 1) (by omega) ys).bind
          fun idx ↦ checkBitSeq δ p idx).outputProb (orQueryEnv p x) true at hcomb
    dsimp only [tMaxErrFrom] at hcomb
    simp only [Nat.zero_add] at hcomb
    rw [tournamentOrSeq, SeqStrategy.errorProb_def, tournamentMaxErrorBound_def]
    linarith

/-- **Repaired Algorithm 2 (`Tournament_OR` with `δ / 2` rescaling, Lemma 3.2)**:
for every `x : Fin n → Bool` (`n ≥ 1`), `δ ∈ (0, 1/2)`, `p ∈ (0, 1/2)`, `tournamentOrRescaledSeq δ
p n id` computes `noisyOrFun x` with worst-case error probability at most `δ` and expected total
queries at most `2 * tournamentConst * (n / (1 - H(p)) + n * log(1/δ) / bscKL p)` (specifically
`≤ tournamentOrExpectedQueries n (δ / 2) p`). -/
theorem tournamentOrRescaledSeq_lemma_tournament_or {n : ℕ}
    {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → Bool) :
    (tournamentOrRescaledSeq δ p n id).errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ ∧
    (tournamentOrRescaledSeq δ p n id).expectedTotalQueries (orQueryEnv p x) ≤
      tournamentOrExpectedQueries n (δ / 2) p ∧
    (tournamentOrRescaledSeq δ p n id).expectedTotalQueries (orQueryEnv p x) ≤
      (2 * tournamentConst) *
        ((n : ℝ) / (1 - Real.binEntropy p) + (n : ℝ) * Real.log (1 / δ) / bscKL p) := by
  have hδ2_pos : 0 < δ / 2 := by linarith
  have hδ2_lt : δ / 2 < 1 / 2 := by linarith
  obtain ⟨_, _, hbd2_zero, _, hbd2_q⟩ :=
    tournamentOr_error_and_queries_bounds n hδ2_pos hδ2_lt hp0 hp12
  have herr : (tournamentOrRescaledSeq δ p n id).errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ := by
    dsimp only [tournamentOrRescaledSeq]
    by_cases hor : noisyOrFun x = true
    · rw [hor]
      obtain ⟨i, hi⟩ := noisyOrFun_eq_true_iff.mp hor
      have hle := tournamentOrSeq_errorProb_true_le hδ2_pos hδ2_lt hp0 hp12 id ⟨i, hi⟩
      obtain ⟨_, hbd_err, _⟩ := tournamentOr_error_and_queries_bounds n hδ0 hδ12 hp0 hp12
      calc (tournamentOrSeq (δ / 2) p n id).errorProb (orQueryEnv p x) true
        _ ≤ tournamentMaxErrorBound n (δ / 2) p + checkBitErrorProb (δ / 2) p := hle
        _ = tournamentOrErrorBound n δ p := (tournamentOrErrorBound_def n δ p).symm
        _ ≤ δ := hbd_err
    · have hf : noisyOrFun x = false := Bool.eq_false_iff.mpr hor
      rw [hf]
      have hall : ∀ m : Fin n, x (id m) = false := noisyOrFun_eq_false_iff.mp hf
      have hle := tournamentOrSeq_errorProb_false hδ2_pos hδ2_lt hp0 hp12 id hall
      rw [hle]
      split_ifs
      · exact hδ0.le
      · exact hbd2_zero.trans (by linarith)
  have hq1 : (tournamentOrRescaledSeq δ p n id).expectedTotalQueries (orQueryEnv p x) ≤
      tournamentOrExpectedQueries n (δ / 2) p :=
    tournamentOrSeq_expectedTotalQueries_le hδ2_pos hδ2_lt hp0 hp12 x n id
  have hlog_le : Real.log (1 / (δ / 2)) ≤ 2 * Real.log (1 / δ) := by
    have hlog2_le : Real.log 2 ≤ Real.log (1 / δ) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
    have hadd : Real.log (1 / (δ / 2)) = Real.log (1 / δ) + Real.log 2 := by
      rw [show 1 / (δ / 2) = (1 / δ) * 2 by ring,
        Real.log_mul (one_div_pos.mpr hδ0).ne' (by norm_num)]
    linarith
  have hkl : 0 < bscKL p := bscKL_pos hp0 hp12
  have hent : 0 < 1 - Real.binEntropy p := one_sub_binEntropy_pos p
  have hC : 0 < tournamentConst := tournamentConst_pos
  have hq2 : tournamentOrExpectedQueries n (δ / 2) p ≤
      (2 * tournamentConst) *
        ((n : ℝ) / (1 - Real.binEntropy p) + (n : ℝ) * Real.log (1 / δ) / bscKL p) := by
    refine hbd2_q.trans ?_
    have hfirst_nn : 0 ≤ (n : ℝ) / (1 - Real.binEntropy p) := by positivity
    have hdiv_le : (n : ℝ) * Real.log (1 / (δ / 2)) / bscKL p ≤
        2 * ((n : ℝ) * Real.log (1 / δ) / bscKL p) := by
      calc (n : ℝ) * Real.log (1 / (δ / 2)) / bscKL p
        _ ≤ (n : ℝ) * (2 * Real.log (1 / δ)) / bscKL p := by gcongr
        _ = 2 * ((n : ℝ) * Real.log (1 / δ) / bscKL p) := by ring
    nlinarith
  exact ⟨herr, hq1, hq1.trans hq2⟩

/-- **Explicit Counterexample to Literal Algorithm 2 without
`δ / 2` Rescaling**: at `n = 2`, `x = ![true, false]` (`OR(x) = true`), `δ = 1 / 4`, and
`p = 1 / 4`, `tournamentOrSeq (1 / 4) (1 / 4) 2 id` has exact error probability `15 / 56 > 1 / 4`.
-/
theorem tournamentOrSeq_literal_delta_counterexample :
    let δ : ℝ := 1 / 4
    let p : ℝ := 1 / 4
    let x : Fin 2 → Bool := ![true, false]
    0 < δ ∧ δ < 1 / 2 ∧ 0 < p ∧ p < 1 / 2 ∧ noisyOrFun x = true ∧
      (tournamentOrSeq δ p 2 id).errorProb (orQueryEnv p x) (noisyOrFun x) = 15 / 56 ∧
      δ < (tournamentOrSeq δ p 2 id).errorProb (orQueryEnv p x) (noisyOrFun x) := by
  dsimp only
  have hδ0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hδ12 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hp0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hp12 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have htol0 : tournamentRoundTol (1 / 4 : ℝ) 0 = 1 / 16 := by
    rw [tournamentRoundTol_def]; norm_num
  have hK1 : checkBitThreshold (1 / 4 : ℝ) (1 / 4 : ℝ) = 1 := by
    rw [checkBitThreshold_def]
    have hlog_ne : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
    have hdiv : Real.log ((1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ)) /
        Real.log ((1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ)) = 1 := by
      rw [show (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ) = 3 by norm_num, div_self hlog_ne]
    rw [hdiv, Nat.ceil_one]
  have hK2 : checkBitThreshold (1 / 16 : ℝ) (1 / 4 : ℝ) = 3 := by
    rw [checkBitThreshold_def]
    have hrat1 : (1 - (1 / 16 : ℝ)) / (1 / 16 : ℝ) = 15 := by norm_num
    have hrat2 : (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ) = 3 := by norm_num
    rw [hrat1, hrat2]
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hle3 : Real.log 15 / Real.log 3 ≤ 3 := by
      rw [div_le_iff₀ hlog3]
      calc Real.log 15 ≤ Real.log ((3 : ℝ) ^ (3 : ℕ)) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 3 * Real.log 3 := by rw [Real.log_pow]; ring
    have hgt2 : (2 : ℝ) < Real.log 15 / Real.log 3 := by
      rw [lt_div_iff₀ hlog3]
      calc (2 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ (2 : ℕ)) := by rw [Real.log_pow]; ring
        _ < Real.log 15 := Real.log_lt_log (by norm_num) (by norm_num)
    exact le_antisymm (Nat.ceil_le.mpr hle3) (by
      by_contra hlt; push Not at hlt
      have : (⌈Real.log 15 / Real.log 3⌉₊ : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hlt
      linarith [Nat.le_ceil (Real.log 15 / Real.log 3)])
  have herr1 : checkBitErrorProb (1 / 4 : ℝ) (1 / 4 : ℝ) = 1 / 4 := by
    rw [checkBitErrorProb_def, hK1]; norm_num
  have herr2 : checkBitErrorProb (1 / 16 : ℝ) (1 / 4 : ℝ) = 1 / 28 := by
    rw [checkBitErrorProb_def, hK2]; norm_num
  let x : Fin 2 → Bool := ![true, false]
  have hor : noisyOrFun x = true := by simp [noisyOrFun_eq_true_iff, x]
  have hν : ∀ q, orQueryEnv (1 / 4) x q ∈ Set.Icc 0 1 :=
    orQueryEnv_mem_Icc (by norm_num) (by norm_num) x
  have hstep1 :
      (tournamentOrElimAux (1 / 4) (1 / 4) 0 2 (by omega) id).outputProb
          (orQueryEnv (1 / 4) x) 0 = 27 / 28 ∧
      (tournamentOrElimAux (1 / 4) (1 / 4) 0 2 (by omega) id).outputProb
          (orQueryEnv (1 / 4) x) 1 = 1 / 28 := by
    rw [tournamentOrElimAux]
    simp only [Nat.le_refl, ↓reduceDIte, htol0]
    have hfin0 : (checkBitSeq (1 / 16) (1 / 4) (0 : Fin 2)).ennrealExpectedTotalQueries
        (orQueryEnv (1 / 4) x) ≠ ⊤ :=
      (checkBitSeq_expectedTotalQueries_eq (δ := 1 / 16) (p := 1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) x 0).left
    have hc0 := checkBitSeq_errorProb_eq (δ := 1 / 16) (p := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) x (0 : Fin 2)
    have hx0 : x (0 : Fin 2) = true := rfl
    rw [hx0, SeqStrategy.errorProb_def, herr2] at hc0
    have hcb_T : (checkBitSeq (1 / 16) (1 / 4) (0 : Fin 2)).outputProb (orQueryEnv (1 / 4) x) true =
        27 / 28 := by linarith
    have hsum_cb := sum_bool_outputProb_eq_one (checkBitSeq (1 / 16) (1 / 4) (0 : Fin 2)) hν hfin0
    have hcb_F : (checkBitSeq (1 / 16) (1 / 4) (0 : Fin 2)).outputProb
        (orQueryEnv (1 / 4) x) false =
        1 / 28 := by linarith
    have hseq_eq : ∀ (b : Bool),
        (SeqStrategy.seqFinM 1 fun (_ : Fin 1) ↦
          checkBitSeq (1 / 16) (1 / 4) (0 : Fin 2)).outputProb (orQueryEnv (1 / 4) x)
          (fun _ ↦ b) =
        (checkBitSeq (1 / 16) (1 / 4) (0 : Fin 2)).outputProb (orQueryEnv (1 / 4) x) b := fun b ↦ by
      rw [SeqStrategy.outputProb_seqFinM _ _ hν]; simp
    let hev : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun v ↦ v 0
        invFun := fun b _ ↦ b
        left_inv := fun v ↦ funext fun j ↦ by simp [Fin.eq_zero j]
        right_inv := fun _ ↦ rfl }
    have hsymm : ∀ b : Bool, hev.symm b = fun _ ↦ b := fun _ ↦ rfl
    have hT := hseq_eq true
    have hF := hseq_eq false
    constructor
    · rw [SeqStrategy.outputProb_bind _ _ hν]
      have huniq : ∀ v : Fin 1 → Bool,
          (tournamentOrElimAux (1 / 4) (1 / 4) 1 1 (by omega)
            (tournamentOrRoundWinners 2 id v)).outputProb (orQueryEnv (1 / 4) x) (0 : Fin 2) =
            if v 0 = true then 1 else 0 := fun v ↦ by
        rw [tournamentOrElimAux]
        simp only [Nat.not_le_of_gt (by omega : 1 < 2), ↓reduceDIte,
          SeqStrategy.outputProb_pure, tournamentOrRoundWinners, tournamentOrWinnerIdx]
        cases hvb : v 0 <;> simp [hvb]
      rw [← Equiv.sum_comp hev.symm, Fintype.sum_bool, hsymm, hsymm]
      simp only [one_div] at huniq hT hF hcb_T ⊢
      change ((SeqStrategy.seqFinM 1 fun j : Fin 1 ↦
            checkBitSeq (16⁻¹ : ℝ) (4⁻¹ : ℝ) (id ⟨2 * j.val, by omega⟩)).outputProb
              (orQueryEnv (4⁻¹ : ℝ) x) (fun _ ↦ true)) *
          (tournamentOrElimAux (4⁻¹ : ℝ) (4⁻¹ : ℝ) 1 1 (by omega)
            (tournamentOrRoundWinners 2 id fun _ ↦ true)).outputProb
              (orQueryEnv (4⁻¹ : ℝ) x) 0 +
        ((SeqStrategy.seqFinM 1 fun j : Fin 1 ↦
            checkBitSeq (16⁻¹ : ℝ) (4⁻¹ : ℝ) (id ⟨2 * j.val, by omega⟩)).outputProb
              (orQueryEnv (4⁻¹ : ℝ) x) (fun _ ↦ false)) *
          (tournamentOrElimAux (4⁻¹ : ℝ) (4⁻¹ : ℝ) 1 1 (by omega)
            (tournamentOrRoundWinners 2 id fun _ ↦ false)).outputProb
              (orQueryEnv (4⁻¹ : ℝ) x) 0 = 27 / 28
      have hfn : (fun j : Fin 1 ↦ checkBitSeq (16⁻¹ : ℝ) (4⁻¹ : ℝ) (id ⟨2 * j.val, by omega⟩)) =
          fun _ ↦ checkBitSeq (16⁻¹ : ℝ) (4⁻¹ : ℝ) (0 : Fin 2) :=
        funext fun j ↦ by simp [Fin.eq_zero j]
      rw [hfn, hT, hF, huniq, huniq]
      simp [hcb_T]
    · rw [SeqStrategy.outputProb_bind _ _ hν]
      have huniq : ∀ v : Fin 1 → Bool,
          (tournamentOrElimAux (1 / 4) (1 / 4) 1 1 (by omega)
            (tournamentOrRoundWinners 2 id v)).outputProb (orQueryEnv (1 / 4) x) (1 : Fin 2) =
            if v 0 = false then 1 else 0 := fun v ↦ by
        rw [tournamentOrElimAux]
        simp only [Nat.not_le_of_gt (by omega : 1 < 2), ↓reduceDIte,
          SeqStrategy.outputProb_pure, tournamentOrRoundWinners, tournamentOrWinnerIdx]
        cases hvb : v 0 <;> simp [hvb]
      rw [← Equiv.sum_comp hev.symm, Fintype.sum_bool, hsymm, hsymm]
      simp only [one_div] at huniq hT hF hcb_F ⊢
      change ((SeqStrategy.seqFinM 1 fun j : Fin 1 ↦
            checkBitSeq (16⁻¹ : ℝ) (4⁻¹ : ℝ) (id ⟨2 * j.val, by omega⟩)).outputProb
              (orQueryEnv (4⁻¹ : ℝ) x) (fun _ ↦ true)) *
          (tournamentOrElimAux (4⁻¹ : ℝ) (4⁻¹ : ℝ) 1 1 (by omega)
            (tournamentOrRoundWinners 2 id fun _ ↦ true)).outputProb
              (orQueryEnv (4⁻¹ : ℝ) x) 1 +
        ((SeqStrategy.seqFinM 1 fun j : Fin 1 ↦
            checkBitSeq (16⁻¹ : ℝ) (4⁻¹ : ℝ) (id ⟨2 * j.val, by omega⟩)).outputProb
              (orQueryEnv (4⁻¹ : ℝ) x) (fun _ ↦ false)) *
          (tournamentOrElimAux (4⁻¹ : ℝ) (4⁻¹ : ℝ) 1 1 (by omega)
            (tournamentOrRoundWinners 2 id fun _ ↦ false)).outputProb
              (orQueryEnv (4⁻¹ : ℝ) x) 1 = 28⁻¹
      have hfn : (fun j : Fin 1 ↦ checkBitSeq (16⁻¹ : ℝ) (4⁻¹ : ℝ) (id ⟨2 * j.val, by omega⟩)) =
          fun _ ↦ checkBitSeq (16⁻¹ : ℝ) (4⁻¹ : ℝ) (0 : Fin 2) :=
        funext fun j ↦ by simp [Fin.eq_zero j]
      rw [hfn, hT, hF, huniq, huniq]
      simp [hcb_F]
  have hfinal :
      (tournamentOrSeq (1 / 4) (1 / 4) 2 id).errorProb (orQueryEnv (1 / 4) x) true = 15 / 56 := by
    rw [tournamentOrSeq, SeqStrategy.errorProb_def, SeqStrategy.outputProb_bind _ _ hν,
      Fin.sum_univ_two]
    have hc0 := checkBitSeq_errorProb_eq (δ := 1 / 4) (p := 1 / 4) hδ0 hδ12 hp0 hp12 x (0 : Fin 2)
    have hc1 := checkBitSeq_errorProb_eq (δ := 1 / 4) (p := 1 / 4) hδ0 hδ12 hp0 hp12 x (1 : Fin 2)
    have hx0 : x (0 : Fin 2) = true := rfl
    have hx1 : x (1 : Fin 2) = false := rfl
    rw [hx0, SeqStrategy.errorProb_def, herr1] at hc0
    rw [hx1, SeqStrategy.errorProb_def, herr1] at hc1
    have hfin1 : (checkBitSeq (1 / 4) (1 / 4) (1 : Fin 2)).ennrealExpectedTotalQueries
        (orQueryEnv (1 / 4) x) ≠ ⊤ :=
      (checkBitSeq_expectedTotalQueries_eq (δ := 1 / 4) (p := 1 / 4) hδ0 hδ12 hp0 hp12 x 1).left
    have hsum1 := sum_bool_outputProb_eq_one (checkBitSeq (1 / 4) (1 / 4) (1 : Fin 2)) hν hfin1
    have h0T : (checkBitSeq (1 / 4) (1 / 4) (0 : Fin 2)).outputProb (orQueryEnv (1 / 4) x) true =
        3 / 4 := by linarith
    have h1T : (checkBitSeq (1 / 4) (1 / 4) (1 : Fin 2)).outputProb (orQueryEnv (1 / 4) x) true =
        1 / 4 := by linarith
    rw [hstep1.left, hstep1.right, h0T, h1T]
    norm_num
  refine ⟨hδ0, hδ12, hp0, hp12, hor, ?_, ?_⟩
  · rw [hor, hfinal]
  · rw [hor, hfinal]; norm_num

end Papers.arxiv_2309_03986
