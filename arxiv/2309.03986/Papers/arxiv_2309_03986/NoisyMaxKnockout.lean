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

public import Papers.arxiv_2309_03986.NoisyMaxAlgo

import Papers.arxiv_2309_03986.CheckBit
import Papers.arxiv_2309_03986.SeqCompose

/-!
# Remark 4.1 Sequential Knockout Strategy and Asymptotic Separation from `NoisyMax`

This module formalizes the actual sequential $(n - 1)$-comparison knockout baseline from Remark 4.1
of Banghua Zhu, Ziao Wang, Nadim Ghaddar, Jiantao Jiao, and Lele Wang, *"Noisy Computing of the
$\mathsf{OR}$ and $\mathsf{MAX}$ Functions"* (`arXiv:2309.03986v1`), under standard Lean axioms.

## Main declarations

- **Remark 4.1 sequential knockout strategy (line 546)**:
  - `naiveKnockoutFrom`, `naiveKnockoutSeq`, `naiveKnockoutSeq_def`, `naiveKnockoutPolicy`,
    `naiveKnockoutPolicy_def`.
  - Exact query and error bounds: `naiveKnockoutSeq_expectedTotalQueries_eq_of_one`,
    `naiveKnockoutSeq_sum_maxIndices_ge_of_one`, `naiveKnockoutSeq_expectedTotalQueries_eq`,
    `naiveKnockoutSeq_sum_maxIndices_ge`, `naiveKnockoutSeq_errorProb_le_of_strictMaxIndex`,
    `naiveKnockoutSeq_errorProb_le`, `naiveKnockoutPolicy_errorProb_le`,
    `naiveKnockoutPolicy_expectedTotalQueries_eq`.
- **Asymptotic query scaling and separation (line 547)**:
  - `naiveKnockout_asymptotic_queries_sub_one`, `naiveKnockout_asymptotic_queries`,
    `naiveKnockout_separation_from_noisyMax`.

## Source correspondence

- `journal_paper.tex`:
  - Section 4.2 (Remark 4.1, lines 546–548).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2309_03986

/-! ### Part A: Remark 4.1 Actual Sequential Knockout Strategy and Asymptotic Separation -/

/-- Iterative sequential knockout loop comparing current champion `c` against indices
`m, m + 1, ..., n - 1` using `noisyCompareSeq δ_step p c i` and keeping the winner. -/
noncomputable def naiveKnockoutFrom {n : ℕ} (δ_step p : ℝ) (c : Fin n) (m : ℕ) :
    SeqStrategy (Fin n × Fin n) (Fin n) :=
  if hmn : m < n then
    let i : Fin n := ⟨m, hmn⟩
    (noisyCompareSeq δ_step p c i).bind fun b ↦
      naiveKnockoutFrom δ_step p (if b then i else c) (m + 1)
  else
    SeqStrategy.pure c
termination_by n - m

/-- Actual sequential $(n - 1)$-comparison knockout strategy (Remark 4.1, Section 4.2, line 546):
tracks the running champion starting at `0` and compares against `1, ..., n - 1` via
`noisyCompareSeq (δ / ((n - 1 : ℕ) : ℝ)) p`. For `n = 1`, halts immediately and returns `0`. -/
noncomputable def naiveKnockoutSeq (n : ℕ) [NeZero n] (δ p : ℝ) :
    SeqStrategy (Fin n × Fin n) (Fin n) :=
  naiveKnockoutFrom (δ / ((n - 1 : ℕ) : ℝ)) p 0 1

theorem naiveKnockoutSeq_def (n : ℕ) [NeZero n] (δ p : ℝ) :
    naiveKnockoutSeq n δ p = naiveKnockoutFrom (δ / ((n - 1 : ℕ) : ℝ)) p 0 1 := (rfl)

/-- Canonical `RandSeqPolicy` packaging `naiveKnockoutSeq n δ p`. -/
noncomputable def naiveKnockoutPolicy (n : ℕ) [NeZero n] (δ p : ℝ) :
    RandSeqPolicy Unit (Fin n × Fin n) (Fin n) :=
  RandSeqPolicy.deterministic (naiveKnockoutSeq n δ p)

theorem naiveKnockoutPolicy_def (n : ℕ) [NeZero n] (δ p : ℝ) :
    naiveKnockoutPolicy n δ p = RandSeqPolicy.deterministic (naiveKnockoutSeq n δ p) := (rfl)

private lemma ext_maxQueryEnv_mem_Icc {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin n → ℝ) (q : Fin n × Fin n) : maxQueryEnv p x q ∈ Set.Icc 0 1 := by
  rw [maxQueryEnv_def]; exact bscBitParam_mem_Icc hp0 hp1 _

private lemma ext_sum_outputProb_eq_one_fin {Q α : Type*} [Fintype α] [DecidableEq α]
    (s : SeqStrategy Q α) {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1)
    (hfin : s.ennrealExpectedTotalQueries ν ≠ ⊤) : ∑ a : α, s.outputProb ν a = 1 := by
  have hnone : Tendsto (fun n : ℕ ↦ (s.evalTree n).outputProb ν none) atTop (nhds 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun n ↦ (s.evalTree n).outputProb_nonneg hν none) ?_
      ((tendsto_const_nhds (x := s.expectedTotalQueries ν)).div_atTop
        tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [le_div_iff₀' (Nat.cast_pos.mpr hn), SeqStrategy.evalTree_def]
    exact (s.nat_mul_outputProb_none_le_expectedTotalQueries hν n []).trans
      ((SeqStrategy.evalTree_def s n) ▸ s.evalTree_expectedTotalQueries_le ν n hfin)
  simp_rw [SeqStrategy.outputProb_def]
  rw [← ENNReal.toReal_sum (fun a _ ↦ s.ennrealOutputProb_ne_top hν a),
    s.sum_ennrealOutputProb_eq_one_of_tendsto_none hν hnone, ENNReal.toReal_one]

private lemma ext_bind_good_outputProb_ge {Q α β : Type*} [Finite α] [DecidableEq α] [Finite β]
    [DecidableEq β] (s : SeqStrategy Q α) (k : α → SeqStrategy Q β) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (goodA : Finset α) (goodB : Finset β)
    {e₁ e₂ : ℝ} (he₁_nn : 0 ≤ e₁) (he₂_nn : 0 ≤ e₂)
    (hs_good : 1 - e₁ ≤ ∑ a ∈ goodA, s.outputProb ν a)
    (hk_good : ∀ a ∈ goodA, 1 - e₂ ≤ ∑ b ∈ goodB, (k a).outputProb ν b) :
    1 - (e₁ + e₂) ≤ ∑ b ∈ goodB, (s.bind k).outputProb ν b := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  by_cases he₂_gt : 1 < e₂
  · linarith [Finset.sum_nonneg fun b (_ : b ∈ goodB) ↦ (s.bind k).outputProb_nonneg ν b]
  · calc 1 - (e₁ + e₂)
      _ ≤ (1 - e₁) * (1 - e₂) := by nlinarith
      _ ≤ (∑ a ∈ goodA, s.outputProb ν a) * (1 - e₂) :=
          mul_le_mul_of_nonneg_right hs_good (by linarith)
      _ = ∑ a ∈ goodA, s.outputProb ν a * (1 - e₂) := Finset.sum_mul _ _ _
      _ ≤ ∑ a ∈ goodA, s.outputProb ν a * ∑ b ∈ goodB, (k a).outputProb ν b :=
          Finset.sum_le_sum fun a ha ↦
            mul_le_mul_of_nonneg_left (hk_good a ha) (s.outputProb_nonneg ν a)
      _ ≤ ∑ a : α, s.outputProb ν a * ∑ b ∈ goodB, (k a).outputProb ν b :=
          Finset.sum_le_univ_sum_of_nonneg fun a ↦ mul_nonneg (s.outputProb_nonneg ν a)
            (Finset.sum_nonneg fun _ _ ↦ SeqStrategy.outputProb_nonneg _ ν _)
      _ = ∑ b ∈ goodB, (s.bind k).outputProb ν b := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ (SeqStrategy.outputProb_bind s k hν b).symm

private lemma naiveKnockoutFrom_expectedTotalQueries_eq {n : ℕ} {δ_step p : ℝ}
    (hδ0 : 0 < δ_step) (hδ12 : δ_step < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → ℝ) :
    ∀ (m : ℕ) (c : Fin n),
      (naiveKnockoutFrom δ_step p c m).ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ ∧
      (naiveKnockoutFrom δ_step p c m).expectedTotalQueries (maxQueryEnv p x) =
        ((n - m : ℕ) : ℝ) * checkBitExpectedQueries δ_step p
  | m, c => by
    have hν := ext_maxQueryEnv_mem_Icc hp0.le (by linarith) x
    unfold naiveKnockoutFrom; split_ifs with hmn
    · let i : Fin n := ⟨m, hmn⟩; let comp := noisyCompareSeq δ_step p c i
      obtain ⟨hcomp_fin, hcomp_eq⟩ :=
        noisyCompareSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x c i
      have hrec : ∀ b : Bool, _ := fun b ↦
        naiveKnockoutFrom_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x (m + 1) (if b then i else c)
      obtain ⟨hfin, hexp⟩ := SeqStrategy.expectedTotalQueries_bind comp
        (fun b ↦ naiveKnockoutFrom δ_step p (if b then i else c) (m + 1))
        hν hcomp_fin fun b ↦ (hrec b).left
      refine ⟨hfin, hexp.trans ?_⟩
      have hsum : ∑ b : Bool, comp.outputProb (maxQueryEnv p x) b *
          (naiveKnockoutFrom δ_step p (if b then i else c) (m + 1)).expectedTotalQueries
            (maxQueryEnv p x) =
          ((n - (m + 1) : ℕ) : ℝ) * checkBitExpectedQueries δ_step p := by
        simp_rw [fun b ↦ (hrec b).right, ← Finset.sum_mul,
          ext_sum_outputProb_eq_one_fin comp hν hcomp_fin, one_mul]
      rw [hsum, show comp.expectedTotalQueries (maxQueryEnv p x) = checkBitExpectedQueries δ_step p
        from hcomp_eq, show n - m = 1 + (n - (m + 1)) by omega, Nat.cast_add, Nat.cast_one]
      ring
    · rw [SeqStrategy.ennrealExpectedTotalQueries_pure, SeqStrategy.expectedTotalQueries_pure,
        show n - m = 0 by omega]
      simp
termination_by m _ => n - m

private lemma naiveKnockoutFrom_sum_maxIndices_ge {n : ℕ} {δ_step p : ℝ}
    (hδ0 : 0 < δ_step) (hδ12 : δ_step < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → ℝ) :
    ∀ (m : ℕ) (c : Fin n), (∀ j : Fin n, j.val < m → x j ≤ x c) →
      1 - ((n - m : ℕ) : ℝ) * checkBitErrorProb δ_step p ≤
        ∑ a ∈ maxIndices x,
          (naiveKnockoutFrom δ_step p c m).outputProb (maxQueryEnv p x) a
  | m, c, hpref => by
    have hν := ext_maxQueryEnv_mem_Icc hp0.le (by linarith) x
    have herr_nn : 0 ≤ checkBitErrorProb δ_step p :=
      (checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12).left
    unfold naiveKnockoutFrom; split_ifs with hmn
    · let i : Fin n := ⟨m, hmn⟩; let comp := noisyCompareSeq δ_step p c i
      obtain ⟨hcomp_fin, _⟩ :=
        noisyCompareSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x c i
      by_cases hxeq : x c = x i
      · have hpref_next : ∀ b : Bool, ∀ j : Fin n, j.val < m + 1 →
            x j ≤ x (if b then i else c) := fun b j hj ↦ by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | hj_eq
          · have hle := hpref j hj_lt; split_ifs <;> linarith
          · rw [show j = i from Fin.ext hj_eq]; split_ifs <;> linarith
        have hcomb := ext_bind_good_outputProb_ge comp
          (fun b ↦ naiveKnockoutFrom δ_step p (if b then i else c) (m + 1)) hν
          Finset.univ (maxIndices x) le_rfl (mul_nonneg (Nat.cast_nonneg _) herr_nn)
          (by rw [ext_sum_outputProb_eq_one_fin comp hν hcomp_fin]; linarith) fun b _ ↦
            naiveKnockoutFrom_sum_maxIndices_ge hδ0 hδ12 hp0 hp12 x (m + 1)
              (if b then i else c) (hpref_next b)
        have hsub : ((n - (m + 1) : ℕ) : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le_sub_left (Nat.le_succ m) n
        linarith [mul_le_mul_of_nonneg_right hsub herr_nn]
      · let b₀ : Bool := decide (x c < x i)
        have hcomp_err := noisyCompareSeq_errorProb_eq hδ0 hδ12 hp0 hp12 x c i
        rw [SeqStrategy.errorProb_def] at hcomp_err
        have hpref_next : ∀ j : Fin n, j.val < m + 1 →
            x j ≤ x (if b₀ then i else c) := fun j hj ↦ by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | hj_eq
          · have hle := hpref j hj_lt; dsimp only [b₀]
            by_cases hlt : x c < x i
            · simp only [decide_eq_true hlt, ↓reduceIte]; exact hle.trans hlt.le
            · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]; exact hle
          · rw [show j = i from Fin.ext hj_eq]; dsimp only [b₀]
            by_cases hlt : x c < x i <;> simp [hlt, not_lt.mp]
        have hcomb := ext_bind_good_outputProb_ge comp
          (fun b ↦ naiveKnockoutFrom δ_step p (if b then i else c) (m + 1)) hν
          {b₀} (maxIndices x) herr_nn (mul_nonneg (Nat.cast_nonneg _) herr_nn)
          (by rw [Finset.sum_singleton]; linarith) fun b hb ↦ by
            rw [Finset.mem_singleton] at hb; subst hb
            exact naiveKnockoutFrom_sum_maxIndices_ge hδ0 hδ12 hp0 hp12 x (m + 1)
              (if b₀ then i else c) hpref_next
        have hcast : ((n - m : ℕ) : ℝ) * checkBitErrorProb δ_step p =
            checkBitErrorProb δ_step p + ((n - (m + 1) : ℕ) : ℝ) * checkBitErrorProb δ_step p := by
          rw [show n - m = 1 + (n - (m + 1)) by omega, Nat.cast_add, Nat.cast_one]; ring
        linarith
    · have hc_mem : c ∈ maxIndices x := mem_maxIndices_iff.mpr fun j ↦
        hpref j (Nat.lt_of_lt_of_le j.isLt (not_lt.mp hmn))
      have hsum : ∑ a ∈ maxIndices x,
          (SeqStrategy.pure c : SeqStrategy (Fin n × Fin n) (Fin n)).outputProb
            (maxQueryEnv p x) a = 1 := by
        simp_rw [SeqStrategy.outputProb_pure]; rw [Finset.sum_ite_eq]; simp [hc_mem]
      rw [hsum, show n - m = 0 by omega, Nat.cast_zero, zero_mul, sub_zero]
termination_by m _ _ => n - m

/-- Exact query-count identity for `naiveKnockoutSeq` in the degenerate case `n = 1`. -/
theorem naiveKnockoutSeq_expectedTotalQueries_eq_of_one (δ p : ℝ) (x : Fin 1 → ℝ) :
    (naiveKnockoutSeq 1 δ p).ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ ∧
    (naiveKnockoutSeq 1 δ p).expectedTotalQueries (maxQueryEnv p x) =
      naiveKnockoutExpectedQueries 1 δ p := by
  have heq : naiveKnockoutSeq 1 δ p = SeqStrategy.pure 0 := by
    rw [naiveKnockoutSeq_def, naiveKnockoutFrom]; simp
  rw [heq, SeqStrategy.ennrealExpectedTotalQueries_pure, SeqStrategy.expectedTotalQueries_pure,
    naiveKnockoutExpectedQueries_def]
  simp

/-- Exact success probability `1` for `naiveKnockoutSeq` in the degenerate case `n = 1`. -/
theorem naiveKnockoutSeq_sum_maxIndices_ge_of_one (δ p : ℝ) (x : Fin 1 → ℝ) :
    1 - naiveKnockoutErrorBound 1 δ p ≤
      ∑ a ∈ maxIndices x, (naiveKnockoutSeq 1 δ p).outputProb (maxQueryEnv p x) a := by
  have heq : naiveKnockoutSeq 1 δ p = SeqStrategy.pure 0 := by
    rw [naiveKnockoutSeq_def, naiveKnockoutFrom]; simp
  have h0_mem : (0 : Fin 1) ∈ maxIndices x :=
    mem_maxIndices_iff.mpr fun j ↦ by rw [Subsingleton.elim j 0]
  rw [heq, naiveKnockoutErrorBound_def]
  simp_rw [SeqStrategy.outputProb_pure]
  rw [Finset.sum_ite_eq]; simp [h0_mem]

/-- **Remark 4.1 Exact Query Count (line 546)**:
for all $n \ge 2$, $\delta \in (0, 1/2)$, $p \in (0, 1/2)$, and $x : \mathrm{Fin}\ n \to
\mathbb{R}$,
`naiveKnockoutSeq n δ p` terminates a.s. with finite expected queries equal to
`naiveKnockoutExpectedQueries n δ p`. -/
theorem naiveKnockoutSeq_expectedTotalQueries_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → ℝ) :
    (naiveKnockoutSeq n δ p).ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ ∧
    (naiveKnockoutSeq n δ p).expectedTotalQueries (maxQueryEnv p x) =
      naiveKnockoutExpectedQueries n δ p := by
  have hn1_ge : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  have htol0 : 0 < δ / ((n - 1 : ℕ) : ℝ) := div_pos hδ0 (zero_lt_one.trans_le hn1_ge)
  have htol12 : δ / ((n - 1 : ℕ) : ℝ) < 1 / 2 := (div_le_self hδ0.le hn1_ge).trans_lt hδ12
  rw [naiveKnockoutSeq_def, naiveKnockoutExpectedQueries_def]
  exact naiveKnockoutFrom_expectedTotalQueries_eq htol0 htol12 hp0 hp12 x 1 0

/-- **Remark 4.1 Success Probability without Injectivity (line 546)**:
for all $n \ge 2$, $\delta \in (0, 1/2)$, $p \in (0, 1/2)$, and any $x : \mathrm{Fin}\ n \to
\mathbb{R}$,
`naiveKnockoutSeq n δ p` returns a maximizing index with probability at least
`1 - naiveKnockoutErrorBound n δ p`. -/
theorem naiveKnockoutSeq_sum_maxIndices_ge {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → ℝ) :
    1 - naiveKnockoutErrorBound n δ p ≤
      ∑ a ∈ maxIndices x, (naiveKnockoutSeq n δ p).outputProb (maxQueryEnv p x) a := by
  have hn1_ge : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  have htol0 : 0 < δ / ((n - 1 : ℕ) : ℝ) := div_pos hδ0 (zero_lt_one.trans_le hn1_ge)
  have htol12 : δ / ((n - 1 : ℕ) : ℝ) < 1 / 2 := (div_le_self hδ0.le hn1_ge).trans_lt hδ12
  rw [naiveKnockoutSeq_def, naiveKnockoutErrorBound_def]
  exact naiveKnockoutFrom_sum_maxIndices_ge htol0 htol12 hp0 hp12 x 1 0 fun j hj ↦ by
    have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
    rw [hj0]

/-- **Remark 4.1 Error Bound for Unique Strict Maximum**:
`errorProb ≤ naiveKnockoutErrorBound n δ p ≤ δ`. -/
theorem naiveKnockoutSeq_errorProb_le_of_strictMaxIndex {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {x : Fin n → ℝ} (hstrict : StrictMaxIndex x (maxIndex x)) :
    (naiveKnockoutSeq n δ p).errorProb (maxQueryEnv p x) (maxIndex x) ≤
      naiveKnockoutErrorBound n δ p ∧
    naiveKnockoutErrorBound n δ p ≤ δ := by
  have hge := naiveKnockoutSeq_sum_maxIndices_ge hn hδ0 hδ12 hp0 hp12 x
  rw [sum_maxIndices_eq_of_strictMaxIndex hstrict] at hge
  rw [SeqStrategy.errorProb_def]
  exact ⟨by linarith, (naiveKnockout_error_and_queries_bounds hn hδ0 hδ12 hp0 hp12).right.left⟩

/-- **Remark 4.1 Error Bound for Injective Inputs**:
`errorProb ≤ naiveKnockoutErrorBound n δ p ≤ δ`. -/
theorem naiveKnockoutSeq_errorProb_le {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {x : Fin n → ℝ} (hinj : Function.Injective x) :
    (naiveKnockoutSeq n δ p).errorProb (maxQueryEnv p x) (maxIndex x) ≤
      naiveKnockoutErrorBound n δ p ∧
    naiveKnockoutErrorBound n δ p ≤ δ :=
  naiveKnockoutSeq_errorProb_le_of_strictMaxIndex hn hδ0 hδ12 hp0 hp12
    (strictMaxIndex_maxIndex_of_injective hinj)

/-- `RandSeqPolicy` error bound for `naiveKnockoutPolicy`. -/
theorem naiveKnockoutPolicy_errorProb_le {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {x : Fin n → ℝ} (hinj : Function.Injective x) :
    (naiveKnockoutPolicy n δ p).errorProb (maxQueryEnv p x) (maxIndex x) ≤ δ := by
  rw [naiveKnockoutPolicy_def, RandSeqPolicy.deterministic_errorProb]
  have h := naiveKnockoutSeq_errorProb_le hn hδ0 hδ12 hp0 hp12 hinj
  exact h.left.trans h.right

/-- `RandSeqPolicy` expected-query identity for `naiveKnockoutPolicy`. -/
theorem naiveKnockoutPolicy_expectedTotalQueries_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → ℝ) :
    (naiveKnockoutPolicy n δ p).ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ ∧
    (naiveKnockoutPolicy n δ p).expectedTotalQueries (maxQueryEnv p x) =
      naiveKnockoutExpectedQueries n δ p := by
  rw [naiveKnockoutPolicy_def, RandSeqPolicy.deterministic_ennrealExpectedTotalQueries,
    RandSeqPolicy.deterministic_expectedTotalQueries]
  exact naiveKnockoutSeq_expectedTotalQueries_eq hn hδ0 hδ12 hp0 hp12 x

private lemma tendsto_log_one_div_atTop_extMax {u : ℕ → ℝ} (hu0 : ∀ᶠ k in atTop, 0 < u k)
    (hu_lim : Tendsto u atTop (nhds 0)) :
    Tendsto (fun k ↦ Real.log (1 / u k)) atTop atTop := by
  have hpos : Tendsto u atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu_lim, hu0⟩
  have hinv : Tendsto (fun k ↦ (u k)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hpos
  exact Real.tendsto_log_atTop.comp (by simpa [Function.comp_def, one_div] using hinv)

private lemma tendsto_checkBitExpectedQueries_ratio_one {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {u : ℕ → ℝ} (hu0 : ∀ᶠ k in atTop, 0 < u k) (hu_lim : Tendsto u atTop (nhds 0)) :
    Tendsto (fun k ↦ checkBitExpectedQueries (u k) p / (Real.log (1 / u k) / bscKL p))
      atTop (nhds 1) := by
  set r : ℝ := (1 - p) / p
  have hr : 1 < r := (one_lt_div hp0).mpr (by linarith)
  have hlog_r : 0 < Real.log r := Real.log_pos hr
  have h12 : 0 < 1 - 2 * p := by linarith
  have hlog_u := tendsto_log_one_div_atTop_extMax hu0 hu_lim
  have hlog_1u : Tendsto (fun k ↦ Real.log (1 - u k)) atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hu_lim).log (by norm_num)
  have hu12 : ∀ᶠ k in atTop, u k < 1 / 2 := hu_lim.eventually (gt_mem_nhds (by norm_num))
  have hlog_rat : Tendsto (fun k ↦ Real.log ((1 - u k) / u k) / Real.log (1 / u k))
      atTop (nhds 1) := by
    have hlim : Tendsto (fun k ↦ Real.log (1 - u k) / Real.log (1 / u k) + 1) atTop (nhds 1) := by
      simpa using (hlog_1u.div_atTop hlog_u).add (tendsto_const_nhds (x := (1 : ℝ)))
    refine hlim.congr' ?_
    filter_upwards [hu0, hu12, hlog_u.eventually_gt_atTop 0] with k huk0 huk12 hlogk
    rw [show (1 - u k) / u k = (1 - u k) * (1 / u k) by ring,
      Real.log_mul (by linarith) (div_pos one_pos huk0).ne']
    field_simp [hlogk.ne']
  have hK_ratio : Tendsto
      (fun k ↦ (checkBitThreshold (u k) p : ℝ) / (Real.log (1 / u k) / Real.log r))
      atTop (nhds 1) := by
    have hhigh : Tendsto
        (fun k ↦ Real.log ((1 - u k) / u k) / Real.log (1 / u k) +
          Real.log r / Real.log (1 / u k)) atTop (nhds 1) := by
      simpa using hlog_rat.add (tendsto_const_nhds.div_atTop hlog_u)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlog_rat hhigh ?_ ?_
    · filter_upwards [hu0, hu12, hlog_u.eventually_gt_atTop 0] with k huk0 huk12 hlogk
      have hK_ge : Real.log ((1 - u k) / u k) / Real.log r ≤ (checkBitThreshold (u k) p : ℝ) := by
        rw [checkBitThreshold_def]; exact Nat.le_ceil _
      have hdiv := div_le_div_of_nonneg_right hK_ge (div_pos hlogk hlog_r).le
      rwa [div_div_div_cancel_right₀ hlog_r.ne'] at hdiv
    · filter_upwards [hu0, hu12, hlog_u.eventually_gt_atTop 0] with k huk0 huk12 hlogk
      have hrat_pos : 0 < Real.log ((1 - u k) / u k) / Real.log r :=
        div_pos (Real.log_pos ((one_lt_div huk0).mpr (by linarith))) hlog_r
      have hK_lt : (checkBitThreshold (u k) p : ℝ) <
          Real.log ((1 - u k) / u k) / Real.log r + 1 := by
        rw [checkBitThreshold_def]; exact Nat.ceil_lt_add_one hrat_pos.le
      have hdiv := div_le_div_of_nonneg_right hK_lt.le (div_pos hlogk hlog_r).le
      have hrhs : (Real.log ((1 - u k) / u k) / Real.log r + 1) /
          (Real.log (1 / u k) / Real.log r) =
          Real.log ((1 - u k) / u k) / Real.log (1 / u k) + Real.log r / Real.log (1 / u k) := by
        field_simp [hlogk.ne', hlog_r.ne']
      rwa [hrhs] at hdiv
  have hrK_atTop : Tendsto (fun k ↦ r ^ checkBitThreshold (u k) p) atTop atTop := by
    have hinv : Tendsto (fun k ↦ 1 / u k) atTop atTop := by
      have ht := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, hu0⟩)
      simpa [Function.comp_def, one_div] using ht
    refine tendsto_atTop_mono' atTop ?_ (hinv.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards [hu0, hu12] with k huk0 huk12
    have hK_ge : Real.log ((1 - u k) / u k) / Real.log r ≤ (checkBitThreshold (u k) p : ℝ) := by
      rw [checkBitThreshold_def]; exact Nat.le_ceil _
    have hlog_le : Real.log ((1 - u k) / u k) ≤ Real.log (r ^ checkBitThreshold (u k) p) := by
      rw [Real.log_pow]; exact (div_le_iff₀ hlog_r).mp hK_ge
    have hpow := (Real.log_le_log_iff (div_pos (by linarith) huk0)
      (pow_pos (zero_lt_one.trans hr) _)).mp hlog_le
    rwa [show (1 - u k) / u k = 1 / u k - 1 by field_simp [huk0.ne']] at hpow
  have hfrac_one : Tendsto
      (fun k ↦ (r ^ checkBitThreshold (u k) p - 1) / (r ^ checkBitThreshold (u k) p + 1))
      atTop (nhds 1) := by
    have hsub : Tendsto (fun k ↦ 1 - 2 / (r ^ checkBitThreshold (u k) p + 1)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop (hrK_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    refine hsub.congr' ?_
    filter_upwards [hrK_atTop.eventually_gt_atTop 0] with k hrk
    field_simp [(by linarith : r ^ checkBitThreshold (u k) p + 1 ≠ 0)]; ring
  have hprod : Tendsto (fun k ↦
      ((checkBitThreshold (u k) p : ℝ) / (Real.log (1 / u k) / Real.log r)) *
      ((r ^ checkBitThreshold (u k) p - 1) / (r ^ checkBitThreshold (u k) p + 1)))
      atTop (nhds 1) := by simpa using hK_ratio.mul hfrac_one
  refine hprod.congr' ?_
  filter_upwards [hu0, hu12, hlog_u.eventually_gt_atTop 0] with k huk0 huk12 hlogk
  rw [checkBitExpectedQueries_def, bscKL_def]
  change ((checkBitThreshold (u k) p : ℝ) / (Real.log (1 / u k) / Real.log r)) *
      ((r ^ checkBitThreshold (u k) p - 1) / (r ^ checkBitThreshold (u k) p + 1)) =
    ((checkBitThreshold (u k) p : ℝ) / (1 - 2 * p) *
      ((r ^ checkBitThreshold (u k) p - 1) / (r ^ checkBitThreshold (u k) p + 1))) /
      (Real.log (1 / u k) / ((1 - 2 * p) * Real.log r))
  field_simp [hlogk.ne', hlog_r.ne', h12.ne']

/-- **Remark 4.1 Asymptotic Query Ratio (Exact $(n - 1)$ Scaling, line 547)**:
for fixed $p \in (0, 1/2)$, $n_k \to \infty$, and $0 < \delta_k < 1/2$,
$$\lim_{k \to \infty}
  \frac{\mathrm{naiveKnockoutExpectedQueries}\ n_k\ \delta_k\ p}
       {((n_k - 1)\log((n_k - 1)/\delta_k)) / D_{\mathsf{KL}}(p \| 1-p)} = 1.$$ -/
theorem naiveKnockout_asymptotic_queries_sub_one {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {n : ℕ → ℕ} (hn_tendsto : Tendsto n atTop atTop)
    {δ : ℕ → ℝ} (hδ0 : ∀ᶠ k in atTop, 0 < δ k) (hδ12 : ∀ᶠ k in atTop, δ k < 1 / 2) :
    Tendsto
      (fun k ↦ naiveKnockoutExpectedQueries (n k) (δ k) p /
        (((n k - 1 : ℕ) : ℝ) * Real.log (((n k - 1 : ℕ) : ℝ) / δ k) / bscKL p))
      atTop (nhds 1) := by
  let u : ℕ → ℝ := fun k ↦ δ k / ((n k - 1 : ℕ) : ℝ)
  have hu0 : ∀ᶠ k in atTop, 0 < u k := by
    filter_upwards [hδ0, hn_tendsto.eventually (eventually_ge_atTop 2)] with k hk0 hnk
    exact div_pos hk0 (by exact_mod_cast (by omega : 0 < n k - 1))
  have hu_lim : Tendsto u atTop (nhds 0) := by
    have hn1_atTop : Tendsto (fun k ↦ ((n k - 1 : ℕ) : ℝ)) atTop atTop := by
      refine Tendsto.congr' ?_
        ((tendsto_natCast_atTop_atTop.comp hn_tendsto).atTop_add
          (tendsto_const_nhds (x := (-1 : ℝ))))
      filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 1)] with k hnk
      dsimp only [Function.comp_apply]; rw [Nat.cast_sub hnk, Nat.cast_one]; ring
    refine squeeze_zero' (hu0.mono fun _ h ↦ h.le) ?_
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).div_atTop hn1_atTop)
    filter_upwards [hδ0, hδ12, hn_tendsto.eventually (eventually_ge_atTop 2)] with k hk0 hk12 hnk
    exact div_le_div_of_nonneg_right hk12.le (by exact_mod_cast (by omega : 0 < n k - 1) :
      (0 : ℝ) < ((n k - 1 : ℕ) : ℝ)).le
  refine (tendsto_checkBitExpectedQueries_ratio_one hp0 hp12 hu0 hu_lim).congr' ?_
  filter_upwards [hδ0, hn_tendsto.eventually (eventually_ge_atTop 2)] with k hk0 hnk
  have hn1 : ((n k - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n k - 1 ≠ 0)
  rw [naiveKnockoutExpectedQueries_def, show 1 / u k = ((n k - 1 : ℕ) : ℝ) / δ k by
    dsimp only [u]; rw [one_div_div]]
  field_simp [hn1]; ring

/-- **Remark 4.1 Asymptotic Query Ratio ($n\log(n/\delta)$ Form, line 547)**:
$$\lim_{k \to \infty}
  \frac{\mathrm{naiveKnockoutExpectedQueries}\ n_k\ \delta_k\ p}
       {(n_k \log(n_k / \delta_k)) / D_{\mathsf{KL}}(p \| 1-p)} = 1.$$ -/
theorem naiveKnockout_asymptotic_queries {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {n : ℕ → ℕ} (hn_tendsto : Tendsto n atTop atTop)
    {δ : ℕ → ℝ} (hδ0 : ∀ᶠ k in atTop, 0 < δ k) (hδ12 : ∀ᶠ k in atTop, δ k < 1 / 2) :
    Tendsto
      (fun k ↦ naiveKnockoutExpectedQueries (n k) (δ k) p /
        ((n k : ℝ) * Real.log ((n k : ℝ) / δ k) / bscKL p))
      atTop (nhds 1) := by
  have hn_real : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn_tendsto
  have hn_inv : Tendsto (fun k ↦ 1 - ((n k : ℝ))⁻¹) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hn_real)
  have hlog_nd : Tendsto (fun k ↦ Real.log ((n k : ℝ) / δ k)) atTop atTop := by
    refine Real.tendsto_log_atTop.comp (tendsto_atTop_mono' atTop ?_
      ((tendsto_const_nhds (x := (2 : ℝ))).pos_mul_atTop (by norm_num) hn_real))
    filter_upwards [hδ0, hδ12] with k hk0 hk12
    rw [le_div_iff₀ hk0]; nlinarith [Nat.cast_nonneg (α := ℝ) (n k)]
  have hlog_sub : Tendsto (fun k ↦ Real.log (((n k - 1 : ℕ) : ℝ) / (n k : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun k ↦ Real.log (1 - ((n k : ℝ))⁻¹)) atTop (nhds 0) := by
      simpa using hn_inv.log one_ne_zero
    refine h1.congr' ?_
    filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 1)] with k hnk
    have hne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hnk, Nat.cast_one, sub_div, div_self hne, one_div]
  have hlog_rat : Tendsto
      (fun k ↦ Real.log (((n k - 1 : ℕ) : ℝ) / δ k) / Real.log ((n k : ℝ) / δ k))
      atTop (nhds 1) := by
    have h1 : Tendsto
        (fun k ↦ 1 + Real.log (((n k - 1 : ℕ) : ℝ) / (n k : ℝ)) / Real.log ((n k : ℝ) / δ k))
        atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hlog_sub.div_atTop hlog_nd)
    refine h1.congr' ?_
    filter_upwards [hδ0, hn_tendsto.eventually (eventually_ge_atTop 2),
      hlog_nd.eventually_gt_atTop 0] with k hk0 hnk hlogk
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < ((n k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n k - 1)
    rw [show ((n k - 1 : ℕ) : ℝ) / δ k = (((n k - 1 : ℕ) : ℝ) / (n k : ℝ)) * ((n k : ℝ) / δ k)
      by field_simp [hn_pos.ne'],
      Real.log_mul (div_pos hn1_pos hn_pos).ne' (div_pos hn_pos hk0).ne']
    field_simp [hlogk.ne']; ring
  have hcomb := (naiveKnockout_asymptotic_queries_sub_one hp0 hp12 hn_tendsto hδ0 hδ12).mul
    (hn_inv.mul hlog_rat)
  rw [mul_one, mul_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hδ0, hδ12, hn_tendsto.eventually (eventually_ge_atTop 2),
    hlog_nd.eventually_gt_atTop 0] with k hk0 hk12 hnk hlogk
  have hn1_pos : (0 : ℝ) < ((n k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n k - 1)
  have hlog1_pos : 0 < Real.log (((n k - 1 : ℕ) : ℝ) / δ k) := by
    refine Real.log_pos ((one_lt_div hk0).mpr ?_)
    have : (1 : ℝ) ≤ ((n k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n k - 1)
    linarith
  have hkl : bscKL p ≠ 0 := (bscKL_pos hp0 hp12).ne'
  have hne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n k), Nat.cast_one] at hn1_pos hlog1_pos ⊢
  field_simp [hn1_pos.ne', hlog1_pos.ne', hkl, hne, hlogk.ne']

private lemma noisyMaxTotalExpectedQueriesBound_pos {n : ℕ} (hn : 3 ≤ n) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    0 < noisyMaxTotalExpectedQueriesBound n δ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_δ : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hkl := bscKL_pos hp0 hp12
  have h12 : 0 < 1 - 2 * p := by linarith
  have hent := one_sub_binEntropy_pos p
  have hC := tournamentConst_pos
  have hA : 0 ≤ noisyMaxEventACutoff n := by rw [noisyMaxEventACutoff_def]; positivity
  have hB : 0 ≤ noisyMaxEventBCutoff n δ := by rw [noisyMaxEventBCutoff_def]; positivity
  have hgood : 0 < noisyMaxGoodEventBound n δ p := by rw [noisyMaxGoodEventBound_def]; positivity
  have hbad : 0 ≤ noisyMaxBadEventBound n δ p := by rw [noisyMaxBadEventBound_def]; positivity
  have hprob : 0 ≤ noisyMaxBadEventProbBound n δ := by
    rw [noisyMaxBadEventProbBound_def]; positivity
  rw [noisyMaxTotalExpectedQueriesBound_def]
  linarith [mul_nonneg hbad hprob]

/-- **Remark 4.1 Asymptotic Separation from `\textsc{NoisyMax}` (line 547)**:
when $p \in (0, 1/2)$, $n_k \to \infty$, $\delta_k \to 0^+$ (eventually positive), and
$\frac{\log(1/\delta_k)}{\log n_k} \to 0$, the expected query complexity of `naiveKnockoutSeq`
strictly dominates every constant multiple of `noisyMaxRescaledPolicy`'s expected query
complexity. -/
theorem naiveKnockout_separation_from_noisyMax {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {n : ℕ → ℕ} (hn_tendsto : Tendsto n atTop atTop)
    {δ : ℕ → ℝ} (hδ0 : ∀ᶠ k in atTop, 0 < δ k)
    (hδ_lim : Tendsto δ atTop (nhds 0))
    (hratio : Tendsto (fun k ↦ Real.log (1 / δ k) / Real.log (n k : ℝ)) atTop (nhds 0)) :
    Tendsto
      (fun k ↦ naiveKnockoutExpectedQueries (n k) (δ k) p /
        noisyMaxTotalExpectedQueriesBound (n k) (δ k / 3) p)
      atTop atTop ∧
    ∀ C : ℝ, ∀ᶠ k in atTop,
      ∃ (pol : RandSeqPolicy (Fin (n k) → Bool) (Fin (n k) × Fin (n k)) (Fin (n k))),
        (∃ hk3 : 3 ≤ n k, pol = noisyMaxRescaledPolicy (n k) hk3 (δ k) p) ∧
        ∀ [NeZero (n k)] (x : Fin (n k) → ℝ),
          C * pol.expectedTotalQueries (maxQueryEnv p x) ≤
            (naiveKnockoutSeq (n k) (δ k) p).expectedTotalQueries (maxQueryEnv p x) := by
  have hkl : 0 < bscKL p := bscKL_pos hp0 hp12
  have hδ12 : ∀ᶠ k in atTop, δ k < 1 / 2 :=
    hδ_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hinv_atTop :
      Tendsto (fun k ↦ (Real.log (1 / δ k) / Real.log (n k : ℝ))⁻¹) atTop atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hratio, ?_⟩)
    filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 2), hδ0, hδ12] with
      k hnk hk0 hk12
    exact div_pos (Real.log_pos ((one_lt_div hk0).mpr (by linarith)))
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n k)))
  have hlog_sep : Tendsto
      (fun k ↦ ((n k : ℝ) * Real.log ((n k : ℝ) / δ k) / bscKL p) /
        ((n k : ℝ) * Real.log (1 / δ k) / bscKL p)) atTop atTop := by
    refine Tendsto.congr' ?_ (hinv_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 2), hδ0, hδ12] with
      k hnk hk0 hk12
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_n : Real.log (n k : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n k))).ne'
    have hlog_δ : Real.log (1 / δ k) ≠ 0 :=
      (Real.log_pos ((one_lt_div hk0).mpr (by linarith))).ne'
    rw [show (n k : ℝ) / δ k = (n k : ℝ) * (1 / δ k) by ring,
      Real.log_mul hn_pos.ne' (div_pos one_pos hk0).ne']
    field_simp [hn_pos.ne', hkl.ne', hlog_n, hlog_δ]
  obtain ⟨hq_ev, hnm_ratio⟩ :=
    thm_max_upper_summary hp0 hp12 hn_tendsto hδ0 hδ_lim
  have hnk_ratio := naiveKnockout_asymptotic_queries hp0 hp12 hn_tendsto hδ0 hδ12
  have hprod_ratio : Tendsto
      (fun k ↦
        (naiveKnockoutExpectedQueries (n k) (δ k) p /
          ((n k : ℝ) * Real.log ((n k : ℝ) / δ k) / bscKL p)) *
        (noisyMaxTotalExpectedQueriesBound (n k) (δ k / 3) p /
          ((n k : ℝ) * Real.log (1 / δ k) / bscKL p))⁻¹)
      atTop (nhds 1) := by simpa using hnk_ratio.mul (by simpa using hnm_ratio.inv₀ one_ne_zero)
  have hsep : Tendsto
      (fun k ↦ naiveKnockoutExpectedQueries (n k) (δ k) p /
        noisyMaxTotalExpectedQueriesBound (n k) (δ k / 3) p) atTop atTop := by
    refine (Tendsto.pos_mul_atTop (C := 1) zero_lt_one hprod_ratio hlog_sep).congr' ?_
    filter_upwards [hn_tendsto.eventually_ge_atTop 3, hδ0, hδ12] with k hk3 hk0 hk12
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_δ : 0 < Real.log (1 / δ k) := Real.log_pos ((one_lt_div hk0).mpr (by linarith))
    have hlog_nd : 0 < Real.log ((n k : ℝ) / δ k) :=
      Real.log_pos ((one_lt_div hk0).mpr
        (by linarith [show (3 : ℝ) ≤ (n k : ℝ) from by exact_mod_cast hk3]))
    have hbd_pos := noisyMaxTotalExpectedQueriesBound_pos hk3 (δ := δ k / 3)
      (div_pos hk0 (by norm_num)) (by linarith) hp0 hp12
    field_simp [hn_pos.ne', hkl.ne', hlog_δ.ne', hlog_nd.ne', hbd_pos.ne']
  refine ⟨hsep, fun C ↦ ?_⟩
  filter_upwards [hn_tendsto.eventually_ge_atTop 3, hδ0, hδ12, hq_ev,
    hsep.eventually_ge_atTop C] with k hk3 hk0 hk12 hq_k hsep_k
  obtain ⟨pol, hpol_eq, hq_x⟩ := hq_k
  refine ⟨pol, hpol_eq, fun [NeZero (n k)] x ↦ ?_⟩
  have hn2 : 2 ≤ n k := by omega
  have hbd_pos := noisyMaxTotalExpectedQueriesBound_pos hk3 (δ := δ k / 3)
    (div_pos hk0 (by norm_num)) (by linarith) hp0 hp12
  rw [(naiveKnockoutSeq_expectedTotalQueries_eq hn2 hk0 hk12 hp0 hp12 x).right]
  have hC_le : C * noisyMaxTotalExpectedQueriesBound (n k) (δ k / 3) p ≤
      naiveKnockoutExpectedQueries (n k) (δ k) p := (le_div_iff₀ hbd_pos).mp hsep_k
  by_cases hC_nn : 0 ≤ C
  · obtain ⟨_, _, _, _, hq_bd⟩ := hq_x x
    exact (mul_le_mul_of_nonneg_left hq_bd hC_nn).trans hC_le
  · have hpol_nn : 0 ≤ pol.expectedTotalQueries (maxQueryEnv p x) := by
      rw [RandSeqPolicy.expectedTotalQueries_def]; exact ENNReal.toReal_nonneg
    obtain ⟨_, _, hnk_qnn, _⟩ := naiveKnockout_error_and_queries_bounds hn2 hk0 hk12 hp0 hp12
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC_nn) hpol_nn).trans hnk_qnn

end Papers.arxiv_2309_03986
