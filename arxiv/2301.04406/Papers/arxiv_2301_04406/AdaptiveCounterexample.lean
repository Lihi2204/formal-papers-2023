module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Note on Property
   Testing of the Binary Rank", arXiv:2301.04406, https://arxiv.org/abs/2301.04406. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04406.AdaptiveCore

import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counterexample to the Literal `2 * \binom{d}{\le s} * 2^d * t` Bound (`main.tex:346-348`)

Constructs, for every trial count `t ≥ 1`, an explicit `(3*t + 1) × (3*t + 1)` rank-`1`
`(0, 1)`-matrix (`counterexampleMatrix t`) on which `Adaptive-Test-Rank` (`d = 1`, `s = 1`,
`\binom{1}{\le 1} * 2^1 = 4`) has a supported accepting execution whose recorded transcript makes
`9 * t + 1` **pairwise distinct** matrix-entry queries — strictly exceeding the paper's literal
bound `2 * \binom{1}{\le 1} * 2^1 * t = 8 * t` (`main.tex:347`). Because all `9 * t + 1` queried
coordinates are pairwise distinct and no sampled row or column ever repeats an element of `X` or
`Y`, the counterexample persists under memoization and under sampling from `[n] \ X` and `[m] \ Y`.
The repaired bound `3 * \binom{d}{\le s} * 2^d * t + 1` is proved in
`AdaptiveCore.isQueryBounded_adaptiveTestRankCore`.
-/

public section

namespace Papers.arxiv_2301_04406

open Cslib

/-! ### Rank-1 counterexample matrix -/

/-- For `t ≥ 1`, the `(3 * t + 1) × (3 * t + 1)` rank-`1` `(0, 1)`-matrix with ones on the
top-left `(3 * t) × (3 * t)` block and zeros on the last row and column. -/
def counterexampleMatrix (t : ℕ) : Matrix (Fin (3 * t + 1)) (Fin (3 * t + 1)) ℕ :=
  Matrix.of fun i j ↦ if i.1 < 3 * t ∧ j.1 < 3 * t then 1 else 0

/-- `counterexampleMatrix t` is a `(0, 1)`-matrix. -/
theorem isZeroOne_counterexampleMatrix (t : ℕ) : IsZeroOne (counterexampleMatrix t) :=
  isZeroOne_iff.mpr fun i j ↦ by
    simp only [counterexampleMatrix, Matrix.of_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- `counterexampleMatrix t` has `1`-binary rank at most `1`. -/
theorem sBinaryRank_counterexampleMatrix_le_one (t : ℕ) :
    sBinaryRank (counterexampleMatrix t) 1 ≤ 1 := by
  rw [sBinaryRank_le_iff _ (le_refl 1) 1, hasSBinaryRankLe_iff]
  refine ⟨fun _ ↦ {i : Fin (3 * t + 1) | i.1 < 3 * t},
    fun _ ↦ {j : Fin (3 * t + 1) | j.1 < 3 * t}, ?_⟩
  rw [isSBinaryCover_iff]
  refine ⟨fun _ i j hi hj ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [counterexampleMatrix, Matrix.of_apply, Set.mem_ofPred_eq] at hi hj ⊢
    simp [hi, hj]
  · simp only [counterexampleMatrix, Matrix.of_apply] at hij
    have hlt : i.1 < 3 * t ∧ j.1 < 3 * t := by
      by_contra h
      simp [h] at hij
    have huniv : ({l : Fin 1 | i.1 < 3 * t ∧ j.1 < 3 * t} : Set (Fin 1)) = Set.univ := by
      ext l; simp [hlt]
    have hcard : ({l : Fin 1 | i.1 < 3 * t ∧ j.1 < 3 * t} : Set (Fin 1)).ncard = 1 := by
      rw [huniv, Set.ncard_univ, Nat.card_fin]
    exact ⟨by simp [hcard], by simp [hcard]⟩

/-! ### Logged execution helper lemmas -/

/-- Stateless `entryOracle M` lifted to `StateT Unit PMF` for transcript logging. -/
noncomputable def entryOracleState {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) :
    (q : Fin n × Fin m) → StateT Unit PMF (entrySpec n m q) :=
  fun q _ ↦ PMF.pure (decide (M q.1 q.2 = 1), ())

private theorem mem_support_runWith_pure {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℕ} {α : Type}
    (a : α) (tr : OracleComp.Transcript (entrySpec n m)) :
    (a, (), tr) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript (entryOracleState M))
      (pure a) ((), tr)).support := by
  simp [ProbOracleComp.runWith_pure]

private theorem mem_support_runWith_bind {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℕ} {α β : Type}
    {p : ProbOracleComp (entrySpec n m) α} {f : α → ProbOracleComp (entrySpec n m) β}
    {a : α} {b : β} {tr₀ tr₁ tr₂ : OracleComp.Transcript (entrySpec n m)}
    (hp : (a, (), tr₁) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript (entryOracleState M))
      p ((), tr₀)).support)
    (hf : (b, (), tr₂) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript (entryOracleState M))
      (f a) ((), tr₁)).support) :
    (b, (), tr₂) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript (entryOracleState M))
      (p >>= f) ((), tr₀)).support := by
  rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff]
  exact ⟨(a, (), tr₁), hp, hf⟩

private theorem mem_support_runWith_sample_unifFin {n m k : ℕ}
    {M : Matrix (Fin n) (Fin m) ℕ} (x : Fin (k + 1))
    (tr : OracleComp.Transcript (entrySpec n m)) :
    (x, (), tr) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript (entryOracleState M))
      (ProbOracleComp.sample (ProbComp.unifFin k)) ((), tr)).support := by
  rw [ProbOracleComp.runWith_sample, ProbComp.eval_unifFin, PMF.mem_support_map_iff]
  refine ⟨x, ?_, rfl⟩
  rw [PMF.mem_support_iff, Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

private theorem mem_support_runWith_query {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℕ}
    (q : Fin n × Fin m) (tr : OracleComp.Transcript (entrySpec n m)) :
    (decide (M q.1 q.2 = 1), (), ⟨q, decide (M q.1 q.2 = 1)⟩ :: tr) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript (entryOracleState M))
        (ProbOracleComp.query q) ((), tr)).support := by
  simp [ProbOracleComp.runWith_query, OracleComp.withTranscript, entryOracleState]

private theorem mem_support_runWith_queryRow {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℕ}
    (x : Fin n) (Y : List (Fin m)) (tr : OracleComp.Transcript (entrySpec n m)) :
    (rowBitsOf M Y x, (),
      (Y.reverse.map fun y ↦ (⟨(x, y), decide (M x y = 1)⟩ : Sigma (entrySpec n m))) ++ tr) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript (entryOracleState M))
        (queryRow x Y) ((), tr)).support := by
  induction Y generalizing tr with
  | nil => simp [queryRow_nil, rowBitsOf_eq]
  | cons y ys ih =>
      rw [queryRow_cons, rowBitsOf_eq, List.map_cons, ← rowBitsOf_eq]
      refine mem_support_runWith_bind (mem_support_runWith_query (x, y) tr) ?_
      refine mem_support_runWith_bind (ih _) ?_
      simp [List.reverse_cons, List.map_append, List.append_assoc]

private theorem mem_support_runWith_queryCol {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℕ}
    (X : List (Fin n)) (y : Fin m) (tr : OracleComp.Transcript (entrySpec n m)) :
    (colBitsOf M X y, (),
      (X.reverse.map fun x ↦ (⟨(x, y), decide (M x y = 1)⟩ : Sigma (entrySpec n m))) ++ tr) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript (entryOracleState M))
        (queryCol X y) ((), tr)).support := by
  induction X generalizing tr with
  | nil => simp [queryCol_nil, colBitsOf_eq]
  | cons x xs ih =>
      rw [queryCol_cons, colBitsOf_eq, List.map_cons, ← colBitsOf_eq]
      refine mem_support_runWith_bind (mem_support_runWith_query (x, y) tr) ?_
      refine mem_support_runWith_bind (ih _) ?_
      simp [List.reverse_cons, List.map_append, List.append_assoc]

/-- Build a supported `searchRow` trace failing on a given list of non-new rows `xs` and ending at
`Sum.inr`. -/
private theorem mem_support_runWith_searchRow_fail {n' m : ℕ}
    {M : Matrix (Fin (n' + 1)) (Fin m) ℕ} {st : SubmatrixState (n' + 1) m}
    (xs : List (Fin (n' + 1)))
    (hfail : ∀ x ∈ xs, isNewRowBits st (rowBitsOf M st.cols x) = false)
    (tr : OracleComp.Transcript (entrySpec (n' + 1) m)) :
    (Sum.inr (xs.map fun x ↦ (x, rowBitsOf M st.cols x)), (),
      (xs.reverse.flatMap fun x ↦
        st.cols.reverse.map fun y ↦
          (⟨(x, y), decide (M x y = 1)⟩ : Sigma (entrySpec (n' + 1) m))) ++
        tr) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript (entryOracleState M))
        (searchRow n' m st xs.length) ((), tr)).support := by
  induction xs generalizing tr with
  | nil => simp [searchRow_zero]
  | cons x xs ih =>
      rw [List.length_cons, searchRow_succ]
      refine mem_support_runWith_bind (mem_support_runWith_sample_unifFin x tr) ?_
      refine mem_support_runWith_bind (mem_support_runWith_queryRow x st.cols tr) ?_
      have hx : isNewRowBits st (rowBitsOf M st.cols x) = false := hfail x (by simp)
      simp only [hx, Bool.false_eq_true, ite_false]
      refine mem_support_runWith_bind (ih (fun x' hx' ↦ hfail x' (List.mem_cons_of_mem _ hx')) _) ?_
      simp [List.reverse_cons, List.flatMap_append, List.append_assoc]

/-- Build a supported `searchRow` trace failing on `xs` and succeeding on the final draw `xFinal`.
-/
private theorem mem_support_runWith_searchRow_hit {n' m : ℕ}
    {M : Matrix (Fin (n' + 1)) (Fin m) ℕ} {st : SubmatrixState (n' + 1) m}
    (xs : List (Fin (n' + 1))) (xFinal : Fin (n' + 1))
    (hfail : ∀ x ∈ xs, isNewRowBits st (rowBitsOf M st.cols x) = false)
    (hhit : isNewRowBits st (rowBitsOf M st.cols xFinal) = true)
    (tr : OracleComp.Transcript (entrySpec (n' + 1) m)) :
    (Sum.inl (xFinal, rowBitsOf M st.cols xFinal), (),
      ((xs ++ [xFinal]).reverse.flatMap fun x ↦
        st.cols.reverse.map fun y ↦
          (⟨(x, y), decide (M x y = 1)⟩ : Sigma (entrySpec (n' + 1) m))) ++
        tr) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript (entryOracleState M))
        (searchRow n' m st (xs.length + 1)) ((), tr)).support := by
  induction xs generalizing tr with
  | nil =>
      rw [List.length_nil, searchRow_succ]
      refine mem_support_runWith_bind (mem_support_runWith_sample_unifFin xFinal tr) ?_
      refine mem_support_runWith_bind (mem_support_runWith_queryRow xFinal st.cols tr) ?_
      simp only [hhit, ite_true]
      simp
  | cons x xs ih =>
      rw [List.length_cons, searchRow_succ]
      refine mem_support_runWith_bind (mem_support_runWith_sample_unifFin x tr) ?_
      refine mem_support_runWith_bind (mem_support_runWith_queryRow x st.cols tr) ?_
      have hx : isNewRowBits st (rowBitsOf M st.cols x) = false := hfail x (by simp)
      simp only [hx, Bool.false_eq_true, ite_false]
      refine mem_support_runWith_bind (ih (fun x' hx' ↦ hfail x' (List.mem_cons_of_mem _ hx')) _) ?_
      simp [List.reverse_cons, List.flatMap_append, List.append_assoc]

/-- Build a supported `searchCol` trace failing on `ys` and ending at `Sum.inr`. -/
private theorem mem_support_runWith_searchCol_fail {n m' : ℕ}
    {M : Matrix (Fin n) (Fin (m' + 1)) ℕ} {st : SubmatrixState n (m' + 1)}
    (ys : List (Fin (m' + 1)))
    (hfail : ∀ y ∈ ys, isNewColBits st (colBitsOf M st.rows y) = false)
    (tr : OracleComp.Transcript (entrySpec n (m' + 1))) :
    (Sum.inr (ys.map fun y ↦ (y, colBitsOf M st.rows y)), (),
      (ys.reverse.flatMap fun y ↦
        st.rows.reverse.map fun x ↦
          (⟨(x, y), decide (M x y = 1)⟩ : Sigma (entrySpec n (m' + 1)))) ++
        tr) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript (entryOracleState M))
        (searchCol n m' st ys.length) ((), tr)).support := by
  induction ys generalizing tr with
  | nil => simp [searchCol_zero]
  | cons y ys ih =>
      rw [List.length_cons, searchCol_succ]
      refine mem_support_runWith_bind (mem_support_runWith_sample_unifFin y tr) ?_
      refine mem_support_runWith_bind (mem_support_runWith_queryCol st.rows y tr) ?_
      have hy : isNewColBits st (colBitsOf M st.rows y) = false := hfail y (by simp)
      simp only [hy, Bool.false_eq_true, ite_false]
      refine mem_support_runWith_bind (ih (fun y' hy' ↦ hfail y' (List.mem_cons_of_mem _ hy')) _) ?_
      simp [List.reverse_cons, List.flatMap_append, List.append_assoc]

/-- Build a supported `searchCol` trace failing on `ys` and succeeding on the final draw `yFinal`.
-/
private theorem mem_support_runWith_searchCol_hit {n m' : ℕ}
    {M : Matrix (Fin n) (Fin (m' + 1)) ℕ} {st : SubmatrixState n (m' + 1)}
    (ys : List (Fin (m' + 1))) (yFinal : Fin (m' + 1))
    (hfail : ∀ y ∈ ys, isNewColBits st (colBitsOf M st.rows y) = false)
    (hhit : isNewColBits st (colBitsOf M st.rows yFinal) = true)
    (tr : OracleComp.Transcript (entrySpec n (m' + 1))) :
    (Sum.inl (yFinal, colBitsOf M st.rows yFinal), (),
      ((ys ++ [yFinal]).reverse.flatMap fun y ↦
        st.rows.reverse.map fun x ↦
          (⟨(x, y), decide (M x y = 1)⟩ : Sigma (entrySpec n (m' + 1)))) ++
        tr) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript (entryOracleState M))
        (searchCol n m' st (ys.length + 1)) ((), tr)).support := by
  induction ys generalizing tr with
  | nil =>
      rw [List.length_nil, searchCol_succ]
      refine mem_support_runWith_bind (mem_support_runWith_sample_unifFin yFinal tr) ?_
      refine mem_support_runWith_bind (mem_support_runWith_queryCol st.rows yFinal tr) ?_
      simp only [hhit, ite_true]
      simp
  | cons y ys ih =>
      rw [List.length_cons, searchCol_succ]
      refine mem_support_runWith_bind (mem_support_runWith_sample_unifFin y tr) ?_
      refine mem_support_runWith_bind (mem_support_runWith_queryCol st.rows y tr) ?_
      have hy : isNewColBits st (colBitsOf M st.rows y) = false := hfail y (by simp)
      simp only [hy, Bool.false_eq_true, ite_false]
      refine mem_support_runWith_bind (ih (fun y' hy' ↦ hfail y' (List.mem_cons_of_mem _ hy')) _) ?_
      simp [List.reverse_cons, List.flatMap_append, List.append_assoc]

/-- Build a supported `searchPair` trace where every pair fails and `none` is returned. -/
private theorem mem_support_runWith_searchPair_none {n m : ℕ}
    {M : Matrix (Fin n) (Fin m) ℕ} {st : SubmatrixState n m}
    (xs : List (Fin n)) (ys : List (Fin m)) (hlen : xs.length = ys.length)
    (hfail : ∀ p ∈ xs.zip ys,
      isNewPairBits st (rowBitsOf M st.cols p.1) (colBitsOf M st.rows p.2)
        (decide (M p.1 p.2 = 1)) = false)
    (tr : OracleComp.Transcript (entrySpec n m)) :
    (none, (),
      ((xs.zip ys).reverse.map fun p ↦ (⟨p, decide (M p.1 p.2 = 1)⟩ : Sigma (entrySpec n m))) ++
        tr) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript (entryOracleState M))
        (searchPair st (xs.map fun x ↦ (x, rowBitsOf M st.cols x))
          (ys.map fun y ↦ (y, colBitsOf M st.rows y))) ((), tr)).support := by
  induction xs generalizing ys tr with
  | nil =>
      cases ys with
      | nil => simp
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.map_cons, searchPair_cons]
          refine mem_support_runWith_bind (mem_support_runWith_query (x, y) tr) ?_
          have hxy : isNewPairBits st (rowBitsOf M st.cols x) (colBitsOf M st.rows y)
              (decide (M x y = 1)) = false := hfail (x, y) (by simp)
          simp only [hxy, Bool.false_eq_true, ite_false]
          have hih := ih ys (by simpa using hlen)
            (fun p hp ↦ hfail p (by simp [List.zip_cons_cons, hp]))
            (⟨(x, y), decide (M x y = 1)⟩ :: tr)
          simpa [List.zip_cons_cons, List.reverse_cons, List.map_append, List.append_assoc]
            using hih

/-! ### Explicit `9 * t + 1` distinct-query counterexample execution -/

/-- Helper producing `List (Fin (3 * t + 1))` of consecutive indices
`[off, off + 1, ..., off + k - 1]`. -/
private def finRangeAt (t off k : ℕ) (h : off + k ≤ 3 * t + 1) : List (Fin (3 * t + 1)) :=
  (List.finRange k).map fun i ↦ ⟨off + i.1, by omega⟩

private theorem finRangeAt_length (t off k : ℕ) (h : off + k ≤ 3 * t + 1) :
    (finRangeAt t off k h).length = k := by
  simp [finRangeAt]

private theorem mem_finRangeAt {t off k : ℕ} {h : off + k ≤ 3 * t + 1} {x : Fin (3 * t + 1)} :
    x ∈ finRangeAt t off k h ↔ off ≤ x.1 ∧ x.1 < off + k := by
  simp only [finRangeAt, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩; dsimp only; exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨x.1 - off, by omega⟩, Fin.ext (by dsimp only; omega)⟩

private theorem nodup_finRangeAt (t off k : ℕ) (h : off + k ≤ 3 * t + 1) :
    (finRangeAt t off k h).Nodup := by
  refine List.Nodup.map (fun i j hij ↦ Fin.ext ?_) (List.nodup_finRange k)
  have hval : off + i.1 = off + j.1 := congrArg Fin.val hij
  omega

/-- **Counterexample witness (`main.tex:346-348`)**: for every `t ≥ 1`, on the rank-`1`
`(3 * t + 1) × (3 * t + 1)` matrix `counterexampleMatrix t`, `Adaptive-Test-Rank` (`d = 1`,
`s = 1`, `\binom{1}{\le 1} * 2^1 = 4`) has a supported accepting execution whose recorded query
transcript has length `9 * t + 1` (strictly exceeding `2 * \binom{1}{\le 1} * 2^1 * t = 8 * t`)
with all `9 * t + 1` queried coordinates pairwise distinct. -/
theorem exists_distinct_query_run_exceeding_two_mul {t : ℕ} (ht : 1 ≤ t) :
    ∃ tr : OracleComp.Transcript (entrySpec (3 * t + 1) (3 * t + 1)),
      (true, (), tr) ∈
        (ProbOracleComp.runWith
          (OracleComp.withTranscript (entryOracleState (counterexampleMatrix t)))
          (adaptiveTestRankCore (3 * t) (3 * t) 1 1 t) ((), [])).support ∧
        tr.length = 9 * t + 1 ∧
        (tr.map Sigma.fst).Nodup ∧
        2 * (binomLe 1 1 * 2 ^ 1) * t < tr.length := by
  set M := counterexampleMatrix t
  have hM_zo : IsZeroOne M := isZeroOne_counterexampleMatrix t
  let z : Fin (3 * t + 1) := ⟨0, by omega⟩
  let last : Fin (3 * t + 1) := ⟨3 * t, by omega⟩
  have hz_lt : z.1 < 3 * t := by dsimp [z]; omega
  have hM_lt : ∀ i j : Fin (3 * t + 1), i.1 < 3 * t → j.1 < 3 * t → M i j = 1 := fun i j hi hj ↦ by
    simp [M, counterexampleMatrix, hi, hj]
  have hM_last_row : ∀ j : Fin (3 * t + 1), M last j = 0 := fun j ↦ by
    simp [M, counterexampleMatrix, last]
  have hM_last_col : ∀ i : Fin (3 * t + 1), M i last = 0 := fun i ↦ by
    simp [M, counterexampleMatrix, last]
  have hB : binomLe 1 1 * 2 ^ 1 = 4 := by
    rw [binomLe_eq_sum]
    decide
  let st₁ := SubmatrixState.init z z (decide (M z z = 1))
  let st₂ := st₁.addRow last (rowBitsOf M st₁.cols last)
  let st₃ := st₂.addCol last (colBitsOf M st₂.rows last)
  have hinv₁ : StateInv M st₁ := StateInv.init M z z
  have hst₁_rank : hasSmallRank st₁ 1 1 = true :=
    (hasSmallRank_eq_true_iff hM_zo (le_refl 1) hinv₁).mpr
      ((sBinaryRank_submatrix_le M (le_refl 1) _ _).trans
        (sBinaryRank_counterexampleMatrix_le_one t))
  have hnew_last_row : IsNewRow M st₁.rows.toFinset st₁.cols.toFinset last := by
    rw [isNewRow_iff]
    intro x' hx'
    simp only [st₁, SubmatrixState.init_rows, List.toFinset_cons, List.toFinset_nil,
      Finset.insert_empty, Finset.mem_singleton] at hx'
    subst hx'
    refine ⟨z, by simp [st₁], ?_⟩
    rw [hM_last_row z, hM_lt z z hz_lt hz_lt]
    omega
  have hinv₂ : StateInv M st₂ := hinv₁.addRow hnew_last_row
  have hst₂_rank : hasSmallRank st₂ 1 1 = true :=
    (hasSmallRank_eq_true_iff hM_zo (le_refl 1) hinv₂).mpr
      ((sBinaryRank_submatrix_le M (le_refl 1) _ _).trans
        (sBinaryRank_counterexampleMatrix_le_one t))
  have hnew_last_col : IsNewCol M st₂.rows.toFinset st₂.cols.toFinset last := by
    rw [isNewCol_iff]
    intro y' hy'
    simp only [st₂, st₁, SubmatrixState.addRow_cols, SubmatrixState.init_cols, List.toFinset_cons,
      List.toFinset_nil, Finset.insert_empty, Finset.mem_singleton] at hy'
    subst hy'
    refine ⟨z, by simp [st₂, st₁], ?_⟩
    rw [hM_last_col z, hM_lt z z hz_lt hz_lt]
    omega
  have hinv₃ : StateInv M st₃ := hinv₂.addCol hnew_last_col
  have hst₃_rank : hasSmallRank st₃ 1 1 = true :=
    (hasSmallRank_eq_true_iff hM_zo (le_refl 1) hinv₃).mpr
      ((sBinaryRank_submatrix_le M (le_refl 1) _ _).trans
        (sBinaryRank_counterexampleMatrix_le_one t))
  -- Five index lists for the three loop iterations
  let xs₁ := finRangeAt t 1 (t - 1) (by omega)
  let xs₂ := finRangeAt t t t (by omega)
  let ys₂ := finRangeAt t 1 (t - 1) (by omega)
  let xs₃ := finRangeAt t (2 * t) t (by omega)
  let ys₃ := finRangeAt t t t (by omega)
  -- Check non-new / new conditions on each list
  have hxs₁_fail : ∀ x ∈ xs₁, isNewRowBits st₁ (rowBitsOf M st₁.cols x) = false := fun x hx ↦ by
    have hlt : x.1 < 3 * t := by have := (mem_finRangeAt.mp hx).2; omega
    rw [Bool.eq_false_iff, ne_eq, isNewRowBits_iff hM_zo hinv₁ x, not_isNewRow_iff]
    refine ⟨z, by simp [st₁], fun y hy ↦ ?_⟩
    simp only [st₁, SubmatrixState.init_cols, List.toFinset_cons, List.toFinset_nil,
      Finset.insert_empty, Finset.mem_singleton] at hy
    subst hy
    rw [hM_lt x z hlt hz_lt, hM_lt z z hz_lt hz_lt]
  have hlast_row_hit : isNewRowBits st₁ (rowBitsOf M st₁.cols last) = true :=
    (isNewRowBits_iff hM_zo hinv₁ last).mpr hnew_last_row
  have hxs₂_fail : ∀ x ∈ xs₂, isNewRowBits st₂ (rowBitsOf M st₂.cols x) = false := fun x hx ↦ by
    have hlt : x.1 < 3 * t := by have := (mem_finRangeAt.mp hx).2; omega
    rw [Bool.eq_false_iff, ne_eq, isNewRowBits_iff hM_zo hinv₂ x, not_isNewRow_iff]
    refine ⟨z, by simp [st₂, st₁], fun y hy ↦ ?_⟩
    simp only [st₂, st₁, SubmatrixState.addRow_cols, SubmatrixState.init_cols, List.toFinset_cons,
      List.toFinset_nil, Finset.insert_empty, Finset.mem_singleton] at hy
    subst hy
    rw [hM_lt x z hlt hz_lt, hM_lt z z hz_lt hz_lt]
  have hys₂_fail : ∀ y ∈ ys₂, isNewColBits st₂ (colBitsOf M st₂.rows y) = false := fun y hy ↦ by
    have hlt : y.1 < 3 * t := by have := (mem_finRangeAt.mp hy).2; omega
    rw [Bool.eq_false_iff, ne_eq, isNewColBits_iff hM_zo hinv₂ y, not_isNewCol_iff]
    refine ⟨z, by simp [st₂, st₁], fun x hx ↦ ?_⟩
    simp only [st₂, st₁, SubmatrixState.addRow_rows, SubmatrixState.init_rows, List.toFinset_cons,
      List.toFinset_nil, Finset.insert_empty, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [hM_last_row y, hM_last_row z]
    · rw [hM_lt z y hz_lt hlt, hM_lt z z hz_lt hz_lt]
  have hlast_col_hit : isNewColBits st₂ (colBitsOf M st₂.rows last) = true :=
    (isNewColBits_iff hM_zo hinv₂ last).mpr hnew_last_col
  have hxs₃_fail : ∀ x ∈ xs₃, isNewRowBits st₃ (rowBitsOf M st₃.cols x) = false := fun x hx ↦ by
    have hlt : x.1 < 3 * t := by have := (mem_finRangeAt.mp hx).2; omega
    rw [Bool.eq_false_iff, ne_eq, isNewRowBits_iff hM_zo hinv₃ x, not_isNewRow_iff]
    refine ⟨z, by simp [st₃, st₂, st₁], fun y hy ↦ ?_⟩
    simp only [st₃, st₂, st₁, SubmatrixState.addCol_cols, SubmatrixState.addRow_cols,
      SubmatrixState.init_cols, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
      Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · rw [hM_last_col x, hM_last_col z]
    · rw [hM_lt x z hlt hz_lt, hM_lt z z hz_lt hz_lt]
  have hys₃_fail : ∀ y ∈ ys₃, isNewColBits st₃ (colBitsOf M st₃.rows y) = false := fun y hy ↦ by
    have hlt : y.1 < 3 * t := by have := (mem_finRangeAt.mp hy).2; omega
    rw [Bool.eq_false_iff, ne_eq, isNewColBits_iff hM_zo hinv₃ y, not_isNewCol_iff]
    refine ⟨z, by simp [st₃, st₂, st₁], fun x hx ↦ ?_⟩
    simp only [st₃, st₂, st₁, SubmatrixState.addCol_rows, SubmatrixState.addRow_rows,
      SubmatrixState.init_rows, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [hM_last_row y, hM_last_row z]
    · rw [hM_lt z y hz_lt hlt, hM_lt z z hz_lt hz_lt]
  have hpair_fail : ∀ p ∈ xs₃.zip ys₃,
      isNewPairBits st₃ (rowBitsOf M st₃.cols p.1) (colBitsOf M st₃.rows p.2)
        (decide (M p.1 p.2 = 1)) = false := fun p hp ↦ by
    have hxlt : p.1.1 < 3 * t := by have := (mem_finRangeAt.mp (List.of_mem_zip hp).1).2; omega
    have hylt : p.2.1 < 3 * t := by have := (mem_finRangeAt.mp (List.of_mem_zip hp).2).2; omega
    rw [Bool.eq_false_iff, ne_eq, isNewPairBits_iff hM_zo hinv₃ p.1 p.2, not_isNewRow_iff]
    refine ⟨z, by simp [st₃, st₂, st₁], fun y hy ↦ ?_⟩
    simp only [st₃, st₂, st₁, SubmatrixState.addCol_cols, SubmatrixState.addRow_cols,
      SubmatrixState.init_cols, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
      Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [hM_lt p.1 p.2 hxlt hylt, hM_lt z p.2 hz_lt hylt]
    · rw [hM_last_col p.1, hM_last_col z]
    · rw [hM_lt p.1 z hxlt hz_lt, hM_lt z z hz_lt hz_lt]
  -- Assemble the 7 transcript blocks
  let mkE : Fin (3 * t + 1) × Fin (3 * t + 1) → Sigma (entrySpec (3 * t + 1) (3 * t + 1)) :=
    fun p ↦ ⟨p, decide (M p.1 p.2 = 1)⟩
  let tr0 : OracleComp.Transcript (entrySpec (3 * t + 1) (3 * t + 1)) := [mkE (z, z)]
  let seg1 := (xs₁ ++ [last]).reverse.flatMap fun x ↦ st₁.cols.reverse.map fun y ↦ mkE (x, y)
  let seg2r := xs₂.reverse.flatMap fun x ↦ st₂.cols.reverse.map fun y ↦ mkE (x, y)
  let seg2c := (ys₂ ++ [last]).reverse.flatMap fun y ↦ st₂.rows.reverse.map fun x ↦ mkE (x, y)
  let seg3r := xs₃.reverse.flatMap fun x ↦ st₃.cols.reverse.map fun y ↦ mkE (x, y)
  let seg3c := ys₃.reverse.flatMap fun y ↦ st₃.rows.reverse.map fun x ↦ mkE (x, y)
  let seg3p := (xs₃.zip ys₃).reverse.map mkE
  let trFinal := seg3p ++ (seg3c ++ (seg3r ++ (seg2c ++ (seg2r ++ (seg1 ++ tr0)))))
  have htr_supp : (true, (), trFinal) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript (entryOracleState M))
        (adaptiveTestRankCore (3 * t) (3 * t) 1 1 t) ((), [])).support := by
    rw [adaptiveTestRankCore_eq, hB]
    refine mem_support_runWith_bind (mem_support_runWith_sample_unifFin z []) ?_
    refine mem_support_runWith_bind (mem_support_runWith_sample_unifFin z []) ?_
    refine mem_support_runWith_bind (mem_support_runWith_query (z, z) []) ?_
    -- Iteration 1: fuel = 4 = 3 + 1, st₁ (1 × 1)
    change (true, (), trFinal) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript (entryOracleState M))
        (adaptiveLoop (3 * t) (3 * t) 1 1 t 4 st₁) ((), tr0)).support
    rw [adaptiveLoop_succ, hB]
    have hst₁_cond : ¬ (st₁.rows.length * st₁.cols.length > 4) := by simp [st₁]
    have hst₁_ge : st₁.rows.length ≥ st₁.cols.length := by simp [st₁]
    simp only [hst₁_cond, hst₁_rank, Bool.not_true, Bool.false_eq_true, ite_false, hst₁_ge,
      ite_true]
    have hlen1 : xs₁.length + 1 = t := by rw [finRangeAt_length]; omega
    have hr1 := mem_support_runWith_searchRow_hit (M := M) (st := st₁) xs₁ last hxs₁_fail
      hlast_row_hit tr0
    rw [hlen1] at hr1
    refine mem_support_runWith_bind hr1 ?_
    -- Iteration 2: fuel = 3 = 2 + 1, st₂ (2 × 1)
    change (true, (), trFinal) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript (entryOracleState M))
        (adaptiveLoop (3 * t) (3 * t) 1 1 t 3 st₂) ((), seg1 ++ tr0)).support
    rw [adaptiveLoop_succ, hB]
    have hst₂_cond : ¬ (st₂.rows.length * st₂.cols.length > 4) := by simp [st₂, st₁]
    have hst₂_ge : st₂.rows.length ≥ st₂.cols.length := by simp [st₂, st₁]
    simp only [hst₂_cond, hst₂_rank, Bool.not_true, Bool.false_eq_true, ite_false, hst₂_ge,
      ite_true]
    have hlen2r : xs₂.length = t := finRangeAt_length t t t (by omega)
    have hr2 := mem_support_runWith_searchRow_fail (M := M) (st := st₂) xs₂ hxs₂_fail (seg1 ++ tr0)
    rw [hlen2r] at hr2
    refine mem_support_runWith_bind hr2 ?_
    have hlen2c : ys₂.length + 1 = t := by rw [finRangeAt_length]; omega
    have hc2 := mem_support_runWith_searchCol_hit (M := M) (st := st₂) ys₂ last hys₂_fail
      hlast_col_hit (seg2r ++ (seg1 ++ tr0))
    rw [hlen2c] at hc2
    refine mem_support_runWith_bind hc2 ?_
    -- Iteration 3: fuel = 2 = 1 + 1, st₃ (2 × 2)
    change (true, (), trFinal) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript (entryOracleState M))
        (adaptiveLoop (3 * t) (3 * t) 1 1 t 2 st₃) ((), seg2c ++ (seg2r ++ (seg1 ++ tr0)))).support
    rw [adaptiveLoop_succ, hB]
    have hst₃_cond : ¬ (st₃.rows.length * st₃.cols.length > 4) := by simp [st₃, st₂, st₁]
    have hst₃_ge : st₃.rows.length ≥ st₃.cols.length := by simp [st₃, st₂, st₁]
    simp only [hst₃_cond, hst₃_rank, Bool.not_true, Bool.false_eq_true, ite_false, hst₃_ge,
      ite_true]
    have hlen3r : xs₃.length = t := finRangeAt_length t (2 * t) t (by omega)
    have hr3 := mem_support_runWith_searchRow_fail (M := M) (st := st₃) xs₃ hxs₃_fail
      (seg2c ++ (seg2r ++ (seg1 ++ tr0)))
    rw [hlen3r] at hr3
    refine mem_support_runWith_bind hr3 ?_
    have hlen3c : ys₃.length = t := finRangeAt_length t t t (by omega)
    have hc3 := mem_support_runWith_searchCol_fail (M := M) (st := st₃) ys₃ hys₃_fail
      (seg3r ++ (seg2c ++ (seg2r ++ (seg1 ++ tr0))))
    rw [hlen3c] at hc3
    refine mem_support_runWith_bind hc3 ?_
    have hp3 := mem_support_runWith_searchPair_none (M := M) (st := st₃) xs₃ ys₃
      (by rw [hlen3r, hlen3c]) hpair_fail (seg3c ++ (seg3r ++ (seg2c ++ (seg2r ++ (seg1 ++ tr0)))))
    refine mem_support_runWith_bind hp3 ?_
    exact mem_support_runWith_pure (M := M) true trFinal
  -- Compute exact length = 9 * t + 1
  have hlen_trFinal : trFinal.length = 9 * t + 1 := by
    have h1 : seg1.length = t := by
      simp [seg1, st₁, xs₁, List.length_flatMap, finRangeAt_length]; omega
    have h2r : seg2r.length = t := by
      simp [seg2r, st₂, st₁, xs₂, List.length_flatMap, finRangeAt_length]
    have h2c : seg2c.length = 2 * t := by
      simp [seg2c, st₂, st₁, ys₂, List.length_flatMap, finRangeAt_length]; omega
    have h3r : seg3r.length = 2 * t := by
      simp [seg3r, st₃, st₂, st₁, xs₃, List.length_flatMap, finRangeAt_length]; omega
    have h3c : seg3c.length = 2 * t := by
      simp [seg3c, st₃, st₂, st₁, ys₃, List.length_flatMap, finRangeAt_length]; omega
    have h3p : seg3p.length = t := by
      simp [seg3p, xs₃, ys₃, finRangeAt_length]
    simp only [trFinal, List.length_append, h1, h2r, h2c, h3r, h3c, h3p, tr0,
      List.length_singleton]
    omega
  -- Prove all 9 * t + 1 queried coordinates are pairwise distinct
  have hnod_app : ∀ {α : Type} {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup →
      (∀ x ∈ l₁, x ∉ l₂) → (l₁ ++ l₂).Nodup := fun h1 h2 hdisj ↦
    List.nodup_append.mpr ⟨h1, h2, fun x hx y hy hxy ↦ hdisj x hx (hxy ▸ hy)⟩
  have hnodup_flatMap : ∀ {α β : Type} (f : α → List β) (l : List α),
      l.Nodup → (∀ a ∈ l, (f a).Nodup) →
      (∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ b ∈ f a₁, b ∉ f a₂) →
      (l.flatMap f).Nodup := by
    intro α β f l hl hnod hdisj
    induction l with
    | nil => simp
    | cons a as ih =>
        rw [List.nodup_cons] at hl
        rw [List.flatMap_cons]
        refine hnod_app (hnod a (by simp))
          (ih hl.2 (fun a' ha' ↦ hnod a' (List.mem_cons_of_mem _ ha'))
            (fun a₁ ha₁ a₂ ha₂ hne ↦
              hdisj a₁ (List.mem_cons_of_mem _ ha₁) a₂ (List.mem_cons_of_mem _ ha₂) hne)) ?_
        intro b hb hb'
        rw [List.mem_flatMap] at hb'
        obtain ⟨a', ha', hba'⟩ := hb'
        exact hdisj a (by simp) a' (List.mem_cons_of_mem _ ha') (fun h ↦ hl.1 (h ▸ ha')) b hb hba'
  have hmap_seg : ∀ (l : List (Fin (3 * t + 1))) (ys : List (Fin (3 * t + 1))),
      ((l.flatMap fun x ↦ ys.map fun y ↦ mkE (x, y)).map Sigma.fst) =
        l.flatMap fun x ↦ ys.map fun y ↦ (x, y) := fun l ys ↦ by
    simp [List.map_flatMap, Function.comp_def, mkE]
  have hmap_seg_col : ∀ (l : List (Fin (3 * t + 1))) (xs : List (Fin (3 * t + 1))),
      ((l.flatMap fun y ↦ xs.map fun x ↦ mkE (x, y)).map Sigma.fst) =
        l.flatMap fun y ↦ xs.map fun x ↦ (x, y) := fun l xs ↦ by
    simp [List.map_flatMap, Function.comp_def, mkE]
  have hnod_row_block : ∀ (l ys : List (Fin (3 * t + 1))), l.Nodup → ys.Nodup →
      (l.flatMap fun x ↦ ys.map fun y ↦ (x, y)).Nodup := fun l ys hl hys ↦
    hnodup_flatMap _ l hl
      (fun x _ ↦ hys.map (fun _ _ h ↦ (Prod.mk.inj h).2))
      (fun x₁ _ x₂ _ hne p hp₁ hp₂ ↦ by
        simp only [List.mem_map] at hp₁ hp₂
        obtain ⟨y₁, _, rfl⟩ := hp₁
        obtain ⟨y₂, _, h⟩ := hp₂
        exact hne (Prod.mk.inj h).1.symm)
  have hnod_col_block : ∀ (l xs : List (Fin (3 * t + 1))), l.Nodup → xs.Nodup →
      (l.flatMap fun y ↦ xs.map fun x ↦ (x, y)).Nodup := fun l xs hl hxs ↦
    hnodup_flatMap _ l hl
      (fun y _ ↦ hxs.map (fun _ _ h ↦ (Prod.mk.inj h).1))
      (fun y₁ _ y₂ _ hne p hp₁ hp₂ ↦ by
        simp only [List.mem_map] at hp₁ hp₂
        obtain ⟨x₁, _, rfl⟩ := hp₁
        obtain ⟨x₂, _, h⟩ := hp₂
        exact hne (Prod.mk.inj h).2.symm)
  have hnod_xs1_last : (xs₁ ++ [last]).Nodup := by
    refine hnod_app (nodup_finRangeAt _ _ _ _) (List.nodup_singleton _) fun x hx hy ↦ ?_
    have hxy : x = last := List.mem_singleton.mp hy
    have hlt := (mem_finRangeAt.mp hx).2
    have hval : x.1 = 3 * t := congrArg Fin.val hxy
    omega
  have hnod_ys2_last : (ys₂ ++ [last]).Nodup := hnod_xs1_last
  have hnod_st1c : st₁.cols.reverse.Nodup := by simp [st₁]
  have hnod_st2c : st₂.cols.reverse.Nodup := by simp [st₂, st₁]
  have hnod_st2r : st₂.rows.reverse.Nodup := by
    rw [List.nodup_reverse]
    simp only [st₂, st₁, SubmatrixState.addRow_rows, SubmatrixState.init_rows]
    refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, List.nodup_singleton _⟩
    have h : last = z := List.mem_singleton.mp hm
    have : 3 * t = 0 := congrArg Fin.val h
    omega
  have hnod_st3c : st₃.cols.reverse.Nodup := by
    rw [List.nodup_reverse]
    simp only [st₃, st₂, st₁, SubmatrixState.addCol_cols, SubmatrixState.addRow_cols,
      SubmatrixState.init_cols]
    refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, List.nodup_singleton _⟩
    have h : last = z := List.mem_singleton.mp hm
    have : 3 * t = 0 := congrArg Fin.val h
    omega
  have hnod_st3r : st₃.rows.reverse.Nodup := by simpa [st₃] using hnod_st2r
  have hnod_seg1 : (seg1.map Sigma.fst).Nodup := by
    rw [hmap_seg]; exact hnod_row_block _ _ (List.nodup_reverse.mpr hnod_xs1_last) hnod_st1c
  have hnod_seg2r : (seg2r.map Sigma.fst).Nodup := by
    rw [hmap_seg]
    exact hnod_row_block _ _ (List.nodup_reverse.mpr (nodup_finRangeAt _ _ _ _)) hnod_st2c
  have hnod_seg2c : (seg2c.map Sigma.fst).Nodup := by
    rw [hmap_seg_col]; exact hnod_col_block _ _ (List.nodup_reverse.mpr hnod_ys2_last) hnod_st2r
  have hnod_seg3r : (seg3r.map Sigma.fst).Nodup := by
    rw [hmap_seg]
    exact hnod_row_block _ _ (List.nodup_reverse.mpr (nodup_finRangeAt _ _ _ _)) hnod_st3c
  have hnod_seg3c : (seg3c.map Sigma.fst).Nodup := by
    rw [hmap_seg_col]
    exact hnod_col_block _ _ (List.nodup_reverse.mpr (nodup_finRangeAt _ _ _ _)) hnod_st3r
  have hnod_seg3p : (seg3p.map Sigma.fst).Nodup := by
    have hmap : seg3p.map Sigma.fst = (xs₃.zip ys₃).reverse := by
      simp [seg3p, Function.comp_def, mkE]
    rw [hmap, List.nodup_reverse]
    exact List.Nodup.of_map Prod.fst (by
      rw [List.map_fst_zip (by rw [finRangeAt_length, finRangeAt_length])]
      exact nodup_finRangeAt _ _ _ _)
  -- Membership characterizations for the 7 coordinate blocks
  have hmem_tr0 : ∀ p ∈ tr0.map Sigma.fst, p.1.1 = 0 ∧ p.2.1 = 0 := fun p hp ↦ by
    simp only [tr0, List.map_cons, List.map_nil, List.mem_singleton, mkE] at hp
    subst hp; exact ⟨rfl, rfl⟩
  have hmem_seg1 : ∀ p ∈ seg1.map Sigma.fst,
      ((1 ≤ p.1.1 ∧ p.1.1 < t) ∨ p.1.1 = 3 * t) ∧ p.2.1 = 0 := fun p hp ↦ by
    rw [hmap_seg, List.mem_flatMap] at hp
    obtain ⟨x, hx, hp'⟩ := hp
    simp only [List.mem_reverse, List.mem_append, List.mem_singleton, List.mem_map, st₁,
      SubmatrixState.init_cols] at hx hp'
    obtain ⟨y, hy, rfl⟩ := hp'
    rw [hy]
    refine ⟨?_, rfl⟩
    rcases hx with hx | rfl
    · left; have := mem_finRangeAt.mp hx; dsimp only; omega
    · right; rfl
  have hmem_seg2r : ∀ p ∈ seg2r.map Sigma.fst,
      (t ≤ p.1.1 ∧ p.1.1 < 2 * t) ∧ p.2.1 = 0 := fun p hp ↦ by
    rw [hmap_seg, List.mem_flatMap] at hp
    obtain ⟨x, hx, hp'⟩ := hp
    simp only [List.mem_reverse, List.mem_map, st₂, st₁, SubmatrixState.addRow_cols,
      SubmatrixState.init_cols, List.mem_singleton] at hx hp'
    obtain ⟨y, hy, rfl⟩ := hp'
    rw [hy]
    have := mem_finRangeAt.mp hx
    exact ⟨by dsimp only; omega, rfl⟩
  have hmem_seg2c : ∀ p ∈ seg2c.map Sigma.fst,
      (p.1.1 = 0 ∨ p.1.1 = 3 * t) ∧ ((1 ≤ p.2.1 ∧ p.2.1 < t) ∨ p.2.1 = 3 * t) := fun p hp ↦ by
    rw [hmap_seg_col, List.mem_flatMap] at hp
    obtain ⟨y, hy, hp'⟩ := hp
    simp only [List.mem_reverse, List.mem_append, List.mem_map, st₂, st₁,
      SubmatrixState.addRow_rows, SubmatrixState.init_rows] at hy hp'
    obtain ⟨x, hx, rfl⟩ := hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [List.mem_singleton] at hy
    constructor
    · rcases hx with rfl | rfl
      · right; rfl
      · left; rfl
    · rcases hy with hy | rfl
      · left; have := mem_finRangeAt.mp hy; dsimp only; omega
      · right; rfl
  have hmem_seg3r : ∀ p ∈ seg3r.map Sigma.fst,
      (2 * t ≤ p.1.1 ∧ p.1.1 < 3 * t) ∧ (p.2.1 = 0 ∨ p.2.1 = 3 * t) := fun p hp ↦ by
    rw [hmap_seg, List.mem_flatMap] at hp
    obtain ⟨x, hx, hp'⟩ := hp
    simp only [List.mem_reverse, List.mem_map, st₃, st₂, st₁, SubmatrixState.addCol_cols,
      SubmatrixState.addRow_cols, SubmatrixState.init_cols] at hx hp'
    obtain ⟨y, hy, rfl⟩ := hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    have := mem_finRangeAt.mp hx
    refine ⟨by dsimp only; omega, ?_⟩
    rcases hy with rfl | rfl
    · right; rfl
    · left; rfl
  have hmem_seg3c : ∀ p ∈ seg3c.map Sigma.fst,
      (p.1.1 = 0 ∨ p.1.1 = 3 * t) ∧ (t ≤ p.2.1 ∧ p.2.1 < 2 * t) := fun p hp ↦ by
    rw [hmap_seg_col, List.mem_flatMap] at hp
    obtain ⟨y, hy, hp'⟩ := hp
    simp only [List.mem_reverse, List.mem_map, st₃, st₂, st₁, SubmatrixState.addCol_rows,
      SubmatrixState.addRow_rows, SubmatrixState.init_rows] at hy hp'
    obtain ⟨x, hx, rfl⟩ := hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have := mem_finRangeAt.mp hy
    refine ⟨?_, by dsimp only; omega⟩
    rcases hx with rfl | rfl
    · right; rfl
    · left; rfl
  have hmem_seg3p : ∀ p ∈ seg3p.map Sigma.fst,
      (2 * t ≤ p.1.1 ∧ p.1.1 < 3 * t) ∧ (t ≤ p.2.1 ∧ p.2.1 < 2 * t) := fun p hp ↦ by
    have hmap : seg3p.map Sigma.fst = (xs₃.zip ys₃).reverse := by
      simp [seg3p, Function.comp_def, mkE]
    rw [hmap, List.mem_reverse] at hp
    have hx := mem_finRangeAt.mp (List.of_mem_zip hp).1
    have hy := mem_finRangeAt.mp (List.of_mem_zip hp).2
    exact ⟨by omega, by omega⟩
  have hnod_trFinal : (trFinal.map Sigma.fst).Nodup := by
    simp only [trFinal, List.map_append]
    refine hnod_app hnod_seg3p
      (hnod_app hnod_seg3c
        (hnod_app hnod_seg3r
          (hnod_app hnod_seg2c
            (hnod_app hnod_seg2r
              (hnod_app hnod_seg1 (by simp [tr0]) fun p hp1 hp0 ↦ by
                have := hmem_seg1 p hp1; have := hmem_tr0 p hp0; omega)
              fun p hp2r hp_rest ↦ by
                have h1 := hmem_seg2r p hp2r
                simp only [List.mem_append] at hp_rest
                rcases hp_rest with hp1 | hp0
                · have := hmem_seg1 p hp1; omega
                · have := hmem_tr0 p hp0; omega)
            fun p hp2c hp_rest ↦ by
              have h1 := hmem_seg2c p hp2c
              simp only [List.mem_append] at hp_rest
              rcases hp_rest with hp2r | hp1 | hp0
              · have := hmem_seg2r p hp2r; omega
              · have := hmem_seg1 p hp1; omega
              · have := hmem_tr0 p hp0; omega)
          fun p hp3r hp_rest ↦ by
            have h1 := hmem_seg3r p hp3r
            simp only [List.mem_append] at hp_rest
            rcases hp_rest with hp2c | hp2r | hp1 | hp0
            · have := hmem_seg2c p hp2c; omega
            · have := hmem_seg2r p hp2r; omega
            · have := hmem_seg1 p hp1; omega
            · have := hmem_tr0 p hp0; omega)
        fun p hp3c hp_rest ↦ by
          have h1 := hmem_seg3c p hp3c
          simp only [List.mem_append] at hp_rest
          rcases hp_rest with hp3r | hp2c | hp2r | hp1 | hp0
          · have := hmem_seg3r p hp3r; omega
          · have := hmem_seg2c p hp2c; omega
          · have := hmem_seg2r p hp2r; omega
          · have := hmem_seg1 p hp1; omega
          · have := hmem_tr0 p hp0; omega)
      fun p hp3p hp_rest ↦ by
        have h1 := hmem_seg3p p hp3p
        simp only [List.mem_append] at hp_rest
        rcases hp_rest with hp3c | hp3r | hp2c | hp2r | hp1 | hp0
        · have := hmem_seg3c p hp3c; omega
        · have := hmem_seg3r p hp3r; omega
        · have := hmem_seg2c p hp2c; omega
        · have := hmem_seg2r p hp2r; omega
        · have := hmem_seg1 p hp1; omega
        · have := hmem_tr0 p hp0; omega
  exact ⟨trFinal, htr_supp, hlen_trFinal, hnod_trFinal, by rw [hB, hlen_trFinal]; omega⟩

/-- **Refutation of the literal `2 * \binom{d}{\le s} * 2^d * t` query bound (`main.tex:346-348`)**:
for every `t ≥ 1`, `Adaptive-Test-Rank` with `d = 1`, `s = 1` on `(3 * t + 1) × (3 * t + 1)`
matrices is NOT query-bounded by `2 * \binom{1}{\le 1} * 2^1 * t = 8 * t`. -/
theorem not_isQueryBounded_two_mul_adaptiveTestRankCore {t : ℕ} (ht : 1 ≤ t) :
    ¬ (adaptiveTestRankCore (3 * t) (3 * t) 1 1 t).IsQueryBounded
      (2 * (binomLe 1 1 * 2 ^ 1) * t) := by
  intro hqb
  obtain ⟨tr, hsupp, _, _, hgt⟩ := exists_distinct_query_run_exceeding_two_mul ht
  have hle := ProbOracleComp.transcript_cost_le hqb
    (entryOracleState (counterexampleMatrix t)) hsupp
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at hle
  omega

end Papers.arxiv_2301_04406
