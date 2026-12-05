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

import Cslib.Probability.PMF
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2301_04406.BinaryRankBounds
import Papers.arxiv_2301_04406.SubmatrixExtension

/-!
# Section 4.1 Analysis: Completeness, Soundness, and Theorem `\ref{TH1}` (Rank at most `d`)

Establishes completeness (`main.tex:386-407`), soundness (`main.tex:441-457`), and the
rank-at-most-`d` half of Theorem `\ref{TH1}` (`main.tex:127-129`) for `Adaptive-Test-Rank` under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2301_04406

open Cslib
open scoped ENNReal

/-! ### Stateless oracle evaluation helpers -/

/-- Shorthand for evaluating a `ProbOracleComp (entrySpec n m)` against `entryOracle M`. -/
private noncomputable def evalM {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) {α : Type}
    (prog : ProbOracleComp (entrySpec n m) α) : PMF α :=
  OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (entryOracle M)) prog

private theorem evalM_pure {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) {α : Type} (a : α) :
    evalM M (pure a) = PMF.pure a :=
  OracleComp.evalWith_pure _ a

private theorem evalM_bind {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) {α β : Type}
    (p : ProbOracleComp (entrySpec n m) α) (f : α → ProbOracleComp (entrySpec n m) β) :
    evalM M (p >>= f) = (evalM M p).bind fun a ↦ evalM M (f a) :=
  OracleComp.evalWith_bind _ p f

private theorem evalM_sample {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) {α : Type}
    (p : ProbComp α) : evalM M (ProbOracleComp.sample p) = ProbComp.eval p :=
  ProbOracleComp.evalWith_sumHandler_unifOracle_sample (entryOracle M) p

private theorem evalM_query {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) (p : Fin n × Fin m) :
    evalM M (ProbOracleComp.query p) = PMF.pure (decide (M p.1 p.2 = 1)) := by
  rw [evalM, ProbOracleComp.evalWith_sumHandler_query, entryOracle_apply]

private theorem evalM_queryRow {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) (x : Fin n)
    (Y : List (Fin m)) : evalM M (queryRow x Y) = PMF.pure (rowBitsOf M Y x) := by
  induction Y with
  | nil => simp [queryRow_nil, rowBitsOf_eq, evalM_pure]
  | cons y ys ih =>
      rw [queryRow_cons, rowBitsOf_eq, List.map_cons, ← rowBitsOf_eq, evalM_bind, evalM_query,
        PMF.pure_bind, evalM_bind, ih, PMF.pure_bind, evalM_pure]

private theorem evalM_queryCol {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) (X : List (Fin n))
    (y : Fin m) : evalM M (queryCol X y) = PMF.pure (colBitsOf M X y) := by
  induction X with
  | nil => simp [queryCol_nil, colBitsOf_eq, evalM_pure]
  | cons x xs ih =>
      rw [queryCol_cons, colBitsOf_eq, List.map_cons, ← colBitsOf_eq, evalM_bind, evalM_query,
        PMF.pure_bind, evalM_bind, ih, PMF.pure_bind, evalM_pure]

/-- Deterministic evaluation of `searchPair` against a fixed matrix `M`. -/
private def searchPairDet {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) (st : SubmatrixState n m) :
    List (Fin n × List Bool) → List (Fin m × List Bool) →
      Option (Fin n × List Bool × Fin m × List Bool × Bool)
  | [], _ => none
  | _, [] => none
  | (x, rbits) :: xs, (y, cbits) :: ys =>
      let v := decide (M x y = 1)
      if isNewPairBits st rbits cbits v then
        some (x, rbits, y, cbits, v)
      else
        searchPairDet M st xs ys

private theorem evalM_searchPair {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ)
    (st : SubmatrixState n m) (xs : List (Fin n × List Bool)) (ys : List (Fin m × List Bool)) :
    evalM M (searchPair st xs ys) = PMF.pure (searchPairDet M st xs ys) := by
  induction xs generalizing ys with
  | nil => simp [searchPair_nil_left, searchPairDet, evalM_pure]
  | cons p xs ih =>
      rcases p with ⟨x, rbits⟩
      cases ys with
      | nil => simp [searchPair_nil_right, searchPairDet, evalM_pure]
      | cons q ys =>
          rcases q with ⟨y, cbits⟩
          simp only [searchPair_cons, searchPairDet, evalM_bind, evalM_query, PMF.pure_bind]
          split_ifs
          · exact evalM_pure M _
          · exact ih ys

private theorem searchPairDet_some_spec {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℕ}
    {st : SubmatrixState n m} :
    ∀ {xs ys x rbits y cbits v},
      searchPairDet M st xs ys = some (x, rbits, y, cbits, v) →
      (x, rbits) ∈ xs ∧ (y, cbits) ∈ ys ∧
        v = decide (M x y = 1) ∧ isNewPairBits st rbits cbits v = true
  | [], _, _, _, _, _, _, h => by simp [searchPairDet] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [searchPairDet] at h
  | (x₀, rb₀) :: xs, (y₀, cb₀) :: ys, x, rbits, y, cbits, v, h => by
      simp only [searchPairDet] at h
      split_ifs at h with hnew
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨by simp, by simp, rfl, hnew⟩
      · obtain ⟨hx, hy, hv, hn⟩ := searchPairDet_some_spec h
        exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy, hv, hn⟩

private theorem searchPairDet_none_spec {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℕ}
    {st : SubmatrixState n m} :
    ∀ {xs ys}, searchPairDet M st xs ys = none →
      ∀ p ∈ xs.zip ys, isNewPairBits st p.1.2 p.2.2 (decide (M p.1.1 p.2.1 = 1)) = false
  | [], _, _, p, hp => by simp at hp
  | _ :: _, [], _, p, hp => by simp at hp
  | (x₀, rb₀) :: xs, (y₀, cb₀) :: ys, h, p, hp => by
      simp only [searchPairDet] at h
      by_cases hnew : isNewPairBits st rb₀ cb₀ (decide (M x₀ y₀ = 1)) = true
      · simp [hnew] at h
      · simp only [hnew] at h
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact Bool.eq_false_iff.mpr hnew
        · exact searchPairDet_none_spec h p hp'

/-! ### Support invariants and one-step expectation formulas for `searchRow` / `searchCol` -/

private theorem evalM_searchRow_support {n' m : ℕ} {M : Matrix (Fin (n' + 1)) (Fin m) ℕ}
    {st : SubmatrixState (n' + 1) m} :
    ∀ {k : ℕ} {res}, res ∈ (evalM M (searchRow n' m st k)).support →
      match res with
      | Sum.inl (x, rbits) => rbits = rowBitsOf M st.cols x ∧ isNewRowBits st rbits = true
      | Sum.inr xs =>
          xs.length = k ∧ ∀ p ∈ xs, p.2 = rowBitsOf M st.cols p.1 ∧ isNewRowBits st p.2 = false
  | 0, res, h => by
      rw [searchRow_zero, evalM_pure, PMF.support_pure, Set.mem_singleton_iff] at h
      subst h
      exact ⟨rfl, by simp⟩
  | k + 1, res, h => by
      simp only [searchRow_succ, evalM_bind, evalM_sample, evalM_queryRow, PMF.pure_bind,
        PMF.mem_support_bind_iff] at h
      obtain ⟨x, _, hif⟩ := h
      split_ifs at hif with hnew
      · rw [evalM_pure, PMF.support_pure, Set.mem_singleton_iff] at hif
        subst hif
        exact ⟨rfl, hnew⟩
      · simp only [evalM_bind, PMF.mem_support_bind_iff] at hif
        obtain ⟨inner, hinner, hlast⟩ := hif
        have hih := evalM_searchRow_support (k := k) hinner
        cases inner with
        | inl found =>
            rw [evalM_pure, PMF.support_pure, Set.mem_singleton_iff] at hlast
            subst hlast
            exact hih
        | inr rest =>
            rw [evalM_pure, PMF.support_pure, Set.mem_singleton_iff] at hlast
            subst hlast
            refine ⟨by simp [hih.1], fun p hp ↦ ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨rfl, Bool.eq_false_iff.mpr hnew⟩
            · exact hih.2 p hp'

private theorem evalM_searchCol_support {n m' : ℕ} {M : Matrix (Fin n) (Fin (m' + 1)) ℕ}
    {st : SubmatrixState n (m' + 1)} :
    ∀ {k : ℕ} {res}, res ∈ (evalM M (searchCol n m' st k)).support →
      match res with
      | Sum.inl (y, cbits) => cbits = colBitsOf M st.rows y ∧ isNewColBits st cbits = true
      | Sum.inr ys =>
          ys.length = k ∧ ∀ q ∈ ys, q.2 = colBitsOf M st.rows q.1 ∧ isNewColBits st q.2 = false
  | 0, res, h => by
      rw [searchCol_zero, evalM_pure, PMF.support_pure, Set.mem_singleton_iff] at h
      subst h
      exact ⟨rfl, by simp⟩
  | k + 1, res, h => by
      simp only [searchCol_succ, evalM_bind, evalM_sample, evalM_queryCol, PMF.pure_bind,
        PMF.mem_support_bind_iff] at h
      obtain ⟨y, _, hif⟩ := h
      split_ifs at hif with hnew
      · rw [evalM_pure, PMF.support_pure, Set.mem_singleton_iff] at hif
        subst hif
        exact ⟨rfl, hnew⟩
      · simp only [evalM_bind, PMF.mem_support_bind_iff] at hif
        obtain ⟨inner, hinner, hlast⟩ := hif
        have hih := evalM_searchCol_support (k := k) hinner
        cases inner with
        | inl found =>
            rw [evalM_pure, PMF.support_pure, Set.mem_singleton_iff] at hlast
            subst hlast
            exact hih
        | inr rest =>
            rw [evalM_pure, PMF.support_pure, Set.mem_singleton_iff] at hlast
            subst hlast
            refine ⟨by simp [hih.1], fun q hq ↦ ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact ⟨rfl, Bool.eq_false_iff.mpr hnew⟩
            · exact hih.2 q hq'

private theorem tsum_pure_mul {α : Type*} (a : α) (f : α → ℝ≥0∞) :
    (∑' r : α, PMF.pure a r * f r) = f a := by
  rw [tsum_eq_single a]
  · simp
  · intro r hr; simp [PMF.pure_apply, hr]

private theorem searchRow_inr_tsum_succ {n' m : ℕ} (M : Matrix (Fin (n' + 1)) (Fin m) ℕ)
    (st : SubmatrixState (n' + 1) m) (k : ℕ) (F : List (Fin (n' + 1) × List Bool) → ℝ≥0∞) :
    (∑' r₁, evalM M (searchRow n' m st (k + 1)) r₁ *
      match r₁ with | Sum.inl _ => 0 | Sum.inr xs => F xs) =
    ∑' x : Fin (n' + 1), Probability.PMF.uniformOfFintype (Fin (n' + 1)) x *
      if isNewRowBits st (rowBitsOf M st.cols x) = true then 0
      else ∑' inner, evalM M (searchRow n' m st k) inner *
        match inner with
        | Sum.inl _ => 0
        | Sum.inr rest => F ((x, rowBitsOf M st.cols x) :: rest) := by
  simp only [searchRow_succ, evalM_bind, evalM_sample, ProbComp.eval_unifFin,
    evalM_queryRow, PMF.pure_bind, PMF.bind_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun x ↦ ?_
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  congr 1
  split_ifs with hnew
  · simp only [evalM_pure]
    rw [tsum_pure_mul]
  · simp only [evalM_bind, PMF.bind_apply]
    simp_rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun inner ↦ ?_
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    congr 1
    cases inner with
    | inl found => simp only [evalM_pure]; rw [tsum_pure_mul]
    | inr rest => simp only [evalM_pure]; rw [tsum_pure_mul]

private theorem searchCol_inr_tsum_succ {n m' : ℕ} (M : Matrix (Fin n) (Fin (m' + 1)) ℕ)
    (st : SubmatrixState n (m' + 1)) (k : ℕ) (G : List (Fin (m' + 1) × List Bool) → ℝ≥0∞) :
    (∑' r₂, evalM M (searchCol n m' st (k + 1)) r₂ *
      match r₂ with | Sum.inl _ => 0 | Sum.inr ys => G ys) =
    ∑' y : Fin (m' + 1), Probability.PMF.uniformOfFintype (Fin (m' + 1)) y *
      if isNewColBits st (colBitsOf M st.rows y) = true then 0
      else ∑' inner, evalM M (searchCol n m' st k) inner *
        match inner with
        | Sum.inl _ => 0
        | Sum.inr rest => G ((y, colBitsOf M st.rows y) :: rest) := by
  simp only [searchCol_succ, evalM_bind, evalM_sample, ProbComp.eval_unifFin,
    evalM_queryCol, PMF.pure_bind, PMF.bind_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun y ↦ ?_
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  congr 1
  split_ifs with hnew
  · simp only [evalM_pure]
    rw [tsum_pure_mul]
  · simp only [evalM_bind, PMF.bind_apply]
    simp_rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun inner ↦ ?_
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    congr 1
    cases inner with
    | inl found => simp only [evalM_pure]; rw [tsum_pure_mul]
    | inr rest => simp only [evalM_pure]; rw [tsum_pure_mul]

/-! ### Completeness (`main.tex:386-407`) -/

private theorem pmf_bind_eq_pure_of_support {α β : Type*} (p : PMF α) (f : α → PMF β) (b : β)
    (hf : ∀ a ∈ p.support, f a = PMF.pure b) : p.bind f = PMF.pure b := by
  classical
  ext y
  rw [PMF.bind_apply, PMF.pure_apply]
  have hterm : ∀ a : α, p a * f a y = p a * (if y = b then 1 else 0) := fun a ↦ by
    by_cases ha : p a = 0
    · simp [ha]
    · rw [hf a ((PMF.mem_support_iff p a).mpr ha), PMF.pure_apply]
  simp_rw [hterm, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private theorem state_prod_le_of_rank {n' m' d s : ℕ}
    {M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ} (hM : IsZeroOne M) (hs : 1 ≤ s)
    (hrank : sBinaryRank M s ≤ d)
    {st : SubmatrixState (n' + 1) (m' + 1)} (hinv : StateInv M st) :
    st.rows.length * st.cols.length ≤ binomLe d s * 2 ^ d := by
  have hsub_le : sBinaryRank (M.submatrix (Subtype.val : st.rows.toFinset → Fin (n' + 1))
      (Subtype.val : st.cols.toFinset → Fin (m' + 1))) s ≤ d :=
    (sBinaryRank_submatrix_le M hs _ _).trans hrank
  have hprod := rowCount_mul_colCount_le (hM.submatrix
    (Subtype.val : st.rows.toFinset → Fin (n' + 1))
    (Subtype.val : st.cols.toFinset → Fin (m' + 1))) hs hsub_le
  have hrc : rowCount (M.submatrix (Subtype.val : st.rows.toFinset → Fin (n' + 1))
      (Subtype.val : st.cols.toFinset → Fin (m' + 1))) = st.rows.length := by
    rw [hinv.distinct_rows.rowCount_submatrix, List.toFinset_card_of_nodup hinv.rows_nodup]
  have hcc : colCount (M.submatrix (Subtype.val : st.rows.toFinset → Fin (n' + 1))
      (Subtype.val : st.cols.toFinset → Fin (m' + 1))) = st.cols.length := by
    rw [hinv.distinct_cols.colCount_submatrix, List.toFinset_card_of_nodup hinv.cols_nodup]
  rw [hrc, hcc] at hprod
  exact hprod

private theorem evalM_adaptiveLoop_eq_pure_true {n' m' d s t : ℕ}
    {M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ} (hM : IsZeroOne M) (hs : 1 ≤ s)
    (hrank : sBinaryRank M s ≤ d) :
    ∀ (fuel : ℕ) (st : SubmatrixState (n' + 1) (m' + 1)),
      StateInv M st →
      binomLe d s * 2 ^ d + 1 - st.rows.length * st.cols.length ≤ fuel →
      evalM M (adaptiveLoop n' m' d s t fuel st) = PMF.pure true := by
  intro fuel
  induction fuel with
  | zero =>
      intro st hinv hfuel
      have := state_prod_le_of_rank hM hs hrank hinv
      omega
  | succ fuel' ih =>
      intro st hinv hfuel
      have hsub_le : sBinaryRank (M.submatrix (Subtype.val : st.rows.toFinset → Fin (n' + 1))
          (Subtype.val : st.cols.toFinset → Fin (m' + 1))) s ≤ d :=
        (sBinaryRank_submatrix_le M hs _ _).trans hrank
      have hprod_le : st.rows.length * st.cols.length ≤ binomLe d s * 2 ^ d :=
        state_prod_le_of_rank hM hs hrank hinv
      have hsmall : hasSmallRank st s d = true :=
        (hasSmallRank_eq_true_iff hM hs hinv).mpr hsub_le
      have hstep_row : ∀ x rbits, rbits = rowBitsOf M st.cols x → isNewRowBits st rbits = true →
          evalM M (adaptiveLoop n' m' d s t fuel' (st.addRow x rbits)) = PMF.pure true := by
        intro x rbits hrb hnew
        subst hrb
        refine ih _ (hinv.addRow ((isNewRowBits_iff hM hinv x).mp hnew)) ?_
        simp only [SubmatrixState.addRow_rows, SubmatrixState.addRow_cols, List.length_cons]
        have hinc : st.rows.length * st.cols.length + 1 ≤ (st.rows.length + 1) * st.cols.length :=
          by have := hinv.cols_pos; nlinarith
        omega
      have hstep_col : ∀ y cbits, cbits = colBitsOf M st.rows y → isNewColBits st cbits = true →
          evalM M (adaptiveLoop n' m' d s t fuel' (st.addCol y cbits)) = PMF.pure true := by
        intro y cbits hcb hnew
        subst hcb
        refine ih _ (hinv.addCol ((isNewColBits_iff hM hinv y).mp hnew)) ?_
        simp only [SubmatrixState.addCol_rows, SubmatrixState.addCol_cols, List.length_cons]
        have hinc : st.rows.length * st.cols.length + 1 ≤ st.rows.length * (st.cols.length + 1) :=
          by have := hinv.rows_pos; nlinarith
        omega
      have hstep_pair : ∀ xs ys,
          (∀ p ∈ xs, p.2 = rowBitsOf M st.cols p.1 ∧ isNewRowBits st p.2 = false) →
          (∀ q ∈ ys, q.2 = colBitsOf M st.rows q.1 ∧ isNewColBits st q.2 = false) →
          evalM M (do
            match ← searchPair st xs ys with
            | some (x, rbits, y, cbits, v) =>
                adaptiveLoop n' m' d s t fuel' (st.addBoth x rbits y cbits v)
            | none => pure true) = PMF.pure true := by
        intro xs ys hxs hys
        rw [evalM_bind, evalM_searchPair, PMF.pure_bind]
        cases hsp : searchPairDet M st xs ys with
        | none => exact evalM_pure M true
        | some p =>
            rcases p with ⟨x, rbits, y, cbits, v⟩
            obtain ⟨hxmem, hymem, hv, hnewp⟩ := searchPairDet_some_spec hsp
            obtain ⟨hrb, hnotx⟩ := hxs (x, rbits) hxmem
            obtain ⟨hcb, hnoty⟩ := hys (y, cbits) hymem
            dsimp only at hrb hnotx hcb hnoty
            subst hrb; subst hcb; subst hv
            have hnx : ¬ IsNewRow M st.rows.toFinset st.cols.toFinset x := by
              rw [← isNewRowBits_iff hM hinv x]; simp [hnotx]
            have hny : ¬ IsNewCol M st.rows.toFinset st.cols.toFinset y := by
              rw [← isNewColBits_iff hM hinv y]; simp [hnoty]
            refine ih _ (hinv.addBoth hnx hny ((isNewPairBits_iff hM hinv x y).mp hnewp)) ?_
            simp only [SubmatrixState.addBoth_rows, SubmatrixState.addBoth_cols, List.length_cons]
            have hinc : st.rows.length * st.cols.length + 1 ≤
                (st.rows.length + 1) * (st.cols.length + 1) := by
              have := hinv.rows_pos; have := hinv.cols_pos; nlinarith
            omega
      rw [adaptiveLoop_succ]
      have hnotgt : ¬ (st.rows.length * st.cols.length > binomLe d s * 2 ^ d) := by omega
      simp only [hnotgt, hsmall, Bool.not_true, Bool.false_eq_true, ite_false]
      split_ifs with hge
      · rw [evalM_bind]
        refine pmf_bind_eq_pure_of_support _ _ true fun r₁ hr₁ ↦ ?_
        have hs₁ := evalM_searchRow_support hr₁
        cases r₁ with
        | inl found => exact hstep_row found.1 found.2 hs₁.1 hs₁.2
        | inr xs =>
            rw [evalM_bind]
            refine pmf_bind_eq_pure_of_support _ _ true fun r₂ hr₂ ↦ ?_
            have hs₂ := evalM_searchCol_support hr₂
            cases r₂ with
            | inl found => exact hstep_col found.1 found.2 hs₂.1 hs₂.2
            | inr ys => exact hstep_pair xs ys hs₁.2 hs₂.2
      · rw [evalM_bind]
        refine pmf_bind_eq_pure_of_support _ _ true fun r₁ hr₁ ↦ ?_
        have hs₁ := evalM_searchCol_support hr₁
        cases r₁ with
        | inl found => exact hstep_col found.1 found.2 hs₁.1 hs₁.2
        | inr ys =>
            rw [evalM_bind]
            refine pmf_bind_eq_pure_of_support _ _ true fun r₂ hr₂ ↦ ?_
            have hs₂ := evalM_searchRow_support hr₂
            cases r₂ with
            | inl found => exact hstep_row found.1 found.2 hs₂.1 hs₂.2
            | inr xs => exact hstep_pair xs ys hs₂.2 hs₁.2

/-- **Completeness Lemma (`main.tex:386-407`)**: if `M` is a `(0, 1)`-matrix with
`\br_s(M) ≤ d` (`s ≥ 1`), then `Adaptive-Test-Rank` accepts `M` with probability `1`. -/
theorem acceptProb_adaptiveTestRankCore_eq_one {n' m' d s t : ℕ}
    {M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ} (hM : IsZeroOne M) (hs : 1 ≤ s)
    (hrank : sBinaryRank M s ≤ d) :
    acceptProb (adaptiveTestRankCore n' m' d s t) M = 1 := by
  have heval : evalM M (adaptiveTestRankCore n' m' d s t) = PMF.pure true := by
    rw [adaptiveTestRankCore_eq, evalM_bind]
    refine pmf_bind_eq_pure_of_support _ _ true fun x₀ _ ↦ ?_
    rw [evalM_bind]
    refine pmf_bind_eq_pure_of_support _ _ true fun y₀ _ ↦ ?_
    rw [evalM_bind, evalM_query, PMF.pure_bind]
    refine evalM_adaptiveLoop_eq_pure_true hM hs hrank (binomLe d s * 2 ^ d)
      (SubmatrixState.init x₀ y₀ (decide (M x₀ y₀ = 1))) (StateInv.init M x₀ y₀) ?_
    simp
  rw [acceptProb_eq]
  change (evalM M (adaptiveTestRankCore n' m' d s t) true).toReal = 1
  rw [heval, PMF.pure_apply_self, ENNReal.toReal_one]

/-! ### Soundness (`main.tex:441-457`) -/

private theorem searchRow_inr_mass_le {n' m : ℕ} {M : Matrix (Fin (n' + 1)) (Fin m) ℕ}
    (hM : IsZeroOne M) {st : SubmatrixState (n' + 1) m} (hinv : StateInv M st)
    [DecidablePred (IsNewRow M st.rows.toFinset st.cols.toFinset)] (k : ℕ) :
    (∑' res, evalM M (searchRow n' m st k) res *
      (match res with | Sum.inl _ => (0 : ℝ≥0∞) | Sum.inr _ => 1)) ≤
    (((Finset.univ.filter fun x : Fin (n' + 1) ↦
        ¬ IsNewRow M st.rows.toFinset st.cols.toFinset x).card : ℝ≥0∞) *
      ((n' + 1 : ℝ≥0∞)⁻¹)) ^ k := by
  set S := Finset.univ.filter fun x : Fin (n' + 1) ↦
    ¬ IsNewRow M st.rows.toFinset st.cols.toFinset x
  induction k with
  | zero =>
      rw [searchRow_zero, evalM_pure, tsum_pure_mul, pow_zero]
  | succ k ih =>
      rw [searchRow_inr_tsum_succ, pow_succ']
      calc ∑' x : Fin (n' + 1), Probability.PMF.uniformOfFintype (Fin (n' + 1)) x *
              (if isNewRowBits st (rowBitsOf M st.cols x) = true then 0
               else ∑' inner, evalM M (searchRow n' m st k) inner *
                 (match inner with | Sum.inl _ => (0 : ℝ≥0∞) | Sum.inr _ => 1))
          ≤ ∑' x : Fin (n' + 1), Probability.PMF.uniformOfFintype (Fin (n' + 1)) x *
              (if x ∈ S then ((S.card : ℝ≥0∞) * (n' + 1 : ℝ≥0∞)⁻¹) ^ k else 0) := by
            refine tsum_le_tsum fun x ↦ mul_le_mul_right ?_ _
            by_cases hx : isNewRowBits st (rowBitsOf M st.cols x) = true
            · simp [hx]
            · have hxS : x ∈ S := by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [← isNewRowBits_iff hM hinv x]
                exact hx
              simp only [hx, hxS, ite_true]
              exact ih
        _ = (S.card : ℝ≥0∞) * (n' + 1 : ℝ≥0∞)⁻¹ * ((S.card : ℝ≥0∞) * (n' + 1 : ℝ≥0∞)⁻¹) ^ k := by
            rw [tsum_fintype]
            have hterm : ∀ x : Fin (n' + 1),
                Probability.PMF.uniformOfFintype (Fin (n' + 1)) x *
                  (if x ∈ S then ((S.card : ℝ≥0∞) * (n' + 1 : ℝ≥0∞)⁻¹) ^ k else 0) =
                if x ∈ S then
                  (n' + 1 : ℝ≥0∞)⁻¹ * ((S.card : ℝ≥0∞) * (n' + 1 : ℝ≥0∞)⁻¹) ^ k
                else 0 := fun x ↦ by
              rw [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
              split_ifs <;> simp
            simp_rw [hterm]
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul, mul_assoc]

private theorem searchCol_inr_mass_le {n m' : ℕ} {M : Matrix (Fin n) (Fin (m' + 1)) ℕ}
    (hM : IsZeroOne M) {st : SubmatrixState n (m' + 1)} (hinv : StateInv M st)
    [DecidablePred (IsNewCol M st.rows.toFinset st.cols.toFinset)] (k : ℕ) :
    (∑' res, evalM M (searchCol n m' st k) res *
      (match res with | Sum.inl _ => (0 : ℝ≥0∞) | Sum.inr _ => 1)) ≤
    (((Finset.univ.filter fun y : Fin (m' + 1) ↦
        ¬ IsNewCol M st.rows.toFinset st.cols.toFinset y).card : ℝ≥0∞) *
      ((m' + 1 : ℝ≥0∞)⁻¹)) ^ k := by
  set S := Finset.univ.filter fun y : Fin (m' + 1) ↦
    ¬ IsNewCol M st.rows.toFinset st.cols.toFinset y
  induction k with
  | zero =>
      rw [searchCol_zero, evalM_pure, tsum_pure_mul, pow_zero]
  | succ k ih =>
      rw [searchCol_inr_tsum_succ, pow_succ']
      calc ∑' y : Fin (m' + 1), Probability.PMF.uniformOfFintype (Fin (m' + 1)) y *
              (if isNewColBits st (colBitsOf M st.rows y) = true then 0
               else ∑' inner, evalM M (searchCol n m' st k) inner *
                 (match inner with | Sum.inl _ => (0 : ℝ≥0∞) | Sum.inr _ => 1))
          ≤ ∑' y : Fin (m' + 1), Probability.PMF.uniformOfFintype (Fin (m' + 1)) y *
              (if y ∈ S then ((S.card : ℝ≥0∞) * (m' + 1 : ℝ≥0∞)⁻¹) ^ k else 0) := by
            refine tsum_le_tsum fun y ↦ mul_le_mul_right ?_ _
            by_cases hy : isNewColBits st (colBitsOf M st.rows y) = true
            · simp [hy]
            · have hyS : y ∈ S := by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [← isNewColBits_iff hM hinv y]
                exact hy
              simp only [hy, hyS, ite_true]
              exact ih
        _ = (S.card : ℝ≥0∞) * (m' + 1 : ℝ≥0∞)⁻¹ * ((S.card : ℝ≥0∞) * (m' + 1 : ℝ≥0∞)⁻¹) ^ k := by
            rw [tsum_fintype]
            have hterm : ∀ y : Fin (m' + 1),
                Probability.PMF.uniformOfFintype (Fin (m' + 1)) y *
                  (if y ∈ S then ((S.card : ℝ≥0∞) * (m' + 1 : ℝ≥0∞)⁻¹) ^ k else 0) =
                if y ∈ S then
                  (m' + 1 : ℝ≥0∞)⁻¹ * ((S.card : ℝ≥0∞) * (m' + 1 : ℝ≥0∞)⁻¹) ^ k
                else 0 := fun y ↦ by
              rw [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
              split_ifs <;> simp
            simp_rw [hterm]
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul, mul_assoc]

private theorem searchRow_searchCol_pair_mass_le {n' m' : ℕ}
    {M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ}
    {st : SubmatrixState (n' + 1) (m' + 1)}
    [DecidablePred (IsDiscrepantPair M st.rows.toFinset st.cols.toFinset)] (k : ℕ) :
    (∑' r₁, evalM M (searchRow n' (m' + 1) st k) r₁ *
      match r₁ with
      | Sum.inl _ => (0 : ℝ≥0∞)
      | Sum.inr xs =>
          ∑' r₂, evalM M (searchCol (n' + 1) m' st k) r₂ *
            match r₂ with
            | Sum.inl _ => (0 : ℝ≥0∞)
            | Sum.inr ys =>
                if ∀ p ∈ xs.zip ys,
                    ¬ IsDiscrepantPair M st.rows.toFinset st.cols.toFinset (p.1.1, p.2.1) then
                  1
                else 0) ≤
    (((Finset.univ.filter fun p : Fin (n' + 1) × Fin (m' + 1) ↦
        ¬ IsDiscrepantPair M st.rows.toFinset st.cols.toFinset p).card : ℝ≥0∞) *
      ((((n' + 1) * (m' + 1) : ℕ) : ℝ≥0∞)⁻¹)) ^ k := by
  set S := Finset.univ.filter fun p : Fin (n' + 1) × Fin (m' + 1) ↦
    ¬ IsDiscrepantPair M st.rows.toFinset st.cols.toFinset p
  set U := fun (xs : List (Fin (n' + 1) × List Bool))
      (ys : List (Fin (m' + 1) × List Bool)) ↦
    if ∀ p ∈ xs.zip ys,
        ¬ IsDiscrepantPair M st.rows.toFinset st.cols.toFinset (p.1.1, p.2.1) then
      (1 : ℝ≥0∞)
    else 0
  induction k with
  | zero =>
      rw [searchRow_zero, evalM_pure, tsum_pure_mul]
      dsimp only
      rw [searchCol_zero, evalM_pure, tsum_pure_mul, pow_zero]
      simp
  | succ k ih =>
      change (∑' r₁, evalM M (searchRow n' (m' + 1) st (k + 1)) r₁ *
          match r₁ with
          | Sum.inl _ => 0
          | Sum.inr xs =>
              ∑' r₂, evalM M (searchCol (n' + 1) m' st (k + 1)) r₂ *
                match r₂ with | Sum.inl _ => 0 | Sum.inr ys => U xs ys) ≤ _
      rw [searchRow_inr_tsum_succ]
      have hinner_le : ∀ x : Fin (n' + 1),
          (if isNewRowBits st (rowBitsOf M st.cols x) = true then 0
           else ∑' inner, evalM M (searchRow n' (m' + 1) st k) inner *
             match inner with
             | Sum.inl _ => 0
             | Sum.inr rest =>
                 ∑' r₂, evalM M (searchCol (n' + 1) m' st (k + 1)) r₂ *
                   match r₂ with
                   | Sum.inl _ => 0
                   | Sum.inr ys => U ((x, rowBitsOf M st.cols x) :: rest) ys) ≤
          ∑' y : Fin (m' + 1), Probability.PMF.uniformOfFintype (Fin (m' + 1)) y *
            if (x, y) ∈ S then
              ((S.card : ℝ≥0∞) * (((n' + 1) * (m' + 1) : ℕ) : ℝ≥0∞)⁻¹) ^ k
            else 0 := by
        intro x
        split_ifs with hnewx
        · simp
        · have hpull : (∑' inner, evalM M (searchRow n' (m' + 1) st k) inner *
              match inner with
              | Sum.inl _ => 0
              | Sum.inr rest =>
                  ∑' r₂, evalM M (searchCol (n' + 1) m' st (k + 1)) r₂ *
                    match r₂ with
                    | Sum.inl _ => 0
                    | Sum.inr ys => U ((x, rowBitsOf M st.cols x) :: rest) ys) =
              ∑' y : Fin (m' + 1), Probability.PMF.uniformOfFintype (Fin (m' + 1)) y *
                if isNewColBits st (colBitsOf M st.rows y) = true then 0
                else if (x, y) ∈ S then
                  ∑' inner, evalM M (searchRow n' (m' + 1) st k) inner *
                    match inner with
                    | Sum.inl _ => 0
                    | Sum.inr rest =>
                        ∑' inner₂, evalM M (searchCol (n' + 1) m' st k) inner₂ *
                          match inner₂ with
                          | Sum.inl _ => 0
                          | Sum.inr rest₂ => U rest rest₂
                else 0 := by
            have hconv : ∀ inner,
                evalM M (searchRow n' (m' + 1) st k) inner *
                  (match inner with
                  | Sum.inl _ => 0
                  | Sum.inr rest =>
                      ∑' r₂, evalM M (searchCol (n' + 1) m' st (k + 1)) r₂ *
                        match r₂ with
                        | Sum.inl _ => 0
                        | Sum.inr ys => U ((x, rowBitsOf M st.cols x) :: rest) ys) =
                ∑' y : Fin (m' + 1),
                  Probability.PMF.uniformOfFintype (Fin (m' + 1)) y *
                    (if isNewColBits st (colBitsOf M st.rows y) = true then 0
                     else if (x, y) ∈ S then
                       evalM M (searchRow n' (m' + 1) st k) inner *
                         match inner with
                         | Sum.inl _ => 0
                         | Sum.inr rest =>
                             ∑' inner₂, evalM M (searchCol (n' + 1) m' st k) inner₂ *
                               match inner₂ with
                               | Sum.inl _ => 0
                               | Sum.inr rest₂ => U rest rest₂
                     else 0) := fun inner ↦ by
              cases inner with
              | inl _ => simp
              | inr rest =>
                  dsimp only
                  rw [searchCol_inr_tsum_succ, ← ENNReal.tsum_mul_left]
                  refine tsum_congr fun y ↦ ?_
                  rw [mul_left_comm]
                  congr 1
                  split_ifs with hnewy hxy
                  · simp
                  · congr 1
                    refine tsum_congr fun inner₂ ↦ ?_
                    cases inner₂ with
                    | inl _ => simp
                    | inr rest₂ =>
                        congr 1
                        have hnd : ¬ IsDiscrepantPair M st.rows.toFinset st.cols.toFinset (x, y) :=
                          (Finset.mem_filter.mp hxy).2
                        have hiff : (∀ p ∈ ((x, rowBitsOf M st.cols x) :: rest).zip
                            ((y, colBitsOf M st.rows y) :: rest₂),
                            ¬ IsDiscrepantPair M st.rows.toFinset st.cols.toFinset (p.1.1, p.2.1)) ↔
                            (∀ p ∈ rest.zip rest₂,
                              ¬ IsDiscrepantPair M st.rows.toFinset st.cols.toFinset
                                (p.1.1, p.2.1)) := by
                          constructor
                          · intro h p hp
                            exact h p (by simp [List.zip_cons_cons, hp])
                          · intro h p hp
                            simp only [List.zip_cons_cons, List.mem_cons] at hp
                            rcases hp with rfl | hp'
                            · exact hnd
                            · exact h p hp'
                        simp only [U, hiff]
                  · have hdisp : IsDiscrepantPair M st.rows.toFinset st.cols.toFinset (x, y) := by
                      simpa [S] using hxy
                    have hzero : ∀ inner₂,
                        evalM M (searchCol (n' + 1) m' st k) inner₂ *
                          (match inner₂ with
                          | Sum.inl _ => 0
                          | Sum.inr rest₂ =>
                              U ((x, rowBitsOf M st.cols x) :: rest)
                                ((y, colBitsOf M st.rows y) :: rest₂)) = 0 := fun inner₂ ↦ by
                      cases inner₂ with
                      | inl _ => simp
                      | inr rest₂ =>
                          have hU0 : U ((x, rowBitsOf M st.cols x) :: rest)
                              ((y, colBitsOf M st.rows y) :: rest₂) = 0 :=
                            ite_eq_right_iff.mpr fun h ↦
                              False.elim (h ((x, rowBitsOf M st.cols x), (y, colBitsOf M st.rows y))
                                (by simp [List.zip_cons_cons]) hdisp)
                          simp [hU0]
                    simp [hzero]
            simp_rw [hconv]
            rw [tsum_comm]
            refine tsum_congr fun y ↦ ?_
            rw [ENNReal.tsum_mul_left]
            congr 1
            split_ifs with hnewy hxy <;> simp
          rw [hpull]
          refine tsum_le_tsum fun y ↦ mul_le_mul_right ?_ _
          split_ifs with hnewy hxy
          · simp
          · simp
          · exact ih
          · exact le_rfl
      calc _ ≤ ∑' x : Fin (n' + 1), Probability.PMF.uniformOfFintype (Fin (n' + 1)) x *
              ∑' y : Fin (m' + 1), Probability.PMF.uniformOfFintype (Fin (m' + 1)) y *
                (if (x, y) ∈ S then
                  ((S.card : ℝ≥0∞) * (((n' + 1) * (m' + 1) : ℕ) : ℝ≥0∞)⁻¹) ^ k
                else 0) :=
            tsum_le_tsum fun x ↦ mul_le_mul_right (hinner_le x) _
        _ = ((S.card : ℝ≥0∞) * (((n' + 1) * (m' + 1) : ℕ) : ℝ≥0∞)⁻¹) ^ (k + 1) := by
            set c := ((S.card : ℝ≥0∞) * (((n' + 1) * (m' + 1) : ℕ) : ℝ≥0∞)⁻¹) ^ k
            rw [pow_succ', tsum_fintype]
            have hinner_eq : ∀ x : Fin (n' + 1),
                Probability.PMF.uniformOfFintype (Fin (n' + 1)) x *
                  ∑' y : Fin (m' + 1), Probability.PMF.uniformOfFintype (Fin (m' + 1)) y *
                    (if (x, y) ∈ S then c else 0) =
                ∑ y : Fin (m' + 1),
                  if (x, y) ∈ S then ((((n' + 1) * (m' + 1) : ℕ) : ℝ≥0∞)⁻¹) * c else 0 := by
              intro x
              rw [tsum_fintype, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Probability.PMF.uniformOfFintype_apply, Probability.PMF.uniformOfFintype_apply,
                Fintype.card_fin, Fintype.card_fin]
              split_ifs
              · rw [← mul_assoc, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp))
                  (Or.inl (by simp))]
              · simp
            simp_rw [hinner_eq]
            rw [← Fintype.sum_prod_type' (fun x y ↦
              if (x, y) ∈ S then ((((n' + 1) * (m' + 1) : ℕ) : ℝ≥0∞)⁻¹) * c else 0)]
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Any nonempty matrix that is `ε`-far from `sBinaryRank H s ≤ d` forces `ε < 1`. -/
private theorem lt_one_of_isFar_le {n' m' d s : ℕ} {ε : ℝ}
    {M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ}
    (hfar : IsFar M (fun H ↦ sBinaryRank H s ≤ d) ε) : ε < 1 := by
  have h0 := (isFar_iff M (fun H ↦ sBinaryRank H s ≤ d) ε).mp hfar 0 isZeroOne_zero (by simp)
  have hle : (matrixDist M 0 : ℝ) ≤ ((n' + 1) * (m' + 1) : ℕ) := by
    exact_mod_cast matrixDist_le_mul M 0
  have hpos : (0 : ℝ) < ((n' + 1) * (m' + 1) : ℕ) := by positivity
  nlinarith

/-- One-step acceptance-probability bound for `searchRow`/`searchCol`/`searchPair` when `M` is
`ε`-far from `sBinaryRank H s ≤ d`. -/
private theorem step_accept_mass_le {n' m' d s t : ℕ} {ε : ℝ}
    {M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ} (hM : IsZeroOne M) (hs : 1 ≤ s)
    (hfar : IsFar M (fun H ↦ sBinaryRank H s ≤ d) ε)
    {st : SubmatrixState (n' + 1) (m' + 1)} (hinv : StateInv M st)
    (hsmall : hasSmallRank st s d = true) :
    (∑' r₁, evalM M (searchRow n' (m' + 1) st t) r₁ *
      match r₁ with
      | Sum.inl _ => (0 : ℝ≥0∞)
      | Sum.inr xs =>
          ∑' r₂, evalM M (searchCol (n' + 1) m' st t) r₂ *
            match r₂ with
            | Sum.inl _ => (0 : ℝ≥0∞)
            | Sum.inr ys => if searchPairDet M st xs ys = none then 1 else 0) ≤
    ENNReal.ofReal ((1 - ε / 3) ^ t) := by
  classical
  have hε1 : ε < 1 := lt_one_of_isFar_le hfar
  have hrank : sBinaryRank (M.submatrix (Subtype.val : st.rows.toFinset → Fin (n' + 1))
      (Subtype.val : st.cols.toFinset → Fin (m' + 1))) s ≤ d :=
    (hasSmallRank_eq_true_iff hM hs hinv).mp hsmall
  have htri := far_submatrix_extension_trichotomy hM hs hfar st.rows.toFinset st.cols.toFinset
    hrank hinv.distinct_rows hinv.distinct_cols
  rcases htri with hrow | hcol | hpair
  · have hle_row : (∑' r₁, evalM M (searchRow n' (m' + 1) st t) r₁ *
        match r₁ with
        | Sum.inl _ => (0 : ℝ≥0∞)
        | Sum.inr xs =>
            ∑' r₂, evalM M (searchCol (n' + 1) m' st t) r₂ *
              match r₂ with
              | Sum.inl _ => (0 : ℝ≥0∞)
              | Sum.inr ys => if searchPairDet M st xs ys = none then 1 else 0) ≤
        ∑' r₁, evalM M (searchRow n' (m' + 1) st t) r₁ *
          match r₁ with | Sum.inl _ => (0 : ℝ≥0∞) | Sum.inr _ => 1 := by
      refine tsum_le_tsum fun r₁ ↦ mul_le_mul_right ?_ _
      cases r₁ with
      | inl _ => exact le_rfl
      | inr xs =>
          calc ∑' r₂, evalM M (searchCol (n' + 1) m' st t) r₂ *
                  (match r₂ with
                  | Sum.inl _ => (0 : ℝ≥0∞)
                  | Sum.inr ys => if searchPairDet M st xs ys = none then 1 else 0)
              ≤ ∑' r₂, evalM M (searchCol (n' + 1) m' st t) r₂ * 1 := by
                refine tsum_le_tsum fun r₂ ↦ mul_le_mul_right ?_ _
                cases r₂ with
                | inl _ => simp
                | inr ys => dsimp only; split_ifs <;> simp
            _ = 1 := by simp [(evalM M (searchCol (n' + 1) m' st t)).tsum_coe]
    refine hle_row.trans ((searchRow_inr_mass_le hM hinv t).trans ?_)
    set S := Finset.univ.filter fun x : Fin (n' + 1) ↦
      ¬ IsNewRow M st.rows.toFinset st.cols.toFinset x
    set T := Finset.univ.filter fun x : Fin (n' + 1) ↦
      IsNewRow M st.rows.toFinset st.cols.toFinset x
    have hT_card : ({x : Fin (n' + 1) | IsNewRow M st.rows.toFinset st.cols.toFinset x} :
        Set (Fin (n' + 1))).ncard = T.card := by
      rw [← Set.ncard_coe_finset T]; congr 1; ext x; simp [T]
    have hST : S.card + T.card = n' + 1 := by
      have hcard := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (n' + 1))))
        (p := fun x ↦ IsNewRow M st.rows.toFinset st.cols.toFinset x)
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      change T.card + S.card = n' + 1 at hcard
      omega
    have hfrac : (S.card : ℝ) / (n' + 1 : ℕ) ≤ 1 - ε / 3 := by
      rw [div_le_iff₀ (by positivity)]
      rw [hT_card] at hrow
      have hSTr : (S.card : ℝ) + (T.card : ℝ) = (n' + 1 : ℕ) := by exact_mod_cast hST
      linarith
    have hcast : ((S.card : ℝ≥0∞) * (n' + 1 : ℝ≥0∞)⁻¹) ^ t =
        ENNReal.ofReal (((S.card : ℝ) / (n' + 1 : ℕ)) ^ t) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]
      simp
    rw [hcast]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hfrac t)
  · have hle_col : (∑' r₁, evalM M (searchRow n' (m' + 1) st t) r₁ *
        match r₁ with
        | Sum.inl _ => (0 : ℝ≥0∞)
        | Sum.inr xs =>
            ∑' r₂, evalM M (searchCol (n' + 1) m' st t) r₂ *
              match r₂ with
              | Sum.inl _ => (0 : ℝ≥0∞)
              | Sum.inr ys => if searchPairDet M st xs ys = none then 1 else 0) ≤
        ∑' r₂, evalM M (searchCol (n' + 1) m' st t) r₂ *
          match r₂ with | Sum.inl _ => (0 : ℝ≥0∞) | Sum.inr _ => 1 := by
      calc ∑' r₁, evalM M (searchRow n' (m' + 1) st t) r₁ *
              (match r₁ with
              | Sum.inl _ => (0 : ℝ≥0∞)
              | Sum.inr xs =>
                  ∑' r₂, evalM M (searchCol (n' + 1) m' st t) r₂ *
                    match r₂ with
                    | Sum.inl _ => (0 : ℝ≥0∞)
                    | Sum.inr ys => if searchPairDet M st xs ys = none then 1 else 0)
          ≤ ∑' r₁, evalM M (searchRow n' (m' + 1) st t) r₁ *
              (∑' r₂, evalM M (searchCol (n' + 1) m' st t) r₂ *
                match r₂ with | Sum.inl _ => (0 : ℝ≥0∞) | Sum.inr _ => 1) := by
            refine tsum_le_tsum fun r₁ ↦ mul_le_mul_right ?_ _
            cases r₁ with
            | inl _ => simp
            | inr xs =>
                refine tsum_le_tsum fun r₂ ↦ mul_le_mul_right ?_ _
                cases r₂ with
                | inl _ => exact le_rfl
                | inr ys => dsimp only; split_ifs <;> simp
        _ = ∑' r₂, evalM M (searchCol (n' + 1) m' st t) r₂ *
              match r₂ with | Sum.inl _ => (0 : ℝ≥0∞) | Sum.inr _ => 1 := by
            rw [ENNReal.tsum_mul_right, (evalM M (searchRow n' (m' + 1) st t)).tsum_coe, one_mul]
    refine hle_col.trans ((searchCol_inr_mass_le hM hinv t).trans ?_)
    set S := Finset.univ.filter fun y : Fin (m' + 1) ↦
      ¬ IsNewCol M st.rows.toFinset st.cols.toFinset y
    set T := Finset.univ.filter fun y : Fin (m' + 1) ↦
      IsNewCol M st.rows.toFinset st.cols.toFinset y
    have hT_card : ({y : Fin (m' + 1) | IsNewCol M st.rows.toFinset st.cols.toFinset y} :
        Set (Fin (m' + 1))).ncard = T.card := by
      rw [← Set.ncard_coe_finset T]; congr 1; ext y; simp [T]
    have hST : S.card + T.card = m' + 1 := by
      have hcard := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (m' + 1))))
        (p := fun y ↦ IsNewCol M st.rows.toFinset st.cols.toFinset y)
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      change T.card + S.card = m' + 1 at hcard
      omega
    have hfrac : (S.card : ℝ) / (m' + 1 : ℕ) ≤ 1 - ε / 3 := by
      rw [div_le_iff₀ (by positivity)]
      rw [hT_card] at hcol
      have hSTr : (S.card : ℝ) + (T.card : ℝ) = (m' + 1 : ℕ) := by exact_mod_cast hST
      linarith
    have hcast : ((S.card : ℝ≥0∞) * (m' + 1 : ℝ≥0∞)⁻¹) ^ t =
        ENNReal.ofReal (((S.card : ℝ) / (m' + 1 : ℕ)) ^ t) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]
      simp
    rw [hcast]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hfrac t)
  · have hle_pair : (∑' r₁, evalM M (searchRow n' (m' + 1) st t) r₁ *
        match r₁ with
        | Sum.inl _ => (0 : ℝ≥0∞)
        | Sum.inr xs =>
            ∑' r₂, evalM M (searchCol (n' + 1) m' st t) r₂ *
              match r₂ with
              | Sum.inl _ => (0 : ℝ≥0∞)
              | Sum.inr ys => if searchPairDet M st xs ys = none then 1 else 0) ≤
        ∑' r₁, evalM M (searchRow n' (m' + 1) st t) r₁ *
          match r₁ with
          | Sum.inl _ => (0 : ℝ≥0∞)
          | Sum.inr xs =>
              ∑' r₂, evalM M (searchCol (n' + 1) m' st t) r₂ *
                match r₂ with
                | Sum.inl _ => (0 : ℝ≥0∞)
                | Sum.inr ys =>
                    if ∀ p ∈ xs.zip ys,
                        ¬ IsDiscrepantPair M st.rows.toFinset st.cols.toFinset (p.1.1, p.2.1) then
                      1
                    else 0 := by
      refine tsum_le_tsum fun r₁ ↦ ?_
      by_cases hr₁ : evalM M (searchRow n' (m' + 1) st t) r₁ = 0
      · simp [hr₁]
      · refine mul_le_mul_right ?_ _
        have hs₁ := evalM_searchRow_support ((PMF.mem_support_iff _ r₁).mpr hr₁)
        cases r₁ with
        | inl _ => exact le_rfl
        | inr xs =>
            refine tsum_le_tsum fun r₂ ↦ ?_
            by_cases hr₂ : evalM M (searchCol (n' + 1) m' st t) r₂ = 0
            · simp [hr₂]
            · refine mul_le_mul_right ?_ _
              have hs₂ := evalM_searchCol_support ((PMF.mem_support_iff _ r₂).mpr hr₂)
              cases r₂ with
              | inl _ => exact le_rfl
              | inr ys =>
                  dsimp only
                  split_ifs with hnone hall
                  · exact le_rfl
                  · exfalso
                    apply hall
                    intro p hp hdisp
                    have hxmem : p.1 ∈ xs := (List.of_mem_zip hp).1
                    have hymem : p.2 ∈ ys := (List.of_mem_zip hp).2
                    have hrb := (hs₁.2 p.1 hxmem).1
                    have hcb := (hs₂.2 p.2 hymem).1
                    have hfalse := searchPairDet_none_spec hnone p hp
                    rw [hrb, hcb] at hfalse
                    have hnewRow : IsNewRow M st.rows.toFinset (insert p.2.1 st.cols.toFinset)
                        p.1.1 :=
                      hdisp.isNewRow_insert hinv.distinct_rows
                    have htrue := (isNewPairBits_iff hM hinv p.1.1 p.2.1).mpr hnewRow
                    simp [htrue] at hfalse
                  · simp
                  · exact le_rfl
    refine hle_pair.trans ((searchRow_searchCol_pair_mass_le (st := st) t).trans ?_)
    set S := Finset.univ.filter fun p : Fin (n' + 1) × Fin (m' + 1) ↦
      ¬ IsDiscrepantPair M st.rows.toFinset st.cols.toFinset p
    set T := Finset.univ.filter fun p : Fin (n' + 1) × Fin (m' + 1) ↦
      IsDiscrepantPair M st.rows.toFinset st.cols.toFinset p
    have hT_card : ({p : Fin (n' + 1) × Fin (m' + 1) |
        IsDiscrepantPair M st.rows.toFinset st.cols.toFinset p} :
        Set (Fin (n' + 1) × Fin (m' + 1))).ncard = T.card := by
      rw [← Set.ncard_coe_finset T]; congr 1; ext p; simp [T]
    have hST : S.card + T.card = (n' + 1) * (m' + 1) := by
      have hcard := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (n' + 1) × Fin (m' + 1))))
        (p := fun p ↦ IsDiscrepantPair M st.rows.toFinset st.cols.toFinset p)
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
      change T.card + S.card = (n' + 1) * (m' + 1) at hcard
      omega
    have hfrac : (S.card : ℝ) / ((n' + 1) * (m' + 1) : ℕ) ≤ 1 - ε / 3 := by
      rw [div_le_iff₀ (by positivity)]
      rw [hT_card] at hpair
      have hSTr : (S.card : ℝ) + (T.card : ℝ) = ((n' + 1) * (m' + 1) : ℕ) := by exact_mod_cast hST
      have hcast_nm : (((n' + 1) * (m' + 1) : ℕ) : ℝ) =
          ((m' + 1 : ℕ) : ℝ) * ((n' + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast_nm] at hSTr ⊢
      nlinarith
    have hcast : ((S.card : ℝ≥0∞) * (((n' + 1) * (m' + 1) : ℕ) : ℝ≥0∞)⁻¹) ^ t =
        ENNReal.ofReal (((S.card : ℝ) / ((n' + 1) * (m' + 1) : ℕ)) ^ t) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]
    rw [hcast]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hfrac t)

/-- Inductive soundness bound on `adaptiveLoop` in `ℝ≥0∞`. -/
private theorem evalM_adaptiveLoop_true_le {n' m' d s t : ℕ} {ε : ℝ}
    {M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ} (hM : IsZeroOne M) (hs : 1 ≤ s)
    (hfar : IsFar M (fun H ↦ sBinaryRank H s ≤ d) ε) :
    ∀ (fuel : ℕ) (st : SubmatrixState (n' + 1) (m' + 1)),
      StateInv M st →
      evalM M (adaptiveLoop n' m' d s t fuel st) true ≤
        ((binomLe d s * 2 ^ d + 1 - st.rows.length * st.cols.length : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal ((1 - ε / 3) ^ t) := by
  set B := binomLe d s * 2 ^ d
  set q := ENNReal.ofReal ((1 - ε / 3) ^ t)
  intro fuel
  induction fuel with
  | zero =>
      intro st _
      rw [adaptiveLoop_zero, evalM_pure, PMF.pure_apply]
      simp
  | succ fuel' ih =>
      intro st hinv
      rw [adaptiveLoop_succ]
      by_cases hgt : st.rows.length * st.cols.length > B
      · simp only [B] at hgt
        simp [hgt, evalM_pure, PMF.pure_apply]
      · simp only [B] at hgt
        simp only [hgt, ite_false]
        by_cases hsmall : hasSmallRank st s d = true
        · simp only [hsmall, Bool.not_true, Bool.false_eq_true, ite_false]
          have hab : st.rows.length * st.cols.length ≤ B := Nat.le_of_not_lt hgt
          set r := B + 1 - st.rows.length * st.cols.length
          have hr_pos : 1 ≤ r := by omega
          have hstep_row : ∀ x rbits, rbits = rowBitsOf M st.cols x → isNewRowBits st rbits = true →
              evalM M (adaptiveLoop n' m' d s t fuel' (st.addRow x rbits)) true ≤
                ((r - 1 : ℕ) : ℝ≥0∞) * q := by
            intro x rbits hrb hnew
            subst hrb
            have hinv' := hinv.addRow ((isNewRowBits_iff hM hinv x).mp hnew)
            refine (ih _ hinv').trans (mul_le_mul_left (Nat.cast_le.mpr ?_) q)
            simp only [SubmatrixState.addRow_rows, SubmatrixState.addRow_cols, List.length_cons]
            have hinc : st.rows.length * st.cols.length + 1 ≤
                (st.rows.length + 1) * st.cols.length := by have := hinv.cols_pos; nlinarith
            omega
          have hstep_col : ∀ y cbits, cbits = colBitsOf M st.rows y → isNewColBits st cbits = true →
              evalM M (adaptiveLoop n' m' d s t fuel' (st.addCol y cbits)) true ≤
                ((r - 1 : ℕ) : ℝ≥0∞) * q := by
            intro y cbits hcb hnew
            subst hcb
            have hinv' := hinv.addCol ((isNewColBits_iff hM hinv y).mp hnew)
            refine (ih _ hinv').trans (mul_le_mul_left (Nat.cast_le.mpr ?_) q)
            simp only [SubmatrixState.addCol_rows, SubmatrixState.addCol_cols, List.length_cons]
            have hinc : st.rows.length * st.cols.length + 1 ≤
                st.rows.length * (st.cols.length + 1) := by have := hinv.rows_pos; nlinarith
            omega
          have hstep_pair : ∀ xs ys,
              (∀ p ∈ xs, p.2 = rowBitsOf M st.cols p.1 ∧ isNewRowBits st p.2 = false) →
              (∀ p ∈ ys, p.2 = colBitsOf M st.rows p.1 ∧ isNewColBits st p.2 = false) →
              evalM M (do
                match ← searchPair st xs ys with
                | some (x, rbits, y, cbits, v) =>
                    adaptiveLoop n' m' d s t fuel' (st.addBoth x rbits y cbits v)
                | none => pure true) true ≤
                ((r - 1 : ℕ) : ℝ≥0∞) * q + if searchPairDet M st xs ys = none then 1 else 0 := by
            intro xs ys hxs hys
            rw [evalM_bind, evalM_searchPair, PMF.pure_bind]
            cases hsp : searchPairDet M st xs ys with
            | none =>
                rw [evalM_pure, PMF.pure_apply_self]
                simp
            | some p =>
                rcases p with ⟨x, rbits, y, cbits, v⟩
                obtain ⟨hxmem, hymem, hv, hnewp⟩ := searchPairDet_some_spec hsp
                obtain ⟨hrb, hnotx⟩ := hxs (x, rbits) hxmem
                obtain ⟨hcb, hnoty⟩ := hys (y, cbits) hymem
                dsimp only at hrb hnotx hcb hnoty
                subst hrb; subst hcb; subst hv
                have hnx : ¬ IsNewRow M st.rows.toFinset st.cols.toFinset x := by
                  rw [← isNewRowBits_iff hM hinv x]; simp [hnotx]
                have hny : ¬ IsNewCol M st.rows.toFinset st.cols.toFinset y := by
                  rw [← isNewColBits_iff hM hinv y]; simp [hnoty]
                have hinv' := hinv.addBoth hnx hny ((isNewPairBits_iff hM hinv x y).mp hnewp)
                simp only [reduceCtorEq, ite_false, add_zero]
                refine (ih _ hinv').trans (mul_le_mul_left (Nat.cast_le.mpr ?_) q)
                simp only [SubmatrixState.addBoth_rows, SubmatrixState.addBoth_cols,
                  List.length_cons]
                have hinc : st.rows.length * st.cols.length + 1 ≤
                    (st.rows.length + 1) * (st.cols.length + 1) := by
                  have := hinv.rows_pos; have := hinv.cols_pos; nlinarith
                omega
          have hcombine : ((r - 1 : ℕ) : ℝ≥0∞) * q +
              (∑' r₁, evalM M (searchRow n' (m' + 1) st t) r₁ *
                match r₁ with
                | Sum.inl _ => 0
                | Sum.inr xs =>
                    ∑' r₂, evalM M (searchCol (n' + 1) m' st t) r₂ *
                      match r₂ with
                      | Sum.inl _ => 0
                      | Sum.inr ys => if searchPairDet M st xs ys = none then 1 else 0) ≤
              (r : ℝ≥0∞) * q := by
            calc _ ≤ ((r - 1 : ℕ) : ℝ≥0∞) * q + q :=
                  add_le_add_right (step_accept_mass_le hM hs hfar hinv hsmall) _
              _ = (r : ℝ≥0∞) * q := by
                  have hreq : (r : ℝ≥0∞) = ((r - 1 : ℕ) : ℝ≥0∞) + 1 := by
                    exact_mod_cast (Nat.sub_add_cancel hr_pos).symm
                  rw [hreq, add_mul, one_mul]
          split_ifs with hge
          · rw [evalM_bind, PMF.bind_apply]
            refine le_trans ?_ hcombine
            calc ∑' r₁, evalM M (searchRow n' (m' + 1) st t) r₁ *
                    (evalM M (match r₁ with
                      | Sum.inl (x, rbits) => adaptiveLoop n' m' d s t fuel' (st.addRow x rbits)
                      | Sum.inr xs => do
                          match ← searchCol (n' + 1) m' st t with
                          | Sum.inl (y, cbits) =>
                              adaptiveLoop n' m' d s t fuel' (st.addCol y cbits)
                          | Sum.inr ys =>
                              match ← searchPair st xs ys with
                              | some (x, rbits, y, cbits, v) =>
                                  adaptiveLoop n' m' d s t fuel' (st.addBoth x rbits y cbits v)
                              | none => pure true) true)
                ≤ ∑' r₁, (evalM M (searchRow n' (m' + 1) st t) r₁ * (((r - 1 : ℕ) : ℝ≥0∞) * q) +
                    evalM M (searchRow n' (m' + 1) st t) r₁ *
                      match r₁ with
                      | Sum.inl _ => 0
                      | Sum.inr xs =>
                          ∑' r₂, evalM M (searchCol (n' + 1) m' st t) r₂ *
                            match r₂ with
                            | Sum.inl _ => 0
                            | Sum.inr ys => if searchPairDet M st xs ys = none then 1 else 0) := by
                  refine tsum_le_tsum fun r₁ ↦ ?_
                  by_cases hr₁ : evalM M (searchRow n' (m' + 1) st t) r₁ = 0
                  · simp [hr₁]
                  · have hs₁ := evalM_searchRow_support ((PMF.mem_support_iff _ r₁).mpr hr₁)
                    cases r₁ with
                    | inl found =>
                        simp only [mul_zero, add_zero]
                        exact mul_le_mul_right (hstep_row found.1 found.2 hs₁.1 hs₁.2) _
                    | inr xs =>
                        rw [← mul_add]
                        refine mul_le_mul_right ?_ _
                        rw [evalM_bind, PMF.bind_apply]
                        calc _ ≤ ∑' r₂, (evalM M (searchCol (n' + 1) m' st t) r₂ *
                                  (((r - 1 : ℕ) : ℝ≥0∞) * q) +
                                evalM M (searchCol (n' + 1) m' st t) r₂ *
                                  match r₂ with
                                  | Sum.inl _ => 0
                                  | Sum.inr ys =>
                                      if searchPairDet M st xs ys = none then 1 else 0) := by
                              refine tsum_le_tsum fun r₂ ↦ ?_
                              by_cases hr₂ : evalM M (searchCol (n' + 1) m' st t) r₂ = 0
                              · simp [hr₂]
                              · have hs₂ := evalM_searchCol_support
                                  ((PMF.mem_support_iff _ r₂).mpr hr₂)
                                cases r₂ with
                                | inl found =>
                                    simp only [mul_zero, add_zero]
                                    exact mul_le_mul_right (hstep_col found.1 found.2 hs₂.1 hs₂.2) _
                                | inr ys =>
                                    rw [← mul_add]
                                    exact mul_le_mul_right (hstep_pair xs ys hs₁.2 hs₂.2) _
                          _ = ((r - 1 : ℕ) : ℝ≥0∞) * q +
                                ∑' r₂, evalM M (searchCol (n' + 1) m' st t) r₂ *
                                  match r₂ with
                                  | Sum.inl _ => 0
                                  | Sum.inr ys =>
                                      if searchPairDet M st xs ys = none then 1 else 0 := by
                              rw [tsum_add, ENNReal.tsum_mul_right,
                                (evalM M (searchCol (n' + 1) m' st t)).tsum_coe, one_mul]
              _ = _ := by
                  rw [tsum_add, ENNReal.tsum_mul_right,
                    (evalM M (searchRow n' (m' + 1) st t)).tsum_coe, one_mul]
          · rw [evalM_bind, PMF.bind_apply]
            refine le_trans ?_ hcombine
            have hswap : (∑' r₂, evalM M (searchCol (n' + 1) m' st t) r₂ *
                match r₂ with
                | Sum.inl _ => (0 : ℝ≥0∞)
                | Sum.inr ys =>
                    ∑' r₁, evalM M (searchRow n' (m' + 1) st t) r₁ *
                      match r₁ with
                      | Sum.inl _ => (0 : ℝ≥0∞)
                      | Sum.inr xs => if searchPairDet M st xs ys = none then 1 else 0) =
                ∑' r₁, evalM M (searchRow n' (m' + 1) st t) r₁ *
                  match r₁ with
                  | Sum.inl _ => (0 : ℝ≥0∞)
                  | Sum.inr xs =>
                      ∑' r₂, evalM M (searchCol (n' + 1) m' st t) r₂ *
                        match r₂ with
                        | Sum.inl _ => (0 : ℝ≥0∞)
                        | Sum.inr ys => if searchPairDet M st xs ys = none then 1 else 0 := by
              have hl : ∀ r₂, evalM M (searchCol (n' + 1) m' st t) r₂ *
                  (match r₂ with
                  | Sum.inl _ => (0 : ℝ≥0∞)
                  | Sum.inr ys =>
                      ∑' r₁, evalM M (searchRow n' (m' + 1) st t) r₁ *
                        match r₁ with
                        | Sum.inl _ => (0 : ℝ≥0∞)
                        | Sum.inr xs => if searchPairDet M st xs ys = none then 1 else 0) =
                  ∑' r₁, evalM M (searchRow n' (m' + 1) st t) r₁ *
                    (evalM M (searchCol (n' + 1) m' st t) r₂ *
                      match r₁, r₂ with
                      | Sum.inr xs, Sum.inr ys => if searchPairDet M st xs ys = none then 1 else 0
                      | _, _ => 0) := fun r₂ ↦ by
                cases r₂ with
                | inl _ => simp
                | inr ys =>
                    rw [← ENNReal.tsum_mul_left]
                    refine tsum_congr fun r₁ ↦ ?_
                    cases r₁ with
                    | inl _ => simp
                    | inr xs => ring
              have hr : ∀ r₁, evalM M (searchRow n' (m' + 1) st t) r₁ *
                  (match r₁ with
                  | Sum.inl _ => (0 : ℝ≥0∞)
                  | Sum.inr xs =>
                      ∑' r₂, evalM M (searchCol (n' + 1) m' st t) r₂ *
                        match r₂ with
                        | Sum.inl _ => (0 : ℝ≥0∞)
                        | Sum.inr ys => if searchPairDet M st xs ys = none then 1 else 0) =
                  ∑' r₂, evalM M (searchRow n' (m' + 1) st t) r₁ *
                    (evalM M (searchCol (n' + 1) m' st t) r₂ *
                      match r₁, r₂ with
                      | Sum.inr xs, Sum.inr ys => if searchPairDet M st xs ys = none then 1 else 0
                      | _, _ => 0) := fun r₁ ↦ by
                cases r₁ with
                | inl _ => simp
                | inr xs =>
                    rw [← ENNReal.tsum_mul_left]
                    refine tsum_congr fun r₂ ↦ ?_
                    cases r₂ with
                    | inl _ => simp
                    | inr ys => rfl
              simp_rw [hl, hr]
              exact tsum_comm
            calc ∑' r₂, evalM M (searchCol (n' + 1) m' st t) r₂ *
                    (evalM M (match r₂ with
                      | Sum.inl (y, cbits) => adaptiveLoop n' m' d s t fuel' (st.addCol y cbits)
                      | Sum.inr ys => do
                          match ← searchRow n' (m' + 1) st t with
                          | Sum.inl (x, rbits) =>
                              adaptiveLoop n' m' d s t fuel' (st.addRow x rbits)
                          | Sum.inr xs =>
                              match ← searchPair st xs ys with
                              | some (x, rbits, y, cbits, v) =>
                                  adaptiveLoop n' m' d s t fuel' (st.addBoth x rbits y cbits v)
                              | none => pure true) true)
                ≤ ∑' r₂, (evalM M (searchCol (n' + 1) m' st t) r₂ * (((r - 1 : ℕ) : ℝ≥0∞) * q) +
                    evalM M (searchCol (n' + 1) m' st t) r₂ *
                      match r₂ with
                      | Sum.inl _ => 0
                      | Sum.inr ys =>
                          ∑' r₁, evalM M (searchRow n' (m' + 1) st t) r₁ *
                            match r₁ with
                            | Sum.inl _ => 0
                            | Sum.inr xs => if searchPairDet M st xs ys = none then 1 else 0) := by
                  refine tsum_le_tsum fun r₂ ↦ ?_
                  by_cases hr₂ : evalM M (searchCol (n' + 1) m' st t) r₂ = 0
                  · simp [hr₂]
                  · have hs₂ := evalM_searchCol_support ((PMF.mem_support_iff _ r₂).mpr hr₂)
                    cases r₂ with
                    | inl found =>
                        simp only [mul_zero, add_zero]
                        exact mul_le_mul_right (hstep_col found.1 found.2 hs₂.1 hs₂.2) _
                    | inr ys =>
                        rw [← mul_add]
                        refine mul_le_mul_right ?_ _
                        rw [evalM_bind, PMF.bind_apply]
                        calc _ ≤ ∑' r₁, (evalM M (searchRow n' (m' + 1) st t) r₁ *
                                  (((r - 1 : ℕ) : ℝ≥0∞) * q) +
                                evalM M (searchRow n' (m' + 1) st t) r₁ *
                                  match r₁ with
                                  | Sum.inl _ => 0
                                  | Sum.inr xs =>
                                      if searchPairDet M st xs ys = none then 1 else 0) := by
                              refine tsum_le_tsum fun r₁ ↦ ?_
                              by_cases hr₁ : evalM M (searchRow n' (m' + 1) st t) r₁ = 0
                              · simp [hr₁]
                              · have hs₁ := evalM_searchRow_support
                                  ((PMF.mem_support_iff _ r₁).mpr hr₁)
                                cases r₁ with
                                | inl found =>
                                    simp only [mul_zero, add_zero]
                                    exact mul_le_mul_right (hstep_row found.1 found.2 hs₁.1 hs₁.2) _
                                | inr xs =>
                                    rw [← mul_add]
                                    exact mul_le_mul_right (hstep_pair xs ys hs₁.2 hs₂.2) _
                          _ = ((r - 1 : ℕ) : ℝ≥0∞) * q +
                                ∑' r₁, evalM M (searchRow n' (m' + 1) st t) r₁ *
                                  match r₁ with
                                  | Sum.inl _ => 0
                                  | Sum.inr xs =>
                                      if searchPairDet M st xs ys = none then 1 else 0 := by
                              rw [tsum_add, ENNReal.tsum_mul_right,
                                (evalM M (searchRow n' (m' + 1) st t)).tsum_coe, one_mul]
              _ = _ := by
                  rw [tsum_add, ENNReal.tsum_mul_right,
                    (evalM M (searchCol (n' + 1) m' st t)).tsum_coe, one_mul, hswap]
        · have hsf : hasSmallRank st s d = false := Bool.eq_false_iff.mpr hsmall
          simp [hsf, evalM_pure, PMF.pure_apply]

/-- Explicit real-valued soundness bound: for any `ε`-far matrix `M`, `Adaptive-Test-Rank` with
parameter `t` accepts with probability at most `\binom{d}{\le s} * 2^d * (1 - ε / 3)^t`. -/
theorem acceptProb_adaptiveTestRankCore_le {n' m' d s t : ℕ} {ε : ℝ}
    {M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ} (hM : IsZeroOne M) (hs : 1 ≤ s)
    (hfar : IsFar M (fun H ↦ sBinaryRank H s ≤ d) ε) :
    acceptProb (adaptiveTestRankCore n' m' d s t) M ≤
      (binomLe d s * 2 ^ d : ℕ) * (1 - ε / 3) ^ t := by
  have hε1 : ε < 1 := lt_one_of_isFar_le hfar
  have h1e_nn : 0 ≤ 1 - ε / 3 := by linarith
  have henn : evalM M (adaptiveTestRankCore n' m' d s t) true ≤
      ((binomLe d s * 2 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 - ε / 3) ^ t) := by
    rw [adaptiveTestRankCore_eq, evalM_bind, PMF.bind_apply]
    calc ∑' x₀, evalM M (ProbOracleComp.sample (ProbComp.unifFin n')) x₀ *
            evalM M (do
              let y₀ ← ProbOracleComp.sample (ProbComp.unifFin m')
              let b₀ ← ProbOracleComp.query (x₀, y₀)
              adaptiveLoop n' m' d s t (binomLe d s * 2 ^ d) (SubmatrixState.init x₀ y₀ b₀)) true
        ≤ ∑' x₀, evalM M (ProbOracleComp.sample (ProbComp.unifFin n')) x₀ *
            (((binomLe d s * 2 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 - ε / 3) ^ t)) := by
          refine tsum_le_tsum fun x₀ ↦ mul_le_mul_right ?_ _
          rw [evalM_bind, PMF.bind_apply]
          calc ∑' y₀, evalM M (ProbOracleComp.sample (ProbComp.unifFin m')) y₀ *
                  evalM M (do
                    let b₀ ← ProbOracleComp.query (x₀, y₀)
                    adaptiveLoop n' m' d s t (binomLe d s * 2 ^ d)
                      (SubmatrixState.init x₀ y₀ b₀)) true
              ≤ ∑' y₀, evalM M (ProbOracleComp.sample (ProbComp.unifFin m')) y₀ *
                  (((binomLe d s * 2 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 - ε / 3) ^ t)) := by
                refine tsum_le_tsum fun y₀ ↦ mul_le_mul_right ?_ _
                rw [evalM_bind, evalM_query, PMF.pure_bind]
                simpa using evalM_adaptiveLoop_true_le hM hs hfar (binomLe d s * 2 ^ d)
                  (SubmatrixState.init x₀ y₀ (decide (M x₀ y₀ = 1))) (StateInv.init M x₀ y₀)
            _ = ((binomLe d s * 2 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 - ε / 3) ^ t) := by
                rw [ENNReal.tsum_mul_right,
                  (evalM M (ProbOracleComp.sample (ProbComp.unifFin m'))).tsum_coe, one_mul]
      _ = ((binomLe d s * 2 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 - ε / 3) ^ t) := by
          rw [ENNReal.tsum_mul_right,
            (evalM M (ProbOracleComp.sample (ProbComp.unifFin n'))).tsum_coe, one_mul]
  rw [acceptProb_eq]
  change (evalM M (adaptiveTestRankCore n' m' d s t) true).toReal ≤ _
  have hrhs_ne : ((binomLe d s * 2 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 - ε / 3) ^ t) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  calc (evalM M (adaptiveTestRankCore n' m' d s t) true).toReal
      ≤ (((binomLe d s * 2 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 - ε / 3) ^ t)).toReal :=
        ENNReal.toReal_mono hrhs_ne henn
    _ = (binomLe d s * 2 ^ d : ℕ) * (1 - ε / 3) ^ t := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]

/-- **Soundness Lemma (`main.tex:441-457`)**: for `d ≥ 1`, `s ≥ 1`, `ε > 0`, and
`t ≥ 9 * d / ε` (in particular `t = ⌈9 * d / ε⌉`), any `ε`-far `(0, 1)`-matrix is accepted by
`Adaptive-Test-Rank` with probability at most `1 / 3`. -/
theorem acceptProb_adaptiveTestRankCore_le_one_third {n' m' d s t : ℕ} {ε : ℝ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hε : 0 < ε) (ht : 9 * (d : ℝ) / ε ≤ (t : ℝ))
    {M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ} (hM : IsZeroOne M)
    (hfar : IsFar M (fun H ↦ sBinaryRank H s ≤ d) ε) :
    acceptProb (adaptiveTestRankCore n' m' d s t) M ≤ 1 / 3 := by
  have hε1 : ε < 1 := lt_one_of_isFar_le hfar
  have h1e_nn : 0 ≤ 1 - ε / 3 := by linarith
  have hB_le : ((binomLe d s * 2 ^ d : ℕ) : ℝ) ≤ (4 : ℝ) ^ d := by
    exact_mod_cast binomLe_mul_two_pow_le_four_pow d s
  have hc : 3 * (d : ℝ) ≤ (t : ℝ) * (ε / 3) := by
    have hmul := mul_le_mul_of_nonneg_right ht (show (0 : ℝ) ≤ ε / 3 by positivity)
    have heq : 9 * (d : ℝ) / ε * (ε / 3) = 3 * (d : ℝ) := by
      field_simp [hε.ne']
      ring
    linarith
  have hpow : (1 - ε / 3) ^ t ≤ Real.exp (-(3 * (d : ℝ))) :=
    Real.one_sub_pow_le_exp (by linarith) hc
  have hexp3 : (13 : ℝ) ≤ Real.exp 3 := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    exact h
  have h4_div : (4 : ℝ) * Real.exp (-3) ≤ 4 / 13 := by
    rw [Real.exp_neg]
    have hinv : (Real.exp 3)⁻¹ ≤ (13 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp3
    linarith
  calc acceptProb (adaptiveTestRankCore n' m' d s t) M
      ≤ (binomLe d s * 2 ^ d : ℕ) * (1 - ε / 3) ^ t :=
        acceptProb_adaptiveTestRankCore_le hM hs hfar
    _ ≤ (4 : ℝ) ^ d * Real.exp (-(3 * (d : ℝ))) :=
        mul_le_mul hB_le hpow (by positivity) (by positivity)
    _ = ((4 : ℝ) * Real.exp (-3)) ^ d := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2; ring
    _ ≤ (4 / 13 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) h4_div d
    _ ≤ (4 / 13 : ℝ) ^ 1 := pow_le_pow_of_le_one (by positivity) (by norm_num) hd
    _ ≤ 1 / 3 := by norm_num

/-! ### Complete adaptive tester for `sBinaryRank M s ≤ d` (Theorem `\ref{TH1}`, `≤ d` part) -/

/-- Explicit worst-case query bound for `adaptiveAtMostTester`. -/
noncomputable def adaptiveAtMostQueryBound (d s : ℕ) (ε : ℝ) : ℕ :=
  if d = 0 then Nat.ceil (2 / ε)
  else 3 * (binomLe d s * 2 ^ d) * Nat.ceil (9 * (d : ℝ) / ε) + 1

/-- Value of `adaptiveAtMostQueryBound` for `d = 0`. -/
theorem adaptiveAtMostQueryBound_zero (s : ℕ) (ε : ℝ) :
    adaptiveAtMostQueryBound 0 s ε = Nat.ceil (2 / ε) := by
  simp [adaptiveAtMostQueryBound]

/-- Value of `adaptiveAtMostQueryBound` for `d ≠ 0`. -/
theorem adaptiveAtMostQueryBound_of_ne_zero {d : ℕ} (hd : d ≠ 0) (s : ℕ) (ε : ℝ) :
    adaptiveAtMostQueryBound d s ε =
      3 * (binomLe d s * 2 ^ d) * Nat.ceil (9 * (d : ℝ) / ε) + 1 := by
  simp [adaptiveAtMostQueryBound, hd]

/-- Adaptive one-sided tester for `sBinaryRank M s ≤ d` covering all dimensions `n, m` and all
ranks `d` (`d = 0` via `zeroMatrixTester`, `d ≥ 1` via `Adaptive-Test-Rank`). -/
noncomputable def adaptiveAtMostTester (n m d s : ℕ) (ε : ℝ) : MatrixTester n m :=
  match n, m with
  | 0, _ => pure true
  | _, 0 => pure true
  | n' + 1, m' + 1 =>
      if d = 0 then zeroMatrixTester n' m' (Nat.ceil (2 / ε))
      else adaptiveTestRankCore n' m' d s (Nat.ceil (9 * (d : ℝ) / ε))

/-- **Theorem `\ref{TH1}` (`≤ d` part, `main.tex:127-129`)**: for all `n, m, d`, `s ≥ 1`, and
`ε > 0`, `adaptiveAtMostTester` is a one-sided adaptive tester for `\br_s(M) ≤ d` with worst-case
query complexity `adaptiveAtMostQueryBound d s ε = O(\binom{d}{\le s} * 2^d * d / ε)`. -/
theorem isOneSidedMatrixTester_adaptiveAtMostTester (n m d s : ℕ) (hs : 1 ≤ s) {ε : ℝ}
    (hε : 0 < ε) :
    IsOneSidedMatrixTester (adaptiveAtMostTester n m d s ε) (fun M ↦ sBinaryRank M s ≤ d) ε
      (adaptiveAtMostQueryBound d s ε) := by
  cases n with
  | zero =>
      refine
        { queryBounded := (OracleComp.IsCostBounded.pure true 0).mono (Nat.zero_le _)
          accept := fun M _ _ ↦ by
            simp [acceptProb_eq, adaptiveAtMostTester, OracleComp.evalWith_pure]
          reject := fun M _ hfar ↦ by
            exfalso
            have h0 := (isFar_iff M (fun H ↦ sBinaryRank H s ≤ d) ε).mp hfar 0 isZeroOne_zero
              (by simp)
            have hdist0 : matrixDist M 0 = 0 := by
              rw [matrixDist_eq_ncard]
              have hempty : ({p : Fin 0 × Fin m | M p.1 p.2 ≠ 0} : Set (Fin 0 × Fin m)) = ∅ := by
                ext p; exact Fin.elim0 p.1
              simp [hempty]
            simp [hdist0] at h0 }
  | succ n' =>
      cases m with
      | zero =>
          refine
            { queryBounded := (OracleComp.IsCostBounded.pure true 0).mono (Nat.zero_le _)
              accept := fun M _ _ ↦ by
                simp [acceptProb_eq, adaptiveAtMostTester, OracleComp.evalWith_pure]
              reject := fun M _ hfar ↦ by
                exfalso
                have h0 := (isFar_iff M (fun H ↦ sBinaryRank H s ≤ d) ε).mp hfar 0 isZeroOne_zero
                  (by simp)
                have hdist0 : matrixDist M 0 = 0 := by
                  rw [matrixDist_eq_ncard]
                  have hempty : ({p : Fin (n' + 1) × Fin 0 | M p.1 p.2 ≠ 0} :
                      Set (Fin (n' + 1) × Fin 0)) = ∅ := by
                    ext p; exact Fin.elim0 p.2
                  simp [hempty]
                simp [hdist0] at h0 }
      | succ m' =>
          by_cases hd0 : d = 0
          · subst hd0
            simpa [adaptiveAtMostTester, adaptiveAtMostQueryBound] using
              isOneSidedMatrixTester_zeroMatrixTester n' m' s hs hε
          · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
            simp only [adaptiveAtMostTester, adaptiveAtMostQueryBound, hd0, ite_false]
            exact
              { queryBounded := isQueryBounded_adaptiveTestRankCore n' m' d s _
                accept := fun M hM hrank ↦
                  acceptProb_adaptiveTestRankCore_eq_one hM hs hrank
                reject := fun M hM hfar ↦
                  acceptProb_adaptiveTestRankCore_le_one_third hd hs hε (Nat.le_ceil _) hM hfar }

end Papers.arxiv_2301_04406
