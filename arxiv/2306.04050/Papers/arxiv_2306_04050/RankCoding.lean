module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandra Shekhara Kaushik Valmeekam, Krishna
   Narayanan, Dileep Kalathil, Jean-Francois Chamberland, Srinivas Shakkottai, "LLMZip: Lossless
   Text Compression using Large Language Models", arXiv:2306.04050 (v1),
   https://arxiv.org/abs/2306.04050. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.SourceCoding.ArithmeticCoding
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2306_04050.Tokenizer

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Rank-Ordered LLM Token Encoding and Lossless Reconstruction

Formalization of the rank-ordering mechanism and sequential lossless encoding/decoding pipeline
from Sections 2 and 3 of Valmeekam, Narayanan, Kalathil, Chamberland, and Shakkottai,
*"LLMZip: Lossless Text Compression using Large Language Models"* (`arXiv:2306.04050v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2306.04050».rankPermFin`, `Papers.«arxiv-2306.04050».rankPerm`, and
  `Papers.«arxiv-2306.04050».sortedPMF`: descending probability rank permutation
  $\gamma_i : \mathcal{X} \simeq \mathrm{Fin}\,|\mathcal{X}|$, sorted PMF $\tilde{q}_i$,
  identity $\tilde{q}_i(\gamma_i(j)) = q_i(j)$, antitonicity, rank-0 maximality, rank-tail
  bounds $(r + 1)\tilde{q}_i(r) \le 1$, and Shannon entropy invariance under rank relabeling.
- `Papers.«arxiv-2306.04050».encodeRanksAux`, `Papers.«arxiv-2306.04050».encodeRanks`,
  `Papers.«arxiv-2306.04050».decodeRanksAux`, `Papers.«arxiv-2306.04050».decodeRanks`, and
  `Papers.«arxiv-2306.04050».ranksEquiv`: sequential rank encoder/decoder driven by a shared
  causal language model `lm : InformationTheory.CausalSource X`, round-trip invertibility,
  and end-to-end lossless reconstruction with compressors and prefix-free tokenizers.
- `Papers.«arxiv-2306.04050».workedThreeTokenExample`: concrete worked example on `Fin 3` with
  probabilities $(1/2, 1/3, 1/6)$.
-/

open PaperLib
open scoped BigOperators ENNReal

public section

namespace Papers.arxiv_2306_04050

section RankOrdering

private lemma pmf_map_equiv_apply {α β : Type*} (e : α ≃ β) (q : PMF α) (b : β) :
    q.map e b = q (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    rw [ite_eq_right_iff]
    intro h
    exact False.elim (ha (e.injective (by simp [h])))

/-- Descending-probability rank permutation $\gamma_i : \mathrm{Fin}\, D \simeq \mathrm{Fin}\, D$
sending each token index `j` to its 0-indexed rank (with `0` at highest probability and ties broken
by increasing index). -/
noncomputable def rankPermFin {D : ℕ} (q : PMF (Fin D)) : Equiv.Perm (Fin D) :=
  (Tuple.sortDesc (fun j : Fin D ↦ (q j).toReal)).symm

/-- Definitional unfolding of `rankPermFin`. -/
lemma rankPermFin_def {D : ℕ} (q : PMF (Fin D)) :
    rankPermFin q = (Tuple.sortDesc (fun j : Fin D ↦ (q j).toReal)).symm := by rw [rankPermFin]

/-- Pointwise evaluation of `rankPermFin`. -/
@[simp] lemma rankPermFin_apply {D : ℕ} (q : PMF (Fin D)) (j : Fin D) :
    rankPermFin q j = (Tuple.sortDesc (fun k : Fin D ↦ (q k).toReal)).symm j := by rw [rankPermFin]

/-- Pointwise evaluation of `(rankPermFin q).symm`. -/
@[simp] lemma rankPermFin_symm_apply {D : ℕ} (q : PMF (Fin D)) (r : Fin D) :
    (rankPermFin q).symm r = Tuple.sortDesc (fun k : Fin D ↦ (q k).toReal) r := by
  rw [rankPermFin, Equiv.symm_symm]

/-- Descending-probability rank equivalence $\gamma_i : X \simeq \mathrm{Fin}\,|X|$ on an
arbitrary finite token alphabet `X`. -/
noncomputable def rankPerm {X : Type*} [Fintype X] (q : PMF X) : X ≃ Fin (Fintype.card X) :=
  (Fintype.equivFin X).trans (rankPermFin (q.map (Fintype.equivFin X)))

/-- Definitional unfolding of `rankPerm`. -/
lemma rankPerm_def {X : Type*} [Fintype X] (q : PMF X) :
    rankPerm q = (Fintype.equivFin X).trans (rankPermFin (q.map (Fintype.equivFin X))) := by
  rw [rankPerm]

/-- Pointwise evaluation of `rankPerm`. -/
@[simp] lemma rankPerm_apply {X : Type*} [Fintype X] (q : PMF X) (x : X) :
    rankPerm q x = rankPermFin (q.map (Fintype.equivFin X)) (Fintype.equivFin X x) := by
  rw [rankPerm, Equiv.trans_apply]

/-- Pointwise evaluation of `(rankPerm q).symm`. -/
@[simp] lemma rankPerm_symm_apply {X : Type*} [Fintype X] (q : PMF X)
    (r : Fin (Fintype.card X)) :
    (rankPerm q).symm r =
      (Fintype.equivFin X).symm ((rankPermFin (q.map (Fintype.equivFin X))).symm r) := by
  rw [rankPerm, Equiv.symm_trans_apply]

/-- Sorted probability mass vector $\tilde{q}(r) = q(\gamma^{-1}(r))$ ordered from most likely
($r = 0$) to least likely ($r = |X| - 1$). -/
noncomputable def sortedPMF {X : Type*} [Fintype X] (q : PMF X)
    (r : Fin (Fintype.card X)) : ℝ :=
  (q ((rankPerm q).symm r)).toReal

/-- Definitional unfolding of `sortedPMF`. -/
lemma sortedPMF_def {X : Type*} [Fintype X] (q : PMF X) (r : Fin (Fintype.card X)) :
    sortedPMF q r = (q ((rankPerm q).symm r)).toReal := by rw [sortedPMF]

/-- Pointwise evaluation of `sortedPMF`. -/
@[simp] lemma sortedPMF_apply {X : Type*} [Fintype X] (q : PMF X) (r : Fin (Fintype.card X)) :
    sortedPMF q r = (q ((rankPerm q).symm r)).toReal := by rw [sortedPMF]

/-- Every entry of `sortedPMF q` is nonnegative. -/
theorem sortedPMF_nonneg {X : Type*} [Fintype X] (q : PMF X) (r : Fin (Fintype.card X)) :
    0 ≤ sortedPMF q r := ENNReal.toReal_nonneg

/-- Every entry of `sortedPMF q` is at most `1`. -/
theorem sortedPMF_le_one {X : Type*} [Fintype X] (q : PMF X) (r : Fin (Fintype.card X)) :
    sortedPMF q r ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one _)

/-- The entries of `sortedPMF q` sum to `1`. -/
theorem sum_sortedPMF {X : Type*} [Fintype X] (q : PMF X) :
    ∑ r : Fin (Fintype.card X), sortedPMF q r = 1 := by
  simp only [sortedPMF_apply]
  exact ((rankPerm q).symm.sum_comp fun x : X ↦ (q x).toReal).trans q.sum_toReal_eq_one

/-- Fundamental rank-permutation identity $\tilde{q}(\gamma(j)) = q(j)$. -/
theorem sortedPMF_apply_rankPerm {X : Type*} [Fintype X] (q : PMF X) (j : X) :
    sortedPMF q (rankPerm q j) = (q j).toReal := by
  rw [sortedPMF_def, Equiv.symm_apply_apply]

/-- `sortedPMF q` is antitone (non-increasing) in the rank index `r`. -/
theorem antitone_sortedPMF {X : Type*} [Fintype X] (q : PMF X) : Antitone (sortedPMF q) := by
  let e := Fintype.equivFin X
  let f : Fin (Fintype.card X) → ℝ := fun j ↦ ((q.map e) j).toReal
  have hconv : sortedPMF q = f ∘ Tuple.sortDesc f := by
    ext r
    simp only [sortedPMF_def, rankPerm_symm_apply, rankPermFin_symm_apply, Function.comp_apply, f,
      e, pmf_map_equiv_apply]
  rw [hconv]
  exact Tuple.antitone_sortDesc f

/-- Any token `x` assigned rank `0` achieves the maximum probability under `q`. -/
theorem le_of_rankPerm_eq_zero {X : Type*} [Fintype X] [Nonempty X] (q : PMF X) {x : X}
    (hx : rankPerm q x = 0) (y : X) : (q y).toReal ≤ (q x).toReal := by
  have hx0 : (rankPerm q).symm 0 = x := by rw [← hx, Equiv.symm_apply_apply]
  calc
    (q y).toReal = sortedPMF q (rankPerm q y) := (sortedPMF_apply_rankPerm q y).symm
    _ ≤ sortedPMF q 0 := antitone_sortedPMF q (Fin.zero_le (rankPerm q y))
    _ = (q x).toReal := by rw [sortedPMF_def, hx0]

/-- Exact characterization of rank `0`: `x` has rank `0` iff it maximizes `q` and precedes all
tied maximizers under `Fintype.equivFin X`. -/
theorem rankPerm_eq_zero_iff {X : Type*} [Fintype X] [Nonempty X] (q : PMF X) (x : X) :
    rankPerm q x = 0 ↔
      ∀ y : X, (q y).toReal ≤ (q x).toReal ∧
        ((q y).toReal = (q x).toReal → Fintype.equivFin X x ≤ Fintype.equivFin X y) := by
  let e := Fintype.equivFin X
  let f : Fin (Fintype.card X) → ℝ := fun j ↦ ((q.map e) j).toReal
  have hrank : rankPerm q x = (Tuple.sortDesc f).symm (e x) := by
    rw [rankPerm_apply, rankPermFin_apply]
  rw [hrank, Equiv.symm_apply_eq]
  constructor
  · intro hx y
    refine ⟨le_of_rankPerm_eq_zero q (by rw [hrank, Equiv.symm_apply_eq]; exact hx) y, fun hyx ↦ ?_⟩
    have hfy : f (e y) = f (e x) := by
      dsimp [f]; rw [pmf_map_equiv_apply, pmf_map_equiv_apply]; simp [e, hyx]
    have hstab := (Tuple.isStable_iff_imp f (Tuple.sortDesc f)).mp (Tuple.isStable_sortDesc f)
      hfy.symm
    have h0 : (Tuple.sortDesc f)⁻¹ (e x) = 0 := by rw [hx]; exact Equiv.symm_apply_apply _ _
    rw [h0] at hstab
    exact hstab (Fin.zero_le _)
  · intro hmax
    let j₀ := Tuple.sortDesc f 0
    have hle1 : (q x).toReal ≤ (q (e.symm j₀)).toReal := by
      have h0_eq : sortedPMF q 0 = (q (e.symm j₀)).toReal := by
        rw [sortedPMF_apply, rankPerm_symm_apply, rankPermFin_symm_apply]
      have hx_eq : sortedPMF q ((Tuple.sortDesc f).symm (e x)) = (q x).toReal := by
        rw [← hrank, sortedPMF_apply_rankPerm]
      linarith [antitone_sortedPMF q (Fin.zero_le ((Tuple.sortDesc f).symm (e x)))]
    obtain ⟨hle2, htie⟩ := hmax (e.symm j₀)
    have heq_prob : (q (e.symm j₀)).toReal = (q x).toReal := le_antisymm hle2 hle1
    have h_ex_le : e x ≤ j₀ := by simpa [e] using htie heq_prob
    have hfj : f j₀ = f (e x) := by
      dsimp [f]; rw [pmf_map_equiv_apply, pmf_map_equiv_apply]; simp [e, heq_prob]
    have hstab := (Tuple.isStable_iff_imp f (Tuple.sortDesc f)).mp (Tuple.isStable_sortDesc f) hfj
    have h0j : (Tuple.sortDesc f)⁻¹ j₀ = 0 := Equiv.symm_apply_apply _ _
    rw [h0j] at hstab
    change e x = j₀
    exact le_antisymm h_ex_le (hstab (Fin.zero_le _))

/-- If `x` strictly maximizes `q` over all other tokens, then `rankPerm q x = 0`. -/
theorem rankPerm_eq_zero_of_strict_max {X : Type*} [Fintype X] [Nonempty X] (q : PMF X) {x : X}
    (hx : ∀ y : X, y ≠ x → (q y).toReal < (q x).toReal) : rankPerm q x = 0 := by
  rw [rankPerm_eq_zero_iff]
  intro y
  by_cases hyx : y = x
  · subst hyx; exact ⟨le_rfl, fun _ ↦ le_rfl⟩
  · exact ⟨(hx y hyx).le, fun heq ↦ False.elim ((hx y hyx).ne heq)⟩

/-- `x` attains the top sorted probability `sortedPMF q 0` iff `x` maximizes `q`. -/
theorem sortedPMF_apply_rankPerm_eq_zero_iff_max {X : Type*} [Fintype X] [Nonempty X] (q : PMF X)
    (x : X) :
    sortedPMF q (rankPerm q x) = sortedPMF q 0 ↔ ∀ y : X, (q y).toReal ≤ (q x).toReal := by
  rw [sortedPMF_apply_rankPerm]
  refine ⟨fun hx y ↦ ?_, fun hmax ↦ le_antisymm ?_ ?_⟩
  · calc
      (q y).toReal = sortedPMF q (rankPerm q y) := (sortedPMF_apply_rankPerm q y).symm
      _ ≤ sortedPMF q 0 := antitone_sortedPMF q (Fin.zero_le _)
      _ = (q x).toReal := hx.symm
  · rw [← sortedPMF_apply_rankPerm q x]; exact antitone_sortedPMF q (Fin.zero_le _)
  · rw [sortedPMF_def]; exact hmax ((rankPerm q).symm 0)

/-- Rank-tail probability bound `(r + 1) * sortedPMF q r ≤ 1`: the `r`-th ranked token cannot
have probability exceeding `1 / (r + 1)`. -/
theorem mul_sortedPMF_le_one {X : Type*} [Fintype X] (q : PMF X) (r : Fin (Fintype.card X)) :
    (r.1 + 1 : ℝ) * sortedPMF q r ≤ 1 := by
  have hconst : (r.1 + 1 : ℝ) * sortedPMF q r = ∑ _k ∈ Finset.Iic r, sortedPMF q r := by
    rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc
    (r.1 + 1 : ℝ) * sortedPMF q r = ∑ _k ∈ Finset.Iic r, sortedPMF q r := hconst
    _ ≤ ∑ k ∈ Finset.Iic r, sortedPMF q k :=
      Finset.sum_le_sum fun k hk ↦ antitone_sortedPMF q (Finset.mem_Iic.mp hk)
    _ ≤ ∑ k : Fin (Fintype.card X), sortedPMF q k :=
      Finset.sum_le_univ_sum_of_nonneg fun k ↦ sortedPMF_nonneg q k
    _ = 1 := sum_sortedPMF q

/-- Reciprocal upper bound `sortedPMF q r ≤ 1 / (r + 1)` on the `r`-th largest probability. -/
theorem sortedPMF_le_inv_succ {X : Type*} [Fintype X] (q : PMF X) (r : Fin (Fintype.card X)) :
    sortedPMF q r ≤ 1 / (r.1 + 1 : ℝ) := by
  have hpos : (0 : ℝ) < r.1 + 1 := by positivity
  rw [le_div_iff₀ hpos, mul_comm]
  exact mul_sortedPMF_le_one q r

/-- Bijective rank relabeling preserves base-`B` Shannon entropy:
`H_B(q.map (rankPerm q)) = H_B(q)`. -/
theorem pmfEntropyBase_map_rankPerm {X : Type*} [Fintype X] (B : ℕ) (q : PMF X) :
    InformationTheory.pmfEntropyBase B (q.map (rankPerm q)) =
      InformationTheory.pmfEntropyBase B q := by
  rw [InformationTheory.pmfEntropyBase_def, InformationTheory.pmfEntropyBase_def]
  congr 1
  simp_rw [pmf_map_equiv_apply (rankPerm q) q]
  exact (rankPerm q).symm.sum_comp fun x : X ↦ Real.negMulLog (q x).toReal

end RankOrdering

section SequentialRankCoding

/-- Auxiliary context-accumulating sequential rank encoder mapping a token list `xs` under prior
context `ctx` to the list of conditional ranks $r_i = \gamma_i(x_i)$. -/
noncomputable def encodeRanksAux {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X) :
    List X → List X → List (Fin (Fintype.card X))
  | _, [] => []
  | ctx, x :: xs => rankPerm (lm ctx) x :: encodeRanksAux lm (ctx ++ [x]) xs

/-- Encoding an empty token list from any context yields `[]`. -/
@[simp] lemma encodeRanksAux_nil {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X)
    (ctx : List X) : encodeRanksAux lm ctx [] = [] := by rw [encodeRanksAux]

/-- Step recurrence for `encodeRanksAux` on `x :: xs`. -/
@[simp] lemma encodeRanksAux_cons {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X)
    (ctx : List X) (x : X) (xs : List X) :
    encodeRanksAux lm ctx (x :: xs) =
      rankPerm (lm ctx) x :: encodeRanksAux lm (ctx ++ [x]) xs := by rw [encodeRanksAux]

/-- `encodeRanksAux` preserves list length. -/
@[simp] lemma encodeRanksAux_length {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X)
    (ctx xs : List X) : (encodeRanksAux lm ctx xs).length = xs.length := by
  induction xs generalizing ctx with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Sequential rank encoder starting from the empty context `[]`. -/
noncomputable def encodeRanks {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X)
    (xs : List X) : List (Fin (Fintype.card X)) := encodeRanksAux lm [] xs

/-- Definitional unfolding of `encodeRanks`. -/
lemma encodeRanks_def {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X)
    (xs : List X) : encodeRanks lm xs = encodeRanksAux lm [] xs := by rw [encodeRanks]

/-- Encoding the empty token sequence yields the empty rank sequence. -/
@[simp] lemma encodeRanks_nil {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X) :
    encodeRanks lm [] = [] := by rw [encodeRanks_def, encodeRanksAux_nil]

/-- `encodeRanks` preserves sequence length. -/
@[simp] lemma encodeRanks_length {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X)
    (xs : List X) : (encodeRanks lm xs).length = xs.length := encodeRanksAux_length lm [] xs

private lemma encodeRanksAux_append_singleton {X : Type*} [Fintype X]
    (lm : InformationTheory.CausalSource X) (ctx xs : List X) (x : X) :
    encodeRanksAux lm ctx (xs ++ [x]) =
      encodeRanksAux lm ctx xs ++ [rankPerm (lm (ctx ++ xs)) x] := by
  induction xs generalizing ctx with
  | nil => simp
  | cons y ys ih => simp [ih (ctx ++ [y])]

/-- Appending a token `x` to `xs` appends `rankPerm (lm xs) x` to `encodeRanks lm xs`. -/
@[simp] theorem encodeRanks_append_singleton {X : Type*} [Fintype X]
    (lm : InformationTheory.CausalSource X) (xs : List X) (x : X) :
    encodeRanks lm (xs ++ [x]) = encodeRanks lm xs ++ [rankPerm (lm xs) x] := by
  simpa [encodeRanks_def] using encodeRanksAux_append_singleton lm [] xs x

/-- Auxiliary context-accumulating sequential rank decoder inverting `encodeRanksAux` by
selecting `(rankPerm (lm ctx)).symm r` at each step and updating `ctx`. -/
noncomputable def decodeRanksAux {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X) :
    List X → List (Fin (Fintype.card X)) → List X
  | _, [] => []
  | ctx, r :: rs =>
    let x := (rankPerm (lm ctx)).symm r
    x :: decodeRanksAux lm (ctx ++ [x]) rs

/-- Decoding an empty rank list from any context yields `[]`. -/
@[simp] lemma decodeRanksAux_nil {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X)
    (ctx : List X) : decodeRanksAux lm ctx [] = [] := by rw [decodeRanksAux]

/-- Step recurrence for `decodeRanksAux` on `r :: rs`. -/
@[simp] lemma decodeRanksAux_cons {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X)
    (ctx : List X) (r : Fin (Fintype.card X)) (rs : List (Fin (Fintype.card X))) :
    decodeRanksAux lm ctx (r :: rs) =
      (rankPerm (lm ctx)).symm r :: decodeRanksAux lm (ctx ++ [(rankPerm (lm ctx)).symm r]) rs := by
  rw [decodeRanksAux]

/-- `decodeRanksAux` preserves list length. -/
@[simp] lemma decodeRanksAux_length {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X)
    (ctx : List X) (rs : List (Fin (Fintype.card X))) :
    (decodeRanksAux lm ctx rs).length = rs.length := by
  induction rs generalizing ctx with
  | nil => simp
  | cons r rs ih => simp [ih]

/-- Sequential rank decoder starting from the empty context `[]`. -/
noncomputable def decodeRanks {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X)
    (rs : List (Fin (Fintype.card X))) : List X := decodeRanksAux lm [] rs

/-- Definitional unfolding of `decodeRanks`. -/
lemma decodeRanks_def {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X)
    (rs : List (Fin (Fintype.card X))) : decodeRanks lm rs = decodeRanksAux lm [] rs := by
  rw [decodeRanks]

/-- Decoding the empty rank list yields the empty token sequence. -/
@[simp] lemma decodeRanks_nil {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X) :
    decodeRanks lm [] = [] := by rw [decodeRanks_def, decodeRanksAux_nil]

/-- `decodeRanks` preserves sequence length. -/
@[simp] lemma decodeRanks_length {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X)
    (rs : List (Fin (Fintype.card X))) : (decodeRanks lm rs).length = rs.length :=
  decodeRanksAux_length lm [] rs

/-- Left-invertibility of `decodeRanksAux` on `encodeRanksAux` from any shared context `ctx`. -/
theorem decodeRanksAux_encodeRanksAux {X : Type*} [Fintype X]
    (lm : InformationTheory.CausalSource X) (ctx xs : List X) :
    decodeRanksAux lm ctx (encodeRanksAux lm ctx xs) = xs := by
  induction xs generalizing ctx with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Exact lossless reconstruction of token sequences: `decodeRanks lm (encodeRanks lm xs) = xs`. -/
@[simp] theorem decodeRanks_encodeRanks {X : Type*} [Fintype X]
    (lm : InformationTheory.CausalSource X) (xs : List X) :
    decodeRanks lm (encodeRanks lm xs) = xs := decodeRanksAux_encodeRanksAux lm [] xs

/-- Right-invertibility of `encodeRanksAux` on `decodeRanksAux` from any shared context `ctx`. -/
theorem encodeRanksAux_decodeRanksAux {X : Type*} [Fintype X]
    (lm : InformationTheory.CausalSource X) (ctx : List X) (rs : List (Fin (Fintype.card X))) :
    encodeRanksAux lm ctx (decodeRanksAux lm ctx rs) = rs := by
  induction rs generalizing ctx with
  | nil => simp
  | cons r rs ih => simp [ih]

/-- Exact round-trip on rank sequences: `encodeRanks lm (decodeRanks lm rs) = rs`. -/
@[simp] theorem encodeRanks_decodeRanks {X : Type*} [Fintype X]
    (lm : InformationTheory.CausalSource X) (rs : List (Fin (Fintype.card X))) :
    encodeRanks lm (decodeRanks lm rs) = rs := encodeRanksAux_decodeRanksAux lm [] rs

/-- Bijection between finite token sequences `List X` and rank sequences
`List (Fin (Fintype.card X))` induced by a causal language model `lm`. -/
noncomputable def ranksEquiv {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X) :
    List X ≃ List (Fin (Fintype.card X)) where
  toFun := encodeRanks lm
  invFun := decodeRanks lm
  left_inv := decodeRanks_encodeRanks lm
  right_inv := encodeRanks_decodeRanks lm

/-- Forward evaluation of `ranksEquiv`. -/
@[simp] lemma ranksEquiv_apply {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X)
    (xs : List X) : ranksEquiv lm xs = encodeRanks lm xs := by rw [ranksEquiv, Equiv.coe_fn_mk]

/-- Inverse evaluation of `ranksEquiv`. -/
@[simp] lemma ranksEquiv_symm_apply {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X)
    (rs : List (Fin (Fintype.card X))) : (ranksEquiv lm).symm rs = decodeRanks lm rs := by
  rw [ranksEquiv, Equiv.coe_fn_symm_mk]

/-- Global injectivity of the sequential rank encoder `encodeRanks lm`. -/
theorem encodeRanks_injective {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X) :
    Function.Injective (encodeRanks lm) := (ranksEquiv lm).injective

/-- Global injectivity of the sequential rank decoder `decodeRanks lm`. -/
theorem decodeRanks_injective {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X) :
    Function.Injective (decodeRanks lm) := (ranksEquiv lm).symm.injective

/-- End-to-end injectivity of LLMZip rank compression `zip ∘ encodeRanks lm` whenever `zip` is
any lossless (injective) bit compressor on rank sequences. -/
theorem zip_encodeRanks_injective {X : Type*} [Fintype X] (lm : InformationTheory.CausalSource X)
    {zip : List (Fin (Fintype.card X)) → List Bool} (hzip : Function.Injective zip) :
    Function.Injective (zip ∘ encodeRanks lm) := hzip.comp (encodeRanks_injective lm)

/-- Explicit end-to-end decompression identity: unzipping `zip (encodeRanks lm xs)` and running
`decodeRanks lm` recovers `xs`. -/
theorem decodeRanks_unzip_zip_encodeRanks {X : Type*} [Fintype X]
    (lm : InformationTheory.CausalSource X) {zip : List (Fin (Fintype.card X)) → List Bool}
    {unzip : List Bool → List (Fin (Fintype.card X))}
    (hunzip : ∀ rs : List (Fin (Fintype.card X)), unzip (zip rs) = rs) (xs : List X) :
    decodeRanks lm (unzip (zip (encodeRanks lm xs))) = xs := by
  rw [hunzip, decodeRanks_encodeRanks]

private lemma no_dict_prefix_nil {S X : Type*} (D : X → List S)
    (hlen_pos : ∀ x : X, 1 ≤ (D x).length) (x : X) : ¬ D x <+: ([] : List S) := fun hx ↦ by
  have hlen := hx.length_le
  simp only [List.length_nil] at hlen
  have hxpos := hlen_pos x
  omega

/-- End-to-end injectivity from concatenated dictionary words `(ts.map D).flatten` through
`SequentialTokenizer.ofPrefixFreeDict`, `encodeRanks lm`, and any injective compressor `zip`. -/
theorem ofPrefixFreeDict_zip_encodeRanks_injective {S X : Type*} [Fintype X]
    {D : X → List S} {hpf : InformationTheory.IsPrefixFreeCode D}
    {hlen_pos : ∀ x : X, 1 ≤ (D x).length} {maxLen : ℕ} {hmax_pos : 1 ≤ maxLen}
    {hcover : ∀ w : List S, w.length = maxLen → ∃ x : X, D x <+: w}
    (lm : InformationTheory.CausalSource X)
    {zip : List (Fin (Fintype.card X)) → List Bool} (hzip : Function.Injective zip) :
    Function.Injective fun ts : List X ↦
      zip (encodeRanks lm
        ((SequentialTokenizer.ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover).emit
          (ts.map D).flatten)) := by
  intro ts₁ ts₂ h
  dsimp only at h
  have he₁ :
      (SequentialTokenizer.ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover).emit
        (ts₁.map D).flatten = ts₁ :=
    SequentialTokenizer.ofPrefixFreeDict_emit_eq (rem := []) (by simp)
      (no_dict_prefix_nil D hlen_pos)
  have he₂ :
      (SequentialTokenizer.ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover).emit
        (ts₂.map D).flatten = ts₂ :=
    SequentialTokenizer.ofPrefixFreeDict_emit_eq (rem := []) (by simp)
      (no_dict_prefix_nil D hlen_pos)
  rw [he₁, he₂] at h
  exact encodeRanks_injective lm (hzip h)

/-- Explicit end-to-end character-stream reconstruction on concatenated dictionary codewords
`(ts.map D).flatten`. -/
theorem ofPrefixFreeDict_flatten_decodeRanks_encodeRanks {S X : Type*} [Fintype X]
    {D : X → List S} {hpf : InformationTheory.IsPrefixFreeCode D}
    {hlen_pos : ∀ x : X, 1 ≤ (D x).length} {maxLen : ℕ} {hmax_pos : 1 ≤ maxLen}
    {hcover : ∀ w : List S, w.length = maxLen → ∃ x : X, D x <+: w}
    (lm : InformationTheory.CausalSource X) (ts : List X) :
    ((decodeRanks lm (encodeRanks lm
      ((SequentialTokenizer.ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover).emit
        (ts.map D).flatten))).map D).flatten = (ts.map D).flatten := by
  have he :
      (SequentialTokenizer.ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover).emit
        (ts.map D).flatten = ts :=
    SequentialTokenizer.ofPrefixFreeDict_emit_eq (rem := []) (by simp)
      (no_dict_prefix_nil D hlen_pos)
  rw [he, decodeRanks_encodeRanks]

/-- End-to-end injectivity on arbitrary hitting-time character prefixes of
`SequentialTokenizer.ofPrefixFreeDict`. -/
theorem ofPrefixFreeDict_hittingPrefix_zip_encodeRanks_injective {S X : Type*} [Fintype X]
    {D : X → List S} {hpf : InformationTheory.IsPrefixFreeCode D}
    {hlen_pos : ∀ x : X, 1 ≤ (D x).length} {maxLen : ℕ} {hmax_pos : 1 ≤ maxLen}
    {hcover : ∀ w : List S, w.length = maxLen → ∃ x : X, D x <+: w}
    (lm : InformationTheory.CausalSource X)
    {zip : List (Fin (Fintype.card X)) → List Bool} (hzip : Function.Injective zip)
    {u v : List S}
    (hu : (SequentialTokenizer.ofPrefixFreeDict
        D hpf hlen_pos maxLen hmax_pos hcover).IsHittingPrefix u)
    (hv : (SequentialTokenizer.ofPrefixFreeDict
        D hpf hlen_pos maxLen hmax_pos hcover).IsHittingPrefix v)
    (heq : zip (encodeRanks lm
        ((SequentialTokenizer.ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover).emit u)) =
      zip (encodeRanks lm
        ((SequentialTokenizer.ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover).emit v))) :
    u = v :=
  (SequentialTokenizer.restrictedInjective_def _).mp
    SequentialTokenizer.ofPrefixFreeDict_restrictedInjective hu hv
    (encodeRanks_injective lm (hzip heq))

/-- Exact character-prefix reconstruction at every token hitting time `m_n(s)` along an infinite
character stream `s : ℕ → S` under `SequentialTokenizer.ofPrefixFreeDict`. -/
theorem ofPrefixFreeDict_charPrefix_hittingTime_reconstruct {S X : Type*} [Fintype X]
    {D : X → List S} {hpf : InformationTheory.IsPrefixFreeCode D}
    {hlen_pos : ∀ x : X, 1 ≤ (D x).length} {maxLen : ℕ} {hmax_pos : 1 ≤ maxLen}
    {hcover : ∀ w : List S, w.length = maxLen → ∃ x : X, D x <+: w}
    (lm : InformationTheory.CausalSource X) (s : ℕ → S) (n : ℕ) :
    let tok := SequentialTokenizer.ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover
    ((decodeRanks lm
      (encodeRanks lm (tok.emit (charPrefix s (tok.hittingTime s n))))).map D).flatten =
      charPrefix s (tok.hittingTime s n) := by
  dsimp only
  set tok := SequentialTokenizer.ofPrefixFreeDict D hpf hlen_pos maxLen hmax_pos hcover
  obtain ⟨ts, hts⟩ :=
    (SequentialTokenizer.ofPrefixFreeDict_isHittingPrefix_iff
      (charPrefix s (tok.hittingTime s n))).mp (tok.hittingTime_isHittingPrefix s n)
  rw [hts]
  exact ofPrefixFreeDict_flatten_decodeRanks_encodeRanks lm ts

end SequentialRankCoding

section WorkedExample

private noncomputable def threeTokenWeights : Fin 3 → ℝ≥0∞
  | 0 => ENNReal.ofReal (1 / 2)
  | 1 => ENNReal.ofReal (1 / 3)
  | 2 => ENNReal.ofReal (1 / 6)

private lemma threeTokenWeights_sum : ∑ i : Fin 3, threeTokenWeights i = 1 := by
  rw [Fin.sum_univ_three]
  dsimp [threeTokenWeights]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Concrete 3-token probability distribution `(1/2, 1/3, 1/6)` on `Fin 3`. -/
noncomputable def threeTokenPMF : PMF (Fin 3) :=
  PMF.ofFintype threeTokenWeights threeTokenWeights_sum

/-- Probability of token `0` under `threeTokenPMF` is `1 / 2`. -/
@[simp] theorem toReal_threeTokenPMF_zero : (threeTokenPMF 0).toReal = 1 / 2 := by
  rw [threeTokenPMF, PMF.ofFintype_apply, threeTokenWeights, ENNReal.toReal_ofReal (by norm_num)]

/-- Probability of token `1` under `threeTokenPMF` is `1 / 3`. -/
@[simp] theorem toReal_threeTokenPMF_one : (threeTokenPMF 1).toReal = 1 / 3 := by
  rw [threeTokenPMF, PMF.ofFintype_apply, threeTokenWeights, ENNReal.toReal_ofReal (by norm_num)]

/-- Probability of token `2` under `threeTokenPMF` is `1 / 6`. -/
@[simp] theorem toReal_threeTokenPMF_two : (threeTokenPMF 2).toReal = 1 / 6 := by
  rw [threeTokenPMF, PMF.ofFintype_apply, threeTokenWeights, ENNReal.toReal_ofReal (by norm_num)]

/-- Since `threeTokenPMF` is already strictly decreasing (`1/2 > 1/3 > 1/6`), `rankPermFin`
is the identity permutation on `Fin 3`. -/
theorem rankPermFin_threeTokenPMF : rankPermFin threeTokenPMF = Equiv.refl (Fin 3) := by
  let f : Fin 3 → ℝ := fun j ↦ (threeTokenPMF j).toReal
  have hsort : Tuple.sortDesc f = Equiv.refl (Fin 3) := by
    symm
    rw [Tuple.eq_sortDesc_iff]
    refine ⟨?_, fun _ _ hij _ ↦ hij⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp [f] <;>
      simp only [toReal_threeTokenPMF_zero, toReal_threeTokenPMF_one, toReal_threeTokenPMF_two] <;>
      norm_num
  rw [rankPermFin_def]
  change (Tuple.sortDesc f).symm = Equiv.refl (Fin 3)
  rw [hsort]
  rfl

/-- Concrete worked example on `Fin 3` with probabilities `(1/2, 1/3, 1/6)`: verifies that
`rankPermFin` maps `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 2`, recovers the sorted probabilities `(1/2, 1/3, 1/6)`,
and round-trips `[2, 0, 1]` through `encodeRanks` and `decodeRanks`. -/
theorem workedThreeTokenExample :
    rankPermFin threeTokenPMF 0 = 0 ∧
    rankPermFin threeTokenPMF 1 = 1 ∧
    rankPermFin threeTokenPMF 2 = 2 ∧
    sortedPMF threeTokenPMF 0 = 1 / 2 ∧
    sortedPMF threeTokenPMF 1 = 1 / 3 ∧
    sortedPMF threeTokenPMF 2 = 1 / 6 ∧
    decodeRanks (fun _ : List (Fin 3) ↦ threeTokenPMF)
      (encodeRanks (fun _ : List (Fin 3) ↦ threeTokenPMF) [2, 0, 1]) = [2, 0, 1] ∧
    encodeRanks (fun _ : List (Fin 3) ↦ threeTokenPMF)
      (decodeRanks (fun _ : List (Fin 3) ↦ threeTokenPMF) [2, 0, 1]) = [2, 0, 1] := by
  have hr0 : rankPerm threeTokenPMF 0 = 0 := by
    apply rankPerm_eq_zero_of_strict_max
    intro y hy
    fin_cases y <;> simp_all <;> norm_num
  have hs0 : sortedPMF threeTokenPMF 0 = 1 / 2 := by
    rw [← hr0, sortedPMF_apply_rankPerm, toReal_threeTokenPMF_zero]
  have hs_ant : sortedPMF threeTokenPMF 2 ≤ sortedPMF threeTokenPMF 1 :=
    antitone_sortedPMF threeTokenPMF (by decide)
  have hx0 : (rankPerm threeTokenPMF).symm 0 = 0 := by
    rw [← hr0, Equiv.symm_apply_apply]
  have hx1_ne : (rankPerm threeTokenPMF).symm 1 ≠ 0 := by
    intro h
    have heq : (1 : Fin (Fintype.card (Fin 3))) = 0 :=
      (rankPerm threeTokenPMF).symm.injective (h.trans hx0.symm)
    exact absurd heq (by decide)
  have hx2_ne : (rankPerm threeTokenPMF).symm 2 ≠ 0 := by
    intro h
    have heq : (2 : Fin (Fintype.card (Fin 3))) = 0 :=
      (rankPerm threeTokenPMF).symm.injective (h.trans hx0.symm)
    exact absurd heq (by decide)
  have hx12_ne : (rankPerm threeTokenPMF).symm 1 ≠ (rankPerm threeTokenPMF).symm 2 := by
    intro h
    have heq : (1 : Fin (Fintype.card (Fin 3))) = 2 := (rankPerm threeTokenPMF).symm.injective h
    exact absurd heq (by decide)
  have hs12 : sortedPMF threeTokenPMF 1 = 1 / 3 ∧ sortedPMF threeTokenPMF 2 = 1 / 6 := by
    rw [sortedPMF_apply, sortedPMF_apply] at hs_ant ⊢
    generalize (rankPerm threeTokenPMF).symm 1 = x₁ at hx1_ne hx12_ne hs_ant ⊢
    generalize (rankPerm threeTokenPMF).symm 2 = x₂ at hx2_ne hx12_ne hs_ant ⊢
    fin_cases x₁ <;> fin_cases x₂ <;> simp at hx1_ne hx2_ne hx12_ne
    · simp
    · simp at hs_ant
      linarith
  refine ⟨?_, ?_, ?_, hs0, hs12.1, hs12.2, ?_, ?_⟩
  · simp [rankPermFin_threeTokenPMF]
  · simp [rankPermFin_threeTokenPMF]
  · simp [rankPermFin_threeTokenPMF]
  · exact decodeRanks_encodeRanks _ [2, 0, 1]
  · exact encodeRanks_decodeRanks _ [2, 0, 1]

end WorkedExample

end Papers.arxiv_2306_04050
