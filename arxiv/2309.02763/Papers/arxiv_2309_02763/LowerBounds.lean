module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Once-Marking and Always-Marking 1-Limited Automata", arXiv:2309.02763,
   https://arxiv.org/abs/2309.02763, DOI: https://doi.org/10.4204/EPTCS.386.17. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2309_02763.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_02763.Shepherdson

/-!
# Witness Language State Lower Bounds and Shepherdson Conversions

This module proves Theorem 2 (`th:WitnesslowerBounds`, `main.tex:657-678`) of Giovanni Pighizzini
and Luca Prigioniero, *"Once-Marking and Always-Marking 1-Limited Automata"* (`arXiv:2309.02763`),
establishing state lower bounds for the witness languages `K_n` and `J_n` on `1DFA`s, `1NFA`s,
and `2NFA`s.

## Main results

- `partialDFA_card_ge_of_distinguishable`, `dfa_card_ge_of_distinguishable`: Myhill–Nerode
  distinguishability lower bounds for partial and complete `1DFA`s.
- `nfa_card_ge_of_fooling_set`: Birget's fooling-set lower bound for `1NFA`s.
- `twoWayNFA_to_dfa_bound`, `twoWayNFA_reverse_to_dfa_bound`: Shepherdson's `2^{k + k^2}`-state
  `1DFA` conversions for a `k`-state `2NFA` and for the reversal of its language.
- `langK_partialDFA_lower_bound`, `langK_dfa_lower_bound`, `langK_nfa_lower_bound`,
  `langK_twoWayNFA_lower_bound`: lower bounds `2^{2^n}`, `2^n`, and `2^{(n-1)/2}` for `K_n`.
- `langJ_partialDFA_lower_bound`, `langJ_dfa_lower_bound`, `langJ_nfa_lower_bound`,
  `langJ_twoWayNFA_lower_bound`: lower bounds `2^n`, `2^n`, and `2^{(n-1)/2}` for `J_n`.
- `witness_lower_bounds`: combined statement of Theorem 2 (`th:WitnesslowerBounds`).
-/

public section

namespace Papers.arxiv_2309_02763

/-! ### Myhill–Nerode and Fooling-Set Lower Bounds -/

/-- Myhill–Nerode state lower bound for partial `1DFA`s: if `u : ι → List α` is a family of
prefixes that each extend to an accepted word and are pairwise distinguishable for `M.accepts`,
then `Fintype.card ι ≤ Fintype.card Q`. -/
theorem partialDFA_card_ge_of_distinguishable {α Q ι : Type*} [Fintype ι] [Fintype Q]
    (M : PartialDFA α Q) (u : ι → List α)
    (hreach : ∀ i, ∃ z, u i ++ z ∈ M.accepts)
    (hdist : ∀ i j, i ≠ j → ∃ z, (u i ++ z ∈ M.accepts) ↔ (u j ++ z ∉ M.accepts)) :
    Fintype.card ι ≤ Fintype.card Q := by
  have hsome : ∀ i, (M.eval (u i)).isSome := by
    intro i
    rcases hreach i with ⟨z, hz⟩
    rw [PartialDFA.mem_accepts_iff, PartialDFA.eval_append] at hz
    rcases hz with ⟨q, _, hq⟩
    cases h : M.eval (u i) with
    | none => rw [h, PartialDFA.evalFrom_none] at hq; cases hq
    | some _ => rfl
  let f : ι → Q := fun i => (M.eval (u i)).get (hsome i)
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have heval : M.eval (u i) = M.eval (u j) := by
      cases hi : M.eval (u i) with
      | none =>
        have hsi := hsome i
        rw [hi] at hsi
        cases hsi
      | some qi =>
        cases hj : M.eval (u j) with
        | none =>
          have hsj := hsome j
          rw [hj] at hsj
          cases hsj
        | some qj =>
          have hq : qi = qj := by
            have h1 : f i = qi := by simp [f, hi]
            have h2 : f j = qj := by simp [f, hj]
            rw [← h1, ← h2, hij]
          rw [hq]
    rcases hdist i j hne with ⟨z, hz⟩
    have hsame : u i ++ z ∈ M.accepts ↔ u j ++ z ∈ M.accepts := by
      simp only [PartialDFA.mem_accepts_iff, PartialDFA.eval_append, heval]
    by_cases h : u j ++ z ∈ M.accepts
    · exact hz.mp (hsame.mpr h) h
    · exact h (hsame.mp (hz.mpr h))
  exact Fintype.card_le_of_injective f hfinj

/-- Myhill–Nerode state lower bound for complete Mathlib `DFA`s. -/
theorem dfa_card_ge_of_distinguishable {α Q ι : Type*} [Fintype ι] [Fintype Q]
    (M : DFA α Q) (u : ι → List α)
    (hdist : ∀ i j, i ≠ j → ∃ z, (u i ++ z ∈ M.accepts) ↔ (u j ++ z ∉ M.accepts)) :
    Fintype.card ι ≤ Fintype.card Q := by
  have hfinj : Function.Injective (fun i => M.eval (u i)) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    rcases hdist i j hne with ⟨z, hz⟩
    have hsame : u i ++ z ∈ M.accepts ↔ u j ++ z ∈ M.accepts := by
      simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
      change M.evalFrom (M.eval (u i)) z ∈ M.accept ↔ M.evalFrom (M.eval (u j)) z ∈ M.accept
      rw [hij]
    by_cases h : u j ++ z ∈ M.accepts
    · exact hz.mp (hsame.mpr h) h
    · exact h (hsame.mp (hz.mpr h))
  exact Fintype.card_le_of_injective _ hfinj

/-- Birget's fooling-set lower bound for `1NFA`s: if `pairs : ι → List α × List α` is a fooling
set for `N.accepts`, then `Fintype.card ι ≤ Fintype.card Q`. -/
theorem nfa_card_ge_of_fooling_set {α Q ι : Type*} [Fintype ι] [Fintype Q]
    (N : NFA α Q) (pairs : ι → List α × List α)
    (hmem : ∀ i, (pairs i).1 ++ (pairs i).2 ∈ N.accepts)
    (hfool : ∀ i j, i ≠ j →
      (pairs i).1 ++ (pairs j).2 ∉ N.accepts ∨ (pairs j).1 ++ (pairs i).2 ∉ N.accepts) :
    Fintype.card ι ≤ Fintype.card Q := by
  have hmid : ∀ i, ∃ q : Q,
      q ∈ N.evalFrom N.start (pairs i).1 ∧
      ∃ f ∈ N.accept, f ∈ N.evalFrom {q} (pairs i).2 := by
    intro i
    have hi := hmem i
    rw [NFA.mem_accepts] at hi
    change ∃ f ∈ N.accept, f ∈ N.evalFrom N.start ((pairs i).1 ++ (pairs i).2) at hi
    rcases hi with ⟨f, hf, hfev⟩
    rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists] at hfev
    rcases hfev with ⟨q, hq, hqf⟩
    exact ⟨q, hq, f, hf, hqf⟩
  let g : ι → Q := fun i => Classical.choose (hmid i)
  have hg : ∀ i,
      g i ∈ N.evalFrom N.start (pairs i).1 ∧
      ∃ f ∈ N.accept, f ∈ N.evalFrom {g i} (pairs i).2 :=
    fun i => Classical.choose_spec (hmid i)
  have hginj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have h1 : (pairs i).1 ++ (pairs j).2 ∈ N.accepts := by
      rw [NFA.mem_accepts]
      rcases (hg j).2 with ⟨f, hf, hfj⟩
      refine ⟨f, hf, ?_⟩
      rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
      exact ⟨g i, (hg i).1, by rw [hij]; exact hfj⟩
    have h2 : (pairs j).1 ++ (pairs i).2 ∈ N.accepts := by
      rw [NFA.mem_accepts]
      rcases (hg i).2 with ⟨f, hf, hfi⟩
      refine ⟨f, hf, ?_⟩
      rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
      exact ⟨g j, (hg j).1, by rw [← hij]; exact hfi⟩
    rcases hfool i j hne with hno | hno
    · exact hno h1
    · exact hno h2
  exact Fintype.card_le_of_injective g hginj

/-! ### Block Decomposition Lemmas for `K_n` and `J_n` -/

private lemma length_flatten_eq_mul {α : Type*} {n : ℕ} (xs : List (List α))
    (h : ∀ y ∈ xs, y.length = n) :
    xs.flatten.length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [h y List.mem_cons_self, ih (fun z hz => h z (List.mem_cons_of_mem _ hz)), Nat.add_comm]

private lemma flatten_eq_flatten_of_length_eq {α : Type*} {n : ℕ} (hn : 0 < n)
    (xs ys : List (List α))
    (hx : ∀ y ∈ xs, y.length = n) (hy : ∀ y ∈ ys, y.length = n)
    (hflat : xs.flatten = ys.flatten) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons z zs =>
      have hlen := congrArg List.length hflat
      simp only [List.flatten_nil, List.flatten_cons, List.length_nil, List.length_append] at hlen
      have hz := hy z List.mem_cons_self
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hlen := congrArg List.length hflat
      simp only [List.flatten_nil, List.flatten_cons, List.length_nil, List.length_append] at hlen
      have hx0 := hx x List.mem_cons_self
      omega
    | cons y ys =>
      simp only [List.flatten_cons] at hflat
      have hxy_len : x.length = y.length :=
        (hx x List.mem_cons_self).trans (hy y List.mem_cons_self).symm
      rcases List.append_inj hflat hxy_len with ⟨rfl, hrest⟩
      congr 1
      exact ih ys (fun z hz => hx z (List.mem_cons_of_mem _ hz))
        (fun z hz => hy z (List.mem_cons_of_mem _ hz)) hrest

private lemma block_ofFn_injective (n : ℕ) :
    Function.Injective (List.ofFn : (Fin n → Bool) → List Bool) := by
  intro f g h
  funext i
  have hi := congrArg (fun l => l[i.val]?) h
  simp only [List.getElem?_ofFn, i.isLt, dite_true, Option.some.injEq] at hi
  exact hi

private noncomputable def prefixOfSet (n : ℕ) (S : Finset (Fin n → Bool)) : List Bool :=
  (S.toList.map List.ofFn).flatten

private lemma prefixOfSet_append_mem_langK_iff {n : ℕ} (hn : 0 < n)
    (S : Finset (Fin n → Bool)) (v : Fin n → Bool) :
    prefixOfSet n S ++ List.ofFn v ∈ langK n ↔ v ∈ S := by
  rw [mem_langK_iff]
  constructor
  · rintro ⟨xs, x, hpos, hslen, hxlen, hmem, heq⟩
    have hleft : (S.toList.map List.ofFn ++ [List.ofFn v]).flatten = (xs ++ [x]).flatten := by
      simpa [prefixOfSet, List.flatten_append] using heq
    have hlen1 : ∀ y ∈ S.toList.map List.ofFn ++ [List.ofFn v], y.length = n := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · rcases List.mem_map.mp hy with ⟨u, _, rfl⟩
        exact List.length_ofFn
      · rw [List.mem_singleton.mp hy]
        exact List.length_ofFn
    have hlen2 : ∀ y ∈ xs ++ [x], y.length = n := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hslen y hy
      · rw [List.mem_singleton.mp hy]
        exact hxlen
    have hlist := flatten_eq_flatten_of_length_eq hn _ _ hlen1 hlen2 hleft
    have hpair := List.append_inj_right' hlist rfl
    have hxs := List.append_inj_left' hlist rfl
    rw [List.singleton_inj] at hpair
    rw [← hxs, ← hpair] at hmem
    rcases List.mem_map.mp hmem with ⟨u, hu, huv⟩
    have hvu : u = v := block_ofFn_injective n huv
    rw [← hvu]
    exact Finset.mem_toList.mp hu
  · intro hv
    refine ⟨S.toList.map List.ofFn, List.ofFn v, ?_, ?_, List.length_ofFn, ?_, rfl⟩
    · rw [List.length_map]
      exact List.length_pos_of_mem (Finset.mem_toList.mpr hv)
    · intro y hy
      rcases List.mem_map.mp hy with ⟨u, _, rfl⟩
      exact List.length_ofFn
    · exact List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩

private lemma pair_mem_langK_iff {n : ℕ} (hn : 0 < n) (u v : Fin n → Bool) :
    List.ofFn u ++ List.ofFn v ∈ langK n ↔ u = v := by
  have h := prefixOfSet_append_mem_langK_iff hn ({u} : Finset (Fin n → Bool)) v
  have hpre : prefixOfSet n {u} = List.ofFn u := by
    simp [prefixOfSet]
  rw [hpre, Finset.mem_singleton] at h
  exact h.trans eq_comm

private lemma pair_mem_langJ_iff {n : ℕ} (hn : 0 < n) (u v : Fin n → Bool) :
    List.ofFn u ++ List.ofFn v ∈ langJ n ↔ u = v := by
  rw [langJ_eq_reverse_langK, Language.mem_reverse, List.reverse_append]
  have hr : ∀ f : Fin n → Bool, (List.ofFn f).reverse = List.ofFn (fun i => f i.rev) := by
    intro f
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, Fin.rev]
      congr 1
      ext
      dsimp
      omega
  rw [hr u, hr v, pair_mem_langK_iff hn]
  constructor
  · intro h
    funext i
    have hi := congrFun h i.rev
    simpa [Fin.rev_rev] using hi.symm
  · rintro rfl
    rfl

/-! ### One-Way State Lower Bounds for `K_n` and `J_n` -/

/-- Every partial `1DFA` accepting `K_n` (`n > 0`) has at least `2^{2^n}` states. -/
theorem langK_partialDFA_lower_bound {n : ℕ} (hn : 0 < n) {Q : Type*} [Fintype Q]
    (M : PartialDFA Bool Q) (hL : M.accepts = langK n) :
    2 ^ (2 ^ n) ≤ Fintype.card Q := by
  have hcard : Fintype.card (Finset (Fin n → Bool)) = 2 ^ (2 ^ n) := by
    rw [Fintype.card_finset, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hcard]
  refine partialDFA_card_ge_of_distinguishable M (prefixOfSet n) ?_ ?_
  · intro S
    rw [hL]
    by_cases hS : S.Nonempty
    · rcases hS with ⟨v, hv⟩
      exact ⟨List.ofFn v, (prefixOfSet_append_mem_langK_iff hn S v).mpr hv⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      let z0 : Fin n → Bool := fun _ => false
      refine ⟨List.ofFn z0 ++ List.ofFn z0, ?_⟩
      simp only [prefixOfSet, Finset.toList_empty, List.map_nil, List.flatten_nil, List.nil_append]
      exact (pair_mem_langK_iff hn z0 z0).mpr rfl
  · intro S T hne
    rw [hL]
    have hdiff : ∃ v, (v ∈ S ∧ v ∉ T) ∨ (v ∈ T ∧ v ∉ S) := by
      by_contra hall
      push Not at hall
      apply hne
      ext v
      exact ⟨(hall v).1, (hall v).2⟩
    rcases hdiff with ⟨v, ⟨hvs, hvt⟩ | ⟨hvt, hvs⟩⟩
    · refine ⟨List.ofFn v, ?_⟩
      rw [prefixOfSet_append_mem_langK_iff hn S v, prefixOfSet_append_mem_langK_iff hn T v]
      exact ⟨fun _ => hvt, fun _ => hvs⟩
    · refine ⟨List.ofFn v, ?_⟩
      rw [prefixOfSet_append_mem_langK_iff hn S v, prefixOfSet_append_mem_langK_iff hn T v]
      exact ⟨fun hs => absurd hs hvs, fun hnt => absurd hvt hnt⟩

/-- Every complete Mathlib `DFA` accepting `K_n` (`n > 0`) has at least `2^{2^n}` states. -/
theorem langK_dfa_lower_bound {n : ℕ} (hn : 0 < n) {Q : Type*} [Fintype Q]
    (M : DFA Bool Q) (hL : M.accepts = langK n) :
    2 ^ (2 ^ n) ≤ Fintype.card Q := by
  exact langK_partialDFA_lower_bound hn (PartialDFA.ofDFA M)
    ((PartialDFA.accepts_ofDFA M).trans hL)

/-- Every `1NFA` accepting `K_n` (`n > 0`) has at least `2^n` states. -/
theorem langK_nfa_lower_bound {n : ℕ} (hn : 0 < n) {Q : Type*} [Fintype Q]
    (N : NFA Bool Q) (hL : N.accepts = langK n) :
    2 ^ n ≤ Fintype.card Q := by
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hcard]
  refine nfa_card_ge_of_fooling_set N (fun v => (List.ofFn v, List.ofFn v)) ?_ ?_
  · intro v
    rw [hL]
    exact (pair_mem_langK_iff hn v v).mpr rfl
  · intro u v hne
    rw [hL]
    left
    rw [pair_mem_langK_iff hn u v]
    exact hne

/-- Every `1NFA` accepting `J_n` (`n > 0`) has at least `2^n` states. -/
theorem langJ_nfa_lower_bound {n : ℕ} (hn : 0 < n) {Q : Type*} [Fintype Q]
    (N : NFA Bool Q) (hL : N.accepts = langJ n) :
    2 ^ n ≤ Fintype.card Q := by
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hcard]
  refine nfa_card_ge_of_fooling_set N (fun v => (List.ofFn v, List.ofFn v)) ?_ ?_
  · intro v
    rw [hL]
    exact (pair_mem_langJ_iff hn v v).mpr rfl
  · intro u v hne
    rw [hL]
    left
    rw [pair_mem_langJ_iff hn u v]
    exact hne

/-- Every partial `1DFA` accepting `J_n` (`n > 0`) has at least `2^n` states. -/
theorem langJ_partialDFA_lower_bound {n : ℕ} (hn : 0 < n) {Q : Type*} [Fintype Q]
    (M : PartialDFA Bool Q) (hL : M.accepts = langJ n) :
    2 ^ n ≤ Fintype.card Q :=
  langJ_nfa_lower_bound hn M.toNFA ((PartialDFA.accepts_toNFA M).trans hL)

/-- Every complete Mathlib `DFA` accepting `J_n` (`n > 0`) has at least `2^n` states. -/
theorem langJ_dfa_lower_bound {n : ℕ} (hn : 0 < n) {Q : Type*} [Fintype Q]
    (M : DFA Bool Q) (hL : M.accepts = langJ n) :
    2 ^ n ≤ Fintype.card Q :=
  langJ_partialDFA_lower_bound hn (PartialDFA.ofDFA M) ((PartialDFA.accepts_ofDFA M).trans hL)

/-! ### Two-Way State Lower Bounds and Theorem 2 (`th:WitnesslowerBounds`) -/

private lemma two_pow_pred_le_sq_of_le_add_sq {n k : ℕ} (hn : 0 < n) (h : 2 ^ n ≤ k + k ^ 2) :
    2 ^ (n - 1) ≤ k ^ 2 := by
  by_cases hk0 : k = 0
  · subst hk0
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  · by_cases hk1 : k = 1
    · subst hk1
      have hn1 : n = 1 := by
        by_contra hne
        have hge : 2 ≤ n := by omega
        have h4 : 4 ≤ 2 ^ n := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hge
        omega
      subst hn1
      norm_num
    · have hk_lt : k < k ^ 2 := by
        rw [sq]
        exact lt_mul_of_one_lt_left (by omega) (by omega)
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
      omega

private lemma rpow_half_le_of_pow_pred_le_sq {n k : ℕ} (hn : 0 < n) (h : 2 ^ (n - 1) ≤ k ^ 2) :
    (2 : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ (k : ℝ) := by
  have hreal : ((2 : ℝ) ^ (n - 1)) ≤ ((k : ℝ) ^ 2) := by exact_mod_cast h
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
  have hpow : ((2 : ℝ) ^ (((n : ℝ) - 1) / 2)) ^ 2 = (2 : ℝ) ^ (n - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (((n : ℝ) - 1) / 2) * (2 : ℕ) = (n : ℝ) - 1 by push_cast; ring]
    rw [← hcast, Real.rpow_natCast]
  have hsq : ((2 : ℝ) ^ (((n : ℝ) - 1) / 2)) ^ 2 ≤ (k : ℝ) ^ 2 := by
    rw [hpow]; exact hreal
  nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (((n : ℝ) - 1) / 2),
             Nat.cast_nonneg (α := ℝ) k]

/-- Every `2NFA` accepting `K_n` (`n > 0`) satisfies `2^n ≤ k + k^2`, hence `k ≥ 2^{(n-1)/2}`. -/
theorem langK_twoWayNFA_lower_bound {n : ℕ} (hn : 0 < n) {Q : Type*} [Fintype Q]
    (M : TwoWayNFA Q Bool) (hL : M.language = langK n) :
    2 ^ n ≤ Fintype.card Q + Fintype.card Q ^ 2 ∧
    2 ^ (n - 1) ≤ Fintype.card Q ^ 2 ∧
    (2 : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ (Fintype.card Q : ℝ) := by
  rcases twoWayNFA_to_dfa_bound M with ⟨S, _, D, hDacc, hScard⟩
  have hdfa : 2 ^ (2 ^ n) ≤ Fintype.card S :=
    langK_dfa_lower_bound hn D (hDacc.trans hL)
  rw [hScard] at hdfa
  have hsum : 2 ^ n ≤ Fintype.card Q + Fintype.card Q ^ 2 :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hdfa
  have hsq := two_pow_pred_le_sq_of_le_add_sq hn hsum
  exact ⟨hsum, hsq, rpow_half_le_of_pow_pred_le_sq hn hsq⟩

/-- Every `2NFA` accepting `J_n` (`n > 0`) satisfies `2^n ≤ k + k^2`, hence `k ≥ 2^{(n-1)/2}`. -/
theorem langJ_twoWayNFA_lower_bound {n : ℕ} (hn : 0 < n) {Q : Type*} [Fintype Q]
    (M : TwoWayNFA Q Bool) (hL : M.language = langJ n) :
    2 ^ n ≤ Fintype.card Q + Fintype.card Q ^ 2 ∧
    2 ^ (n - 1) ≤ Fintype.card Q ^ 2 ∧
    (2 : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ (Fintype.card Q : ℝ) := by
  rcases twoWayNFA_reverse_to_dfa_bound M with ⟨S, _, D, hDacc, hScard⟩
  have hrev : (M.language).reverse = langK n := by
    rw [hL, langJ_eq_reverse_langK, Language.reverse_reverse]
  have hdfa : 2 ^ (2 ^ n) ≤ Fintype.card S :=
    langK_dfa_lower_bound hn D (hDacc.trans hrev)
  rw [hScard] at hdfa
  have hsum : 2 ^ n ≤ Fintype.card Q + Fintype.card Q ^ 2 :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hdfa
  have hsq := two_pow_pred_le_sq_of_le_add_sq hn hsum
  exact ⟨hsum, hsq, rpow_half_le_of_pow_pred_le_sq hn hsq⟩

/-- **Theorem 2 (`th:WitnesslowerBounds`, `main.tex:657-678`)**: For every integer `n > 0`:
- To accept `J_n`, `1DFA`s and `1NFA`s need at least `2^n` states, and `2NFA`s need at least
  `2^{(n-1)/2}` states.
- To accept `K_n`, `1DFA`s need at least `2^{2^n}` states, `1NFA`s need at least `2^n` states,
  and `2NFA`s need at least `2^{(n-1)/2}` states. -/
theorem witness_lower_bounds {n : ℕ} (hn : 0 < n) :
    (∀ (Q : Type) [Fintype Q] (M : PartialDFA Bool Q),
      M.accepts = langJ n → 2 ^ n ≤ Fintype.card Q) ∧
    (∀ (Q : Type) [Fintype Q] (N : NFA Bool Q),
      N.accepts = langJ n → 2 ^ n ≤ Fintype.card Q) ∧
    (∀ (Q : Type) [Fintype Q] (M : TwoWayNFA Q Bool),
      M.language = langJ n → (2 : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ (Fintype.card Q : ℝ)) ∧
    (∀ (Q : Type) [Fintype Q] (M : PartialDFA Bool Q),
      M.accepts = langK n → 2 ^ (2 ^ n) ≤ Fintype.card Q) ∧
    (∀ (Q : Type) [Fintype Q] (N : NFA Bool Q),
      N.accepts = langK n → 2 ^ n ≤ Fintype.card Q) ∧
    (∀ (Q : Type) [Fintype Q] (M : TwoWayNFA Q Bool),
      M.language = langK n → (2 : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ (Fintype.card Q : ℝ)) :=
  ⟨fun _ _ M hM => langJ_partialDFA_lower_bound hn M hM,
   fun _ _ N hN => langJ_nfa_lower_bound hn N hN,
   fun _ _ M hM => (langJ_twoWayNFA_lower_bound hn M hM).2.2,
   fun _ _ M hM => langK_partialDFA_lower_bound hn M hM,
   fun _ _ N hN => langK_nfa_lower_bound hn N hN,
   fun _ _ M hM => (langK_twoWayNFA_lower_bound hn M hM).2.2⟩

end Papers.arxiv_2309_02763
