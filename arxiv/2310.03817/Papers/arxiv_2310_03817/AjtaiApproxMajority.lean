module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Barcelo, Alexander Kozachinskiy,
   Anthony Widjaja Lin, Vladimir Podolskii, "Logical Languages Accepted by Transformer Encoders
   with Hard Attention", arXiv:2310.03817, https://arxiv.org/abs/2310.03817. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03817.Defs

import CslibFrontier.Computability.Circuit.Formula
import CslibFrontier.Computability.Languages.Slice
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ajtai's `AC^0` Approximate Majority Construction

This module proves unconditionally under standard Lean axioms the theorem of Ajtai (1983) cited
in Section 3.1 of `arXiv:2310.03817` (`main.tex:296-297`):

- `exists_ac0_approxMajority`: there exists a binary language `L ⊆ {0, 1}^+` belonging to
  `Cslib.Circuits.Boolean.AC0` (decided by depth-3 unbounded-fan-in `AND`-of-`OR`-of-`AND`
  circuits of size `O(n^3)`) that accepts all strings of length `n > 0` with at least `2n/3` ones
  and rejects all strings with at most `n/3` ones.

All declarations live inside `namespace Papers.arxiv_2310_03817`.
-/

public section

namespace Papers.arxiv_2310_03817

open Cslib.Circuits Cslib.Circuits.Boolean

/-- A depth-3 `AND`-of-`OR`-of-`AND` formula over the unbounded Boolean basis with wiring `w`. -/
private def andOrAndFormula {n m r k : ℕ} (w : Fin m → Fin r → Fin k → Fin n) :
    Formula Unbounded.signature n :=
  .gate (.and m) fun a ↦
    .gate (.or r) fun b ↦
      .gate (.and k) fun c ↦
        .input (w a b c)

private theorem eval_andOrAndFormula {n m r k : ℕ} (w : Fin m → Fin r → Fin k → Fin n)
    (x : Fin n → Bool) :
    (andOrAndFormula w).eval Unbounded.interpretation x =
      decide (∀ a : Fin m, ∃ b : Fin r, ∀ c : Fin k, x (w a b c) = true) := by
  simp [andOrAndFormula]

private theorem size_andOrAndFormula {n m r k : ℕ} (w : Fin m → Fin r → Fin k → Fin n) :
    (andOrAndFormula w).size = 1 + m + m * r := by
  simp only [andOrAndFormula, Formula.size_gate, Formula.size_input, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_zero]
  ring

private theorem depth_andOrAndFormula_le {n m r k : ℕ} (w : Fin m → Fin r → Fin k → Fin n) :
    (andOrAndFormula w).depth ≤ 3 := by
  simp only [andOrAndFormula, Formula.depth_gate, Formula.depth_input]
  have h1 : ∀ a : Fin m,
      (Finset.univ.sup fun b : Fin r ↦
        (Finset.univ.sup fun _ : Fin k ↦ (0 : ℕ)) + 1) + 1 ≤ 2 := by
    intro a
    have h0 : (Finset.univ.sup fun _ : Fin k ↦ (0 : ℕ)) = 0 := by simp
    simp only [h0, zero_add]
    have hsup : (Finset.univ.sup fun _ : Fin r ↦ (1 : ℕ)) ≤ 1 := Finset.sup_le fun _ _ ↦ le_rfl
    omega
  have h2 : (Finset.univ.sup fun a : Fin m ↦
      (Finset.univ.sup fun b : Fin r ↦
        (Finset.univ.sup fun _ : Fin k ↦ (0 : ℕ)) + 1) + 1) ≤ 2 :=
    Finset.sup_le fun a _ ↦ h1 a
  exact Nat.add_le_add_right h2 1

/-- Exact DNF formula for any Boolean function `f : (Fin n → Bool) → Bool`, of depth `≤ 3` and
size `≤ 1 + 2 ^ n * (n + 1)` (used for small lengths `n < 20`). -/
private noncomputable def exactDNFFormula {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Formula Unbounded.signature n :=
  let S : List (Fin n → Bool) := (Finset.univ.filter fun y ↦ f y = true).toList
  .gate (.or S.length) fun a ↦
    .gate (.and n) fun i ↦
      if S[a] i = true then .input i else .gate .not fun _ ↦ .input i

private theorem eval_exactDNFFormula {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    (exactDNFFormula f).eval Unbounded.interpretation x = f x := by
  set S : List (Fin n → Bool) := (Finset.univ.filter fun y ↦ f y = true).toList
  have hmem : ∀ y : Fin n → Bool, y ∈ S ↔ f y = true := by
    intro y
    simp [S]
  have hmatch : ∀ y : Fin n → Bool,
      (∀ i : Fin n,
        ((if y i = true then Formula.input i
          else Formula.gate Unbounded.Op.not fun _ ↦ Formula.input i).eval
          Unbounded.interpretation x) = true) ↔ x = y := by
    intro y
    constructor
    · intro h
      funext i
      specialize h i
      cases hy : y i <;> cases hx : x i <;> simp_all
    · rintro rfl i
      cases hx : x i <;> simp [hx]
  simp only [exactDNFFormula, Formula.eval_gate, Unbounded.interpretation_or,
    Unbounded.interpretation_and, decide_eq_true_eq]
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha⟩
    have hxa : x = S[a] := (hmatch S[a]).1 ha
    rw [hxa]
    exact (hmem S[a]).1 (List.getElem_mem a.isLt)
  · intro hfx
    obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.1 ((hmem x).2 hfx)
    exact ⟨⟨idx, hlt⟩, (hmatch S[idx]).2 hget.symm⟩

private theorem size_exactDNFFormula_le {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (exactDNFFormula f).size ≤ 1 + 2 ^ n * (n + 1) := by
  set S : List (Fin n → Bool) := (Finset.univ.filter fun y ↦ f y = true).toList
  have hSlen : S.length ≤ 2 ^ n := by
    rw [Finset.length_toList]
    exact (Finset.card_le_univ _).trans_eq (by simp)
  have hterm : ∀ a : Fin S.length,
      (∑ i : Fin n,
        (if S[a] i = true then Formula.input i
         else Formula.gate Unbounded.Op.not fun _ ↦ Formula.input i :
          Formula Unbounded.signature n).size) ≤ n := by
    intro a
    calc ∑ i : Fin n,
          (if S[a] i = true then Formula.input i
           else Formula.gate Unbounded.Op.not fun _ ↦ Formula.input i :
            Formula Unbounded.signature n).size
      _ ≤ ∑ _i : Fin n, 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs <;> simp
      _ = n := by simp
  change (∑ a : Fin S.length,
      ((∑ i : Fin n,
        (if S[a] i = true then Formula.input i
         else Formula.gate Unbounded.Op.not fun _ ↦ Formula.input i :
          Formula Unbounded.signature n).size) + 1)) + 1 ≤ 1 + 2 ^ n * (n + 1)
  have hsum : (∑ a : Fin S.length,
      ((∑ i : Fin n,
        (if S[a] i = true then Formula.input i
         else Formula.gate Unbounded.Op.not fun _ ↦ Formula.input i :
          Formula Unbounded.signature n).size) + 1)) ≤ S.length * (n + 1) := by
    calc _ ≤ ∑ _a : Fin S.length, (n + 1) :=
          Finset.sum_le_sum fun a _ ↦ Nat.add_le_add_right (hterm a) 1
      _ = S.length * (n + 1) := by simp
  have hmul : S.length * (n + 1) ≤ 2 ^ n * (n + 1) := Nat.mul_le_mul_right _ hSlen
  have htot := hsum.trans hmul
  omega

private theorem depth_exactDNFFormula_le {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (exactDNFFormula f).depth ≤ 3 := by
  set S : List (Fin n → Bool) := (Finset.univ.filter fun y ↦ f y = true).toList
  have hlit : ∀ (b : Bool) (i : Fin n),
      (if b = true then Formula.input i
       else Formula.gate Unbounded.Op.not fun _ ↦ Formula.input i :
        Formula Unbounded.signature n).depth ≤ 1 := by
    intro b i
    cases b <;> simp
  change (Finset.univ.sup fun a : Fin S.length ↦
      (Finset.univ.sup fun i : Fin n ↦
        (if S[a] i = true then Formula.input i
         else Formula.gate Unbounded.Op.not fun _ ↦ Formula.input i :
          Formula Unbounded.signature n).depth) + 1) + 1 ≤ 3
  have hinner : ∀ a : Fin S.length,
      (Finset.univ.sup fun i : Fin n ↦
        (if S[a] i = true then Formula.input i
         else Formula.gate Unbounded.Op.not fun _ ↦ Formula.input i :
          Formula Unbounded.signature n).depth) + 1 ≤ 2 := by
    intro a
    have hs : (Finset.univ.sup fun i : Fin n ↦
        (if S[a] i = true then Formula.input i
         else Formula.gate Unbounded.Op.not fun _ ↦ Formula.input i :
          Formula Unbounded.signature n).depth) ≤ 1 :=
      Finset.sup_le fun i _ ↦ hlit _ i
    omega
  exact Nat.add_le_add_right (Finset.sup_le fun a _ ↦ hinner a) 1

/-- Number of `k`-tuples in `Fin n` all hitting `S : Finset (Fin n)` is `S.card ^ k`. -/
private theorem card_tuples_in_finset {n k : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter fun u : Fin k → Fin n ↦ ∀ c : Fin k, u c ∈ S).card = S.card ^ k := by
  have heq : (Finset.univ.filter fun u : Fin k → Fin n ↦ ∀ c : Fin k, u c ∈ S) =
      Fintype.piFinset (fun _ : Fin k ↦ S) := by
    ext u
    simp [Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset_const]

/-- Counting lemma for an `OR`-of-`AND`s failing (evaluating to `false`) on `x`. -/
private theorem card_or_and_false {n r k : ℕ} (x : Fin n → Bool) :
    let wt := (Finset.univ.filter fun i : Fin n ↦ x i = true).card
    (Finset.univ.filter fun v : Fin r → Fin k → Fin n ↦
      ¬ ∃ b : Fin r, ∀ c : Fin k, x (v b c) = true).card =
      (n ^ k - wt ^ k) ^ r := by
  intro wt
  let G : Finset (Fin k → Fin n) := Finset.univ.filter fun u ↦ ¬ ∀ c : Fin k, x (u c) = true
  have hGcard : G.card = n ^ k - wt ^ k := by
    have hgood : (Finset.univ.filter fun u : Fin k → Fin n ↦ ∀ c : Fin k, x (u c) = true).card =
        wt ^ k := by
      simpa [wt] using
        card_tuples_in_finset (k := k) (Finset.univ.filter fun i : Fin n ↦ x i = true)
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k → Fin n))) (p := fun u ↦ ∀ c : Fin k, x (u c) = true)
    simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const] at htot
    rw [hgood] at htot
    dsimp only [G]
    omega
  have heq : (Finset.univ.filter fun v : Fin r → Fin k → Fin n ↦
      ¬ ∃ b : Fin r, ∀ c : Fin k, x (v b c) = true) =
      Fintype.piFinset (fun _ : Fin r ↦ G) := by
    ext v
    simp [G, Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset_const, hGcard]

/-- Counting lemma for `AND`-of-`OR`-of-`AND`s evaluating to `true` on `x`. -/
private theorem card_and_or_and_true {n m r k : ℕ} (x : Fin n → Bool) :
    let wt := (Finset.univ.filter fun i : Fin n ↦ x i = true).card
    (Finset.univ.filter fun w : Fin m → Fin r → Fin k → Fin n ↦
      ∀ a : Fin m, ∃ b : Fin r, ∀ c : Fin k, x (w a b c) = true).card =
      ((n ^ k) ^ r - (n ^ k - wt ^ k) ^ r) ^ m := by
  intro wt
  let H : Finset (Fin r → Fin k → Fin n) :=
    Finset.univ.filter fun v ↦ ∃ b : Fin r, ∀ c : Fin k, x (v b c) = true
  have hHcard : H.card = (n ^ k) ^ r - (n ^ k - wt ^ k) ^ r := by
    have hbad := card_or_and_false (r := r) (k := k) x
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin r → Fin k → Fin n)))
      (p := fun v ↦ ∃ b : Fin r, ∀ c : Fin k, x (v b c) = true)
    have hcard_univ : (Finset.univ : Finset (Fin r → Fin k → Fin n)).card = (n ^ k) ^ r := by
      simp [Fintype.card_pi]
    rw [hcard_univ] at htot
    dsimp only at hbad
    rw [hbad] at htot
    exact Nat.eq_sub_of_add_eq htot
  have heq : (Finset.univ.filter fun w : Fin m → Fin r → Fin k → Fin n ↦
      ∀ a : Fin m, ∃ b : Fin r, ∀ c : Fin k, x (w a b c) = true) =
      Fintype.piFinset (fun _ : Fin m ↦ H) := by
    ext w
    simp [H, Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset_const, hHcard]

/-- Elementary inequality: `2 * n * (3 / 4)^n < 1 / 4` for all `n ≥ 20`. -/
private theorem two_mul_three_fourths_pow_lt {n : ℕ} (hn : 20 ≤ n) :
    2 * (n : ℝ) * ((3 / 4 : ℝ) ^ n) < 1 / 4 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hmR : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hstep : 2 * ((m + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (m + 1) ≤
        2 * (m : ℝ) * (3 / 4 : ℝ) ^ m := by
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      have hpos : 0 ≤ (3 / 4 : ℝ) ^ m := by positivity
      have hlin : 2 * ((m : ℝ) + 1) * (3 / 4 : ℝ) ≤ 2 * (m : ℝ) := by linarith
      nlinarith
    exact lt_of_le_of_lt hstep ih

/-- Elementary inequality: `1 - (1 - p)^r ≤ r * p` for `0 ≤ p ≤ 1`. -/
private theorem one_sub_one_sub_pow_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    1 - (1 - p) ^ r ≤ (r : ℝ) * p := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : 0 ≤ (1 - p) ^ r := pow_nonneg (by linarith) r
    have h2 : (1 - p) ^ r ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith

/-- For every `n ≥ 20`, there exists a depth-3 `AND-OR-AND` circuit of size `≤ 24 n^3 + 4 n + 1`
computing approximate majority on `BitString n`. -/
private theorem exists_approxMaj_formula_large {n : ℕ} (hn : 20 ≤ n) :
    ∃ F : Formula Unbounded.signature n,
      F.depth ≤ 3 ∧ F.size ≤ 24 * n ^ 3 + 4 * n + 1 ∧
      ∀ x : Fin n → Bool,
        let wt := (Finset.univ.filter fun i : Fin n ↦ x i = true).card
        (2 * n ≤ 3 * wt → F.eval Unbounded.interpretation x = true) ∧
        (3 * wt ≤ n → F.eval Unbounded.interpretation x = false) := by
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let k : ℕ := Nat.clog 2 (6 * n)
  have hk_ge : 6 * n ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) (6 * n)
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk_ge
    omega
  have hk_le : 2 ^ k < 12 * n := by
    have hlt : 2 ^ (k - 1) < 6 * n := Nat.pow_pred_clog_lt_self 2 (show 1 < 6 * n by omega)
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    omega
  let r : ℕ := Nat.ceil ((n : ℝ) * (3 / 2 : ℝ) ^ k)
  let m : ℕ := 2 * n
  have hr_le : r ≤ 12 * n ^ 2 := by
    have h32 : (3 / 2 : ℝ) ^ k ≤ (2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h2k : ((2 : ℝ) ^ k) ≤ (12 * n : ℝ) := by
      have : (2 ^ k : ℝ) ≤ ((12 * n : ℕ) : ℝ) := by exact_mod_cast le_of_lt hk_le
      simpa using this
    have hprod : (n : ℝ) * (3 / 2 : ℝ) ^ k ≤ ((12 * n ^ 2 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact Nat.ceil_le.mpr hprod
  let Ω := Fin m → Fin r → Fin k → Fin n
  have hΩ_card : (Fintype.card Ω : ℝ) = (((n : ℝ) ^ k) ^ r) ^ m := by
    simp [Ω, Fintype.card_pi]
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    rw [hΩ_card]
    positivity
  let badHigh (x : Fin n → Bool) : Finset Ω :=
    Finset.univ.filter fun w ↦ ¬ (∀ a : Fin m, ∃ b : Fin r, ∀ c : Fin k, x (w a b c) = true)
  let badLow (x : Fin n → Bool) : Finset Ω :=
    Finset.univ.filter fun w ↦ ∀ a : Fin m, ∃ b : Fin r, ∀ c : Fin k, x (w a b c) = true
  let isHigh (x : Fin n → Bool) : Prop :=
    2 * n ≤ 3 * (Finset.univ.filter fun i : Fin n ↦ x i = true).card
  let isLow (x : Fin n → Bool) : Prop :=
    3 * (Finset.univ.filter fun i : Fin n ↦ x i = true).card ≤ n
  classical
  -- Step 1: Bound `badHigh` for each high-weight input `x`
  have hbadHigh_bound : ∀ x : Fin n → Bool, isHigh x →
      ((badHigh x).card : ℝ) / (Fintype.card Ω : ℝ) ≤ (2 * (n : ℝ)) * Real.exp (-(n : ℝ)) := by
    intro x hx
    set wt := (Finset.univ.filter fun i : Fin n ↦ x i = true).card
    have hwt_le : wt ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hp_ge : (2 / 3 : ℝ) ≤ (wt : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hnR]
      have : (2 * n : ℝ) ≤ (3 * wt : ℝ) := by exact_mod_cast hx
      linarith
    have hsub : (badHigh x) ⊆ Finset.biUnion Finset.univ fun a : Fin m ↦
        Finset.univ.filter fun w : Ω ↦ ¬ ∃ b : Fin r, ∀ c : Fin k, x (w a b c) = true := by
      intro w hw
      simp only [badHigh, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hw
      obtain ⟨a, ha⟩ := hw
      exact Finset.mem_biUnion.mpr
        ⟨a, Finset.mem_univ a, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ha⟩⟩
    have hcard_one : ∀ a : Fin m,
        ((Finset.univ.filter fun w : Ω ↦
          ¬ ∃ b : Fin r, ∀ c : Fin k, x (w a b c) = true).card : ℝ) / (Fintype.card Ω : ℝ) =
        (1 - ((wt : ℝ) / (n : ℝ)) ^ k) ^ r := by
      intro a
      let S_a : Finset (Fin r → Fin k → Fin n) :=
        Finset.univ.filter fun v ↦ ¬ ∃ b : Fin r, ∀ c : Fin k, x (v b c) = true
      have heq : (Finset.univ.filter fun w : Ω ↦
          ¬ ∃ b : Fin r, ∀ c : Fin k, x (w a b c) = true) =
          Fintype.piFinset (fun a' : Fin m ↦ if a' = a then S_a else Finset.univ) := by
        ext w
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        simp only [Finset.mem_univ, true_and]
        constructor
        · intro h a'
          split_ifs with ha'
          · subst ha'; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          · exact Finset.mem_univ _
        · intro h
          have ha := h a
          simp only [↓reduceIte, S_a, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          exact ha
      rw [heq, Fintype.card_piFinset]
      have hprod : (∏ a' : Fin m,
          ((if a' = a then S_a else Finset.univ).card : ℝ)) =
          (S_a.card : ℝ) * (((n : ℝ) ^ k) ^ r) ^ (m - 1) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
        simp only [↓reduceIte]
        congr 1
        have hcongr : ∀ a' ∈ Finset.univ.erase a,
            ((if a' = a then S_a else Finset.univ).card : ℝ) = ((n : ℝ) ^ k) ^ r := by
          intro a' ha'
          have hne : a' ≠ a := (Finset.mem_erase.mp ha').1
          simp [hne, Fintype.card_pi]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      rw [Nat.cast_prod, hprod, hΩ_card]
      have hpow_m : (((n : ℝ) ^ k) ^ r) ^ m =
          (((n : ℝ) ^ k) ^ r) * (((n : ℝ) ^ k) ^ r) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      rw [hpow_m, mul_div_mul_right _ _ (by positivity)]
      have hSa : (S_a.card : ℝ) = ((n : ℝ) ^ k - (wt : ℝ) ^ k) ^ r := by
        have hnat := card_or_and_false (r := r) (k := k) x
        have hle : wt ^ k ≤ n ^ k := Nat.pow_le_pow_left hwt_le k
        have hcast : ((n ^ k - wt ^ k : ℕ) : ℝ) = (n : ℝ) ^ k - (wt : ℝ) ^ k := by
          rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
        dsimp only [S_a]
        rw [hnat, Nat.cast_pow, hcast]
      rw [hSa, ← div_pow, sub_div, div_self (by positivity), div_pow]
    have hunion : ((badHigh x).card : ℝ) / (Fintype.card Ω : ℝ) ≤
        (m : ℝ) * (1 - ((wt : ℝ) / (n : ℝ)) ^ k) ^ r := by
      have h1 : (badHigh x).card ≤ ∑ a : Fin m,
          (Finset.univ.filter fun w : Ω ↦
            ¬ ∃ b : Fin r, ∀ c : Fin k, x (w a b c) = true).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h2 : ((badHigh x).card : ℝ) / (Fintype.card Ω : ℝ) ≤
          ∑ a : Fin m, ((Finset.univ.filter fun w : Ω ↦
            ¬ ∃ b : Fin r, ∀ c : Fin k, x (w a b c) = true).card : ℝ) / (Fintype.card Ω : ℝ) := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (le_of_lt hΩ_pos)
      calc _ ≤ ∑ _a : Fin m, (1 - ((wt : ℝ) / (n : ℝ)) ^ k) ^ r := by
            have hsum_eq : (∑ a : Fin m, ((Finset.univ.filter fun w : Ω ↦
                ¬ ∃ b : Fin r, ∀ c : Fin k, x (w a b c) = true).card : ℝ) / (Fintype.card Ω : ℝ)) =
                ∑ _a : Fin m, (1 - ((wt : ℝ) / (n : ℝ)) ^ k) ^ r :=
              Finset.sum_congr rfl fun a _ ↦ hcard_one a
            rwa [← hsum_eq]
        _ = (m : ℝ) * (1 - ((wt : ℝ) / (n : ℝ)) ^ k) ^ r := by simp
    have hpow_le : (1 - ((wt : ℝ) / (n : ℝ)) ^ k) ^ r ≤ Real.exp (-(n : ℝ)) := by
      have hpk : (2 / 3 : ℝ) ^ k ≤ ((wt : ℝ) / (n : ℝ)) ^ k :=
        pow_le_pow_left₀ (by norm_num) hp_ge k
      have hwt_div_le : ((wt : ℝ) / (n : ℝ)) ^ k ≤ 1 :=
        pow_le_one₀ (by positivity) ((div_le_one hnR).2 (by exact_mod_cast hwt_le))
      have h1 : 1 - ((wt : ℝ) / (n : ℝ)) ^ k ≤ 1 - (2 / 3 : ℝ) ^ k := by linarith
      have h2 : 1 - (2 / 3 : ℝ) ^ k ≤ Real.exp (-((2 / 3 : ℝ) ^ k)) := by
        linarith [Real.add_one_le_exp (-((2 / 3 : ℝ) ^ k))]
      have h3 : (1 - ((wt : ℝ) / (n : ℝ)) ^ k) ^ r ≤ (Real.exp (-((2 / 3 : ℝ) ^ k))) ^ r :=
        pow_le_pow_left₀ (by linarith) (h1.trans h2) r
      rw [← Real.exp_nat_mul] at h3
      have hr_ge : (n : ℝ) * (3 / 2 : ℝ) ^ k ≤ (r : ℝ) := Nat.le_ceil _
      have hr_mul : (n : ℝ) ≤ (r : ℝ) * (2 / 3 : ℝ) ^ k := by
        have hinv : (3 / 2 : ℝ) ^ k * (2 / 3 : ℝ) ^ k = 1 := by
          rw [← mul_pow]; norm_num
        nlinarith [pow_pos (show (0 : ℝ) < 2 / 3 by norm_num) k]
      exact h3.trans (Real.exp_le_exp.mpr (by linarith))
    have hm_eq : (m : ℝ) = 2 * (n : ℝ) := by simp [m]
    rw [← hm_eq]
    exact hunion.trans (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg m))
  -- Step 2: Bound `badLow` for each low-weight input `x`
  have hbadLow_bound : ∀ x : Fin n → Bool, isLow x →
      ((badLow x).card : ℝ) / (Fintype.card Ω : ℝ) ≤ (1 / 16 : ℝ) ^ n := by
    intro x hx
    set wt := (Finset.univ.filter fun i : Fin n ↦ x i = true).card
    have hwt_le : wt ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hp_le : (wt : ℝ) / (n : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hnR (by norm_num)]
      have : (3 * wt : ℝ) ≤ (n : ℝ) := by exact_mod_cast hx
      linarith
    have hcard_eq : ((badLow x).card : ℝ) / (Fintype.card Ω : ℝ) =
        (1 - (1 - ((wt : ℝ) / (n : ℝ)) ^ k) ^ r) ^ m := by
      have hnat := card_and_or_and_true (m := m) (r := r) (k := k) x
      have hle1 : wt ^ k ≤ n ^ k := Nat.pow_le_pow_left hwt_le k
      have hle2 : (n ^ k - wt ^ k) ^ r ≤ (n ^ k) ^ r := Nat.pow_le_pow_left (Nat.sub_le _ _) r
      have hcast1 : ((n ^ k - wt ^ k : ℕ) : ℝ) = (n : ℝ) ^ k - (wt : ℝ) ^ k := by
        rw [Nat.cast_sub hle1, Nat.cast_pow, Nat.cast_pow]
      have hcast2 : (((n ^ k) ^ r - (n ^ k - wt ^ k) ^ r : ℕ) : ℝ) =
          ((n : ℝ) ^ k) ^ r - ((n : ℝ) ^ k - (wt : ℝ) ^ k) ^ r := by
        rw [Nat.cast_sub hle2, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, hcast1]
      dsimp only [badLow]
      rw [hnat, hΩ_card, Nat.cast_pow, hcast2, ← div_pow, sub_div, div_self (by positivity),
        ← div_pow, sub_div, div_self (by positivity), div_pow]
    rw [hcard_eq]
    have hinner : 1 - (1 - ((wt : ℝ) / (n : ℝ)) ^ k) ^ r ≤ 1 / 4 := by
      have hstep1 := one_sub_one_sub_pow_le (p := ((wt : ℝ) / (n : ℝ)) ^ k)
        (by positivity) (pow_le_one₀ (by positivity) (by linarith)) r
      have hpk : ((wt : ℝ) / (n : ℝ)) ^ k ≤ (1 / 3 : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) hp_le k
      have hr_lt : (r : ℝ) < (n : ℝ) * (3 / 2 : ℝ) ^ k + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hprod1 : ((n : ℝ) * (3 / 2 : ℝ) ^ k + 1) * (1 / 3 : ℝ) ^ k =
          (n : ℝ) / (2 : ℝ) ^ k + (1 / 3 : ℝ) ^ k := by
        have h32 : (3 / 2 : ℝ) ^ k * (1 / 3 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
          rw [← mul_pow]; norm_num
        rw [add_mul, mul_assoc, h32, one_mul, one_div, inv_pow, ← div_eq_mul_inv]
      have h2k_ge : (6 * n : ℝ) ≤ (2 : ℝ) ^ k := by
        have : ((6 * n : ℕ) : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast hk_ge
        simpa using this
      have hterm1 : (n : ℝ) / (2 : ℝ) ^ k ≤ 1 / 6 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h3k_ge : (120 : ℝ) ≤ (3 : ℝ) ^ k := by
        have h23 : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
        have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hterm2 : (1 / 3 : ℝ) ^ k ≤ 1 / 120 := by
        rw [one_div, inv_pow, one_div]
        exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr h3k_ge
      have hr_mul : (r : ℝ) * ((wt : ℝ) / (n : ℝ)) ^ k ≤
          ((n : ℝ) * (3 / 2 : ℝ) ^ k + 1) * (1 / 3 : ℝ) ^ k :=
        mul_le_mul (le_of_lt hr_lt) hpk (by positivity) (by positivity)
      linarith
    have hnonneg : 0 ≤ 1 - (1 - ((wt : ℝ) / (n : ℝ)) ^ k) ^ r := by
      have hpk1 : ((wt : ℝ) / (n : ℝ)) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      have hpow1 : (1 - ((wt : ℝ) / (n : ℝ)) ^ k) ^ r ≤ 1 := by
        have hp0 : (0 : ℝ) ≤ ((wt : ℝ) / (n : ℝ)) ^ k := by positivity
        exact pow_le_one₀ (by linarith) (by linarith)
      linarith
    calc (1 - (1 - ((wt : ℝ) / (n : ℝ)) ^ k) ^ r) ^ m
      _ ≤ (1 / 4 : ℝ) ^ m := pow_le_pow_left₀ hnonneg hinner m
      _ = (1 / 16 : ℝ) ^ n := by
        dsimp only [m]
        rw [pow_mul]
        norm_num
  -- Step 3: Union bound over all `2^n` inputs
  let allBad : Finset Ω :=
    (Finset.univ.filter isHigh).biUnion badHigh ∪ (Finset.univ.filter isLow).biUnion badLow
  have hallBad_lt : (allBad.card : ℝ) < (Fintype.card Ω : ℝ) := by
    have hcard_le : (allBad.card : ℝ) ≤
        (∑ x ∈ Finset.univ.filter isHigh, ((badHigh x).card : ℝ)) +
        (∑ x ∈ Finset.univ.filter isLow, ((badLow x).card : ℝ)) := by
      have hnat : allBad.card ≤
          (∑ x ∈ Finset.univ.filter isHigh, (badHigh x).card) +
          (∑ x ∈ Finset.univ.filter isLow, (badLow x).card) :=
        (Finset.card_union_le _ _).trans
          (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
      exact_mod_cast hnat
    have hdiv : (allBad.card : ℝ) / (Fintype.card Ω : ℝ) < 1 := by
      have h1 : (∑ x ∈ Finset.univ.filter isHigh,
          ((badHigh x).card : ℝ) / (Fintype.card Ω : ℝ)) < 1 / 4 := by
        calc _ ≤ ∑ _x ∈ Finset.univ.filter isHigh, (2 * (n : ℝ)) * Real.exp (-(n : ℝ)) :=
              Finset.sum_le_sum fun x hx ↦ hbadHigh_bound x (Finset.mem_filter.mp hx).2
          _ ≤ (2 : ℝ) ^ n * ((2 * (n : ℝ)) * Real.exp (-(n : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcl : ((Finset.univ.filter isHigh).card : ℝ) ≤ (2 : ℝ) ^ n := by
                have := (Finset.card_le_univ (Finset.univ.filter isHigh)).trans_eq
                  (show (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n by simp)
                exact_mod_cast this
              exact mul_le_mul_of_nonneg_right hcl (by positivity)
          _ = 2 * (n : ℝ) * (2 / Real.exp 1) ^ n := by
              rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg, ← div_eq_mul_inv]
              ring
          _ ≤ 2 * (n : ℝ) * (3 / 4 : ℝ) ^ n := by
              have hexp : (8 / 3 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have h2e : 2 / Real.exp 1 ≤ 3 / 4 := by
                rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
                linarith
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) h2e n) (by positivity)
          _ < 1 / 4 := two_mul_three_fourths_pow_lt hn
      have h2 : (∑ x ∈ Finset.univ.filter isLow,
          ((badLow x).card : ℝ) / (Fintype.card Ω : ℝ)) < 1 / 4 := by
        calc _ ≤ ∑ _x ∈ Finset.univ.filter isLow, (1 / 16 : ℝ) ^ n :=
              Finset.sum_le_sum fun x hx ↦ hbadLow_bound x (Finset.mem_filter.mp hx).2
          _ ≤ (2 : ℝ) ^ n * (1 / 16 : ℝ) ^ n := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcl : ((Finset.univ.filter isLow).card : ℝ) ≤ (2 : ℝ) ^ n := by
                have := (Finset.card_le_univ (Finset.univ.filter isLow)).trans_eq
                  (show (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n by simp)
                exact_mod_cast this
              exact mul_le_mul_of_nonneg_right hcl (by positivity)
          _ = (1 / 8 : ℝ) ^ n := by rw [← mul_pow]; norm_num
          _ ≤ (1 / 8 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ < 1 / 4 := by norm_num
      have h3 : (allBad.card : ℝ) / (Fintype.card Ω : ℝ) ≤
          (∑ x ∈ Finset.univ.filter isHigh, ((badHigh x).card : ℝ) / (Fintype.card Ω : ℝ)) +
          (∑ x ∈ Finset.univ.filter isLow, ((badLow x).card : ℝ) / (Fintype.card Ω : ℝ)) := by
        rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
        exact div_le_div_of_nonneg_right hcard_le (le_of_lt hΩ_pos)
      linarith
    exact (div_lt_one hΩ_pos).mp hdiv
  have hallBad_lt_nat : allBad.card < (Finset.univ : Finset Ω).card := by
    rw [Finset.card_univ]
    exact_mod_cast hallBad_lt
  obtain ⟨w, -, hw_good⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_lt_nat
  refine ⟨andOrAndFormula w, depth_andOrAndFormula_le w, ?_, ?_⟩
  · rw [size_andOrAndFormula]
    have : m * r ≤ 2 * n * (12 * n ^ 2) := Nat.mul_le_mul_left _ hr_le
    dsimp only [m] at this ⊢
    nlinarith
  · intro x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [eval_andOrAndFormula, decide_eq_true_eq]
      by_contra hbad
      exact hw_good (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, hbad⟩⟩))
    · rw [eval_andOrAndFormula, decide_eq_false_iff_not]
      intro hbad
      exact hw_good (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, hbad⟩⟩))

/-- **Ajtai's Theorem (1983, `main.tex:296-297`)**: There exists a language `L ⊆ {0, 1}^+` in
`Cslib.Circuits.Boolean.AC0` satisfying the approximate majority promise (`IsApproxMajority L`). -/
theorem exists_ac0_approxMajority :
    ∃ L : _root_.Language Bool, ([] ∉ L) ∧ L ∈ AC0 ∧ IsApproxMajority L := by
  classical
  have hF : ∀ n : ℕ, ∃ F : Formula Unbounded.signature n,
      F.depth ≤ 3 ∧ F.size ≤ 24 * n ^ 3 + 4 * n + 2 ^ 20 * 21 + 1 ∧
      (n = 0 → ∀ x, F.eval Unbounded.interpretation x = false) ∧
      (0 < n → ∀ x : Fin n → Bool,
        let wt := (Finset.univ.filter fun i : Fin n ↦ x i = true).card
        (2 * n ≤ 3 * wt → F.eval Unbounded.interpretation x = true) ∧
        (3 * wt ≤ n → F.eval Unbounded.interpretation x = false)) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨.gate (.or 0) Fin.elim0, by simp, by simp, ?_, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
      intro x; simp
    · by_cases hn20 : 20 ≤ n
      · obtain ⟨F, hd, hs, hspec⟩ := exists_approxMaj_formula_large hn20
        exact ⟨F, hd, by omega, fun h ↦ absurd h hn0, fun _ ↦ hspec⟩
      · let f : (Fin n → Bool) → Bool := fun x ↦
          decide (2 * n ≤ 3 * (Finset.univ.filter fun i : Fin n ↦ x i = true).card)
        refine ⟨exactDNFFormula f, depth_exactDNFFormula_le f, ?_, fun h ↦ absurd h hn0, ?_⟩
        · have h2n : 2 ^ n ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h1 : 1 + 2 ^ n * (n + 1) ≤ 1 + 2 ^ 20 * 21 := by
            have : 2 ^ n * (n + 1) ≤ 2 ^ 20 * 21 := Nat.mul_le_mul h2n (by omega)
            omega
          exact (size_exactDNFFormula_le f).trans (by omega)
        · intro _ x
          rw [eval_exactDNFFormula]
          refine ⟨fun h ↦ by simp [f, h], fun h ↦ ?_⟩
          simp only [f, decide_eq_false_iff_not]
          omega
  choose F hF_depth hF_size hF_zero hF_pos using hF
  let L : _root_.Language Bool :=
    _root_.Language.ofSlices fun n x ↦ (F n).eval Unbounded.interpretation x
  refine ⟨L, ?_, ?_, ?_⟩
  · intro hnil
    have h0 : L.slice 0 Fin.elim0 = true := by
      simpa [_root_.Language.slice] using hnil
    rw [_root_.Language.slice_ofSlices] at h0
    have := hF_zero 0 rfl Fin.elim0
    rw [this] at h0
    cases h0
  · rw [AC0, ConstDepth.mem_iff]
    refine ⟨3, fun n ↦ 24 * n ^ 3 + 4 * n + 2 ^ 20 * 21 + 1, by fun_prop, fun n ↦ ?_⟩
    refine ⟨(F n).toCircuit, ?_, (Formula.depth_toCircuit_le _).trans (hF_depth n), ?_⟩
    · rw [_root_.Language.slice_ofSlices]
      exact Formula.Computes.toCircuit fun _ ↦ rfl
    · rw [Formula.size_toCircuit]
      exact hF_size n
  · rw [isApproxMajority_iff]
    intro w hw
    have hn : 0 < w.length := List.length_pos_of_ne_nil hw
    let x : Fin w.length → Bool := fun i ↦ w[i]
    have hwt : (Finset.univ.filter fun i : Fin w.length ↦ x i = true).card = w.count true := by
      have hlist : w = List.ofFn x := (List.ofFn_getElem (xs := w)).symm
      conv_rhs => rw [hlist]
      rw [List.count_ofFn]
    have hmem : w ∈ L ↔ (F w.length).eval Unbounded.interpretation x = true := by
      change (F w.length).eval Unbounded.interpretation (fun i ↦ w[i]) = true ↔ _
      rfl
    rw [hmem, ← hwt]
    have ⟨hhi, hlo⟩ := hF_pos w.length hn x
    exact ⟨hhi, fun h htr ↦ by rw [hlo h] at htr; cases htr⟩

end Papers.arxiv_2310_03817
