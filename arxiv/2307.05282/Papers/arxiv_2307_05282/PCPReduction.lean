module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Gerlach, Oyendrila Dobe, Erika
   Ábrahám, Ezio Bartocci, Borzoo Bonakdarpour, "Introducing Asynchronicity to Probabilistic
   Hyperproperties", arXiv:2307.05282, https://arxiv.org/abs/2307.05282. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05282.RatFormulaCoding
public import CslibFrontier.Computability.PostCorrespondence.Basic

/-!
# PCP-to-HyperPCTL Gadget MDP and Base-4 Word Coding

This module constructs the base-4 rational word encoding (`wordVal`, `wordScale`), the gadget
rational MDP `pcpToRatMDP`, and the fixed rational HyperPCTL formula `pcpHyperPCTLFormula` used
to prove Theorem 1 (`main.tex:1009-1014`) in `Undecidability.lean`, together with its
primitive-recursiveness (`primrec_pcpToRatMDP`) and exact Bellman step lemmas.

## Main definitions

* `wordNum`, `wordVal`, `wordScale`: injective base-4 rational coding of binary words.
* `pcpToRatMDP`: primitive-recursive encoding of a binary PCP instance `P` as a `RatMDP`
  over `6 * P.length + 2` states and `3` actions.
* `pcpLockstepNQ`, `pcpBodyNQ`, `pcpHyperPCTLFormula`: fixed rational HyperPCTL reduction formula.

## Main results

* `wordVal_append`, `wordVal_injective`: homomorphic concatenation law and injectivity.
* `primrec_pcpToRatMDP`: primitive recursiveness of `pcpToRatMDP`.
* `pcp_until_prob_pickedStop`, `pcp_until_prob_pickedCont`, `hyperProduct_until_proj`:
  exact single-step probability identities for arbitrary countable-memory schedulers.
-/

public section

namespace Papers.arxiv_2307_05282

open Cslib.PostCorrespondence MeasureTheory

/-! ### Base-4 Rational Word Coding and Primitive-Recursive Fraction Reduction -/

section WordCoding

/-- Base-4 numerator of a binary word (`false ↦ 1`, `true ↦ 2`). -/
def wordNum : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 2 else 1) * 4 ^ w.length + wordNum w

/-- Base-4 rational encoding `wordVal w = wordNum w / 4 ^ |w| ∈ [0, 1)`. -/
def wordVal (w : List Bool) : ℚ :=
  (wordNum w : ℚ) / (4 ^ w.length : ℚ)

/-- Base-4 scaling factor `wordScale w = 1 / 4 ^ |w| ∈ (0, 1]`. -/
def wordScale (w : List Bool) : ℚ :=
  1 / (4 ^ w.length : ℚ)

theorem wordNum_add_one_le (w : List Bool) : wordNum w + 1 ≤ 4 ^ w.length := by
  induction w with
  | nil => simp [wordNum]
  | cons b w ih =>
    simp only [wordNum, List.length_cons, pow_succ]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem wordVal_nil : wordVal [] = 0 := by simp [wordVal, wordNum]

theorem wordVal_cons (b : Bool) (w : List Bool) :
    wordVal (b :: w) = (if b then (2 : ℚ) / 4 else 1 / 4) + (1 / 4) * wordVal w := by
  unfold wordVal
  rw [wordNum]
  simp only [List.length_cons, pow_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h4 : (4 : ℚ) ^ w.length ≠ 0 := pow_ne_zero _ (by norm_num)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_one, one_mul]
    field_simp [h4]
  · simp only [↓reduceIte, Nat.cast_ofNat]
    field_simp [h4]

theorem wordScale_nil : wordScale [] = 1 := by simp [wordScale]

theorem wordScale_cons (b : Bool) (w : List Bool) :
    wordScale (b :: w) = (1 / 4) * wordScale w := by
  unfold wordScale
  simp only [List.length_cons, pow_succ]
  have h4 : (4 : ℚ) ^ w.length ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h4]

theorem wordVal_nonneg (w : List Bool) : 0 ≤ wordVal w := by
  unfold wordVal; positivity

theorem wordScale_pos (w : List Bool) : 0 < wordScale w := by
  unfold wordScale; positivity

theorem wordVal_add_wordScale_le_one (w : List Bool) : wordVal w + wordScale w ≤ 1 := by
  unfold wordVal wordScale
  have h4 : (0 : ℚ) < (4 : ℚ) ^ w.length := by positivity
  rw [← add_div, div_le_one h4]
  exact_mod_cast wordNum_add_one_le w

theorem wordVal_lt_one (w : List Bool) : wordVal w < 1 := by
  linarith [wordVal_add_wordScale_le_one w, wordScale_pos w]

theorem wordVal_append (u v : List Bool) :
    wordVal (u ++ v) = wordVal u + wordScale u * wordVal v := by
  induction u with
  | nil => simp [wordVal_nil, wordScale_nil]
  | cons b u ih =>
    simp only [List.cons_append, wordVal_cons, wordScale_cons, ih]
    ring

theorem wordVal_injective : Function.Injective wordVal := by
  intro u
  induction u with
  | nil =>
    intro v hv
    cases v with
    | nil => rfl
    | cons b v =>
      rw [wordVal_nil, wordVal_cons] at hv
      have hnn := wordVal_nonneg v
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hv <;> linarith
  | cons b₁ u ih =>
    intro v hv
    cases v with
    | nil =>
      rw [wordVal_nil, wordVal_cons] at hv
      have hnn := wordVal_nonneg u
      cases b₁ <;> simp only [↓reduceIte, Bool.false_eq_true] at hv <;> linarith
    | cons b₂ v =>
      rw [wordVal_cons, wordVal_cons] at hv
      have hu0 := wordVal_nonneg u
      have hu1 := wordVal_lt_one u
      have hv0 := wordVal_nonneg v
      have hv1 := wordVal_lt_one v
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hv <;>
          first | rfl | linarith
      subst hb
      have huv : wordVal u = wordVal v := by
        cases b₁ <;> simp only [↓reduceIte, Bool.false_eq_true] at hv <;> linarith
      rw [ih huv]

private theorem primrec_pow_const (c : ℕ) : Primrec (fun k : ℕ => c ^ k) := by
  have h : Primrec (fun k : ℕ => (fun x : ℕ => c * x)^[k] 1) :=
    Primrec.nat_iterate Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const c) Primrec.snd).to₂
  exact h.of_eq fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ']

/-- Iteratively strip common factors of `2` from `(a, b)`. -/
private def stripTwos : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | s + 1, p => if p.1 % 2 = 0 ∧ p.2 % 2 = 0 then stripTwos s (p.1 / 2, p.2 / 2) else p

private theorem stripTwos_spec :
    ∀ (m a : ℕ),
      let r := stripTwos m (a, 2 ^ m)
      0 < r.2 ∧ Nat.Coprime r.1 r.2 ∧ r.1 * 2 ^ m = a * r.2
  | 0, a => by simp [stripTwos]
  | m + 1, a => by
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    have hmod2 : 2 ^ (m + 1) % 2 = 0 := by rw [hpow]; omega
    have hdiv2 : 2 ^ (m + 1) / 2 = 2 ^ m := by rw [hpow]; omega
    simp only [stripTwos, hmod2, and_true]
    by_cases ha : a % 2 = 0
    · simp only [ha, ↓reduceIte, hdiv2]
      obtain ⟨hpos, hcop, heq⟩ := stripTwos_spec m (a / 2)
      refine ⟨hpos, hcop, ?_⟩
      have ha2 : 2 * (a / 2) = a := by omega
      calc (stripTwos m (a / 2, 2 ^ m)).1 * 2 ^ (m + 1)
          = 2 * ((stripTwos m (a / 2, 2 ^ m)).1 * 2 ^ m) := by rw [hpow]; ring
        _ = 2 * ((a / 2) * (stripTwos m (a / 2, 2 ^ m)).2) := by rw [heq]
        _ = a * (stripTwos m (a / 2, 2 ^ m)).2 := by rw [← mul_assoc, ha2]
    · simp only [ha, ↓reduceIte]
      refine ⟨by positivity, ?_, trivial⟩
      have h2 : Nat.Coprime a 2 := by
        rw [Nat.coprime_comm]
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 fun h =>
          ha (Nat.mod_eq_zero_of_dvd h)
      exact h2.pow_right (m + 1)

/-- Canonical `RawRat` encoding of `(num : ℚ) / (4 ^ k : ℚ)`. -/
private def rawDivPow4 (num k : ℕ) : RawRat :=
  let r := stripTwos (2 * k) (num, 2 ^ (2 * k))
  ((false, r.1), r.2)

private theorem rawDivPow4_eq_ratToRaw (num k : ℕ) :
    rawDivPow4 num k = ratToRaw ((num : ℚ) / (4 ^ k : ℚ)) := by
  obtain ⟨hpos, hcop, heq⟩ := stripTwos_spec (2 * k) num
  set r := stripTwos (2 * k) (num, 2 ^ (2 * k))
  have hval : validRawRat ((false, r.1), r.2) :=
    (validRawRat_iff _).2 ⟨hpos, fun h => Bool.noConfusion h, hcop⟩
  have hpow4 : (2 ^ (2 * k) : ℕ) = 4 ^ k := by rw [pow_mul]; norm_num
  have hq : rawToRat ((false, r.1), r.2) hval = (num : ℚ) / (4 ^ k : ℚ) := by
    rw [rawToRat_eq_div_of_nonneg ((false, r.1), r.2) hval rfl]
    have hr2 : (r.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hpos)
    have h4 : (4 ^ k : ℚ) ≠ 0 := pow_ne_zero k (by norm_num)
    rw [div_eq_div_iff hr2 h4]
    have hqeq : ((r.1 * 2 ^ (2 * k) : ℕ) : ℚ) = ((num * r.2 : ℕ) : ℚ) := by exact_mod_cast heq
    rw [hpow4] at hqeq
    simpa [Nat.cast_mul, Nat.cast_pow] using hqeq
  have hrt := ratToRaw_rawToRat ((false, r.1), r.2) hval
  rw [hq] at hrt
  exact hrt.symm

private theorem primrec_wordNum : Primrec wordNum := by
  have h := Primrec.list_foldr Primrec.id (Primrec.const (0, 1))
    (Primrec.pair
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp
          (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
            (Primrec.const 2) (Primrec.const 1))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂
  have heq : ∀ w : List Bool,
      w.foldr (fun b (acc : ℕ × ℕ) => ((if b then 2 else 1) * acc.2 + acc.1, 4 * acc.2))
        (0, 1) = (wordNum w, 4 ^ w.length) := by
    intro w
    induction w with
    | nil => rfl
    | cons b tl ih =>
      simp only [List.foldr_cons, ih, wordNum, List.length_cons, pow_succ']
  exact (Primrec.fst.comp h).of_eq fun w => congrArg Prod.fst (heq w)

private theorem primrec_stripTwos : Primrec₂ stripTwos := by
  have hstep : Primrec (fun p : ℕ × ℕ =>
      if p.1 % 2 = 0 ∧ p.2 % 2 = 0 then (p.1 / 2, p.2 / 2) else p) :=
    Primrec.ite
      ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 0)).and
        (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)))
      (Primrec.pair (Primrec.nat_div.comp Primrec.fst (Primrec.const 2))
        (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))
      Primrec.id
  have hit : Primrec (fun z : ℕ × ℕ × ℕ =>
      (fun p : ℕ × ℕ =>
        if p.1 % 2 = 0 ∧ p.2 % 2 = 0 then (p.1 / 2, p.2 / 2) else p)^[z.1] z.2) :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (hstep.comp Primrec.snd).to₂
  exact hit.of_eq fun ⟨s, p⟩ => by
    induction s generalizing p with
    | zero => rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply, stripTwos]
      split_ifs with h
      · exact ih _
      · rw [ih]
        clear ih
        induction s with
        | zero => rfl
        | succ s _ => simp [stripTwos, h]

private theorem primrec_rawDivPow4 : Primrec₂ rawDivPow4 := by
  have h2k : Primrec (fun z : ℕ × ℕ => 2 * z.2) :=
    Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  have hpair : Primrec (fun z : ℕ × ℕ => (z.1, 2 ^ (2 * z.2))) :=
    Primrec.pair Primrec.fst ((primrec_pow_const 2).comp h2k)
  have hst : Primrec (fun z : ℕ × ℕ => stripTwos (2 * z.2) (z.1, 2 ^ (2 * z.2))) :=
    primrec_stripTwos.comp h2k hpair
  exact Primrec.pair (Primrec.pair (Primrec.const false) (Primrec.fst.comp hst))
    (Primrec.snd.comp hst)

end WordCoding

/-! ### PCP Gadget MDP (`pcpToRatMDP`) and Fixed Formula (`pcpHyperPCTLFormula`) -/

section PCPGadget

/-- Transition probability function for `pcpToRatMDP P`. -/
@[expose] def pcpTrans (P : List (Domino Bool)) (s : Fin (6 * P.length + 2)) (a : Fin 3)
    (s' : Fin (6 * P.length + 2)) : ℚ :=
  let k := P.length
  let i := s.1
  let j := s'.1
  if i < k then
    if a.1 = 0 then if j = (i + 1) % k then 1 else 0
    else if a.1 = 1 then if j = k + i then 1 else 0
    else if j = 2 * k + i then 1 else 0
  else if i < 2 * k then
    if a.1 = 0 then
      let w := (P.getD (i - k) ⟨[], []⟩).top
      if j = 6 * k then wordVal w
      else if j = 0 then wordScale w
      else if j = 6 * k + 1 then 1 - wordVal w - wordScale w
      else 0
    else 0
  else if i < 3 * k then
    if a.1 = 0 then
      let w := (P.getD (i - 2 * k) ⟨[], []⟩).top
      if j = 6 * k then wordVal w
      else if j = 6 * k + 1 then 1 - wordVal w
      else 0
    else 0
  else if i < 4 * k then
    let idx := i - 3 * k
    if a.1 = 0 then if j = 3 * k + (idx + 1) % k then 1 else 0
    else if a.1 = 1 then if j = 4 * k + idx then 1 else 0
    else if j = 5 * k + idx then 1 else 0
  else if i < 5 * k then
    if a.1 = 0 then
      let w := (P.getD (i - 4 * k) ⟨[], []⟩).bottom
      if j = 6 * k then wordVal w
      else if j = 3 * k then wordScale w
      else if j = 6 * k + 1 then 1 - wordVal w - wordScale w
      else 0
    else 0
  else if i < 6 * k then
    if a.1 = 0 then
      let w := (P.getD (i - 5 * k) ⟨[], []⟩).bottom
      if j = 6 * k then wordVal w
      else if j = 6 * k + 1 then 1 - wordVal w
      else 0
    else 0
  else
    if a.1 = 0 then if j = i then 1 else 0 else 0

/-- State labeling for `pcpToRatMDP P`:
- `0`: `initT` (`choose(T, 0)`), `1`: `initB` (`choose(B, 0)`),
- `2`: `isChoose`, `3`: `isCont`, `4`: `isStop`, `5`: `isWin`, `6`: `isTerm` (`win` or `lose`). -/
@[expose] def pcpLabels (P : List (Domino Bool)) (s : Fin (6 * P.length + 2)) : List ℕ :=
  let k := P.length
  let i := s.1
  if i < k then if i = 0 then [0, 2] else [2]
  else if i < 2 * k then [3]
  else if i < 3 * k then [4]
  else if i < 4 * k then if i = 3 * k then [1, 2] else [2]
  else if i < 5 * k then [3]
  else if i < 6 * k then [4]
  else if i = 6 * k then [5, 6]
  else [6]

theorem pcpTrans_nonneg (P : List (Domino Bool)) (s : Fin (6 * P.length + 2)) (a : Fin 3)
    (s' : Fin (6 * P.length + 2)) : 0 ≤ pcpTrans P s a s' := by
  unfold pcpTrans; dsimp only
  by_cases h1 : s.1 < P.length
  · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
  · by_cases h2 : s.1 < 2 * P.length
    · simp only [h1, h2, ↓reduceIte]
      split_ifs
      · exact wordVal_nonneg _
      · exact le_of_lt (wordScale_pos _)
      · linarith [wordVal_add_wordScale_le_one (P.getD (s.1 - P.length) ⟨[], []⟩).top]
      · exact le_rfl
      · exact le_rfl
    · by_cases h3 : s.1 < 3 * P.length
      · simp only [h1, h2, h3, ↓reduceIte]
        split_ifs
        · exact wordVal_nonneg _
        · linarith [wordVal_lt_one (P.getD (s.1 - 2 * P.length) ⟨[], []⟩).top]
        · exact le_rfl
        · exact le_rfl
      · by_cases h4 : s.1 < 4 * P.length
        · simp only [h1, h2, h3, h4, ↓reduceIte]; split_ifs <;> norm_num
        · by_cases h5 : s.1 < 5 * P.length
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            split_ifs
            · exact wordVal_nonneg _
            · exact le_of_lt (wordScale_pos _)
            · linarith [wordVal_add_wordScale_le_one (P.getD (s.1 - 4 * P.length) ⟨[], []⟩).bottom]
            · exact le_rfl
            · exact le_rfl
          · by_cases h6 : s.1 < 6 * P.length
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
              split_ifs
              · exact wordVal_nonneg _
              · linarith [wordVal_lt_one (P.getD (s.1 - 5 * P.length) ⟨[], []⟩).bottom]
              · exact le_rfl
              · exact le_rfl
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]; split_ifs <;> norm_num

theorem sum_fin_ite_one {n : ℕ} (c : ℕ) (hc : c < n) :
    (∑ j : Fin n, if j.1 = c then (1 : ℚ) else 0) = 1 := by
  rw [Finset.sum_eq_single ⟨c, hc⟩]
  · simp
  · intro j _ hj
    have hne : j.1 ≠ c := fun h => hj (Fin.ext h)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem sum_fin_three_targets {n : ℕ} (c₁ c₂ c₃ : ℕ)
    (h1 : c₁ < n) (h2 : c₂ < n) (h3 : c₃ < n)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) (v₁ v₂ v₃ : ℚ) :
    (∑ j : Fin n, if j.1 = c₁ then v₁ else if j.1 = c₂ then v₂ else if j.1 = c₃ then v₃ else 0) =
      v₁ + v₂ + v₃ := by
  let S : Finset (Fin n) := {⟨c₁, h1⟩, ⟨c₂, h2⟩, ⟨c₃, h3⟩}
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · have hne12 : (⟨c₁, h1⟩ : Fin n) ≠ ⟨c₂, h2⟩ := fun h => h12 (congrArg Fin.val h)
    have hne13 : (⟨c₁, h1⟩ : Fin n) ≠ ⟨c₃, h3⟩ := fun h => h13 (congrArg Fin.val h)
    have hne23 : (⟨c₂, h2⟩ : Fin n) ≠ ⟨c₃, h3⟩ := fun h => h23 (congrArg Fin.val h)
    simp [S, hne12, hne13, hne23, h12.symm, h13.symm, h23.symm]
    ring
  · intro j _ hj
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hj1 : j.1 ≠ c₁ := fun h => hj.1 (Fin.ext h)
    have hj2 : j.1 ≠ c₂ := fun h => hj.2.1 (Fin.ext h)
    have hj3 : j.1 ≠ c₃ := fun h => hj.2.2 (Fin.ext h)
    simp [hj1, hj2, hj3]

private theorem sum_fin_two_targets {n : ℕ} (c₁ c₂ : ℕ)
    (h1 : c₁ < n) (h2 : c₂ < n) (h12 : c₁ ≠ c₂) (v₁ v₂ : ℚ) :
    (∑ j : Fin n, if j.1 = c₁ then v₁ else if j.1 = c₂ then v₂ else 0) = v₁ + v₂ := by
  let S : Finset (Fin n) := {⟨c₁, h1⟩, ⟨c₂, h2⟩}
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · have hne12 : (⟨c₁, h1⟩ : Fin n) ≠ ⟨c₂, h2⟩ := fun h => h12 (congrArg Fin.val h)
    simp [S, hne12, h12.symm]
  · intro j _ hj
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hj1 : j.1 ≠ c₁ := fun h => hj.1 (Fin.ext h)
    have hj2 : j.1 ≠ c₂ := fun h => hj.2 (Fin.ext h)
    simp [hj1, hj2]

theorem pcpTrans_sum_act_zero (P : List (Domino Bool)) (s : Fin (6 * P.length + 2)) :
    ∑ s' : Fin (6 * P.length + 2), pcpTrans P s 0 s' = 1 := by
  unfold pcpTrans; dsimp only [Fin.val_zero]
  by_cases h1 : s.1 < P.length
  · simp only [h1, ↓reduceIte]
    exact sum_fin_ite_one ((s.1 + 1) % P.length)
      (by have := Nat.mod_lt (s.1 + 1) (by omega : 0 < P.length); omega)
  · by_cases h2 : s.1 < 2 * P.length
    · simp only [h1, h2, ↓reduceIte]
      have hk : 0 < P.length := by omega
      rw [sum_fin_three_targets (6 * P.length) 0 (6 * P.length + 1) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]
      ring
    · by_cases h3 : s.1 < 3 * P.length
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [sum_fin_two_targets (6 * P.length) (6 * P.length + 1) (by omega) (by omega) (by omega)]
        ring
      · by_cases h4 : s.1 < 4 * P.length
        · simp only [h1, h2, h3, h4, ↓reduceIte]
          have hk : 0 < P.length := by omega
          exact sum_fin_ite_one (3 * P.length + (s.1 - 3 * P.length + 1) % P.length)
            (by have := Nat.mod_lt (s.1 - 3 * P.length + 1) hk; omega)
        · by_cases h5 : s.1 < 5 * P.length
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            have hk : 0 < P.length := by omega
            rw [sum_fin_three_targets (6 * P.length) (3 * P.length) (6 * P.length + 1)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
            ring
          · by_cases h6 : s.1 < 6 * P.length
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
              rw [sum_fin_two_targets (6 * P.length) (6 * P.length + 1)
                (by omega) (by omega) (by omega)]
              ring
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
              exact sum_fin_ite_one s.1 s.2

theorem pcpTrans_sum_eq_one_or_zero (P : List (Domino Bool))
    (s : Fin (6 * P.length + 2)) (a : Fin 3) :
    (∑ s' : Fin (6 * P.length + 2), pcpTrans P s a s') = 1 ∨
      (∑ s' : Fin (6 * P.length + 2), pcpTrans P s a s') = 0 := by
  fin_cases a
  · exact Or.inl (pcpTrans_sum_act_zero P s)
  · unfold pcpTrans; dsimp only [Fin.val_one, one_ne_zero]
    by_cases h1 : s.1 < P.length
    · left; simp only [h1, ↓reduceIte]; exact sum_fin_ite_one (P.length + s.1) (by omega)
    · by_cases h2 : s.1 < 2 * P.length
      · right; simp [h1, h2]
      · by_cases h3 : s.1 < 3 * P.length
        · right; simp [h1, h2, h3]
        · by_cases h4 : s.1 < 4 * P.length
          · left; simp only [h1, h2, h3, h4, ↓reduceIte]
            exact sum_fin_ite_one (4 * P.length + (s.1 - 3 * P.length)) (by omega)
          · by_cases h5 : s.1 < 5 * P.length
            · right; simp [h1, h2, h3, h4, h5]
            · by_cases h6 : s.1 < 6 * P.length
              · right; simp [h1, h2, h3, h4, h5, h6]
              · right; simp [h1, h2, h3, h4, h5, h6]
  · unfold pcpTrans; dsimp only [Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    by_cases h1 : s.1 < P.length
    · left; simp only [h1, ↓reduceIte]; exact sum_fin_ite_one (2 * P.length + s.1) (by omega)
    · by_cases h2 : s.1 < 2 * P.length
      · right; simp [h1, h2]
      · by_cases h3 : s.1 < 3 * P.length
        · right; simp [h1, h2, h3]
        · by_cases h4 : s.1 < 4 * P.length
          · left; simp only [h1, h2, h3, h4, ↓reduceIte]
            exact sum_fin_ite_one (5 * P.length + (s.1 - 3 * P.length)) (by omega)
          · by_cases h5 : s.1 < 5 * P.length
            · right; simp [h1, h2, h3, h4, h5]
            · by_cases h6 : s.1 < 6 * P.length
              · right; simp [h1, h2, h3, h4, h5, h6]
              · right; simp [h1, h2, h3, h4, h5, h6]

/-- The rational MDP encoding a binary PCP instance `P`. -/
@[expose] def pcpToRatMDP (P : List (Domino Bool)) : RatMDP where
  nStates := 6 * P.length + 2
  nStates_pos := by omega
  nActs := 3
  nActs_pos := by omega
  labels := pcpLabels P
  trans := pcpTrans P
  trans_nonneg := pcpTrans_nonneg P
  enabled_nonempty s := ⟨0, pcpTrans_sum_act_zero P s⟩
  sum_eq_one_or_zero := pcpTrans_sum_eq_one_or_zero P

/-- View of `(pcpToRatMDP P).toMDP` with explicit state type `Fin (6 * P.length + 2)` and action
type `Fin 3`. -/
def pcpMDP (P : List (Domino Bool)) : MDP (Fin (6 * P.length + 2)) ℕ (Fin 3) :=
  (pcpToRatMDP P).toMDP

theorem pcpMDP_label_iff (P : List (Domino Bool)) (s : Fin (6 * P.length + 2)) (a : ℕ) :
    a ∈ (pcpMDP P).label s ↔ a ∈ pcpLabels P s := by
  unfold pcpMDP; exact RatMDP.toMDP_label (pcpToRatMDP P) s a

theorem pcpMDP_trans (P : List (Domino Bool)) (s : Fin (6 * P.length + 2)) (a : Fin 3)
    (s' : Fin (6 * P.length + 2)) :
    (pcpMDP P).trans s a s' = (pcpTrans P s a s' : ℝ) := by
  unfold pcpMDP; exact RatMDP.toMDP_trans (pcpToRatMDP P) s a s'

theorem hyperPCTLModelChecking_pcp_iff (P : List (Domino Bool)) (φ : RatHyperPCTLFormula ℕ) :
    HyperPCTLModelChecking (pcpToRatMDP P, φ) ↔
      (pcpMDP P).SatisfiesHyperPCTL φ.toHyperPCTL := by
  rw [hyperPCTLModelChecking_iff]; unfold pcpMDP; rfl

/-- Lockstep synchronization invariant: whenever neither execution has terminated (`¬isTerm`),
both executions agree on `isChoose`, `isCont`, and `isStop`. -/
@[expose] def pcpLockstepNQ : RatNQFormula ℕ 2 :=
  let iffF (a : ℕ) : RatNQFormula ℕ 2 :=
    .and (.imp (.atom a 0) (.atom a 1)) (.imp (.atom a 1) (.atom a 0))
  .imp (.and (.not (.atom 6 0)) (.not (.atom 6 1)))
    (.and (iffF 2) (.and (iffF 3) (iffF 4)))

/-- Non-quantified body of the PCP reduction formula. -/
@[expose] def pcpBodyNQ : RatNQFormula ℕ 2 :=
  .and (.atom 0 0) <|
  .and (.atom 1 1) <|
  .and (.rel .eq (.prob (.until .tt (.not pcpLockstepNQ))) (.const 0)) <|
  .and (.rel .gt (.prob (.until .tt (.atom 4 0))) (.const 0)) <|
    .rel .eq (.prob (.until .tt (.atom 5 0))) (.prob (.until .tt (.atom 5 1)))

/-- Fixed rational HyperPCTL formula for the PCP undecidability reduction:
`∃ σ, ∃ s₁(σ), ∃ s₂(σ), initT(s₁) ∧ initB(s₂) ∧ P(F ¬Φ_lockstep) = 0 ∧ P(F isStop₁) > 0 ∧
P(F isWin₁) = P(F isWin₂)`. -/
@[expose] def pcpHyperPCTLFormula : RatHyperPCTLFormula ℕ :=
  .existsSched (.ofState (.existsState 0 (.existsState 0 (.ofNQ pcpBodyNQ))))

/-! ### Sector Characterization Lemmas for `pcpLabels` and `pcpTrans` -/

theorem pcpLabels_mem_five_iff (P : List (Domino Bool)) (s : Fin (6 * P.length + 2)) :
    5 ∈ pcpLabels P s ↔ s.1 = 6 * P.length := by
  unfold pcpLabels; dsimp only
  by_cases h1 : s.1 < P.length
  · simp only [h1, ↓reduceIte]; split_ifs <;> simp <;> omega
  · by_cases h2 : s.1 < 2 * P.length
    · simp only [h1, h2, ↓reduceIte]; simp; omega
    · by_cases h3 : s.1 < 3 * P.length
      · simp only [h1, h2, h3, ↓reduceIte]; simp; omega
      · by_cases h4 : s.1 < 4 * P.length
        · simp only [h1, h2, h3, h4, ↓reduceIte]; split_ifs <;> simp <;> omega
        · by_cases h5 : s.1 < 5 * P.length
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; simp; omega
          · by_cases h6 : s.1 < 6 * P.length
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]; simp; omega
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
              by_cases he : s.1 = 6 * P.length <;> simp [he]

theorem pcpLabels_mem_six_iff (P : List (Domino Bool)) (s : Fin (6 * P.length + 2)) :
    6 ∈ pcpLabels P s ↔ 6 * P.length ≤ s.1 := by
  unfold pcpLabels; dsimp only
  by_cases h1 : s.1 < P.length
  · simp only [h1, ↓reduceIte]; split_ifs <;> simp <;> omega
  · by_cases h2 : s.1 < 2 * P.length
    · simp only [h1, h2, ↓reduceIte]; simp; omega
    · by_cases h3 : s.1 < 3 * P.length
      · simp only [h1, h2, h3, ↓reduceIte]; simp; omega
      · by_cases h4 : s.1 < 4 * P.length
        · simp only [h1, h2, h3, h4, ↓reduceIte]; split_ifs <;> simp <;> omega
        · by_cases h5 : s.1 < 5 * P.length
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; simp; omega
          · by_cases h6 : s.1 < 6 * P.length
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]; simp; omega
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
              split_ifs <;> simp <;> omega

theorem pcpLabels_mem_zero_iff (P : List (Domino Bool)) (s : Fin (6 * P.length + 2)) :
    0 ∈ pcpLabels P s ↔ s.1 = 0 ∧ 0 < P.length := by
  unfold pcpLabels; dsimp only
  by_cases h1 : s.1 < P.length
  · simp only [h1, ↓reduceIte]
    split_ifs with h0
    · simp [h0]; omega
    · simp [h0]
  · simp only [h1, ↓reduceIte]
    have hnot : ¬ (s.1 = 0 ∧ 0 < P.length) := by omega
    simp only [hnot, iff_false]
    split_ifs <;> simp

theorem pcpLabels_mem_one_iff (P : List (Domino Bool)) (s : Fin (6 * P.length + 2)) :
    1 ∈ pcpLabels P s ↔ s.1 = 3 * P.length ∧ 0 < P.length := by
  unfold pcpLabels; dsimp only
  by_cases h1 : s.1 < P.length
  · simp only [h1, ↓reduceIte]; split_ifs <;> simp <;> omega
  · by_cases h2 : s.1 < 2 * P.length
    · simp only [h1, h2, ↓reduceIte]; simp; omega
    · by_cases h3 : s.1 < 3 * P.length
      · simp only [h1, h2, h3, ↓reduceIte]; simp; omega
      · by_cases h4 : s.1 < 4 * P.length
        · simp only [h1, h2, h3, h4, ↓reduceIte]
          split_ifs with h0
          · simp [h0]; omega
          · simp [h0]
        · simp only [h1, h2, h3, h4, ↓reduceIte]
          have hnot : ¬ (s.1 = 3 * P.length ∧ 0 < P.length) := by omega
          simp only [hnot, iff_false]
          split_ifs <;> simp

theorem pcpLabels_mem_two_iff (P : List (Domino Bool)) (s : Fin (6 * P.length + 2)) :
    2 ∈ pcpLabels P s ↔ s.1 < P.length ∨ (3 * P.length ≤ s.1 ∧ s.1 < 4 * P.length) := by
  unfold pcpLabels; dsimp only
  by_cases h1 : s.1 < P.length
  · simp only [h1, ↓reduceIte, true_or, iff_true]; split_ifs <;> simp
  · by_cases h2 : s.1 < 2 * P.length
    · simp only [h1, h2, ↓reduceIte]; simp; omega
    · by_cases h3 : s.1 < 3 * P.length
      · simp only [h1, h2, h3, ↓reduceIte]; simp; omega
      · by_cases h4 : s.1 < 4 * P.length
        · have hge : 3 * P.length ≤ s.1 := by omega
          simp only [h1, h2, h3, h4, hge, and_self, or_true, ↓reduceIte, iff_true]
          split_ifs <;> simp
        · simp only [h1, h2, h3, h4, ↓reduceIte]
          split_ifs <;> simp

theorem pcpLabels_mem_three_iff (P : List (Domino Bool)) (s : Fin (6 * P.length + 2)) :
    3 ∈ pcpLabels P s ↔
      (P.length ≤ s.1 ∧ s.1 < 2 * P.length) ∨ (4 * P.length ≤ s.1 ∧ s.1 < 5 * P.length) := by
  unfold pcpLabels; dsimp only
  by_cases h1 : s.1 < P.length
  · simp only [h1, ↓reduceIte]; split_ifs <;> simp <;> omega
  · by_cases h2 : s.1 < 2 * P.length
    · simp only [h1, h2, ↓reduceIte]; simp; omega
    · by_cases h3 : s.1 < 3 * P.length
      · simp only [h1, h2, h3, ↓reduceIte]; simp; omega
      · by_cases h4 : s.1 < 4 * P.length
        · simp only [h1, h2, h3, h4, ↓reduceIte]; split_ifs <;> simp <;> omega
        · by_cases h5 : s.1 < 5 * P.length
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; simp; omega
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            split_ifs <;> simp

theorem pcpLabels_mem_four_iff (P : List (Domino Bool)) (s : Fin (6 * P.length + 2)) :
    4 ∈ pcpLabels P s ↔
      (2 * P.length ≤ s.1 ∧ s.1 < 3 * P.length) ∨ (5 * P.length ≤ s.1 ∧ s.1 < 6 * P.length) := by
  unfold pcpLabels; dsimp only
  by_cases h1 : s.1 < P.length
  · simp only [h1, ↓reduceIte]; split_ifs <;> simp <;> omega
  · by_cases h2 : s.1 < 2 * P.length
    · simp only [h1, h2, ↓reduceIte]; simp; omega
    · by_cases h3 : s.1 < 3 * P.length
      · simp only [h1, h2, h3, ↓reduceIte]; simp; omega
      · by_cases h4 : s.1 < 4 * P.length
        · simp only [h1, h2, h3, h4, ↓reduceIte]; split_ifs <;> simp <;> omega
        · by_cases h5 : s.1 < 5 * P.length
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; simp; omega
          · by_cases h6 : s.1 < 6 * P.length
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]; simp; omega
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
              split_ifs <;> simp

theorem pcpTrans_of_term (P : List (Domino Bool)) (s s' : Fin (6 * P.length + 2))
    (hs : 6 * P.length ≤ s.1) :
    pcpTrans P s 0 s' = if s'.1 = s.1 then 1 else 0 := by
  unfold pcpTrans
  simp [show ¬ s.1 < P.length by omega, show ¬ s.1 < 2 * P.length by omega,
    show ¬ s.1 < 3 * P.length by omega, show ¬ s.1 < 4 * P.length by omega,
    show ¬ s.1 < 5 * P.length by omega, show ¬ s.1 < 6 * P.length by omega]

theorem pcpTrans_chooseT (P : List (Domino Bool)) (s s' : Fin (6 * P.length + 2)) (a : Fin 3)
    (hs : s.1 < P.length) :
    pcpTrans P s a s' =
      if a.1 = 0 then if s'.1 = (s.1 + 1) % P.length then 1 else 0
      else if a.1 = 1 then if s'.1 = P.length + s.1 then 1 else 0
      else if s'.1 = 2 * P.length + s.1 then 1 else 0 := by
  unfold pcpTrans; simp [hs]

theorem pcpTrans_contT (P : List (Domino Bool)) (s s' : Fin (6 * P.length + 2))
    (hs1 : P.length ≤ s.1) (hs2 : s.1 < 2 * P.length) :
    pcpTrans P s 0 s' =
      let w := (P.getD (s.1 - P.length) ⟨[], []⟩).top
      if s'.1 = 6 * P.length then wordVal w
      else if s'.1 = 0 then wordScale w
      else if s'.1 = 6 * P.length + 1 then 1 - wordVal w - wordScale w
      else 0 := by
  unfold pcpTrans
  have h1 : ¬ s.1 < P.length := by omega
  simp [h1, hs2]

theorem pcpTrans_stopT (P : List (Domino Bool)) (s s' : Fin (6 * P.length + 2))
    (hs1 : 2 * P.length ≤ s.1) (hs2 : s.1 < 3 * P.length) :
    pcpTrans P s 0 s' =
      let w := (P.getD (s.1 - 2 * P.length) ⟨[], []⟩).top
      if s'.1 = 6 * P.length then wordVal w
      else if s'.1 = 6 * P.length + 1 then 1 - wordVal w
      else 0 := by
  unfold pcpTrans
  have h1 : ¬ s.1 < P.length := by omega
  have h2 : ¬ s.1 < 2 * P.length := by omega
  simp [h1, h2, hs2]

theorem pcpTrans_chooseB (P : List (Domino Bool)) (s s' : Fin (6 * P.length + 2)) (a : Fin 3)
    (hs1 : 3 * P.length ≤ s.1) (hs2 : s.1 < 4 * P.length) :
    pcpTrans P s a s' =
      if a.1 = 0 then if s'.1 = 3 * P.length + (s.1 - 3 * P.length + 1) % P.length then 1 else 0
      else if a.1 = 1 then if s'.1 = 4 * P.length + (s.1 - 3 * P.length) then 1 else 0
      else if s'.1 = 5 * P.length + (s.1 - 3 * P.length) then 1 else 0 := by
  unfold pcpTrans
  have h1 : ¬ s.1 < P.length := by omega
  have h2 : ¬ s.1 < 2 * P.length := by omega
  have h3 : ¬ s.1 < 3 * P.length := by omega
  simp [h1, h2, h3, hs2]

theorem pcpTrans_contB (P : List (Domino Bool)) (s s' : Fin (6 * P.length + 2))
    (hs1 : 4 * P.length ≤ s.1) (hs2 : s.1 < 5 * P.length) :
    pcpTrans P s 0 s' =
      let w := (P.getD (s.1 - 4 * P.length) ⟨[], []⟩).bottom
      if s'.1 = 6 * P.length then wordVal w
      else if s'.1 = 3 * P.length then wordScale w
      else if s'.1 = 6 * P.length + 1 then 1 - wordVal w - wordScale w
      else 0 := by
  unfold pcpTrans
  simp [show ¬ s.1 < P.length by omega, show ¬ s.1 < 2 * P.length by omega,
    show ¬ s.1 < 3 * P.length by omega, show ¬ s.1 < 4 * P.length by omega, hs2]

theorem pcpTrans_stopB (P : List (Domino Bool)) (s s' : Fin (6 * P.length + 2))
    (hs1 : 5 * P.length ≤ s.1) (hs2 : s.1 < 6 * P.length) :
    pcpTrans P s 0 s' =
      let w := (P.getD (s.1 - 5 * P.length) ⟨[], []⟩).bottom
      if s'.1 = 6 * P.length then wordVal w
      else if s'.1 = 6 * P.length + 1 then 1 - wordVal w
      else 0 := by
  unfold pcpTrans
  simp [show ¬ s.1 < P.length by omega, show ¬ s.1 < 2 * P.length by omega,
    show ¬ s.1 < 3 * P.length by omega, show ¬ s.1 < 4 * P.length by omega,
    show ¬ s.1 < 5 * P.length by omega, hs2]

theorem DTMC.satNQ_pcpLockstepNQ_iff {Ω : Type*} (D : DTMC Ω ((_ : Fin 2) × ℕ)) (y : Ω) :
    D.satNQ y pcpLockstepNQ.toNQ ↔
      ((¬ (⟨0, 6⟩ ∈ D.label y) ∧ ¬ (⟨1, 6⟩ ∈ D.label y)) →
        ((⟨0, 2⟩ ∈ D.label y ↔ ⟨1, 2⟩ ∈ D.label y) ∧
         (⟨0, 3⟩ ∈ D.label y ↔ ⟨1, 3⟩ ∈ D.label y) ∧
         (⟨0, 4⟩ ∈ D.label y ↔ ⟨1, 4⟩ ∈ D.label y))) := by
  simp only [pcpLockstepNQ, RatNQFormula.toNQ_imp, RatNQFormula.toNQ_and, RatNQFormula.toNQ_not,
    RatNQFormula.toNQ_atom, DTMC.satNQ_imp, DTMC.satNQ_and, DTMC.satNQ_not, DTMC.satNQ_atom]
  tauto

theorem DTMC.satNQ_pcpBodyNQ_iff {Ω : Type*} (D : DTMC Ω ((_ : Fin 2) × ℕ)) (y : Ω) :
    D.satNQ y pcpBodyNQ.toNQ ↔
      (⟨0, 0⟩ ∈ D.label y ∧
       ⟨1, 1⟩ ∈ D.label y ∧
       D.pathProb y (DTMC.untilEvent (fun _ => True) (fun z => ¬ D.satNQ z pcpLockstepNQ.toNQ)) =
         0 ∧
       0 < D.pathProb y (DTMC.untilEvent (fun _ => True) (fun z => ⟨0, 4⟩ ∈ D.label z)) ∧
       D.pathProb y (DTMC.untilEvent (fun _ => True) (fun z => ⟨0, 5⟩ ∈ D.label z)) =
         D.pathProb y (DTMC.untilEvent (fun _ => True) (fun z => ⟨1, 5⟩ ∈ D.label z))) := by
  simp only [pcpBodyNQ, RatNQFormula.toNQ_and, RatNQFormula.toNQ_atom, RatNQFormula.toNQ_rel,
    RatProbExpr.toProbExpr_prob, RatProbExpr.toProbExpr_const,
    RatPathFormula.toPathFormula_until, RatNQFormula.toNQ_tt, RatNQFormula.toNQ_not,
    DTMC.satNQ_and, DTMC.satNQ_atom, DTMC.satNQ_rel, RelOp.eval_eq, RelOp.eval_gt,
    DTMC.evalProbExpr_const, DTMC.evalProbExpr_prob, DTMC.satPath_until_eq_untilEvent,
    DTMC.satNQ_tt, DTMC.satNQ_not, Rat.cast_zero, gt_iff_lt]

theorem pcpMDP_satisfiesHyperPCTL_pcpFormula_iff (P : List (Domino Bool)) :
    (pcpMDP P).SatisfiesHyperPCTL pcpHyperPCTLFormula.toHyperPCTL ↔
      ∃ (σ : Scheduler.{0} (pcpMDP P)) (s₁ s₂ : Fin (6 * P.length + 2)),
        ((pcpMDP P).hyperInducedProductDTMC (fun _ : Fin 2 => σ)).satNQ
          (Fin.cons (σ.init s₁, s₁) (Fin.cons (σ.init s₂, s₂) Fin.elim0)) pcpBodyNQ.toNQ := by
  simp only [MDP.satisfiesHyperPCTL_iff, pcpHyperPCTLFormula,
    RatHyperSchedFormula.toHyperSched_existsSched, RatHyperSchedFormula.toHyperSched_ofState,
    RatHyperStateFormula.toHyperState_existsState, RatHyperStateFormula.toHyperState_ofNQ,
    MDP.satHyperSched_existsSched, MDP.satHyperSched_ofState,
    MDP.satHyperState_existsState, MDP.satHyperState_ofNQ]
  refine exists_congr fun σ => exists_congr fun s₁ => exists_congr fun s₂ => ?_
  have hexps :
      @Fin.snoc 1 (fun _ => MDP.HyperExperiment (pcpMDP P))
        (@Fin.snoc 0 (fun _ => MDP.HyperExperiment (pcpMDP P)) Fin.elim0
          ⟨@Fin.snoc 0 (fun _ => Scheduler.{0} (pcpMDP P)) Fin.elim0 σ 0,
            ((@Fin.snoc 0 (fun _ => Scheduler.{0} (pcpMDP P)) Fin.elim0 σ 0).init s₁, s₁)⟩)
        ⟨@Fin.snoc 0 (fun _ => Scheduler.{0} (pcpMDP P)) Fin.elim0 σ 0,
          ((@Fin.snoc 0 (fun _ => Scheduler.{0} (pcpMDP P)) Fin.elim0 σ 0).init s₂, s₂)⟩ =
      fun i : Fin 2 =>
        let p : Fin 2 → σ.Mode × Fin (6 * P.length + 2) :=
          Fin.cons (σ.init s₁, s₁) (Fin.cons (σ.init s₂, s₂) Fin.elim0)
        ⟨σ, p i⟩ := by
    funext i; fin_cases i <;> rfl
  rw [hexps]

/-! ### Helper Lemmas on `pcpToRatMDP` Transitions and Single-Coordinate Projection -/

theorem pcp_only_act_zero_enabled (P : List (Domino Bool))
    (s : Fin (6 * P.length + 2))
    (hnotChoose : ¬ (s.1 < P.length) ∧ ¬ (3 * P.length ≤ s.1 ∧ s.1 < 4 * P.length))
    (a : Fin 3) (ha : a ≠ 0) :
    a ∉ (pcpMDP P).enabledActions s := by
  rw [MDP.mem_enabledActions_iff]
  simp_rw [pcpMDP_trans]
  rw [← Rat.cast_sum]
  have hz : ∑ s' : Fin (6 * P.length + 2), pcpTrans P s a s' = 0 := by
    have h1 : ¬ s.1 < P.length := hnotChoose.1
    have h4 : ∀ (h3 : ¬ s.1 < 3 * P.length), ¬ s.1 < 4 * P.length := fun h3 hlt =>
      hnotChoose.2 ⟨by omega, hlt⟩
    fin_cases a
    · exact (ha rfl).elim
    · unfold pcpTrans; dsimp only [Fin.val_one, one_ne_zero]
      by_cases h2 : s.1 < 2 * P.length
      · simp [h1, h2]
      · by_cases h3 : s.1 < 3 * P.length
        · simp [h1, h2, h3]
        · have h4' := h4 h3
          by_cases h5 : s.1 < 5 * P.length
          · simp [h1, h2, h3, h4', h5]
          · by_cases h6 : s.1 < 6 * P.length
            · simp [h1, h2, h3, h4', h5, h6]
            · simp [h1, h2, h3, h4', h5, h6]
    · unfold pcpTrans; dsimp only [Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      by_cases h2 : s.1 < 2 * P.length
      · simp [h1, h2]
      · by_cases h3 : s.1 < 3 * P.length
        · simp [h1, h2, h3]
        · have h4' := h4 h3
          by_cases h5 : s.1 < 5 * P.length
          · simp [h1, h2, h3, h4', h5]
          · by_cases h6 : s.1 < 6 * P.length
            · simp [h1, h2, h3, h4', h5, h6]
            · simp [h1, h2, h3, h4', h5, h6]
  rw [hz]; norm_num

theorem pcp_act_zero_eq_one (P : List (Domino Bool))
    (σ : Scheduler.{0} (pcpMDP P)) (q : σ.Mode) (s : Fin (6 * P.length + 2))
    (hnotChoose : ¬ (s.1 < P.length) ∧ ¬ (3 * P.length ≤ s.1 ∧ s.1 < 4 * P.length)) :
    σ.act q s 0 = 1 := by
  have hsum := σ.sum_act_eq_one q s
  rw [Fin.sum_univ_three] at hsum
  have h1 : σ.act q s 1 = 0 :=
    σ.act_eq_zero_of_not_enabled q s 1 (pcp_only_act_zero_enabled P s hnotChoose 1 (by decide))
  have h2 : σ.act q s 2 = 0 :=
    σ.act_eq_zero_of_not_enabled q s 2 (pcp_only_act_zero_enabled P s hnotChoose 2 (by decide))
  linarith

theorem pcp_induced_prob_eq_of_act_one (P : List (Domino Bool))
    (σ : Scheduler.{0} (pcpMDP P)) (q : σ.Mode) (s : Fin (6 * P.length + 2))
    (a : Fin 3) (ha : σ.act q s a = 1) (q' : σ.Mode) (s' : Fin (6 * P.length + 2)) :
    ((pcpMDP P).inducedDTMC σ).prob (q, s) (q', s') =
      by classical
         exact if q' = σ.modef q s then ((pcpTrans P s a s' : ℚ) : ℝ) else 0 := by
  classical
  rw [MDP.inducedDTMC_prob]
  split_ifs with hq
  · rw [Finset.sum_eq_single a]
    · rw [ha, one_mul, pcpMDP_trans]
    · intro b _ hb
      have hb0 : σ.act q s b = 0 := by
        have hsum := σ.sum_act_eq_one q s
        have hle : σ.act q s a + σ.act q s b ≤ ∑ c : Fin 3, σ.act q s c := by
          have := Finset.sum_le_sum_of_subset_of_nonneg
            (s := ({a, b} : Finset (Fin 3))) (t := Finset.univ)
            (Finset.subset_univ _) (fun c _ _ => σ.act_nonneg q s c)
          simpa [Finset.sum_pair hb.symm] using this
        linarith [σ.act_nonneg q s b]
      rw [hb0, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rfl

theorem pcp_until_prob_step_det (P : List (Domino Bool))
    (σ : Scheduler.{0} (pcpMDP P)) (q : σ.Mode) (s s' : Fin (6 * P.length + 2))
    (a : Fin 3) (ha : σ.act q s a = 1) (htrans : ∀ t, pcpTrans P s a t = if t = s' then 1 else 0)
    (P₂ : σ.Mode × Fin (6 * P.length + 2) → Prop) (hnot : ¬ P₂ (q, s)) :
    ((pcpMDP P).inducedDTMC σ).pathProb (q, s) (DTMC.untilEvent (fun _ => True) P₂) =
      ((pcpMDP P).inducedDTMC σ).pathProb (σ.modef q s, s')
        (DTMC.untilEvent (fun _ => True) P₂) := by
  let D := (pcpMDP P).inducedDTMC σ
  rw [DTMC.pathProb_eq_toReal, DTMC.pathProb_eq_toReal,
    D.pathMeasure_until_step (fun _ => True) P₂ trivial hnot]
  rw [tsum_eq_single (σ.modef q s, s')]
  · have hprob : D.prob (q, s) (σ.modef q s, s') = 1 := by
      rw [pcp_induced_prob_eq_of_act_one P σ q s a ha, ite_eq_left rfl, htrans s', ite_eq_left rfl]
      norm_num
    rw [← D.ofReal_prob, hprob, ENNReal.ofReal_one, one_mul]
  · intro ⟨q₁, t⟩ hne
    have hprob : D.prob (q, s) (q₁, t) = 0 := by
      rw [pcp_induced_prob_eq_of_act_one P σ q s a ha]
      by_cases hq : q₁ = σ.modef q s
      · subst hq
        have ht : t ≠ s' := fun h => hne (Prod.ext rfl h)
        rw [ite_eq_left rfl, htrans t, ite_eq_right ht]; norm_num
      · rw [ite_eq_right hq]
    rw [← D.ofReal_prob, hprob, ENNReal.ofReal_zero, zero_mul]

theorem pcp_until_prob_lose_zero (P : List (Domino Bool))
    (σ : Scheduler.{0} (pcpMDP P)) (q : σ.Mode) :
    ((pcpMDP P).inducedDTMC σ).pathProb (q, ⟨6 * P.length + 1, by omega⟩)
        (DTMC.untilEvent (fun _ => True) (fun x => x.2.1 = 6 * P.length)) = 0 := by
  let D := (pcpMDP P).inducedDTMC σ
  let lose : Fin (6 * P.length + 2) := ⟨6 * P.length + 1, by omega⟩
  apply le_antisymm _ (D.pathProb_nonneg _ _)
  by_contra hpos
  push Not at hpos
  obtain ⟨w, hwin, _⟩ := (D.pathProb_until_pos_iff _ _ _).mp hpos
  have hall : ∀ i : Fin (w.len + 1), (w.states i).2 = lose := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact congrArg Prod.snd w.start_eq
    | succ i ih =>
      have hprev : (w.states ⟨i, by omega⟩).2 = lose := ih (by omega)
      have hstep := w.step_pos ⟨i, by omega⟩
      have hact : σ.act (w.states ⟨i, by omega⟩).1 lose 0 = 1 :=
        pcp_act_zero_eq_one P σ _ lose ⟨by simp [lose]; omega, by simp [lose]; omega⟩
      have hst : w.states ⟨i, by omega⟩ = ((w.states ⟨i, by omega⟩).1, lose) :=
        Prod.ext rfl hprev
      have hcast : (⟨i, by omega⟩ : Fin w.len).castSucc = ⟨i, by omega⟩ := rfl
      have hsucc : (⟨i, by omega⟩ : Fin w.len).succ = ⟨i + 1, hi⟩ := rfl
      rw [hcast, hsucc, hst, pcp_induced_prob_eq_of_act_one P σ _ lose 0 hact] at hstep
      by_contra hne
      have h0 : pcpTrans P lose 0 (w.states ⟨i + 1, hi⟩).2 = 0 := by
        rw [pcpTrans_of_term P lose _ (by simp [lose])]
        have hneq : (w.states ⟨i + 1, hi⟩).2.1 ≠ lose.1 := fun h => hne (Fin.ext h)
        simp [hneq]
      split_ifs at hstep with hq
      · rw [h0] at hstep; norm_num at hstep
      · linarith
  have hlast := hall (Fin.last w.len)
  rw [hlast] at hwin
  simp [lose] at hwin

theorem pcp_until_prob_pickedStop (P : List (Domino Bool))
    (σ : Scheduler.{0} (pcpMDP P)) (q : σ.Mode) (i : Fin P.length) (isBot : Bool) :
    let s : Fin (6 * P.length + 2) :=
      if isBot then ⟨5 * P.length + i.1, by omega⟩ else ⟨2 * P.length + i.1, by omega⟩
    let w : List Bool := if isBot then (P.get i).bottom else (P.get i).top
    ((pcpMDP P).inducedDTMC σ).pathProb (q, s)
        (DTMC.untilEvent (fun _ => True) (fun x => x.2.1 = 6 * P.length)) = (wordVal w : ℝ) := by
  intro s w
  let D := (pcpMDP P).inducedDTMC σ
  let win : Fin (6 * P.length + 2) := ⟨6 * P.length, by omega⟩
  let lose : Fin (6 * P.length + 2) := ⟨6 * P.length + 1, by omega⟩
  let P₂ : σ.Mode × Fin (6 * P.length + 2) → Prop := fun x => x.2.1 = 6 * P.length
  have hnotWin : ¬ P₂ (q, s) := by cases isBot <;> simp [P₂, s] <;> omega
  have hnotChoose : ¬ (s.1 < P.length) ∧ ¬ (3 * P.length ≤ s.1 ∧ s.1 < 4 * P.length) := by
    cases isBot <;> simp [s] <;> omega
  have hact := pcp_act_zero_eq_one P σ q s hnotChoose
  have hget : P.getD (if isBot then s.1 - 5 * P.length else s.1 - 2 * P.length) ⟨[], []⟩ =
      P.get i := by
    have hidx : (if isBot then s.1 - 5 * P.length else s.1 - 2 * P.length) = i.1 := by
      cases isBot <;> simp [s]
    rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2, Option.getD_some]
    rfl
  have htrans : ∀ t : Fin (6 * P.length + 2),
      pcpTrans P s 0 t =
        if t = win then wordVal w else if t = lose then 1 - wordVal w else 0 := by
    intro t
    unfold pcpTrans; dsimp only [Fin.val_zero]
    cases isBot
    · have h1 : ¬ s.1 < P.length := by simp only [s, Bool.false_eq_true, ↓reduceIte]; omega
      have h2 : ¬ s.1 < 2 * P.length := by simp only [s, Bool.false_eq_true, ↓reduceIte]; omega
      have h3 : s.1 < 3 * P.length := by simp only [s, Bool.false_eq_true, ↓reduceIte]; omega
      simp only [h1, h2, h3, ↓reduceIte]
      have hg : P.getD (s.1 - 2 * P.length) ⟨[], []⟩ = P.get i := by simpa using hget
      rw [hg]
      by_cases hw : t = win
      · subst hw; simp [win, w]
      · have hwn : t.1 ≠ 6 * P.length := fun h => hw (Fin.ext h)
        by_cases hl : t = lose
        · subst hl; simp [hw, lose, w]
        · have hln : t.1 ≠ 6 * P.length + 1 := fun h => hl (Fin.ext h)
          simp [hw, hl, hwn, hln]
    · have h1 : ¬ s.1 < P.length := by simp only [s, ↓reduceIte]; omega
      have h2 : ¬ s.1 < 2 * P.length := by simp only [s, ↓reduceIte]; omega
      have h3 : ¬ s.1 < 3 * P.length := by simp only [s, ↓reduceIte]; omega
      have h4 : ¬ s.1 < 4 * P.length := by simp only [s, ↓reduceIte]; omega
      have h5 : ¬ s.1 < 5 * P.length := by simp only [s, ↓reduceIte]; omega
      have h6 : s.1 < 6 * P.length := by simp only [s, ↓reduceIte]; omega
      simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
      have hg : P.getD (s.1 - 5 * P.length) ⟨[], []⟩ = P.get i := by simpa using hget
      rw [hg]
      by_cases hw : t = win
      · subst hw; simp [win, w]
      · have hwn : t.1 ≠ 6 * P.length := fun h => hw (Fin.ext h)
        by_cases hl : t = lose
        · subst hl; simp [hw, lose, w]
        · have hln : t.1 ≠ 6 * P.length + 1 := fun h => hl (Fin.ext h)
          simp [hw, hl, hwn, hln]
  let q' := σ.modef q s
  classical
  rw [DTMC.pathProb_eq_toReal, D.pathMeasure_until_step (fun _ => True) P₂ trivial hnotWin]
  let S : Finset (σ.Mode × Fin (6 * P.length + 2)) := {(q', win), (q', lose)}
  rw [tsum_eq_sum (s := S)]
  · have hne : (q', win) ≠ (q', lose) := fun h => by
      have := congrArg (fun p => p.2.1) h; simp [win, lose] at this
    rw [Finset.sum_pair hne]
    have hpw : D.prob (q, s) (q', win) = (wordVal w : ℝ) := by
      rw [pcp_induced_prob_eq_of_act_one P σ q s 0 hact, ite_eq_left rfl, htrans win,
        ite_eq_left rfl]
    have hpl : D.prob (q, s) (q', lose) = (1 - wordVal w : ℝ) := by
      have hwl : lose ≠ win := fun h => by have := congrArg Fin.val h; simp [win, lose] at this
      rw [pcp_induced_prob_eq_of_act_one P σ q s 0 hact, ite_eq_left rfl, htrans lose,
        ite_eq_right hwl, ite_eq_left rfl]
      push_cast; ring
    have hmw : D.pathMeasure (q', win) (DTMC.untilEvent (fun _ => True) P₂) = 1 :=
      D.pathMeasure_until_of_pos _ P₂ rfl
    have hml : D.pathMeasure (q', lose) (DTMC.untilEvent (fun _ => True) P₂) = 0 := by
      have hz := pcp_until_prob_lose_zero P σ q'
      rw [DTMC.pathProb_eq_toReal, ENNReal.toReal_eq_zero_iff] at hz
      let _ : MeasurableSpace (σ.Mode × Fin (6 * P.length + 2)) := ⊤
      have _ : IsProbabilityMeasure (D.pathMeasure (q', lose)) :=
        DTMC.isProbabilityMeasure_pathMeasure D _
      exact hz.resolve_right (measure_ne_top _ _)
    rw [← D.ofReal_prob, ← D.ofReal_prob, hpw, hpl, hmw, hml, mul_one, mul_zero, add_zero,
      ENNReal.toReal_ofReal (by exact_mod_cast wordVal_nonneg w)]
  · intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hprob0 : D.prob (q, s) x = 0 := by
      rw [pcp_induced_prob_eq_of_act_one P σ q s 0 hact]
      by_cases hq : x.1 = q'
      · rw [ite_eq_left hq, htrans x.2]
        have h1 : x.2 ≠ win := fun h => hx.1 (Prod.ext hq h)
        have h2 : x.2 ≠ lose := fun h => hx.2 (Prod.ext hq h)
        simp [h1, h2]
      · rw [ite_eq_right hq]
    rw [← D.ofReal_prob, hprob0, ENNReal.ofReal_zero, zero_mul]

theorem pcp_until_prob_pickedCont (P : List (Domino Bool))
    (σ : Scheduler.{0} (pcpMDP P)) (q : σ.Mode) (i : Fin P.length) (isBot : Bool) :
    let s : Fin (6 * P.length + 2) :=
      if isBot then ⟨4 * P.length + i.1, by omega⟩ else ⟨P.length + i.1, by omega⟩
    let c0 : Fin (6 * P.length + 2) :=
      if isBot then ⟨3 * P.length, by omega⟩ else ⟨0, by omega⟩
    let w : List Bool := if isBot then (P.get i).bottom else (P.get i).top
    ((pcpMDP P).inducedDTMC σ).pathProb (q, s)
        (DTMC.untilEvent (fun _ => True) (fun x => x.2.1 = 6 * P.length)) =
      (wordVal w : ℝ) + (wordScale w : ℝ) *
        ((pcpMDP P).inducedDTMC σ).pathProb (σ.modef q s, c0)
          (DTMC.untilEvent (fun _ => True) (fun x => x.2.1 = 6 * P.length)) := by
  intro s c0 w
  let D := (pcpMDP P).inducedDTMC σ
  let win : Fin (6 * P.length + 2) := ⟨6 * P.length, by omega⟩
  let lose : Fin (6 * P.length + 2) := ⟨6 * P.length + 1, by omega⟩
  let P₂ : σ.Mode × Fin (6 * P.length + 2) → Prop := fun x => x.2.1 = 6 * P.length
  have hk : 0 < P.length := Nat.pos_of_ne_zero (by intro h; have := i.2; omega)
  have hnotWin : ¬ P₂ (q, s) := by cases isBot <;> simp [P₂, s] <;> omega
  have hnotChoose : ¬ (s.1 < P.length) ∧ ¬ (3 * P.length ≤ s.1 ∧ s.1 < 4 * P.length) := by
    cases isBot <;> simp [s] <;> omega
  have hact := pcp_act_zero_eq_one P σ q s hnotChoose
  have hget : P.getD (if isBot then s.1 - 4 * P.length else s.1 - P.length) ⟨[], []⟩ =
      P.get i := by
    have hidx : (if isBot then s.1 - 4 * P.length else s.1 - P.length) = i.1 := by
      cases isBot <;> simp [s]
    rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2, Option.getD_some]
    rfl
  have htrans : ∀ t : Fin (6 * P.length + 2),
      pcpTrans P s 0 t =
        if t = win then wordVal w
        else if t = c0 then wordScale w
        else if t = lose then 1 - wordVal w - wordScale w
        else 0 := by
    intro t
    unfold pcpTrans; dsimp only [Fin.val_zero]
    cases isBot
    · have h1 : ¬ s.1 < P.length := by simp only [s, Bool.false_eq_true, ↓reduceIte]; omega
      have h2 : s.1 < 2 * P.length := by simp only [s, Bool.false_eq_true, ↓reduceIte]; omega
      simp only [h1, h2, ↓reduceIte]
      have hg : P.getD (s.1 - P.length) ⟨[], []⟩ = P.get i := by simpa using hget
      rw [hg]
      by_cases hw : t = win
      · subst hw; simp [win, w]
      · have hwn : t.1 ≠ 6 * P.length := fun h => hw (Fin.ext h)
        by_cases hc : t = c0
        · subst hc
          rw [ite_eq_right hw, ite_eq_left rfl]
          simp [c0, show (0 : ℕ) ≠ 6 * P.length by omega, w]
        · have hcn : t.1 ≠ 0 := fun h => hc (Fin.ext h)
          by_cases hl : t = lose
          · subst hl; simp [hw, hc, lose, w]
          · have hln : t.1 ≠ 6 * P.length + 1 := fun h => hl (Fin.ext h)
            simp [hw, hc, hl, hwn, hcn, hln]
    · have h1 : ¬ s.1 < P.length := by simp only [s, ↓reduceIte]; omega
      have h2 : ¬ s.1 < 2 * P.length := by simp only [s, ↓reduceIte]; omega
      have h3 : ¬ s.1 < 3 * P.length := by simp only [s, ↓reduceIte]; omega
      have h4 : ¬ s.1 < 4 * P.length := by simp only [s, ↓reduceIte]; omega
      have h5 : s.1 < 5 * P.length := by simp only [s, ↓reduceIte]; omega
      simp only [h1, h2, h3, h4, h5, ↓reduceIte]
      have hg : P.getD (s.1 - 4 * P.length) ⟨[], []⟩ = P.get i := by simpa using hget
      rw [hg]
      by_cases hw : t = win
      · subst hw; simp [win, w]
      · have hwn : t.1 ≠ 6 * P.length := fun h => hw (Fin.ext h)
        by_cases hc : t = c0
        · subst hc
          rw [ite_eq_right hw, ite_eq_left rfl]
          simp [c0, show 3 * P.length ≠ 6 * P.length by omega, w]
        · have hcn : t.1 ≠ 3 * P.length := fun h => hc (Fin.ext h)
          by_cases hl : t = lose
          · subst hl; simp [hw, hc, lose, show 6 * P.length + 1 ≠ 3 * P.length by omega, w]
          · have hln : t.1 ≠ 6 * P.length + 1 := fun h => hl (Fin.ext h)
            simp [hw, hc, hl, hwn, hcn, hln]
  let q' := σ.modef q s
  classical
  let _ : MeasurableSpace (σ.Mode × Fin (6 * P.length + 2)) := ⊤
  have _ : ∀ x, IsProbabilityMeasure (D.pathMeasure x) := DTMC.isProbabilityMeasure_pathMeasure D
  rw [DTMC.pathProb_eq_toReal, D.pathMeasure_until_step (fun _ => True) P₂ trivial hnotWin]
  let S : Finset (σ.Mode × Fin (6 * P.length + 2)) := {(q', win), (q', c0), (q', lose)}
  rw [tsum_eq_sum (s := S)]
  · have hwc : win ≠ c0 := fun h => by
      have hv := congrArg Fin.val h
      cases isBot
      · dsimp only [win, c0] at hv
        simp only [Bool.false_eq_true, ↓reduceIte] at hv; omega
      · dsimp only [win, c0] at hv; simp only [↓reduceIte] at hv; omega
    have hwl : win ≠ lose := fun h => by
      have := congrArg Fin.val h; simp [win, lose] at this
    have hcl : c0 ≠ lose := fun h => by
      have hv := congrArg Fin.val h
      cases isBot
      · dsimp only [c0, lose] at hv
        simp only [Bool.false_eq_true, ↓reduceIte] at hv; omega
      · dsimp only [c0, lose] at hv; simp only [↓reduceIte] at hv; omega
    have hne1 : (q', win) ≠ (q', c0) := fun h => hwc (congrArg Prod.snd h)
    have hne2 : (q', win) ≠ (q', lose) := fun h => hwl (congrArg Prod.snd h)
    have hne3 : (q', c0) ≠ (q', lose) := fun h => hcl (congrArg Prod.snd h)
    let E := DTMC.untilEvent (fun _ => True) P₂
    have hSsum : ∑ x ∈ S, D.chain (q, s) x * D.pathMeasure x E =
        D.chain (q, s) (q', win) * D.pathMeasure (q', win) E +
        (D.chain (q, s) (q', c0) * D.pathMeasure (q', c0) E +
        D.chain (q, s) (q', lose) * D.pathMeasure (q', lose) E) := by
      simp [S, Finset.sum_insert, hne1, hne2, hne3]
    rw [hSsum]
    have hpw : D.prob (q, s) (q', win) = (wordVal w : ℝ) := by
      rw [pcp_induced_prob_eq_of_act_one P σ q s 0 hact, ite_eq_left rfl, htrans win,
        ite_eq_left rfl]
    have hpc : D.prob (q, s) (q', c0) = (wordScale w : ℝ) := by
      rw [pcp_induced_prob_eq_of_act_one P σ q s 0 hact, ite_eq_left rfl, htrans c0,
        ite_eq_right hwc.symm, ite_eq_left rfl]
    have hmw : D.pathMeasure (q', win) (DTMC.untilEvent (fun _ => True) P₂) = 1 :=
      D.pathMeasure_until_of_pos _ P₂ rfl
    have hml : D.pathMeasure (q', lose) (DTMC.untilEvent (fun _ => True) P₂) = 0 := by
      have hz := pcp_until_prob_lose_zero P σ q'
      rw [DTMC.pathProb_eq_toReal, ENNReal.toReal_eq_zero_iff] at hz
      exact hz.resolve_right (measure_ne_top _ _)
    rw [← D.ofReal_prob, ← D.ofReal_prob, hpw, hpc, hmw, hml, mul_one, mul_zero, add_zero,
      ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by exact_mod_cast wordVal_nonneg w),
      ENNReal.toReal_ofReal (by exact_mod_cast le_of_lt (wordScale_pos w)),
      ← DTMC.pathProb_eq_toReal]
  · intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hprob0 : D.prob (q, s) x = 0 := by
      rw [pcp_induced_prob_eq_of_act_one P σ q s 0 hact]
      by_cases hq : x.1 = q'
      · rw [ite_eq_left hq, htrans x.2]
        have h1 : x.2 ≠ win := fun h => hx.1 (Prod.ext hq h)
        have h2 : x.2 ≠ c0 := fun h => hx.2.1 (Prod.ext hq h)
        have h3 : x.2 ≠ lose := fun h => hx.2.2 (Prod.ext hq h)
        simp [h1, h2, h3]
      · rw [ite_eq_right hq]
    rw [← D.ofReal_prob, hprob0, ENNReal.ofReal_zero, zero_mul]

/-- Projecting a single-coordinate `untilEvent` on a composed product DTMC onto coordinate `i`. -/
theorem hyperProduct_until_proj {S AP Act : Type*} [Fintype S] [Nonempty S]
    [Fintype Act] [Nonempty Act] (M : MDP S AP Act) (σ : Scheduler.{0} M)
    (x : Fin 2 → σ.Mode × S) (i : Fin 2) (P₂ : σ.Mode × S → Prop) :
    (M.hyperInducedProductDTMC (fun _ : Fin 2 => σ)).pathProb x
        (DTMC.untilEvent (fun _ => True) (fun y => P₂ (y i))) =
      (M.inducedDTMC σ).pathProb (x i) (DTMC.untilEvent (fun _ => True) P₂) := by
  let _ : MeasurableSpace (∀ _ : Fin 2, σ.Mode × S) := ⊤
  let _ : MeasurableSpace (σ.Mode × S) := ⊤
  have hproj := DTMC.pathMeasure_map_comp
    (M.hyperInducedProductDTMC (fun _ : Fin 2 => σ)) (M.inducedDTMC σ) (fun y => y i)
    (fun y => by rw [MDP.hyperInducedProductDTMC_chain_step]; exact pmfPi_map_eval _ i) x
  have hpre : (fun (π : ℕ → ∀ _ : Fin 2, σ.Mode × S) (t : ℕ) => π t i) ⁻¹'
      DTMC.untilEvent (fun _ => True) P₂ =
      DTMC.untilEvent (fun _ => True) (fun y => P₂ (y i)) := by
    ext π
    simp only [Set.mem_preimage, DTMC.mem_untilEvent_iff]
  have hmeas : Measurable (fun (π : ℕ → ∀ _ : Fin 2, σ.Mode × S) (t : ℕ) => π t i) :=
    measurable_pi_iff.2 fun t =>
      (Measurable.of_discrete (f := fun f : Fin 2 → σ.Mode × S => f i)).comp (measurable_pi_apply t)
  rw [DTMC.pathProb_eq_toReal, DTMC.pathProb_eq_toReal, ← hpre]
  congr 1
  rw [← Measure.map_apply hmeas (DTMC.measurableSet_untilEvent _ _)]
  exact congrArg (fun μ => μ (DTMC.untilEvent (fun _ => True) P₂)) hproj

/-! ### Primitive Recursiveness of `pcpToRatMDP` -/

private def pcpRawEntry (P : List (Domino Bool)) (i a j : ℕ) : RawRat :=
  let k := P.length
  let r0 : RawRat := ((false, 0), 1)
  let r1 : RawRat := ((false, 1), 1)
  if i < k then
    if a = 0 then if j = (i + 1) % k then r1 else r0
    else if a = 1 then if j = k + i then r1 else r0
    else if j = 2 * k + i then r1 else r0
  else if i < 2 * k then
    if a = 0 then
      let w := (P.getD (i - k) ⟨[], []⟩).top
      if j = 6 * k then rawDivPow4 (wordNum w) w.length
      else if j = 0 then rawDivPow4 1 w.length
      else if j = 6 * k + 1 then rawDivPow4 (4 ^ w.length - wordNum w - 1) w.length
      else r0
    else r0
  else if i < 3 * k then
    if a = 0 then
      let w := (P.getD (i - 2 * k) ⟨[], []⟩).top
      if j = 6 * k then rawDivPow4 (wordNum w) w.length
      else if j = 6 * k + 1 then rawDivPow4 (4 ^ w.length - wordNum w) w.length
      else r0
    else r0
  else if i < 4 * k then
    let idx := i - 3 * k
    if a = 0 then if j = 3 * k + (idx + 1) % k then r1 else r0
    else if a = 1 then if j = 4 * k + idx then r1 else r0
    else if j = 5 * k + idx then r1 else r0
  else if i < 5 * k then
    if a = 0 then
      let w := (P.getD (i - 4 * k) ⟨[], []⟩).bottom
      if j = 6 * k then rawDivPow4 (wordNum w) w.length
      else if j = 3 * k then rawDivPow4 1 w.length
      else if j = 6 * k + 1 then rawDivPow4 (4 ^ w.length - wordNum w - 1) w.length
      else r0
    else r0
  else if i < 6 * k then
    if a = 0 then
      let w := (P.getD (i - 5 * k) ⟨[], []⟩).bottom
      if j = 6 * k then rawDivPow4 (wordNum w) w.length
      else if j = 6 * k + 1 then rawDivPow4 (4 ^ w.length - wordNum w) w.length
      else r0
    else r0
  else
    if a = 0 then if j = i then r1 else r0 else r0

private theorem primrec_pcpRawEntry :
    Primrec (fun z : ((List (Domino Bool) × ℕ) × ℕ) × ℕ =>
      pcpRawEntry z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  have hP : Primrec (fun z : ((List (Domino Bool) × ℕ) × ℕ) × ℕ => z.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec (fun z : ((List (Domino Bool) × ℕ) × ℕ) × ℕ => z.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have ha : Primrec (fun z : ((List (Domino Bool) × ℕ) × ℕ) × ℕ => z.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun z : ((List (Domino Bool) × ℕ) × ℕ) × ℕ => z.2) := Primrec.snd
  have hk' := Primrec.list_length.comp hP
  have mkK (c : ℕ) := Primrec.nat_mul.comp (Primrec.const c) hk'
  let r0 : RawRat := ((false, 0), 1)
  let r1 : RawRat := ((false, 1), 1)
  have cr0 : Primrec (fun _ : ((List (Domino Bool) × ℕ) × ℕ) × ℕ => r0) := Primrec.const r0
  have cr1 : Primrec (fun _ : ((List (Domino Bool) × ℕ) × ℕ) × ℕ => r1) := Primrec.const r1
  have mkTop (c : ℕ) : Primrec (fun z : ((List (Domino Bool) × ℕ) × ℕ) × ℕ =>
      (z.1.1.1.getD (z.1.1.2 - c * z.1.1.1.length) ⟨[], []⟩).top) :=
    Domino.primrec_top.comp
      ((Primrec.list_getD (⟨[], []⟩ : Domino Bool)).comp hP (Primrec.nat_sub.comp hi (mkK c)))
  have mkBot (c : ℕ) : Primrec (fun z : ((List (Domino Bool) × ℕ) × ℕ) × ℕ =>
      (z.1.1.1.getD (z.1.1.2 - c * z.1.1.1.length) ⟨[], []⟩).bottom) :=
    Domino.primrec_bottom.comp
      ((Primrec.list_getD (⟨[], []⟩ : Domino Bool)).comp hP (Primrec.nat_sub.comp hi (mkK c)))
  have mkVal {fw : ((List (Domino Bool) × ℕ) × ℕ) × ℕ → List Bool} (hw : Primrec fw) :=
    primrec_rawDivPow4.comp (primrec_wordNum.comp hw) (Primrec.list_length.comp hw)
  have mkSc {fw : ((List (Domino Bool) × ℕ) × ℕ) × ℕ → List Bool} (hw : Primrec fw) :=
    primrec_rawDivPow4.comp (Primrec.const 1) (Primrec.list_length.comp hw)
  have mkRem2 {fw : ((List (Domino Bool) × ℕ) × ℕ) × ℕ → List Bool} (hw : Primrec fw) :=
    primrec_rawDivPow4.comp
      (Primrec.nat_sub.comp
        (Primrec.nat_sub.comp ((primrec_pow_const 4).comp (Primrec.list_length.comp hw))
          (primrec_wordNum.comp hw))
        (Primrec.const 1))
      (Primrec.list_length.comp hw)
  have mkRem1 {fw : ((List (Domino Bool) × ℕ) × ℕ) × ℕ → List Bool} (hw : Primrec fw) :=
    primrec_rawDivPow4.comp
      (Primrec.nat_sub.comp ((primrec_pow_const 4).comp (Primrec.list_length.comp hw))
        (primrec_wordNum.comp hw))
      (Primrec.list_length.comp hw)
  have h6k1 := Primrec.nat_add.comp (mkK 6) (Primrec.const 1)
  have hw1 : Primrec (fun z : ((List (Domino Bool) × ℕ) × ℕ) × ℕ =>
      (z.1.1.1.getD (z.1.1.2 - z.1.1.1.length) ⟨[], []⟩).top) :=
    Domino.primrec_top.comp
      ((Primrec.list_getD (⟨[], []⟩ : Domino Bool)).comp hP (Primrec.nat_sub.comp hi hk'))
  have hw2 := mkTop 2
  have hw4 := mkBot 4
  have hw5 := mkBot 5
  refine Primrec.ite (Primrec.nat_lt.comp hi hk')
    (Primrec.ite (Primrec.eq.comp ha (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp hj
        (Primrec.nat_mod.comp (Primrec.nat_add.comp hi (Primrec.const 1)) hk')) cr1 cr0) <|
     Primrec.ite (Primrec.eq.comp ha (Primrec.const 1))
      (Primrec.ite (Primrec.eq.comp hj (Primrec.nat_add.comp hk' hi)) cr1 cr0) <|
      Primrec.ite (Primrec.eq.comp hj (Primrec.nat_add.comp (mkK 2) hi)) cr1 cr0) ?_
  refine Primrec.ite (Primrec.nat_lt.comp hi (mkK 2))
    (Primrec.ite (Primrec.eq.comp ha (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp hj (mkK 6)) (mkVal hw1) <|
       Primrec.ite (Primrec.eq.comp hj (Primrec.const 0)) (mkSc hw1) <|
       Primrec.ite (Primrec.eq.comp hj h6k1) (mkRem2 hw1) cr0) cr0) ?_
  refine Primrec.ite (Primrec.nat_lt.comp hi (mkK 3))
    (Primrec.ite (Primrec.eq.comp ha (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp hj (mkK 6)) (mkVal hw2) <|
       Primrec.ite (Primrec.eq.comp hj h6k1) (mkRem1 hw2) cr0) cr0) ?_
  have hidx := Primrec.nat_sub.comp hi (mkK 3)
  refine Primrec.ite (Primrec.nat_lt.comp hi (mkK 4))
    (Primrec.ite (Primrec.eq.comp ha (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp hj
        (Primrec.nat_add.comp (mkK 3)
          (Primrec.nat_mod.comp (Primrec.nat_add.comp hidx (Primrec.const 1)) hk'))) cr1 cr0) <|
     Primrec.ite (Primrec.eq.comp ha (Primrec.const 1))
      (Primrec.ite (Primrec.eq.comp hj (Primrec.nat_add.comp (mkK 4) hidx)) cr1 cr0) <|
      Primrec.ite (Primrec.eq.comp hj (Primrec.nat_add.comp (mkK 5) hidx)) cr1 cr0) ?_
  refine Primrec.ite (Primrec.nat_lt.comp hi (mkK 5))
    (Primrec.ite (Primrec.eq.comp ha (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp hj (mkK 6)) (mkVal hw4) <|
       Primrec.ite (Primrec.eq.comp hj (mkK 3)) (mkSc hw4) <|
       Primrec.ite (Primrec.eq.comp hj h6k1) (mkRem2 hw4) cr0) cr0) ?_
  refine Primrec.ite (Primrec.nat_lt.comp hi (mkK 6))
    (Primrec.ite (Primrec.eq.comp ha (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp hj (mkK 6)) (mkVal hw5) <|
       Primrec.ite (Primrec.eq.comp hj h6k1) (mkRem1 hw5) cr0) cr0) ?_
  exact Primrec.ite (Primrec.eq.comp ha (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp hj hi) cr1 cr0) cr0

private theorem pcpRawEntry_eq_ratToRaw (P : List (Domino Bool))
    (s : Fin (6 * P.length + 2)) (a : Fin 3) (s' : Fin (6 * P.length + 2)) :
    pcpRawEntry P s.1 a.1 s'.1 = ratToRaw (pcpTrans P s a s') := by
  have hval_eq : ∀ w : List Bool, rawDivPow4 (wordNum w) w.length = ratToRaw (wordVal w) :=
    fun w => rawDivPow4_eq_ratToRaw (wordNum w) w.length
  have hsc_eq : ∀ w : List Bool, rawDivPow4 1 w.length = ratToRaw (wordScale w) :=
    fun w => by simpa [wordScale] using rawDivPow4_eq_ratToRaw 1 w.length
  have hrem2_eq : ∀ w : List Bool,
      rawDivPow4 (4 ^ w.length - wordNum w - 1) w.length =
        ratToRaw (1 - wordVal w - wordScale w) := by
    intro w
    rw [rawDivPow4_eq_ratToRaw]; congr 1
    have hle := wordNum_add_one_le w
    have h4 : (4 : ℚ) ^ w.length ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcast : ((4 ^ w.length - wordNum w - 1 : ℕ) : ℚ) =
        (4 : ℚ) ^ w.length - (wordNum w : ℚ) - 1 := by
      have hle1 : wordNum w ≤ 4 ^ w.length := by omega
      have hle2 : 1 ≤ 4 ^ w.length - wordNum w := by omega
      rw [Nat.cast_sub hle2, Nat.cast_sub hle1]; simp
    rw [hcast, wordVal, wordScale]; field_simp [h4]
  have hrem1_eq : ∀ w : List Bool,
      rawDivPow4 (4 ^ w.length - wordNum w) w.length = ratToRaw (1 - wordVal w) := by
    intro w
    rw [rawDivPow4_eq_ratToRaw]; congr 1
    have hle := wordNum_add_one_le w
    have h4 : (4 : ℚ) ^ w.length ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcast : ((4 ^ w.length - wordNum w : ℕ) : ℚ) =
        (4 : ℚ) ^ w.length - (wordNum w : ℚ) := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast, wordVal]; field_simp [h4]
  unfold pcpRawEntry pcpTrans; dsimp only
  by_cases h1 : s.1 < P.length
  · simp only [h1, ↓reduceIte]; split_ifs <;> simp [ratToRaw_zero, ratToRaw_one]
  · by_cases h2 : s.1 < 2 * P.length
    · simp only [h1, h2, ↓reduceIte]
      split_ifs <;> first | exact ratToRaw_zero.symm | exact hval_eq _ | exact hsc_eq _ |
        exact hrem2_eq _
    · by_cases h3 : s.1 < 3 * P.length
      · simp only [h1, h2, h3, ↓reduceIte]
        split_ifs <;> first | exact ratToRaw_zero.symm | exact hval_eq _ | exact hrem1_eq _
      · by_cases h4 : s.1 < 4 * P.length
        · simp only [h1, h2, h3, h4, ↓reduceIte]; split_ifs <;> simp [ratToRaw_zero, ratToRaw_one]
        · by_cases h5 : s.1 < 5 * P.length
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            split_ifs <;> first | exact ratToRaw_zero.symm | exact hval_eq _ | exact hsc_eq _ |
              exact hrem2_eq _
          · by_cases h6 : s.1 < 6 * P.length
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
              split_ifs <;> first | exact ratToRaw_zero.symm | exact hval_eq _ | exact hrem1_eq _
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
              split_ifs <;> simp [ratToRaw_zero, ratToRaw_one]

/-- `pcpToRatMDP` is primitive recursive. -/
theorem primrec_pcpToRatMDP : Primrec pcpToRatMDP := by
  rw [primrec_ratMDP_iff]
  let pcpRaw (P : List (Domino Bool)) : RawRatMDP :=
    let k := P.length
    let nS := 6 * k + 2
    let lbls := (List.range nS).map fun i =>
      if i < k then if i = 0 then [0, 2] else [2]
      else if i < 2 * k then [3]
      else if i < 3 * k then [4]
      else if i < 4 * k then if i = 3 * k then [1, 2] else [2]
      else if i < 5 * k then [3]
      else if i < 6 * k then [4]
      else if i = 6 * k then [5, 6]
      else [6]
    let mat := (List.range nS).map fun i =>
      (List.range 3).map fun a =>
        (List.range nS).map fun j => pcpRawEntry P i a j
    (nS, 3, lbls, mat)
  have heq : ∀ P, pcpRaw P = ratMDPToRaw (pcpToRatMDP P) := by
    intro P
    rw [ratMDPToRaw_eq]
    simp only [pcpRaw, pcpToRatMDP]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · refine List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn])
        fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, pcpLabels]
    · refine List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn])
        fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      refine List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn])
        fun a ha1 ha2 => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      refine List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn])
        fun j hj1 hj2 => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact pcpRawEntry_eq_ratToRaw P ⟨i, by simp only [List.length_ofFn] at hi2; exact hi2⟩
        ⟨a, by simp only [List.length_ofFn] at ha2; exact ha2⟩
        ⟨j, by simp only [List.length_ofFn] at hj2; exact hj2⟩
  have hraw : Primrec pcpRaw := by
    have hk : Primrec (fun P : List (Domino Bool) => P.length) := Primrec.list_length
    have hnS : Primrec (fun P : List (Domino Bool) => 6 * P.length + 2) :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) hk) (Primrec.const 2)
    have hlbls : Primrec (fun P : List (Domino Bool) =>
        (List.range (6 * P.length + 2)).map fun i =>
          if i < P.length then if i = 0 then [0, 2] else [2]
          else if i < 2 * P.length then [3]
          else if i < 3 * P.length then [4]
          else if i < 4 * P.length then if i = 3 * P.length then [1, 2] else [2]
          else if i < 5 * P.length then [3]
          else if i < 6 * P.length then [4]
          else if i = 6 * P.length then [5, 6]
          else [6]) := by
      refine Primrec.list_map (Primrec.list_range.comp hnS) ?_
      have hk' : Primrec (fun p : List (Domino Bool) × ℕ => p.1.length) := hk.comp Primrec.fst
      have hi : Primrec (fun p : List (Domino Bool) × ℕ => p.2) := Primrec.snd
      have mkK (c : ℕ) : Primrec (fun p : List (Domino Bool) × ℕ => c * p.1.length) :=
        Primrec.nat_mul.comp (Primrec.const c) hk'
      exact (Primrec.ite (Primrec.nat_lt.comp hi hk')
        (Primrec.ite (Primrec.eq.comp hi (Primrec.const 0)) (Primrec.const [0, 2])
          (Primrec.const [2])) <|
        Primrec.ite (Primrec.nat_lt.comp hi (mkK 2)) (Primrec.const [3]) <|
        Primrec.ite (Primrec.nat_lt.comp hi (mkK 3)) (Primrec.const [4]) <|
        Primrec.ite (Primrec.nat_lt.comp hi (mkK 4))
          (Primrec.ite (Primrec.eq.comp hi (mkK 3)) (Primrec.const [1, 2]) (Primrec.const [2])) <|
        Primrec.ite (Primrec.nat_lt.comp hi (mkK 5)) (Primrec.const [3]) <|
        Primrec.ite (Primrec.nat_lt.comp hi (mkK 6)) (Primrec.const [4]) <|
        Primrec.ite (Primrec.eq.comp hi (mkK 6)) (Primrec.const [5, 6]) (Primrec.const [6])).to₂
    have hmap_j : Primrec (fun q : (List (Domino Bool) × ℕ) × ℕ =>
        (List.range (6 * q.1.1.length + 2)).map fun j => pcpRawEntry q.1.1 q.1.2 q.2 j) :=
      Primrec.list_map (Primrec.list_range.comp (hnS.comp (Primrec.fst.comp Primrec.fst)))
        primrec_pcpRawEntry.to₂
    have hmap_a : Primrec (fun p : List (Domino Bool) × ℕ =>
        (List.range 3).map fun a =>
          (List.range (6 * p.1.length + 2)).map fun j => pcpRawEntry p.1 p.2 a j) :=
      Primrec.list_map (Primrec.const (List.range 3)) hmap_j.to₂
    have hmat : Primrec (fun P : List (Domino Bool) =>
        (List.range (6 * P.length + 2)).map fun i =>
          (List.range 3).map fun a =>
            (List.range (6 * P.length + 2)).map fun j => pcpRawEntry P i a j) :=
      Primrec.list_map (Primrec.list_range.comp hnS) hmap_a.to₂
    exact Primrec.pair hnS (Primrec.pair (Primrec.const 3) (Primrec.pair hlbls hmat))
  exact hraw.of_eq heq

end PCPGadget

end Papers.arxiv_2307_05282

end
