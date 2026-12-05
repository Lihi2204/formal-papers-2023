module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Arseny M. Shur, Stefan
   Zorcic, "Power-free complementary binary morphisms", arXiv:2310.15064,
   https://arxiv.org/abs/2310.15064v3, DOI: https://doi.org/10.1016/j.jcta.2024.105910. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15064.ClippedBase
public import Papers.arxiv_2310_15064.TruncatedTMLemmas

/-!
# Automata, Overlap-Freeness, and Prefix-Suffix Laws for `xSeq` and `ySeq`

This module formalizes the underlying sequence and automaton machinery of Section 3.3 of Shallit,
Shur, and Zorcic, *Power-free complementary binary morphisms* (`arXiv:2310.15064`), inside
`namespace Papers.arxiv_2310_15064` under standard Lean axioms:

1. Automaticity and both LSB-first (`xDFAO`, `yDFAO`) and MSB-first (`xMsdDFAO`, `yMsdDFAO`,
   Figures 2 and 3) DFAOs for `xSeq` ($\mathbf{x} = 0\overline{\mathbf{t}}$) and `ySeq`
   ($\mathbf{y} = 010\mu^2(\mathbf{y})$, OEIS A059448), together with the fixed-point equation
   `ySeq_eq_twisted` and uniqueness `ySeq_unique`.
2. Overlap-freeness (`isOverlapFreeInf_xSeq`, `isOverlapFreeInf_ySeq`), avoidance of `00100` and
   `11011`, and exact prefix-suffix characterizations `x_pref_suff_00_iff`, `x_pref_suff_01_iff`,
   `y_pref_suff_00_iff`, and `y_pref_suff_01_iff`.
3. `HasClippedCubefreeShape` for prefixes `xSeq[0..k-1]` (`k ≥ 5`, `k % 4 = 1`) and
   `ySeq[0..k-1]` (`k ≥ 7`, `k % 4 = 3`).
-/

public section

namespace Papers.arxiv_2310_15064

open PaperLib

/-! ### 1. Binary Digit Helpers, `xSeq`, and `ySeq` Automata -/

section AutomataAndIdentities

private def lsbBits (n : ℕ) : List (Fin 2) :=
  (Nat.digits 2 n).map (Fin.ofNat 2)

private lemma digits_two_mul {n : ℕ} (hn : n ≠ 0) :
    Nat.digits 2 (2 * n) = 0 :: Nat.digits 2 n := by
  rw [← zero_add (2 * n)]
  exact Nat.digits_add 2 (by decide) 0 n (by decide) (Or.inr hn)

private lemma digits_two_mul_add_one (n : ℕ) :
    Nat.digits 2 (2 * n + 1) = 1 :: Nat.digits 2 n := by
  rw [add_comm]
  exact Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))

private lemma lsbBits_zero : lsbBits 0 = [] := by simp [lsbBits]

private lemma lsbBits_two_mul {n : ℕ} (hn : n ≠ 0) :
    lsbBits (2 * n) = 0 :: lsbBits n := by
  simp [lsbBits, digits_two_mul hn]

private lemma lsbBits_two_mul_add_one (n : ℕ) :
    lsbBits (2 * n + 1) = 1 :: lsbBits n := by
  rw [lsbBits, digits_two_mul_add_one n]; rfl

private lemma msdBits_zero : msdBits 0 = [] := by rw [msdBits_def]; simp

private lemma msdBits_one : msdBits 1 = [true] := by decide

private lemma msdBits_two_mul {n : ℕ} (hn : n ≠ 0) :
    msdBits (2 * n) = msdBits n ++ [false] := by
  rw [msdBits_def, digits_two_mul hn, List.reverse_cons, List.map_append, ← msdBits_def]
  rfl

private lemma msdBits_two_mul_add_one (n : ℕ) :
    msdBits (2 * n + 1) = msdBits n ++ [true] := by
  rw [msdBits_def, digits_two_mul_add_one n, List.reverse_cons, List.map_append, ← msdBits_def]
  rfl

private lemma xSeq_one : xSeq 1 = true := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, xSeq_succ, TauCeti.thueMorse_zero]; rfl

private lemma thueMorse_two : TauCeti.thueMorse 2 = true := TauCeti.thueMorse_two_pow 1

private lemma thueMorse_four : TauCeti.thueMorse 4 = true := TauCeti.thueMorse_two_pow 2

private lemma xSeq_two_mul_add_one (n : ℕ) :
    xSeq (2 * n + 1) = !(TauCeti.thueMorse n) := by
  rw [xSeq_succ, TauCeti.thueMorse_two_mul]

private lemma xSeq_two_mul_of_pos {n : ℕ} (hn : 1 ≤ n) :
    xSeq (2 * n) = !(xSeq n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, xSeq_succ,
    TauCeti.thueMorse_two_mul_add_one, xSeq_succ, Bool.not_not]

private lemma xSeq_four_mul (n : ℕ) : xSeq (4 * n) = xSeq n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rfl
  · rw [show 4 * n = 2 * (2 * n) by omega, xSeq_two_mul_of_pos (by omega),
      xSeq_two_mul_of_pos (by omega), Bool.not_not]

private lemma xDFAO_evalFrom_two_three (n : ℕ) :
    (xDFAO.evalFrom 2 (lsbBits n) = if TauCeti.thueMorse n then 3 else 2) ∧
      (xDFAO.evalFrom 3 (lsbBits n) = if TauCeti.thueMorse n then 2 else 3) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [lsbBits_zero, TauCeti.DFAO.evalFrom_nil, TauCeti.DFAO.evalFrom_nil,
        TauCeti.thueMorse_zero]
      exact ⟨rfl, rfl⟩
    · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm0 : m ≠ 0 := by omega
        have h2m : m + m = 2 * m := by omega
        obtain ⟨ih2, ih3⟩ := ih m (by omega)
        rw [h2m, lsbBits_two_mul hm0, TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_cons,
          xDFAO_step_two_zero, xDFAO_step_three_zero, TauCeti.thueMorse_two_mul]
        exact ⟨ih2, ih3⟩
      · obtain ⟨ih2, ih3⟩ := ih m (by omega)
        rw [lsbBits_two_mul_add_one, TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_cons,
          xDFAO_step_two_one, xDFAO_step_three_one, TauCeti.thueMorse_two_mul_add_one, ih3, ih2]
        cases TauCeti.thueMorse m <;> exact ⟨rfl, rfl⟩

private lemma xDFAO_evalFrom_zero_one (n : ℕ) :
    xDFAO.output (xDFAO.evalFrom 0 (lsbBits n)) = xSeq n ∧
      xDFAO.output (xDFAO.evalFrom 1 (lsbBits n)) = xSeq (2 * n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [lsbBits_zero, TauCeti.DFAO.evalFrom_nil, TauCeti.DFAO.evalFrom_nil, Nat.mul_zero,
        xSeq_zero, xDFAO_output_zero, xDFAO_output_one]
      exact ⟨rfl, rfl⟩
    · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm0 : m ≠ 0 := by omega
        have h2m : m + m = 2 * m := by omega
        obtain ⟨ih0, ih1⟩ := ih m (by omega)
        rw [h2m, lsbBits_two_mul hm0, TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_cons,
          xDFAO_step_zero_zero, xDFAO_step_one_zero,
          show 2 * (2 * m) = 4 * m by omega, xSeq_four_mul]
        exact ⟨ih1, ih0⟩
      · rw [lsbBits_two_mul_add_one, TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_cons,
          xDFAO_step_zero_one, xDFAO_step_one_one, xSeq_two_mul_add_one,
          show 2 * (2 * m + 1) = (4 * m + 1) + 1 by omega, xSeq_succ,
          show 4 * m + 1 = 2 * (2 * m) + 1 by omega, TauCeti.thueMorse_two_mul_add_one,
          TauCeti.thueMorse_two_mul, Bool.not_not]
        obtain ⟨h2, h3⟩ := xDFAO_evalFrom_two_three m
        rw [h2, h3]
        cases TauCeti.thueMorse m <;> simp

/-- Evaluation of the LSB-first 4-state automaton `xDFAO` matches `xSeq`. -/
theorem xDFAO_eval (n : ℕ) :
    xDFAO.output (xDFAO.eval ((Nat.digits 2 n).map (Fin.ofNat 2))) = xSeq n := by
  rw [TauCeti.DFAO.eval_eq_evalFrom, xDFAO_start]
  exact (xDFAO_evalFrom_zero_one n).1

/-- `xSeq` is `2`-automatic, witnessed by `xDFAO`. -/
theorem xDFAO_isAutomatic : TauCeti.IsAutomatic 2 xSeq :=
  TauCeti.isAutomatic_iff.mpr ⟨Fin 4, inferInstance, xDFAO, fun n ↦ (xDFAO_eval n).symm⟩

/-- Exact 5-state MSB-first DFAO generating `xSeq` (Figure 2, `xx1.pdf`). -/
@[expose] def xMsdDFAO : TauCeti.DFAO Bool (Fin 5) Bool where
  step q b := match q, b with
    | 0, false => 0 | 0, true => 1
    | 1, false => 2 | 1, true => 3
    | 2, false => 1 | 2, true => 3
    | 3, false => 4 | 3, true => 1
    | 4, false => 3 | 4, true => 1
  start := 0
  output
    | 0 => false | 1 => true | 2 => false | 3 => false | 4 => true

private lemma xMsdDFAO_eval_pos (n : ℕ) (hn : 1 ≤ n) :
    xMsdDFAO.eval (msdBits n) =
      match TauCeti.thueMorse n, xSeq n with
      | true, true => 1
      | true, false => 2
      | false, false => 3
      | false, true => 4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [msdBits_one, TauCeti.thueMorse_one, xSeq_one, TauCeti.DFAO.eval_singleton]
      rfl
    · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm1 : 1 ≤ m := by omega
        have h2m : m + m = 2 * m := by omega
        rw [h2m, msdBits_two_mul (by omega), TauCeti.DFAO.eval_append_singleton,
          ih m (by omega) hm1, TauCeti.thueMorse_two_mul, xSeq_two_mul_of_pos hm1]
        cases TauCeti.thueMorse m <;> cases xSeq m <;> rfl
      · have hm1 : 1 ≤ m := by omega
        rw [msdBits_two_mul_add_one, TauCeti.DFAO.eval_append_singleton,
          ih m (by omega) hm1, TauCeti.thueMorse_two_mul_add_one, xSeq_two_mul_add_one]
        cases TauCeti.thueMorse m <;> cases xSeq m <;> rfl

/-- The MSB-first 5-state DFAO `xMsdDFAO` computes `xSeq` on `msdBits n`. -/
theorem xMsdDFAO_eval_msdBits (n : ℕ) :
    xMsdDFAO.output (xMsdDFAO.eval (msdBits n)) = xSeq n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [msdBits_zero, TauCeti.DFAO.eval_nil]
    rfl
  · rw [xMsdDFAO_eval_pos n (Nat.pos_of_ne_zero hn)]
    cases TauCeti.thueMorse n <;> cases xSeq n <;> rfl

private def zeroParity (n : ℕ) : Bool :=
  decide (((Nat.digits 2 n).dropLast.count 0) % 2 = 1)

private lemma zeroParity_zero : zeroParity 0 = false := by decide
private lemma zeroParity_one : zeroParity 1 = false := by decide

private lemma zeroParity_two_mul {n : ℕ} (hn : n ≠ 0) :
    zeroParity (2 * n) = !(zeroParity n) := by
  have hne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hdrop : (Nat.digits 2 (2 * n)).dropLast = 0 :: (Nat.digits 2 n).dropLast := by
    rw [digits_two_mul hn]
    cases hd : Nat.digits 2 n with
    | nil => exact absurd hd hne
    | cons a l => simp [List.dropLast]
  simp only [zeroParity, hdrop, List.count_cons, beq_self_eq_true, ↓reduceIte]
  rcases Nat.mod_two_eq_zero_or_one ((Nat.digits 2 n).dropLast.count 0) with h | h <;>
    simp [Nat.add_mod, h]

private lemma zeroParity_two_mul_add_one (n : ℕ) :
    zeroParity (2 * n + 1) = zeroParity n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rfl
  · have hne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
    have hdrop : (Nat.digits 2 (2 * n + 1)).dropLast = 1 :: (Nat.digits 2 n).dropLast := by
      rw [digits_two_mul_add_one n]
      cases hd : Nat.digits 2 n with
      | nil => exact absurd hd hne
      | cons a l => simp [List.dropLast]
    rw [zeroParity, zeroParity, hdrop, List.count_cons_of_ne (by decide)]

/-- Base value of the twisted sequence `ySeq`: `ySeq 0 = false`. -/
lemma ySeq_zero : ySeq 0 = false := by decide
private lemma ySeq_one : ySeq 1 = true := by decide
private lemma ySeq_two : ySeq 2 = false := by decide

private lemma ySeq_two_mul (n : ℕ) : ySeq (2 * n) = zeroParity n :=
  zeroParity_two_mul_add_one n

private lemma ySeq_two_mul_add_one (n : ℕ) : ySeq (2 * n + 1) = !(ySeq n) := by
  change zeroParity (2 * n + 1 + 1) = !(zeroParity (n + 1))
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
  exact zeroParity_two_mul (Nat.succ_ne_zero n)

private lemma tmMorph_pow_two_mapLetter (b : Bool) :
    (tmMorph.pow 2).mapLetter b = [b, !b, !b, b] := by cases b <;> decide

/-- Fixed-point equation for `ySeq`: `y = 010 μ²(y)`. -/
theorem ySeq_eq_twisted :
    ySeq 0 = false ∧ ySeq 1 = true ∧ ySeq 2 = false ∧
      ∀ q r : ℕ, (hr : r < 4) →
        ySeq (3 + 4 * q + r) =
          ((tmMorph.pow 2).mapLetter (ySeq q))[r]'(by
            rw [length_tmMorph_pow_mapLetter]; exact hr) := by
  refine ⟨ySeq_zero, ySeq_one, ySeq_two, fun q r hr ↦ ?_⟩
  simp only [tmMorph_pow_two_mapLetter]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · rw [show 3 + 4 * q + 0 = 2 * (2 * q + 1) + 1 by omega,
      ySeq_two_mul_add_one, ySeq_two_mul_add_one, Bool.not_not]; rfl
  · rw [show 3 + 4 * q + 1 = 2 * (2 * (q + 1)) by omega,
      ySeq_two_mul, zeroParity_two_mul (Nat.succ_ne_zero q)]; rfl
  · rw [show 3 + 4 * q + 2 = 2 * (2 * q + 2) + 1 by omega,
      ySeq_two_mul_add_one, show 2 * q + 2 = 2 * (q + 1) by omega, ySeq_two_mul]; rfl
  · rw [show 3 + 4 * q + 3 = 2 * (2 * q + 3) by omega,
      ySeq_two_mul, show 2 * q + 3 = 2 * (q + 1) + 1 by omega, zeroParity_two_mul_add_one]; rfl

/-- Uniqueness of the twisted fixed point: any sequence satisfying `z = 010 μ²(z)` equals `ySeq`.
-/
theorem ySeq_unique {z : ℕ → Bool}
    (h0 : z 0 = false) (h1 : z 1 = true) (h2 : z 2 = false)
    (hstep : ∀ q r : ℕ, (hr : r < 4) →
      z (3 + 4 * q + r) =
        ((tmMorph.pow 2).mapLetter (z q))[r]'(by
          rw [length_tmMorph_pow_mapLetter]; exact hr)) :
    z = ySeq := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn3
    · exact h0.trans ySeq_zero.symm
    · exact h1.trans ySeq_one.symm
    · exact h2.trans ySeq_two.symm
    · set q := (n - 3) / 4
      set r := (n - 3) % 4
      have hr : r < 4 := Nat.mod_lt _ (by decide)
      have hn_eq : n = 3 + 4 * q + r := by omega
      have hq_lt : q < n := by omega
      have hy := ySeq_eq_twisted.2.2.2 q r hr
      have hz := hstep q r hr
      rw [ih q hq_lt] at hz
      rw [hn_eq]
      exact hz.trans hy.symm

private lemma yDFAO_evalFrom_tail (n : ℕ) :
    (yDFAO.evalFrom 1 (lsbBits n) = if zeroParity n then 4 else 1) ∧
      (1 ≤ n → yDFAO.evalFrom 5 (lsbBits n) = if zeroParity n then 4 else 1) ∧
      (1 ≤ n → yDFAO.evalFrom 3 (lsbBits n) = if zeroParity n then 1 else 4) ∧
      (1 ≤ n → yDFAO.evalFrom 4 (lsbBits n) = if zeroParity n then 1 else 4) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [lsbBits_zero, zeroParity_zero, TauCeti.DFAO.evalFrom_nil]
      exact ⟨rfl, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
    · rcases eq_or_ne n 1 with rfl | hn1
      · have hlsb1 : lsbBits 1 = [1] := by decide
        rw [hlsb1, zeroParity_one]
        simp only [TauCeti.DFAO.evalFrom_singleton, yDFAO_step_one_one, yDFAO_step_five_one,
          yDFAO_step_three_one, yDFAO_step_four_one]
        exact ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
      · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hm1 : 1 ≤ m := by omega
          have h2m : m + m = 2 * m := by omega
          obtain ⟨ih1, ih5, ih3, ih4⟩ := ih m (by omega)
          rw [h2m, lsbBits_two_mul (by omega), zeroParity_two_mul (by omega)]
          simp only [TauCeti.DFAO.evalFrom_cons, yDFAO_step_one_zero, yDFAO_step_five_zero,
            yDFAO_step_three_zero, yDFAO_step_four_zero]
          refine ⟨?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
          · rw [ih3 hm1]; cases zeroParity m <;> rfl
          · rw [ih4 hm1]; cases zeroParity m <;> rfl
          · rw [ih1]; cases zeroParity m <;> rfl
          · rw [ih5 hm1]; cases zeroParity m <;> rfl
        · have hm1 : 1 ≤ m := by omega
          obtain ⟨ih1, _, _, ih4⟩ := ih m (by omega)
          rw [lsbBits_two_mul_add_one, zeroParity_two_mul_add_one]
          simp only [TauCeti.DFAO.evalFrom_cons, yDFAO_step_one_one, yDFAO_step_five_one,
            yDFAO_step_three_one, yDFAO_step_four_one]
          exact ⟨ih1, fun _ ↦ ih1, fun _ ↦ ih4 hm1, fun _ ↦ ih4 hm1⟩

private lemma yDFAO_evalFrom_zero_two (n : ℕ) :
    yDFAO.output (yDFAO.evalFrom 0 (lsbBits n)) = ySeq n ∧
      yDFAO.output (yDFAO.evalFrom 2 (lsbBits n)) = ySeq (2 * n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [lsbBits_zero, ySeq_zero, Nat.mul_zero, Nat.zero_add, ySeq_one,
        TauCeti.DFAO.evalFrom_nil, TauCeti.DFAO.evalFrom_nil, yDFAO_output_zero,
        yDFAO_output_two]
      exact ⟨rfl, rfl⟩
    · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm1 : 1 ≤ m := by omega
        have h2m : m + m = 2 * m := by omega
        obtain ⟨ih1, _, _, ih4⟩ := yDFAO_evalFrom_tail m
        rw [h2m, lsbBits_two_mul (by omega), ySeq_two_mul,
          ySeq_two_mul_add_one, ySeq_two_mul, TauCeti.DFAO.evalFrom_cons,
          TauCeti.DFAO.evalFrom_cons, yDFAO_step_zero_zero, yDFAO_step_two_zero, ih1, ih4 hm1]
        cases zeroParity m <;> simp
      · obtain ⟨ih0, ih2⟩ := ih m (by omega)
        rw [lsbBits_two_mul_add_one, TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_cons,
          yDFAO_step_zero_one, yDFAO_step_two_one,
          show 2 * (2 * m + 1) + 1 = 3 + 4 * m + 0 by omega,
          ySeq_eq_twisted.2.2.2 m 0 (by decide)]
        refine ⟨ih2, ?_⟩
        simp only [tmMorph_pow_two_mapLetter]
        exact ih0

/-- Evaluation of the LSB-first 6-state automaton `yDFAO` matches `ySeq`. -/
theorem yDFAO_eval (n : ℕ) :
    yDFAO.output (yDFAO.eval ((Nat.digits 2 n).map (Fin.ofNat 2))) = ySeq n := by
  rw [TauCeti.DFAO.eval_eq_evalFrom, yDFAO_start]
  exact (yDFAO_evalFrom_zero_two n).1

/-- `ySeq` is `2`-automatic, witnessed by `yDFAO`. -/
theorem yDFAO_isAutomatic : TauCeti.IsAutomatic 2 ySeq :=
  TauCeti.isAutomatic_iff.mpr ⟨Fin 6, inferInstance, yDFAO, fun n ↦ (yDFAO_eval n).symm⟩

/-- Exact 5-state MSB-first DFAO generating `ySeq` (Figure 3, `yy1.pdf`). -/
@[expose] def yMsdDFAO : TauCeti.DFAO Bool (Fin 5) Bool where
  step q b := match q, b with
    | 0, false => 0 | 0, true => 1
    | 1, false => 2 | 1, true => 3
    | 2, false => 1 | 2, true => 4
    | 3, false => 2 | 3, true => 1
    | 4, false => 1 | 4, true => 2
  start := 0
  output
    | 0 => false | 1 => true | 2 => false | 3 => false | 4 => true

private lemma yMsdDFAO_eval_pos (n : ℕ) (hn : 1 ≤ n) :
    yMsdDFAO.eval (msdBits n) =
      match zeroParity n, ySeq n with
      | false, true => 1
      | true, false => 2
      | false, false => 3
      | true, true => 4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [msdBits_one, zeroParity_one, ySeq_one, TauCeti.DFAO.eval_singleton]
      rfl
    · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm1 : 1 ≤ m := by omega
        have h2m : m + m = 2 * m := by omega
        rw [h2m, msdBits_two_mul (by omega), TauCeti.DFAO.eval_append_singleton,
          ih m (by omega) hm1, zeroParity_two_mul (by omega), ySeq_two_mul]
        cases zeroParity m <;> cases ySeq m <;> rfl
      · have hm1 : 1 ≤ m := by omega
        rw [msdBits_two_mul_add_one, TauCeti.DFAO.eval_append_singleton,
          ih m (by omega) hm1, zeroParity_two_mul_add_one, ySeq_two_mul_add_one]
        cases zeroParity m <;> cases ySeq m <;> rfl

/-- The MSB-first 5-state DFAO `yMsdDFAO` computes `ySeq` on `msdBits n`. -/
theorem yMsdDFAO_eval_msdBits (n : ℕ) :
    yMsdDFAO.output (yMsdDFAO.eval (msdBits n)) = ySeq n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [msdBits_zero, TauCeti.DFAO.eval_nil]
    rfl
  · rw [yMsdDFAO_eval_pos n (Nat.pos_of_ne_zero hn)]
    cases zeroParity n <;> cases ySeq n <;> rfl

end AutomataAndIdentities

/-! ### 2. Overlap-Freeness, `00100`/`11011` Avoidance, and Prefix-Suffix Laws -/

section OverlapFreeAndPrefixSuffix

private lemma not_thueMorse_odd_shift {q : ℕ}
    (h1 : TauCeti.thueMorse 1 = TauCeti.thueMorse (2 * q + 1 + 1))
    (h2 : TauCeti.thueMorse 2 = TauCeti.thueMorse (2 * q + 1 + 2)) : False := by
  rw [TauCeti.thueMorse_one, show 2 * q + 1 + 1 = 2 * (q + 1) by omega,
    TauCeti.thueMorse_two_mul] at h1
  rw [thueMorse_two, show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by omega,
    TauCeti.thueMorse_two_mul_add_one, ← h1] at h2
  exact Bool.noConfusion h2

private lemma not_thueMorse_prefix_square {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∀ j < m, TauCeti.thueMorse j = TauCeti.thueMorse (m + j) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro h
    rcases eq_or_ne m 1 with rfl | hm1
    · have h0 := h 0 (by omega)
      simp at h0
    · rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · refine ih q (by omega) (by omega) fun j hj ↦ ?_
        have h2j := h (2 * j) (by omega)
        rw [show q + q + 2 * j = 2 * (q + j) by omega,
          TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul] at h2j
        exact h2j
      · exact not_thueMorse_odd_shift (h 1 (by omega)) (h 2 (by omega))

private lemma infSlice_xSeq_succ (s n : ℕ) :
    List.infSlice xSeq (s + 1) n = (List.infSlice TauCeti.thueMorse s n).bitCompl := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  have hj' : j < n := by simpa using hj
  simp [List.getElem_infSlice, List.bitCompl_def, show s + 1 + j = (s + j) + 1 by omega]

private lemma infPrefix_xSeq_succ (m : ℕ) :
    List.infPrefix xSeq (m + 1) = false :: (List.infPrefix TauCeti.thueMorse m).bitCompl := by
  rw [← List.infSlice_zero_left, show m + 1 = 1 + m by omega, List.infSlice_add,
    List.infSlice_one, xSeq_zero, infSlice_xSeq_succ, List.infSlice_zero_left,
    List.singleton_append]

private lemma infPrefix_xSeq_eight :
    List.infPrefix xSeq 8 = [false, true, false, false, true, false, true, true] := by
  have h7 : List.infPrefix TauCeti.thueMorse 7 =
      [false, true, true, false, true, false, false] := by
    simpa [List.infPrefix_take] using congrArg (List.take 7) ThueMorse.infPrefix_thueMorse_sixteen
  rw [infPrefix_xSeq_succ, h7]
  rfl

private lemma infPrefix_xSeq_four :
    List.infPrefix xSeq 4 = [false, true, false, false] := by
  simpa [List.infPrefix_take] using congrArg (List.take 4) infPrefix_xSeq_eight

private lemma xSeq_lt_eight {j : ℕ} (hj : j < 8) :
    xSeq j = [false, true, false, false, true, false, true, true][j]'hj := by
  have h := congrArg (·[j]?) infPrefix_xSeq_eight
  rw [List.getElem?_eq_getElem (by rw [List.length_infPrefix]; exact hj),
    List.getElem_infPrefix, List.getElem?_eq_getElem (by simpa using hj)] at h
  exact Option.some.inj h

/-- Every finite factor of `xSeq` is overlap-free. -/
theorem isOverlapFreeInf_xSeq :
    ∀ w : List Bool, List.IsFactorOfInf w xSeq → List.IsOverlapFreeWord w := by
  intro w hw
  obtain ⟨s, hs⟩ := List.isFactorOfInf_iff.mp hw
  rw [← hs]
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [List.infSlice_zero_left]
    rcases eq_or_ne w.length 0 with hlen0 | hlen0
    · rw [hlen0, List.infPrefix_zero]; exact List.isOverlapFreeWord_nil
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hlen0
      rw [hm, infPrefix_xSeq_succ, List.isOverlapFreeWord_iff]
      intro u ⟨pref, suff, hfull⟩ hov
      rcases pref with _ | ⟨c, pref'⟩
      · rcases hov with ⟨a, x, rfl⟩
        have h0 := congrArg (·[0]?) hfull
        simp only [List.nil_append, List.cons_append, List.getElem?_cons_zero,
          Option.some.injEq] at h0
        subst h0
        have htail : (x ++ [false] ++ x ++ [false]) ++ suff =
            (List.infPrefix TauCeti.thueMorse m).bitCompl := by
          simpa [List.append_assoc] using congrArg List.tail hfull
        have hpre_tm : (x.bitCompl ++ [true]) ++ (x.bitCompl ++ [true]) <+:
            List.infPrefix TauCeti.thueMorse m := by
          refine ⟨suff.bitCompl, ?_⟩
          have hc := congrArg List.bitCompl htail
          simpa [List.bitCompl_def, List.map_map, Function.comp_def, Bool.not_not,
            List.append_assoc] using hc
        set q := x.length + 1
        refine not_thueMorse_prefix_square (m := q) (by omega) fun j hj ↦ ?_
        obtain ⟨r, hr⟩ := hpre_tm
        have hlen_q : (x.bitCompl ++ [true]).length = q := by
          simp [q, List.bitCompl_def]
        have hj_m : j < m := by
          have := congrArg List.length hr
          simp only [List.length_append, List.length_infPrefix, hlen_q] at this; omega
        have hqj_m : q + j < m := by
          have := congrArg List.length hr
          simp only [List.length_append, List.length_infPrefix, hlen_q] at this; omega
        have h1 := congrArg (·[j]?) hr
        have h2 := congrArg (·[q + j]?) hr
        rw [List.getElem?_eq_getElem (by simp only [List.length_append, hlen_q]; omega),
          List.getElem?_eq_getElem (by rw [List.length_infPrefix]; exact hj_m),
          List.getElem_infPrefix,
          List.getElem_append_left (by simp only [List.length_append, hlen_q]; omega),
          List.getElem_append_left (by rw [hlen_q]; exact hj)] at h1
        rw [List.getElem?_eq_getElem (by simp only [List.length_append, hlen_q]; omega),
          List.getElem?_eq_getElem (by rw [List.length_infPrefix]; exact hqj_m),
          List.getElem_infPrefix,
          List.getElem_append_left (by simp only [List.length_append, hlen_q]; omega),
          List.getElem_append_right (by rw [hlen_q]; omega)] at h2
        simp only [hlen_q, Nat.add_sub_cancel_left] at h2
        exact Option.some.inj (h1.symm.trans h2)
      · have htl : pref' ++ u ++ suff = (List.infPrefix TauCeti.thueMorse m).bitCompl := by
          simpa [List.append_assoc] using congrArg List.tail hfull
        have hcb : List.IsOverlapFreeWord (List.infPrefix TauCeti.thueMorse m).bitCompl :=
          isOverlapFreeWord_bitCompl (isOverlapFreeWord_of_isFactorOfInf_thueMorse
            (List.isFactorOfInf_infPrefix TauCeti.thueMorse m))
        exact hcb u ⟨pref', suff, htl⟩ hov
  · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
    rw [infSlice_xSeq_succ]
    exact isOverlapFreeWord_bitCompl (isOverlapFreeWord_of_isFactorOfInf_thueMorse
      (List.isFactorOfInf_infSlice TauCeti.thueMorse s' w.length))

private lemma not_thueMorse_a_a_na_a_a (a : Bool) :
    ¬ List.IsFactorOfInf [a, a, !a, a, a] TauCeti.thueMorse := by
  rintro ⟨s, hs⟩
  have hget : ∀ j (hj : j < 5), TauCeti.thueMorse (s + j) = [a, a, !a, a, a][j]'hj := by
    intro j hj
    have hq := congrArg (·[j]?) hs
    rw [List.getElem?_infSlice, List.getElem?_eq_getElem (by simp; omega),
      ite_eq_left_iff.mpr (by intro hlt; exfalso; apply hlt; simp; omega)] at hq
    exact Option.some.inj hq
  have h01 : TauCeti.thueMorse s = TauCeti.thueMorse (s + 1) := by
    simpa using (hget 0 (by omega)).trans (hget 1 (by omega)).symm
  have h34 : TauCeti.thueMorse (s + 3) = TauCeti.thueMorse (s + 4) := by
    simpa using (hget 3 (by omega)).trans (hget 4 (by omega)).symm
  rcases Nat.even_or_odd s with hev | ⟨m, rfl⟩
  · exact ThueMorse.thueMorse_ne_succ_of_even hev h01
  · have hev2 : Even (2 * m + 1 + 3) := ⟨m + 2, by omega⟩
    exact ThueMorse.thueMorse_ne_succ_of_even hev2 (by simpa [Nat.add_assoc] using h34)

private lemma not_xSeq_a_a_na_a_a (a : Bool) :
    ¬ List.IsFactorOfInf [a, a, !a, a, a] xSeq := by
  rintro ⟨s, hs⟩
  rcases eq_or_ne s 0 with rfl | hs0
  · have hq0 : xSeq 0 = a := by
      have h := congrArg (·[0]?) hs
      simpa [List.getElem?_infPrefix] using h
    have hq1 : xSeq 1 = a := by
      have h := congrArg (·[1]?) hs
      simpa [List.getElem?_infPrefix] using h
    rw [xSeq_zero] at hq0; rw [xSeq_one] at hq1
    exact Bool.false_ne_true (hq0.trans hq1.symm)
  · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
    rw [infSlice_xSeq_succ] at hs
    have htm : List.infSlice TauCeti.thueMorse s' 5 = [!a, !a, a, !a, !a] := by
      have hc := congrArg List.bitCompl hs
      simpa [List.bitCompl_def, List.map_map, Function.comp_def, Bool.not_not] using hc
    have hfac : List.IsFactorOfInf [!a, !a, !(!a), !a, !a] TauCeti.thueMorse := by
      rw [Bool.not_not]; exact ⟨s', htm⟩
    exact not_thueMorse_a_a_na_a_a (!a) hfac

/-- `00100` does not occur as a factor of `xSeq`. -/
theorem not_infix_00100_xSeq :
    ¬ List.IsFactorOfInf [false, false, true, false, false] xSeq :=
  not_xSeq_a_a_na_a_a false

/-- `11011` does not occur as a factor of `xSeq`. -/
theorem not_infix_11011_xSeq :
    ¬ List.IsFactorOfInf [true, true, false, true, true] xSeq :=
  not_xSeq_a_a_na_a_a true

private lemma infSlice_ySeq_three_add_mul_four (i n : ℕ) :
    List.infSlice ySeq (3 + 4 * i) (4 * n) =
      (tmMorph.pow 2).expand (List.infSlice ySeq i n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, List.infSlice_add, ih, List.infSlice_succ ySeq i n,
      WordMorphism.expand_append, WordMorphism.expand_singleton]
    congr 1
    refine List.ext_getElem (by simp) fun r hr₁ _ ↦ ?_
    have hr : r < 4 := by simpa using hr₁
    rw [List.getElem_infSlice, show 3 + 4 * i + 4 * n + r = 3 + 4 * (i + n) + r by omega,
      ySeq_eq_twisted.2.2.2 (i + n) r hr]

private lemma ySeq_three_add_two_mul_ne (m : ℕ) :
    ySeq (3 + 2 * m) ≠ ySeq (3 + 2 * m + 1) := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have h0 := ySeq_eq_twisted.2.2.2 (m / 2) 0 (by decide)
    have h1 := ySeq_eq_twisted.2.2.2 (m / 2) 1 (by decide)
    rw [show 3 + 4 * (m / 2) + 0 = 3 + 2 * m by omega] at h0
    rw [show 3 + 4 * (m / 2) + 1 = 3 + 2 * m + 1 by omega] at h1
    rw [h0, h1]
    simp only [tmMorph_pow_two_mapLetter]
    cases ySeq (m / 2) <;> simp
  · have h2 := ySeq_eq_twisted.2.2.2 (m / 2) 2 (by decide)
    have h3 := ySeq_eq_twisted.2.2.2 (m / 2) 3 (by decide)
    rw [show 3 + 4 * (m / 2) + 2 = 3 + 2 * m by omega] at h2
    rw [show 3 + 4 * (m / 2) + 3 = 3 + 2 * m + 1 by omega] at h3
    rw [h2, h3]
    simp only [tmMorph_pow_two_mapLetter]
    cases ySeq (m / 2) <;> simp

private lemma ySeq_three_add_four_mul_add_one_eq (q : ℕ) :
    ySeq (3 + 4 * q + 1) = ySeq (3 + 4 * q + 2) := by
  have h1 := ySeq_eq_twisted.2.2.2 q 1 (by decide)
  have h2 := ySeq_eq_twisted.2.2.2 q 2 (by decide)
  rw [h1, h2]; cases ySeq q <;> rfl

private lemma ySeq_eight_mod_four {i : ℕ} (hi : 3 ≤ i)
    (h : List.infSlice ySeq i 8 = [false, true, true, false, true, false, false, true] ∨
      List.infSlice ySeq i 8 = [true, false, false, true, false, true, true, false]) :
    (i - 3) % 4 = 0 := by
  set j := i - 3
  have hij : i = 3 + j := by omega
  have hget : ∀ t (ht : t < 8),
      ySeq (3 + j + t) =
        (if List.infSlice ySeq i 8 = [false, true, true, false, true, false, false, true]
          then [false, true, true, false, true, false, false, true]
          else [true, false, false, true, false, true, true, false])[t]'(by
            split_ifs <;> simp [ht]) := by
    intro t ht
    have hq : (List.infSlice ySeq i 8)[t]'(by simp [ht]) =
        (if List.infSlice ySeq i 8 = [false, true, true, false, true, false, false, true]
          then [false, true, true, false, true, false, false, true]
          else [true, false, false, true, false, true, true, false])[t]'(by
            split_ifs <;> simp [ht]) := by
      rcases h with h0 | h0 <;> simp [h0]
    simpa [List.getElem_infSlice, hij] using hq
  have heq12 : ySeq (3 + (j + 1)) = ySeq (3 + (j + 1) + 1) := by
    rw [show 3 + (j + 1) = 3 + j + 1 by omega, show 3 + j + 1 + 1 = 3 + j + 2 by omega,
      hget 1 (by decide), hget 2 (by decide)]
    split_ifs <;> rfl
  have hj_even : j % 2 = 0 := by
    by_contra hodd
    have hmod : (j + 1) % 2 = 0 := by omega
    exact ySeq_three_add_two_mul_ne ((j + 1) / 2)
      (by simpa [show 2 * ((j + 1) / 2) = j + 1 by omega] using heq12)
  have hne34 : ySeq (3 + (j + 3)) ≠ ySeq (3 + (j + 3) + 1) := by
    rw [show 3 + (j + 3) = 3 + j + 3 by omega, show 3 + j + 3 + 1 = 3 + j + 4 by omega,
      hget 3 (by decide), hget 4 (by decide)]
    split_ifs <;> simp
  have hj_ne2 : j % 4 ≠ 2 := by
    intro hmod2
    have heq := ySeq_three_add_four_mul_add_one_eq ((j + 3) / 4)
    rw [show 3 + 4 * ((j + 3) / 4) + 1 = 3 + (j + 3) by omega,
      show 3 + 4 * ((j + 3) / 4) + 2 = 3 + (j + 3) + 1 by omega] at heq
    exact hne34 heq
  omega

private lemma ySeq_four_mul_eq_succ {q : ℕ} (hq : 1 ≤ q) :
    ySeq (4 * q) = ySeq (4 * q + 1) := by
  have h0 := ySeq_eq_twisted.2.2.2 (q - 1) 1 (by decide)
  have h1 := ySeq_eq_twisted.2.2.2 (q - 1) 2 (by decide)
  rw [show 3 + 4 * (q - 1) + 1 = 4 * q by omega] at h0
  rw [show 3 + 4 * (q - 1) + 2 = 4 * q + 1 by omega] at h1
  rw [h0, h1]
  simp only [tmMorph_pow_two_mapLetter]
  cases ySeq (q - 1) <;> rfl

private lemma infSlice_infix_infPrefix (z : ℕ → Bool) {s L N : ℕ} (h : s + L ≤ N) :
    List.infSlice z s L <:+: List.infPrefix z N := by
  rw [← List.infSlice_zero_left]
  refine ⟨List.infSlice z 0 s, List.infSlice z (s + L) (N - s - L), ?_⟩
  have h1 := List.infSlice_add z 0 s (L + (N - s - L))
  rw [Nat.zero_add] at h1
  rw [List.append_assoc, ← List.infSlice_add, ← h1, show s + (L + (N - s - L)) = N by omega]

/-- `ySeq` has no non-empty overlapping prefix and suffix (`y_pref_suff_00` is empty). -/
theorem y_pref_suff_00_iff {i k : ℕ} :
    ¬ (1 ≤ k ∧ k ≤ 2 * i ∧ i < k ∧ ∀ j < i, ySeq j = ySeq (k - i + j)) := by
  rintro ⟨hk1, hk2i, hik, hmatch⟩
  by_cases hi11 : i < 11
  · have hdec : ((List.range 11).all fun a ↦
        (List.range (2 * a + 1)).all fun b ↦
          !(decide (1 ≤ b ∧ a < b)) ||
            !((List.range a).all fun j ↦ ySeq j == ySeq (b - a + j))) = true := by
      decide
    have ha := List.all_eq_true.mp hdec i (List.mem_range.mpr hi11)
    have hb := List.all_eq_true.mp ha k (List.mem_range.mpr (by omega))
    have h1 : decide (1 ≤ k ∧ i < k) = true := decide_eq_true ⟨hk1, hik⟩
    have h2 : ((List.range i).all fun j ↦ ySeq j == ySeq (k - i + j)) = true :=
      List.all_eq_true.mpr fun j hj ↦ beq_iff_eq.mpr (hmatch j (List.mem_range.mp hj))
    rw [h1, h2] at hb
    simp only [Bool.not_true, Bool.false_or] at hb
    exact Bool.noConfusion hb
  · set p := k - i
    have hp1 : 1 ≤ p := by omega
    have hslice : List.infSlice ySeq (3 + p) 8 =
        [false, true, true, false, true, false, false, true] := by
      have h3 : List.infSlice ySeq 3 8 =
          [false, true, true, false, true, false, false, true] := by decide
      rw [← h3]
      refine List.ext_getElem (by simp) fun t ht _ ↦ ?_
      have ht8 : t < 8 := by simpa using ht
      simp only [List.getElem_infSlice]
      rw [show 3 + p + t = p + (3 + t) by omega]
      exact (hmatch (3 + t) (by omega)).symm
    have hmod4 := ySeq_eight_mod_four (i := 3 + p) (by omega) (Or.inl hslice)
    have hp4 : p % 4 = 0 := by simpa using hmod4
    set q := p / 4
    have hq1 : 1 ≤ q := by omega
    have hp_eq : p = 4 * q := by omega
    have heq := (ySeq_zero.symm.trans (hmatch 0 (by omega))).trans (by
      rw [Nat.add_zero, hp_eq, ySeq_four_mul_eq_succ hq1, ← hp_eq,
        ← hmatch 1 (by omega), ySeq_one])
    exact Bool.noConfusion heq

/-- Every finite factor of `ySeq` is overlap-free. -/
theorem isOverlapFreeInf_ySeq :
    ∀ w : List Bool, List.IsFactorOfInf w ySeq → List.IsOverlapFreeWord w := by
  have hlen : ∀ L : ℕ, ∀ s : ℕ, List.IsOverlapFreeWord (List.infSlice ySeq s L) := by
    intro L
    induction L using Nat.strong_induction_on with
    | ind L ih =>
      intro s
      rw [List.isOverlapFreeWord_iff]
      intro U hU hov
      by_cases hUL : U.length < L
      · obtain ⟨i, hi⟩ := List.isFactorOfInf_iff.mp
          ((List.isFactorOfInf_infSlice ySeq s L).of_infix hU)
        exact ih U.length hUL i U (by rw [hi]) hov
      · have hU_len : U.length = L := le_antisymm (by simpa using hU.length_le) (by omega)
        have hU_eq : U = List.infSlice ySeq s L := hU.eq_of_length (by simp [hU_len])
        subst hU_eq
        rcases le_or_gt 3 s with hs3 | hs3
        · have h3L : 3 ≤ L := by have := hov.three_le_length; simpa using this
          set q₀ := (s - 3) / 4
          set r₀ := (s - 3) % 4
          set m := (r₀ + L + 3) / 4
          have hmL : m < L := by omega
          have hsub : List.infSlice ySeq s L <:+: List.infSlice ySeq (3 + 4 * q₀) (4 * m) := by
            refine ⟨List.infSlice ySeq (3 + 4 * q₀) r₀,
              List.infSlice ySeq (s + L) (4 * m - r₀ - L), ?_⟩
            rw [List.append_assoc]
            have h1 := List.infSlice_add ySeq s L (4 * m - r₀ - L)
            rw [← h1]
            have h2 := List.infSlice_add ySeq (3 + 4 * q₀) r₀ (L + (4 * m - r₀ - L))
            rw [show 3 + 4 * q₀ + r₀ = s by omega] at h2
            rw [← h2, show r₀ + (L + (4 * m - r₀ - L)) = 4 * m by omega]
          rw [infSlice_ySeq_three_add_mul_four] at hsub
          have hovf_m : List.IsOverlapFreeWord (List.infSlice ySeq q₀ m) := ih m hmL q₀
          have hovf_exp : List.IsOverlapFreeWord
              ((tmMorph.pow 2).expand (List.infSlice ySeq q₀ m)) := by
            rw [← isExtPowerFreeWord_two_plus_iff]
            exact (thue_tmMorph_two_plus_free.pow 2) _ (isExtPowerFreeWord_two_plus_iff.mpr hovf_m)
          exact hovf_exp.of_infix hsub _ (List.infix_refl _) hov
        · by_cases hL20 : L ≤ 20
          · have hovf23 : List.IsOverlapFreeWord (List.infPrefix ySeq 23) := by decide
            exact hovf23 _ (infSlice_infix_infPrefix ySeq (by omega)) hov
          · have hdrop := (List.isWordOverlap_iff_take_eq_drop.mp hov).2.2
            simp only [List.length_infSlice] at hdrop
            set p := L / 2
            have hp10 : 10 ≤ p := by omega
            have hL_odd : L % 2 = 1 := by
              simpa [List.length_infSlice] using (List.isWordOverlap_iff_take_eq_drop.mp hov).2.1
            have hL_eq : L = 2 * p + 1 := by omega
            have hmatch : ∀ j ≤ p, ySeq (s + j) = ySeq (s + p + j) := by
              intro j hj
              have hq := congrArg (·[j]?) hdrop
              have hlt1 : j < ((List.infSlice ySeq s L).take ((L + 1) / 2)).length := by
                simp; omega
              have hlt2 : j < ((List.infSlice ySeq s L).drop (L / 2)).length := by
                simp; omega
              rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2,
                List.getElem_take, List.getElem_drop, List.getElem_infSlice,
                List.getElem_infSlice, Option.some.injEq] at hq
              simpa [p, Nat.add_assoc] using hq
            have hslice8 : List.infSlice ySeq (3 + p) 8 =
                [false, true, true, false, true, false, false, true] := by
              have h3 : List.infSlice ySeq 3 8 =
                  [false, true, true, false, true, false, false, true] := by decide
              rw [← h3]
              refine List.ext_getElem (by simp) fun t ht _ ↦ ?_
              have ht8 : t < 8 := by simpa using ht
              simp only [List.getElem_infSlice]
              have hm := hmatch (3 - s + t) (by omega)
              rw [show s + (3 - s + t) = 3 + t by omega,
                show s + p + (3 - s + t) = 3 + p + t by omega] at hm
              exact hm.symm
            have hmod4 := ySeq_eight_mod_four (i := 3 + p) (by omega) (Or.inl hslice8)
            have hp4 : p % 4 = 0 := by simpa using hmod4
            set q := p / 4
            have hq3 : 3 ≤ q := by omega
            have hp_eq : p = 4 * q := by omega
            rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | hs12
            · have h0 := hmatch 0 (by omega)
              have h1 := hmatch 1 (by omega)
              simp only [Nat.zero_add, Nat.add_zero] at h0 h1
              rw [hp_eq, ySeq_four_mul_eq_succ (by omega)] at h0
              rw [hp_eq] at h1
              exact Bool.noConfusion (ySeq_zero.symm.trans (h0.trans (h1.symm.trans ySeq_one)))
            · refine y_pref_suff_00_iff (i := q) (k := 2 * q)
                ⟨by omega, by omega, by omega, fun t ht ↦ ?_⟩
              have hm := hmatch (3 - s + 4 * t) (by omega)
              rw [show s + (3 - s + 4 * t) = 3 + 4 * t + 0 by omega,
                show s + p + (3 - s + 4 * t) = 3 + 4 * (q + t) + 0 by omega,
                ySeq_eq_twisted.2.2.2 t 0 (by decide),
                ySeq_eq_twisted.2.2.2 (q + t) 0 (by decide)] at hm
              simp only [tmMorph_pow_two_mapLetter, List.getElem_cons_zero] at hm
              rw [show 2 * q - q = q by omega]; exact hm
  intro w hw
  obtain ⟨s, hs⟩ := List.isFactorOfInf_iff.mp hw
  exact hs ▸ hlen w.length s

private lemma not_ySeq_marker {w : List Bool}
    (hw_len : w.length = 5)
    (hw_pre : ¬ (w <:+: List.infPrefix ySeq 7))
    (hw_morph : ∀ a b : Bool, ¬ (w <:+: (tmMorph.pow 2).expand [a, b])) :
    ¬ List.IsFactorOfInf w ySeq := by
  rintro ⟨s, hs⟩
  rw [hw_len] at hs
  rcases le_or_gt 3 s with hs3 | hs3
  · set q := (s - 3) / 4
    set r := (s - 3) % 4
    have hinf : w <:+: List.infSlice ySeq (3 + 4 * q) 8 := by
      refine ⟨List.infSlice ySeq (3 + 4 * q) r,
        List.infSlice ySeq (s + 5) (8 - r - 5), ?_⟩
      rw [← hs, List.append_assoc, ← List.infSlice_add, ← show 3 + 4 * q + r = s by omega,
        ← List.infSlice_add, show r + (5 + (8 - r - 5)) = 8 by omega]
    have h8 : List.infSlice ySeq (3 + 4 * q) 8 =
        (tmMorph.pow 2).expand [ySeq q, ySeq (q + 1)] := by
      rw [show (8 : ℕ) = 4 * 2 by decide, infSlice_ySeq_three_add_mul_four,
        show List.infSlice ySeq q 2 = [ySeq q, ySeq (q + 1)] by
          rw [List.infSlice_succ, List.infSlice_one]; rfl]
    rw [h8] at hinf
    exact hw_morph (ySeq q) (ySeq (q + 1)) hinf
  · apply hw_pre; rw [← hs]; exact infSlice_infix_infPrefix ySeq (by omega)

/-- `00100` does not occur as a factor of `ySeq`. -/
theorem not_infix_00100_ySeq :
    ¬ List.IsFactorOfInf [false, false, true, false, false] ySeq := by
  refine not_ySeq_marker (by decide) (by decide) fun a b ↦ ?_
  cases a <;> cases b <;> decide

/-- `11011` does not occur as a factor of `ySeq`. -/
theorem not_infix_11011_ySeq :
    ¬ List.IsFactorOfInf [true, true, false, true, true] ySeq := by
  refine not_ySeq_marker (by decide) (by decide) fun a b ↦ ?_
  cases a <;> cases b <;> decide

/-- Characterization of identical prefix-suffix overlaps in `xSeq` (`x_pref_suff_00`). -/
theorem x_pref_suff_00_iff {i k : ℕ} :
    (1 ≤ k ∧ k ≤ 2 * i ∧ i < k ∧ ∀ j < i, xSeq j = xSeq (k - i + j)) ↔
      (i = 3 ∧ k = 6) := by
  constructor
  · rintro ⟨hk1, hk2i, hik, hmatch⟩
    set p := k - i
    have hp1 : 1 ≤ p := by omega
    by_cases hi4 : i < 4
    · let x8 : List Bool := [false, true, false, false, true, false, true, true]
      have hx8 : ∀ idx < 8, xSeq idx = x8[idx]?.getD false := fun idx hidx ↦ by
        rw [xSeq_lt_eight hidx]; interval_cases idx <;> rfl
      have hdec : ((List.range 4).all fun a ↦ (List.range (2 * a + 1)).all fun b ↦
          !(decide (1 ≤ b ∧ a < b)) ||
            !((List.range a).all fun j ↦ x8[j]?.getD false == x8[b - a + j]?.getD false) ||
            decide (a = 3 ∧ b = 6)) = true := by decide
      have ha := List.all_eq_true.mp hdec i (List.mem_range.mpr hi4)
      have hb := List.all_eq_true.mp ha k (List.mem_range.mpr (by omega))
      have h1 : decide (1 ≤ k ∧ i < k) = true := decide_eq_true ⟨hk1, hik⟩
      have h2 : ((List.range i).all fun j ↦
          x8[j]?.getD false == x8[k - i + j]?.getD false) = true :=
        List.all_eq_true.mpr fun j hj ↦ by
          have hj' : j < i := List.mem_range.mp hj
          rw [beq_iff_eq, ← hx8 j (by omega), ← hx8 (k - i + j) (by omega)]
          exact hmatch j hj'
      rw [h1, h2] at hb
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hb
      exact hb
    · exfalso
      have htm : ∀ r < i - 1, TauCeti.thueMorse r = TauCeti.thueMorse (p + r) := by
        intro r hr
        have h := hmatch (r + 1) (by omega)
        rw [xSeq_succ, show p + (r + 1) = (p + r) + 1 by omega, xSeq_succ] at h
        exact Bool.not_inj h
      by_cases hp_lt : p < i - 1
      · refine ThueMorse.not_thueMorse_overlap (m := p) hp1 0 fun r hr ↦ ?_
        simpa using htm r (by omega)
      · by_cases hp_eq : p = i - 1
        · exact not_thueMorse_prefix_square (m := p) hp1 fun r hr ↦ htm r (by omega)
        · have hp_i : p = i := by omega
          rcases Nat.even_or_odd p with ⟨q, hq⟩ | ⟨q, hq⟩
          · refine not_thueMorse_prefix_square (m := q) (by omega) fun s hs ↦ ?_
            have hs2 := htm (2 * s) (by omega)
            rwa [hq, show q + q = 2 * q by omega, show 2 * q + 2 * s = 2 * (q + s) by omega,
              TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul] at hs2
          · refine not_thueMorse_odd_shift (q := q) ?_ ?_
            · have h1 := htm 1 (by omega); rwa [hq] at h1
            · have h2 := htm 2 (by omega); rwa [hq] at h2
  · rintro ⟨rfl, rfl⟩
    refine ⟨by omega, by omega, by omega, fun j hj ↦ ?_⟩
    interval_cases j <;> rw [xSeq_lt_eight (by omega), xSeq_lt_eight (by omega)] <;> rfl

private lemma thueMorse_antiperiod_classify :
    ∀ m p : ℕ, 1 ≤ m → 1 ≤ p → p ≤ m + 1 →
      (∀ r < m, TauCeti.thueMorse r = !(TauCeti.thueMorse (p + r))) →
      ∃ a : ℕ, p = 2 ^ a ∧ (m = 2 ^ a - 1 ∨ m = 2 ^ a) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hm1 hp1 hpm hanti
    rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | hm3
    · rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl
      · exact ⟨0, rfl, Or.inr rfl⟩
      · exact ⟨1, rfl, Or.inl rfl⟩
    · rcases (by omega : p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl
      · have h1 := hanti 1 (by omega)
        rw [TauCeti.thueMorse_one, show 1 + 1 = 2 by rfl, thueMorse_two] at h1
        exact Bool.noConfusion h1
      · exact ⟨1, rfl, Or.inr rfl⟩
      · have h1 := hanti 1 (by omega)
        rw [TauCeti.thueMorse_one, show 3 + 1 = 4 by rfl, thueMorse_four] at h1
        exact Bool.noConfusion h1
    · rcases Nat.even_or_odd p with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hp2q : p = 2 * q := by omega
        set m' := (m + 1) / 2
        have hm'2 : 2 ≤ m' := by omega
        have hm'_lt : m' < m := by omega
        have hanti' : ∀ s < m', TauCeti.thueMorse s = !(TauCeti.thueMorse (q + s)) := by
          intro s hs
          have h2s := hanti (2 * s) (by omega)
          rwa [hp2q, show 2 * q + 2 * s = 2 * (q + s) by omega,
            TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul] at h2s
        obtain ⟨a, hqa, hm'a⟩ := ih m' hm'_lt q (by omega) (by omega) (by omega) hanti'
        have hm'_eq : m' = 2 ^ a := by
          rcases hm'a with hsub | heq
          · have h2pos : 1 ≤ 2 ^ a := Nat.one_le_two_pow; omega
          · exact heq
        refine ⟨a + 1, by rw [hp2q, hqa, pow_succ'], ?_⟩
        rw [pow_succ']
        have hdiv : (m + 1) / 2 = 2 ^ a := hm'_eq
        rcases Nat.mod_two_eq_zero_or_one (m + 1) with hmod | hmod <;> [left; right] <;> omega
      · exfalso
        have h1 := hanti 1 (by omega)
        have h2 := hanti 2 (by omega)
        rw [hq, TauCeti.thueMorse_one, show 2 * q + 1 + 1 = 2 * (q + 1) by omega,
          TauCeti.thueMorse_two_mul] at h1
        rw [hq, thueMorse_two, show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by omega,
          TauCeti.thueMorse_two_mul_add_one, Bool.not_not] at h2
        rw [← h2] at h1
        exact Bool.noConfusion h1

private lemma xSeq_pow_two_even_antiperiod (n j : ℕ) (hj : j < 2 ^ (2 * n)) :
    xSeq j = !(xSeq (2 ^ (2 * n) + j)) := by
  have hpos : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [xSeq_zero, Nat.add_zero, ← show 2 ^ (2 * n) - 1 + 1 = 2 ^ (2 * n) by omega,
      xSeq_succ, Bool.not_not, ThueMorse.thueMorse_two_pow_sub_one]
    simp
  · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rw [xSeq_succ, show 2 ^ (2 * n) + (j' + 1) = (2 ^ (2 * n) + j') + 1 by omega,
      xSeq_succ, TauCeti.thueMorse_two_pow_add (by omega), Bool.not_not]

/-- Characterization of complementary prefix-suffix overlaps in `xSeq` (`x_pref_suff_01`). -/
theorem x_pref_suff_01_iff {i k : ℕ} :
    (1 ≤ k ∧ k ≤ 2 * i ∧ i < k ∧ ∀ j < i, xSeq j = !(xSeq (k - i + j))) ↔
      ∃ n : ℕ, (i = 2 ^ (2 * n) ∧ k = 2 ^ (2 * n + 1)) ∨
        (i = 2 ^ (2 * n) + 1 ∧ k = 2 ^ (2 * n + 1) + 1) := by
  constructor
  · rintro ⟨hk1, hk2i, hik, hmatch⟩
    set p := k - i
    have hp1 : 1 ≤ p := by omega
    have h0 := hmatch 0 (by omega)
    rw [Nat.add_zero, xSeq_zero] at h0
    have hxp : xSeq p = true := by cases hx : xSeq p <;> simp_all
    have htp1 : TauCeti.thueMorse (p - 1) = false := by
      obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      rw [hp', xSeq_succ] at hxp
      simpa [hp'] using Bool.not_inj (hxp.trans (by simp))
    rcases eq_or_ne i 1 with rfl | hi1
    · exact ⟨0, Or.inl ⟨rfl, by omega⟩⟩
    · have hanti : ∀ r < i - 1, TauCeti.thueMorse r = !(TauCeti.thueMorse (p + r)) := by
        intro r hr
        have hj := hmatch (r + 1) (by omega)
        rw [xSeq_succ, show p + (r + 1) = (p + r) + 1 by omega, xSeq_succ, Bool.not_not] at hj
        cases h1 : TauCeti.thueMorse r <;> cases h2 : TauCeti.thueMorse (p + r) <;> simp_all
      obtain ⟨a, hpa, hma⟩ :=
        thueMorse_antiperiod_classify (i - 1) p (by omega) hp1 (by omega) hanti
      rw [hpa, ThueMorse.thueMorse_two_pow_sub_one] at htp1
      have ha_even : a % 2 = 0 := by
        by_contra hodd
        have h1 : a % 2 = 1 := by omega
        simp [h1] at htp1
      refine ⟨a / 2, ?_⟩
      have ha_eq : a = 2 * (a / 2) := by omega
      rw [ha_eq] at hpa hma
      have hpow_succ : 2 ^ (2 * (a / 2) + 1) = 2 ^ (2 * (a / 2)) + 2 ^ (2 * (a / 2)) := by
        rw [pow_succ, mul_two]
      have hpos : 1 ≤ 2 ^ (2 * (a / 2)) := Nat.one_le_two_pow
      rcases hma with hm_sub | hm_eq
      · left; exact ⟨by omega, by omega⟩
      · right; exact ⟨by omega, by omega⟩
  · rintro ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hpos : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
      have hpow : 2 ^ (2 * n + 1) = 2 * 2 ^ (2 * n) := by rw [pow_succ']
      refine ⟨by omega, by omega, by omega, fun j hj ↦ ?_⟩
      rw [hpow, show 2 * 2 ^ (2 * n) - 2 ^ (2 * n) = 2 ^ (2 * n) by omega]
      exact xSeq_pow_two_even_antiperiod n j hj
    · have hpos : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
      have hpow : 2 ^ (2 * n + 1) = 2 * 2 ^ (2 * n) := by rw [pow_succ']
      refine ⟨by omega, by omega, by omega, fun j hj ↦ ?_⟩
      rw [hpow, show 2 * 2 ^ (2 * n) + 1 - (2 ^ (2 * n) + 1) = 2 ^ (2 * n) by omega]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact xSeq_pow_two_even_antiperiod n j hlt
      · have hm2 : 2 ^ (2 * n) + 2 ^ (2 * n) = 2 ^ (2 * n + 1) := by
          rw [pow_succ', two_mul (2 ^ (2 * n))]
        rw [hm2, ← show 2 ^ (2 * n) - 1 + 1 = 2 ^ (2 * n) by omega, xSeq_succ,
          ← show 2 ^ (2 * n + 1) - 1 + 1 = 2 ^ (2 * n + 1) by omega, xSeq_succ, Bool.not_not,
          ThueMorse.thueMorse_two_pow_sub_one, ThueMorse.thueMorse_two_pow_sub_one]
        simp [Nat.add_mod]

/-- Characterization of complementary prefix-suffix overlaps in `ySeq` (`y_pref_suff_01`). -/
theorem y_pref_suff_01_iff {i k : ℕ} :
    (1 ≤ k ∧ k ≤ 2 * i ∧ i < k ∧ ∀ j < i, ySeq j = !(ySeq (k - i + j))) ↔
      (i = 1 ∧ k = 2) ∨ (i = 2 ∧ k = 3) := by
  constructor
  · rintro ⟨hk1, hk2i, hik, hmatch⟩
    by_cases hi11 : i < 11
    · have hdec : ((List.range 11).all fun a ↦
          (List.range (2 * a + 1)).all fun b ↦
            !(decide (1 ≤ b ∧ a < b)) ||
              !((List.range a).all fun j ↦ ySeq j == !(ySeq (b - a + j))) ||
              decide ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3))) = true := by
        decide
      have ha := List.all_eq_true.mp hdec i (List.mem_range.mpr hi11)
      have hb := List.all_eq_true.mp ha k (List.mem_range.mpr (by omega))
      have h1 : decide (1 ≤ k ∧ i < k) = true := decide_eq_true ⟨hk1, hik⟩
      have h2 : ((List.range i).all fun j ↦ ySeq j == !(ySeq (k - i + j))) = true :=
        List.all_eq_true.mpr fun j hj ↦ beq_iff_eq.mpr (hmatch j (List.mem_range.mp hj))
      rw [h1, h2] at hb
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hb
      exact hb
    · exfalso
      set p := k - i
      have hp1 : 1 ≤ p := by omega
      have hslice : List.infSlice ySeq (3 + p) 8 =
          [true, false, false, true, false, true, true, false] := by
        have h3 : (List.infSlice ySeq 3 8).bitCompl =
            [true, false, false, true, false, true, true, false] := by decide
        rw [← h3]
        refine List.ext_getElem (by simp) fun t ht _ ↦ ?_
        have ht8 : t < 8 := by simpa using ht
        simp only [List.bitCompl_def, List.getElem_map, List.getElem_infSlice]
        rw [show 3 + p + t = p + (3 + t) by omega]
        cases h_eq : ySeq (3 + t) <;> have hm := hmatch (3 + t) (by omega) <;>
          cases h_p : ySeq (p + (3 + t)) <;> simp_all
      have hmod4 := ySeq_eight_mod_four (i := 3 + p) (by omega) (Or.inr hslice)
      have hp4 : p % 4 = 0 := by simpa using hmod4
      set q := p / 4
      have hq1 : 1 ≤ q := by omega
      have hp_eq : p = 4 * q := by omega
      have h0 := ySeq_zero.symm.trans (hmatch 0 (by omega))
      rw [Nat.add_zero, hp_eq, ySeq_four_mul_eq_succ hq1, ← hp_eq] at h0
      have h1 := ySeq_one.symm.trans (hmatch 1 (by omega))
      exact Bool.noConfusion (h0.trans h1.symm)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨by omega, by omega, by omega, fun j hj ↦ ?_⟩; interval_cases j; decide
    · refine ⟨by omega, by omega, by omega, fun j hj ↦ ?_⟩; interval_cases j <;> decide

end OverlapFreeAndPrefixSuffix

/-! ### 3. Clipped Shapes for `xSeq` and `ySeq` Prefixes -/

section ClippedShapes

/-- For `k ≥ 5` with `k % 4 = 1`, `List.infPrefix xSeq k` satisfies `HasClippedCubefreeShape`. -/
theorem hasClippedCubefreeShape_infPrefix_xSeq {k : ℕ} (hk5 : 5 ≤ k) (hk4 : k % 4 = 1) :
    HasClippedCubefreeShape (List.infPrefix xSeq k) := by
  have hpre : [false, true, false, false] <+: List.infPrefix xSeq k :=
    infPrefix_xSeq_four ▸ List.infPrefix_prefix_of_le (by omega)
  have hsuf_slice : List.infSlice xSeq (k - 4) 4 <:+ List.infPrefix xSeq k := by
    refine ⟨List.infPrefix xSeq (k - 4), ?_⟩
    rw [← List.infPrefix_add, show k - 4 + 4 = k by omega]
  set q := (k - 5) / 4
  have hk_sub : k - 4 = 4 * q + 1 := by omega
  have hslice_eq : List.infSlice xSeq (k - 4) 4 =
      ((tmMorph.pow 2).mapLetter (TauCeti.thueMorse q)).bitCompl := by
    rw [hk_sub, infSlice_xSeq_succ, show 4 * q = q * 2 ^ 2 by omega,
      show (4 : ℕ) = 2 ^ 2 by decide, infSlice_thueMorse_mul_two_pow]
  have hsuf : [false, true, true, false] <:+ List.infPrefix xSeq k ∨
      [true, false, false, true] <:+ List.infPrefix xSeq k := by
    rw [hslice_eq, tmMorph_pow_two_mapLetter] at hsuf_slice
    cases hq : TauCeti.thueMorse q <;> rw [hq, List.bitCompl_def] at hsuf_slice
    · exact Or.inr hsuf_slice
    · exact Or.inl hsuf_slice
  exact hasClippedCubefreeShape_iff.mpr (Or.inr ⟨Or.inl hpre, hsuf⟩)

/-- For `k ≥ 7` with `k % 4 = 3`, `List.infPrefix ySeq k` satisfies `HasClippedCubefreeShape`. -/
theorem hasClippedCubefreeShape_infPrefix_ySeq {k : ℕ} (hk7 : 7 ≤ k) (hk4 : k % 4 = 3) :
    HasClippedCubefreeShape (List.infPrefix ySeq k) := by
  have hpre : [false, true, false, false] <+: List.infPrefix ySeq k := by
    have h4 : List.infPrefix ySeq 4 = [false, true, false, false] := by decide
    exact h4 ▸ List.infPrefix_prefix_of_le (by omega)
  have hsuf_slice : List.infSlice ySeq (k - 4) 4 <:+ List.infPrefix ySeq k := by
    refine ⟨List.infPrefix ySeq (k - 4), ?_⟩
    rw [← List.infPrefix_add, show k - 4 + 4 = k by omega]
  set q := (k - 7) / 4
  have hk_sub : k - 4 = 3 + 4 * q := by omega
  have hslice_eq : List.infSlice ySeq (k - 4) 4 = (tmMorph.pow 2).mapLetter (ySeq q) := by
    rw [hk_sub, show (4 : ℕ) = 4 * 1 by omega, infSlice_ySeq_three_add_mul_four,
      List.infSlice_one, WordMorphism.expand_singleton]
  have hsuf : [false, true, true, false] <:+ List.infPrefix ySeq k ∨
      [true, false, false, true] <:+ List.infPrefix ySeq k := by
    rw [hslice_eq, tmMorph_pow_two_mapLetter] at hsuf_slice
    cases hq : ySeq q <;> rw [hq] at hsuf_slice
    · exact Or.inl hsuf_slice
    · exact Or.inr hsuf_slice
  exact hasClippedCubefreeShape_iff.mpr (Or.inr ⟨Or.inl hpre, hsuf⟩)


end ClippedShapes

end Papers.arxiv_2310_15064
