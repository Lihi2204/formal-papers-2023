module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Elizabeth Thomas, K Vishnu
   Namboothiri, "A computable formula for evaluating the mean square sum of $L$-functions",
   arXiv:2307.01889, https://arxiv.org/abs/2307.01889v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01889.Defs
public import Papers.arxiv_2307_01889.MeanSquareFormulas
public import Papers.arxiv_2307_01889.Examples

/-!
# Explicit Mean-Square $L$-Value Evaluations at $r = 5$ and $r = 6$ (Section 3.3, Lines 605–617)

This module formalizes the two explicit mean-square Dirichlet $L$-function evaluations in
Subsection 3.3 (*Examples*, lines 605–617) of Neha Elizabeth Thomas and K Vishnu Namboothiri,
*A computable formula for evaluating the mean square sum of $L$-functions* (`arXiv:2307.01889`):

- `Papers.arxiv_2307_01889.sigma2Odd_two` and
  `Papers.arxiv_2307_01889.sum_normSq_dirichletLFunction_five`:
  $$\Sigma_2(k, 2) = -\frac{5}{16632 k^8}\bigl(J_{10}(k) - 22 J_4(k) - 231 J_2(k)\bigr)$$
  and
  $$\sum_{\substack{\chi \pmod{k} \\ \chi \text{ odd}}} |L(5, \chi)|^2 =
  \frac{\pi^{10}\phi(k)}{187110 \, k^{10}}\bigl(J_{10}(k) - 22 J_4(k) - 231 J_2(k)\bigr).$$
- `Papers.arxiv_2307_01889.sigma2Even_three` and
  `Papers.arxiv_2307_01889.sum_normSq_dirichletLFunction_six`:
  $$\Sigma'_2(k, 3) = \frac{1}{2522520 k^{10}}
  \bigl(691 J_{12}(k) + 2860 J_6(k) + 63063 J_4(k) + 573300 J_2(k)\bigr)$$
  and
  $$\sum_{\substack{\chi \pmod{k} \\ \chi \text{ even}}} |L(6, \chi)|^2 =
  \frac{\pi^{12}\phi(k)}{1277025750 \, k^{12}}
  \bigl(691 J_{12}(k) + 2860 J_6(k) + 63063 J_4(k) + 573300 J_2(k)\bigr).$$

## Source correspondence (`main.tex`, `arXiv:2307.01889`)

- Section 3.3 (line 605–608): `sigma2Odd_two`, `sum_normSq_dirichletLFunction_five`.
- Section 3.3 (line 614–617): `sigma2Even_three`, `sum_normSq_dirichletLFunction_six`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01889

open Finset
open scoped Real

section FastTables

private def listIcc (a b : ℕ) : List ℕ :=
  List.range' a (b + 1 - a)

private def listSum {α : Type*} (l : List α) (f : α → ℚ) : ℚ :=
  l.foldl (fun acc x ↦ acc + f x) 0

private def listSumZ {α : Type*} (l : List α) (f : α → ℤ) : ℤ :=
  l.foldl (fun acc x ↦ acc + f x) 0

private lemma sum_Icc_eq_listSum (a b : ℕ) (f : ℕ → ℚ) :
    ∑ x ∈ Finset.Icc a b, f x = listSum (listIcc a b) f := by
  have hval : (Finset.Icc a b).val = ↑(listIcc a b) := rfl
  rw [Finset.sum, hval, Multiset.map_coe, Multiset.sum_coe, List.sum_eq_foldl, listSum,
    List.foldl_map]

private lemma sum_Icc_filter_eq_listSum (a b : ℕ) (p : ℕ → Bool) (f : ℕ → ℚ) :
    ∑ x ∈ (Finset.Icc a b).filter (fun x ↦ p x = true), f x =
      listSum ((listIcc a b).filter p) f := by
  have hval : ((Finset.Icc a b).filter (fun x ↦ p x = true)).val = ↑((listIcc a b).filter p) := rfl
  rw [Finset.sum, hval, Multiset.map_coe, Multiset.sum_coe, List.sum_eq_foldl, listSum,
    List.foldl_map]

private lemma sum_Icc_filter_prop_eq_listSum (a b : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → ℚ) :
    ∑ x ∈ (Finset.Icc a b).filter P, f x =
      listSum ((listIcc a b).filter (fun x ↦ decide (P x))) f := by
  have h : (Finset.Icc a b).filter P =
      (Finset.Icc a b).filter (fun x ↦ decide (P x) = true) := by
    ext x; simp
  rw [h, sum_Icc_filter_eq_listSum]

private lemma listSum_eq_div_listSumZ {α : Type*} (l : List α) (f : α → ℤ) (d : ℚ) :
    listSum l (fun x ↦ (f x : ℚ) / d) = (listSumZ l f : ℚ) / d := by
  unfold listSum listSumZ
  suffices ∀ (l : List α) (acc : ℤ),
      l.foldl (fun a x ↦ a + (f x : ℚ) / d) ((acc : ℚ) / d) =
        ((l.foldl (fun a x ↦ a + f x) acc : ℤ) : ℚ) / d by
    simpa using this l 0
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons]
    have hacc : ((acc : ℚ) / d + (f x : ℚ) / d) = (((acc + f x : ℤ) : ℚ) / d) := by
      rw [Int.cast_add, add_div]
    rw [hacc]
    exact ih (acc + f x)

private lemma listSum_eq_div_listSumZ_of {α : Type*} {l : List α} {f : α → ℚ} {g : α → ℤ}
    {d : ℚ} (hfg : ∀ x ∈ l, f x = (g x : ℚ) / d) :
    listSum l f = (listSumZ l g : ℚ) / d := by
  rw [← listSum_eq_div_listSumZ]
  unfold listSum
  suffices ∀ (l : List α) (acc : ℚ), (∀ x ∈ l, f x = (g x : ℚ) / d) →
      l.foldl (fun a x ↦ a + f x) acc = l.foldl (fun a x ↦ a + (g x : ℚ) / d) acc from
    this l 0 hfg
  intro l
  induction l with
  | nil => intro acc _; rfl
  | cons x xs ih =>
    intro acc hfg
    simp only [List.foldl_cons, hfg x List.mem_cons_self]
    exact ih _ (fun y hy ↦ hfg y (List.mem_cons_of_mem _ hy))

private lemma listSum_congr {α : Type*} {l : List α} {f g : α → ℚ}
    (h : ∀ x ∈ l, f x = g x) : listSum l f = listSum l g := by
  unfold listSum
  suffices ∀ (l : List α) (acc : ℚ), (∀ x ∈ l, f x = g x) →
      l.foldl (fun a x ↦ a + f x) acc = l.foldl (fun a x ↦ a + g x) acc from
    this l 0 h
  intro l
  induction l with
  | nil => intro acc _; rfl
  | cons x xs ih =>
    intro acc h
    simp only [List.foldl_cons, h x List.mem_cons_self]
    exact ih _ (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

private def bernoulliFast : ℕ → ℚ
  | 0 => 1
  | 1 => -1 / 2
  | 2 => 1 / 6
  | 4 => -1 / 30
  | _ => 0

private def bernoulliNum5 : ℕ → ℤ
  | 0 => 30
  | 1 => -15
  | 2 => 5
  | 4 => -1
  | _ => 0

private lemma bernoulli_four_val : bernoulli 4 = -1 / 30 := by
  have h := sum_choose_mul_bernoulli_Icc_pred (r := 5) (by omega)
  rw [show Finset.Icc 0 4 = insert 0 (insert 1 (insert 2 (insert 3 {4}))) by decide] at h
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    zero_ne_one, Nat.reduceEqDiff, not_false_eq_true, or_self] at h
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)
  rw [bernoulli_zero, bernoulli_one, bernoulli_two, hb3] at h
  simp only [Nat.choose] at h
  push_cast at h
  norm_num at h
  have hreal : (bernoulli 4 : ℝ) = (-1 / 30 : ℚ) := by push_cast; linarith
  exact_mod_cast hreal

private lemma bernoulliFast_eq :
    ∀ q ∈ Finset.Icc 0 4, bernoulliFast q = bernoulli q := by
  intro q hq
  obtain ⟨_, hq4⟩ := Finset.mem_Icc.mp hq
  interval_cases q
  · exact bernoulli_zero.symm
  · rw [bernoulli_one]; norm_num [bernoulliFast]
  · rw [bernoulli_two]; norm_num [bernoulliFast]
  · exact (bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)).symm
  · exact bernoulli_four_val.symm

private lemma bernoulliFast_eq_div :
    ∀ q ∈ Finset.Icc 0 4, bernoulliFast q = (bernoulliNum5 q : ℚ) / 30 := by
  intro q hq
  obtain ⟨_, hq4⟩ := Finset.mem_Icc.mp hq
  interval_cases q <;> norm_num [bernoulliFast, bernoulliNum5]

private def alkanCoeffFast : ℕ → ℕ → ℤ
  | 0, 1 => 1
  | 1, 1 => -1 | 1, 2 => -1
  | 2, 1 => 1  | 2, 2 => 3   | 2, 3 => 2
  | 3, 1 => -1 | 3, 2 => -7  | 3, 3 => -12  | 3, 4 => -6
  | 4, 1 => 1  | 4, 2 => 15  | 4, 3 => 50   | 4, 4 => 60   | 4, 5 => 24
  | 5, 1 => -1 | 5, 2 => -31 | 5, 3 => -180 | 5, 4 => -390 | 5, 5 => -360 | 5, 6 => -120
  | _, _ => 0

private lemma alkanCoeffFast_eq :
    ∀ q ∈ Finset.Icc 0 5, ∀ j ∈ Finset.Icc 1 6, alkanCoeffFast q j = alkanCoeff q j := by
  decide

private def factFast : ℕ → ℚ
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 6 | 4 => 24 | 5 => 120 | 6 => 720
  | 7 => 5040 | 8 => 40320 | 9 => 362880 | 10 => 3628800 | 11 => 39916800 | 12 => 479001600
  | _ => 1

private lemma factFast_eq :
    ∀ n ∈ Finset.Icc 0 12, factFast n = (n.factorial : ℚ) := by
  decide

private def pow2Fast : ℕ → ℚ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64
  | 7 => 128 | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192
  | _ => 1

private lemma pow2Fast_eq :
    ∀ n ∈ Finset.Icc 0 13, pow2Fast n = (2 : ℚ) ^ n := by
  decide

private def factInv12 : ℕ → ℤ
  | 0 => 479001600 | 1 => 479001600 | 2 => 239500800 | 3 => 79833600
  | 4 => 19958400 | 5 => 3991680 | 6 => 665280 | 7 => 95040
  | 8 => 11880 | 9 => 1320 | 10 => 132 | 11 => 12 | 12 => 1
  | _ => 0

private lemma factFast_inv12 :
    ∀ n ∈ Finset.Icc 0 12, 1 / factFast n = (factInv12 n : ℚ) / 479001600 := by
  intro n hn
  obtain ⟨_, hn12⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;> norm_num [factFast, factInv12]

private def factInv6 : ℕ → ℤ
  | 0 => 720 | 1 => 720 | 2 => 360 | 3 => 120 | 4 => 30 | 5 => 6 | 6 => 1
  | _ => 0

private lemma factFast_inv6 :
    ∀ n ∈ Finset.Icc 0 6, 1 / factFast n = (factInv6 n : ℚ) / 720 := by
  intro n hn
  obtain ⟨_, hn6⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;> norm_num [factFast, factInv6]

private def pow2Inv13 : ℕ → ℤ
  | 0 => 8192 | 1 => 4096 | 2 => 2048 | 3 => 1024 | 4 => 512 | 5 => 256 | 6 => 128
  | 7 => 64 | 8 => 32 | 9 => 16 | 10 => 8 | 11 => 4 | 12 => 2 | 13 => 1
  | _ => 0

private lemma pow2Fast_inv13 :
    ∀ n ∈ Finset.Icc 0 13, 1 / pow2Fast n = (pow2Inv13 n : ℚ) / 8192 := by
  intro n hn
  obtain ⟨_, hn13⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;> norm_num [pow2Fast, pow2Inv13]

private def negOnePowQ (k : ℕ) : ℚ :=
  if k % 2 = 0 then 1 else -1

private def negOnePowZ (k : ℕ) : ℤ :=
  if k % 2 = 0 then 1 else -1

private lemma negOnePowZ_cast (k : ℕ) : (negOnePowZ k : ℚ) = negOnePowQ k := by
  simp only [negOnePowZ, negOnePowQ]
  split_ifs <;> rfl

private lemma negOnePowQ_eq (k : ℕ) : negOnePowQ k = (-1 : ℚ) ^ k := by
  induction k with
  | zero => simp [negOnePowQ]
  | succ k ih =>
    have hpar : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hpar with hk | hk
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp only [negOnePowQ, hk1, ↓reduceIte, pow_succ]
      rw [← ih]
      simp only [negOnePowQ, hk, ↓reduceIte]
      norm_num
    · have hk0 : k % 2 ≠ 0 := by omega
      have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [negOnePowQ, hk1, ↓reduceIte, pow_succ]
      rw [← ih]
      simp only [negOnePowQ, hk0, ↓reduceIte]
      norm_num

private def sinCoeffNum6 : ℕ → ℕ → ℤ
  | 0, 0 => 638512875
  | 1, 1 => 212837625
  | 2, 1 => 141891750
  | 2, 2 => 14189175
  | 3, 1 => 113513400
  | 3, 2 => 14189175
  | 3, 3 => 1351350
  | 4, 1 => 97297200
  | 4, 2 => 13243230
  | 4, 3 => 1801800
  | 4, 4 => 135135
  | 5, 1 => 86486400
  | 5, 2 => 12312300
  | 5, 3 => 1951950
  | 5, 4 => 225225
  | 5, 5 => 13650
  | 6, 1 => 78624000
  | 6, 2 => 11507496
  | 6, 3 => 1987700
  | 6, 4 => 279279
  | 6, 5 => 27300
  | 6, 6 => 1382
  | _, _ => 0

private lemma sinCoeff_eq_div6 :
    ∀ n ∈ Finset.Icc 0 6, ∀ i ∈ Finset.Icc 0 6,
      sinCoeff n i = (sinCoeffNum6 n i : ℚ) / 638512875 := by
  intro n hn i hi
  obtain ⟨_, hn6⟩ := Finset.mem_Icc.mp hn
  obtain ⟨_, hi6⟩ := Finset.mem_Icc.mp hi
  interval_cases n <;> interval_cases i <;>
    (rw [sinCoeff_def]; dsimp only [sinCoeffNum6]; norm_num)

private def sigma2CommonDen : ℚ :=
  30 * 30 * 8192 * 720 * 479001600 * 638512875

private lemma sum_q_eq_listSum0124 (f : ℕ → ℚ) :
    (∑ q ∈ Finset.Icc 0 4, if q = 3 then 0 else f q) = listSum [0, 1, 2, 4] f := by
  have hIcc : Finset.Icc 0 4 = {0, 1, 2, 3, 4} := by decide
  rw [hIcc]
  simp [listSum]
  ring

private lemma sigma2_inner_eq_div {m₁ m₂ i : ℕ} (hm₁ : m₁ ≤ 5) (hm₂ : m₂ ≤ 5) (hi : i ≤ 6) :
    (listSum (listIcc 1 (m₁ + 1)) fun α ↦
      (alkanCoeffFast m₁ α : ℚ) *
        ((listSum ((listIcc 1 (m₂ + 1)).filter (fun β ↦ decide (Even (α + β)))) fun β ↦
            listSum (listIcc 0 ((α + β) / 2)) fun c ↦
              listSum (listIcc 0 ((α + β - 2 * c) / 2)) fun d ↦
                negOnePowQ (c + d + (α + β) / 2) * (alkanCoeffFast m₂ β : ℚ) *
                  (((α + β : ℕ) : ℚ) * factFast (α + β - c - 1) /
                    (pow2Fast (2 * c + 1) * factFast c * factFast (α + β - 2 * c))) *
                  (Nat.choose ((α + β - 2 * c) / 2) d : ℚ) *
                  sinCoeff ((α + β - 2 * d) / 2) i) +
         (listSum ((listIcc 1 (m₂ + 1)).filter (fun β ↦ decide (¬ Even (α + β)))) fun β ↦
            listSum (listIcc 0 ((α + β - 1) / 2)) fun e ↦
              listSum (listIcc 0 ((α + β - 2 * e - 1) / 2)) fun f ↦
                negOnePowQ (e + f + (α + β + 1) / 2) * (alkanCoeffFast m₂ β : ℚ) *
                  (factFast (α + β - e - 1) /
                    (pow2Fast (2 * e + 1) * factFast e * factFast (α + β - 2 * e - 1))) *
                  (Nat.choose ((α + β - 2 * e - 1) / 2) f : ℚ) *
                  sinCoeff ((α + β - 2 * f - 1) / 2) i))) =
      ((listSumZ (listIcc 1 (m₁ + 1)) fun α ↦
        alkanCoeffFast m₁ α *
          ((listSumZ ((listIcc 1 (m₂ + 1)).filter (fun β ↦ decide (Even (α + β)))) fun β ↦
              listSumZ (listIcc 0 ((α + β) / 2)) fun c ↦
                listSumZ (listIcc 0 ((α + β - 2 * c) / 2)) fun d ↦
                  negOnePowZ (c + d + (α + β) / 2) * alkanCoeffFast m₂ β *
                    ((α + β : ℕ) : ℤ) * ((α + β - c - 1).factorial : ℤ) *
                    pow2Inv13 (2 * c + 1) * factInv6 c * factInv12 (α + β - 2 * c) *
                    (Nat.choose ((α + β - 2 * c) / 2) d : ℤ) *
                    sinCoeffNum6 ((α + β - 2 * d) / 2) i) +
           (listSumZ ((listIcc 1 (m₂ + 1)).filter (fun β ↦ decide (¬ Even (α + β)))) fun β ↦
              listSumZ (listIcc 0 ((α + β - 1) / 2)) fun e ↦
                listSumZ (listIcc 0 ((α + β - 2 * e - 1) / 2)) fun f ↦
                  negOnePowZ (e + f + (α + β + 1) / 2) * alkanCoeffFast m₂ β *
                    ((α + β - e - 1).factorial : ℤ) *
                    pow2Inv13 (2 * e + 1) * factInv6 e * factInv12 (α + β - 2 * e - 1) *
                    (Nat.choose ((α + β - 2 * e - 1) / 2) f : ℤ) *
                    sinCoeffNum6 ((α + β - 2 * f - 1) / 2) i)) : ℤ) : ℚ) /
        (8192 * 720 * 479001600 * 638512875) := by
  rw [← listSum_eq_div_listSumZ, ← sum_Icc_eq_listSum, ← sum_Icc_eq_listSum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα' := Finset.mem_Icc.mp hα
  push_cast
  rw [mul_div_assoc, add_div]
  congr 1
  congr 1
  · rw [← listSum_eq_div_listSumZ, ← sum_Icc_filter_eq_listSum, ← sum_Icc_filter_eq_listSum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβ' := Finset.mem_Icc.mp (Finset.mem_filter.mp hβ).1
    rw [← listSum_eq_div_listSumZ, ← sum_Icc_eq_listSum, ← sum_Icc_eq_listSum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hc' := Finset.mem_Icc.mp hc
    rw [← listSum_eq_div_listSumZ, ← sum_Icc_eq_listSum, ← sum_Icc_eq_listSum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd' := Finset.mem_Icc.mp hd
    have hf1 := factFast_eq (α + β - c - 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    have hp := pow2Fast_inv13 (2 * c + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    have hf2 := factFast_inv6 c (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    have hf3 := factFast_inv12 (α + β - 2 * c) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    have hs := sinCoeff_eq_div6 ((α + β - 2 * d) / 2)
      (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩) i (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hi⟩)
    rw [← negOnePowZ_cast, hf1, hs]
    have hdiv :
        ((negOnePowZ (c + d + (α + β) / 2) : ℚ) * (alkanCoeffFast m₂ β : ℚ) *
          (((α : ℚ) + (β : ℚ)) * ((α + β - c - 1).factorial : ℚ) /
            (pow2Fast (2 * c + 1) * factFast c * factFast (α + β - 2 * c))) *
          (Nat.choose ((α + β - 2 * c) / 2) d : ℚ) *
          ((sinCoeffNum6 ((α + β - 2 * d) / 2) i : ℚ) / 638512875)) =
        (negOnePowZ (c + d + (α + β) / 2) : ℚ) * (alkanCoeffFast m₂ β : ℚ) *
          ((α : ℚ) + (β : ℚ)) * ((α + β - c - 1).factorial : ℚ) *
          (1 / pow2Fast (2 * c + 1)) * (1 / factFast c) * (1 / factFast (α + β - 2 * c)) *
          (Nat.choose ((α + β - 2 * c) / 2) d : ℚ) *
          ((sinCoeffNum6 ((α + β - 2 * d) / 2) i : ℚ) / 638512875) := by ring
    rw [hdiv, hp, hf2, hf3]
    push_cast
    ring
  · rw [← listSum_eq_div_listSumZ, ← sum_Icc_filter_eq_listSum, ← sum_Icc_filter_eq_listSum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβ' := Finset.mem_Icc.mp (Finset.mem_filter.mp hβ).1
    rw [← listSum_eq_div_listSumZ, ← sum_Icc_eq_listSum, ← sum_Icc_eq_listSum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he' := Finset.mem_Icc.mp he
    rw [← listSum_eq_div_listSumZ, ← sum_Icc_eq_listSum, ← sum_Icc_eq_listSum]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hf' := Finset.mem_Icc.mp hf
    have hf1 := factFast_eq (α + β - e - 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    have hp := pow2Fast_inv13 (2 * e + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    have hf2 := factFast_inv6 e (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    have hf3 := factFast_inv12 (α + β - 2 * e - 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    have hs := sinCoeff_eq_div6 ((α + β - 2 * f - 1) / 2)
      (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩) i (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hi⟩)
    rw [← negOnePowZ_cast, hf1, hs]
    have hdiv :
        ((negOnePowZ (e + f + (α + β + 1) / 2) : ℚ) * (alkanCoeffFast m₂ β : ℚ) *
          (((α + β - e - 1).factorial : ℚ) /
            (pow2Fast (2 * e + 1) * factFast e * factFast (α + β - 2 * e - 1))) *
          (Nat.choose ((α + β - 2 * e - 1) / 2) f : ℚ) *
          ((sinCoeffNum6 ((α + β - 2 * f - 1) / 2) i : ℚ) / 638512875)) =
        (negOnePowZ (e + f + (α + β + 1) / 2) : ℚ) * (alkanCoeffFast m₂ β : ℚ) *
          ((α + β - e - 1).factorial : ℚ) *
          (1 / pow2Fast (2 * e + 1)) * (1 / factFast e) * (1 / factFast (α + β - 2 * e - 1)) *
          (Nat.choose ((α + β - 2 * e - 1) / 2) f : ℚ) *
          ((sinCoeffNum6 ((α + β - 2 * f - 1) / 2) i : ℚ) / 638512875) := by ring
    rw [hdiv, hp, hf2, hf3]
    push_cast
    ring

end FastTables

section OddMeanSquareExample

/-- Computable rational coefficient of $k^{p - 10} J_{2i}(k)$ in $\Sigma_2(k, 2)$, where
$p = q_1 + q_2 + j + s \in \{2, \dots, 10\}$ and $i \in \{0, \dots, 5\}$. -/
private def sigma2OddTwoCoeff (p i : ℕ) : ℚ :=
  listSum [0, 1, 2, 4] fun q₁ ↦
    listSum [0, 1, 2, 4] fun q₂ ↦
      bernoulliFast q₁ * bernoulliFast q₂ * (Nat.choose 5 q₁ : ℚ) * (Nat.choose 5 q₂ : ℚ) *
        listSum (listIcc 1 (5 - q₁)) fun j ↦
          if q₁ + q₂ + j < p ∧ p ≤ q₁ + q₂ + j + (5 - q₂) then
            listSum (listIcc 1 (5 - q₂)) fun s ↦
              if q₁ + q₂ + j + s = p then
                (Nat.choose (5 - q₁) j : ℚ) * (Nat.choose (5 - q₂) s : ℚ) *
                  listSum (listIcc 1 (6 - q₁ - j)) fun α ↦
                    (alkanCoeffFast (5 - q₁ - j) α : ℚ) *
                      ((listSum ((listIcc 1 (6 - q₂ - s)).filter (fun β ↦ decide (Even (α + β))))
                          fun β ↦
                            listSum (listIcc 0 ((α + β) / 2)) fun c ↦
                              listSum (listIcc 0 ((α + β - 2 * c) / 2)) fun d ↦
                                negOnePowQ (c + d + (α + β) / 2) *
                                  (alkanCoeffFast (5 - q₂ - s) β : ℚ) *
                                  (((α + β : ℕ) : ℚ) * factFast (α + β - c - 1) /
                                    (pow2Fast (2 * c + 1) * factFast c *
                                      factFast (α + β - 2 * c))) *
                                  (Nat.choose ((α + β - 2 * c) / 2) d : ℚ) *
                                  sinCoeff ((α + β - 2 * d) / 2) i) +
                       (listSum ((listIcc 1 (6 - q₂ - s)).filter (fun β ↦ decide (¬ Even (α + β))))
                          fun β ↦
                            listSum (listIcc 0 ((α + β - 1) / 2)) fun e ↦
                              listSum (listIcc 0 ((α + β - 2 * e - 1) / 2)) fun f ↦
                                negOnePowQ (e + f + (α + β + 1) / 2) *
                                  (alkanCoeffFast (5 - q₂ - s) β : ℚ) *
                                  (factFast (α + β - e - 1) /
                                    (pow2Fast (2 * e + 1) * factFast e *
                                      factFast (α + β - 2 * e - 1))) *
                                  (Nat.choose ((α + β - 2 * e - 1) / 2) f : ℚ) *
                                  sinCoeff ((α + β - 2 * f - 1) / 2) i))
              else 0
          else 0

/-- Pure-integer numerator of `sigma2OddTwoCoeff p i` over `sigma2CommonDen`. -/
private def sigma2OddTwoCoeffNum (p i : ℕ) : ℤ :=
  listSumZ [0, 1, 2, 4] fun q₁ ↦
    listSumZ [0, 1, 2, 4] fun q₂ ↦
      bernoulliNum5 q₁ * bernoulliNum5 q₂ * (Nat.choose 5 q₁ : ℤ) * (Nat.choose 5 q₂ : ℤ) *
        listSumZ (listIcc 1 (5 - q₁)) fun j ↦
          if q₁ + q₂ + j < p ∧ p ≤ q₁ + q₂ + j + (5 - q₂) then
            listSumZ (listIcc 1 (5 - q₂)) fun s ↦
              if q₁ + q₂ + j + s = p then
                (Nat.choose (5 - q₁) j : ℤ) * (Nat.choose (5 - q₂) s : ℤ) *
                  listSumZ (listIcc 1 (6 - q₁ - j)) fun α ↦
                    alkanCoeffFast (5 - q₁ - j) α *
                      ((listSumZ ((listIcc 1 (6 - q₂ - s)).filter (fun β ↦ decide (Even (α + β))))
                          fun β ↦
                            listSumZ (listIcc 0 ((α + β) / 2)) fun c ↦
                              listSumZ (listIcc 0 ((α + β - 2 * c) / 2)) fun d ↦
                                negOnePowZ (c + d + (α + β) / 2) * alkanCoeffFast (5 - q₂ - s) β *
                                  ((α + β : ℕ) : ℤ) * ((α + β - c - 1).factorial : ℤ) *
                                  pow2Inv13 (2 * c + 1) * factInv6 c * factInv12 (α + β - 2 * c) *
                                  (Nat.choose ((α + β - 2 * c) / 2) d : ℤ) *
                                  sinCoeffNum6 ((α + β - 2 * d) / 2) i) +
                       (listSumZ ((listIcc 1 (6 - q₂ - s)).filter
                            (fun β ↦ decide (¬ Even (α + β))))
                          fun β ↦
                            listSumZ (listIcc 0 ((α + β - 1) / 2)) fun e ↦
                              listSumZ (listIcc 0 ((α + β - 2 * e - 1) / 2)) fun f ↦
                                negOnePowZ (e + f + (α + β + 1) / 2) *
                                  alkanCoeffFast (5 - q₂ - s) β *
                                  ((α + β - e - 1).factorial : ℤ) *
                                  pow2Inv13 (2 * e + 1) * factInv6 e *
                                  factInv12 (α + β - 2 * e - 1) *
                                  (Nat.choose ((α + β - 2 * e - 1) / 2) f : ℤ) *
                                  sinCoeffNum6 ((α + β - 2 * f - 1) / 2) i))
              else 0
          else 0

private lemma sigma2OddTwoCoeff_eq_div {p i : ℕ} (hi : i ≤ 5) :
    sigma2OddTwoCoeff p i = (sigma2OddTwoCoeffNum p i : ℚ) / sigma2CommonDen := by
  unfold sigma2OddTwoCoeff sigma2OddTwoCoeffNum sigma2CommonDen
  refine listSum_eq_div_listSumZ_of fun q₁ hq₁ ↦ ?_
  have hq₁_le : q₁ ≤ 4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₁
    rcases hq₁ with rfl | rfl | rfl | rfl <;> omega
  refine listSum_eq_div_listSumZ_of fun q₂ hq₂ ↦ ?_
  have hq₂_le : q₂ ≤ 4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₂
    rcases hq₂ with rfl | rfl | rfl | rfl <;> omega
  rw [bernoulliFast_eq_div q₁ (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hq₁_le⟩),
    bernoulliFast_eq_div q₂ (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hq₂_le⟩)]
  have hdiv5 : ∀ (a b c d e f : ℚ),
      e = f / (8192 * 720 * 479001600 * 638512875) →
      (a / 30) * (b / 30) * c * d * e =
        (a * b * c * d * f) / (30 * 30 * 8192 * 720 * 479001600 * 638512875) := by
    intro a b c d e f h; rw [h]; ring
  simp only [Int.cast_mul, Int.cast_natCast]
  refine hdiv5 _ _ _ _ _ _ ?_
  refine listSum_eq_div_listSumZ_of fun j hj ↦ ?_
  rw [listIcc, List.mem_range'] at hj
  split_ifs with hcond
  · refine listSum_eq_div_listSumZ_of fun s hs ↦ ?_
    rw [listIcc, List.mem_range'] at hs
    split_ifs with hp_eq
    · have hm₁ : 6 - q₁ - j = 5 - q₁ - j + 1 := by omega
      have hm₂ : 6 - q₂ - s = 5 - q₂ - s + 1 := by omega
      rw [hm₁, hm₂,
        sigma2_inner_eq_div (m₁ := 5 - q₁ - j) (m₂ := 5 - q₂ - s) (by omega) (by omega)
          (by omega : i ≤ 6),
        Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, mul_div_assoc]
    · simp
  · simp

private def sigma2OddTwoTarget : ℕ → ℤ
  | 1 => 50 * 30 * 30 * 8192 * 479001600 * 638512875
  | 2 => 91216125000 * 30 * 8192 * 479001600
  | 5 => -5 * 30 * 30 * 1024 * 80 * 2764125 * 479001600
  | _ => 0

private def sigma2OddTwoRow (p : ℕ) : List ℤ :=
  (List.range 6).map (sigma2OddTwoCoeffNum p)

private lemma sigma2OddTwoRow_eq :
    ∀ p ∈ Finset.Icc 2 10,
      sigma2OddTwoRow p =
        if p = 2 then (List.range 6).map sigma2OddTwoTarget else [0, 0, 0, 0, 0, 0] := by
  decide

private lemma sigma2OddTwoCoeff_spec :
    (∀ p ∈ Finset.Icc 3 10, ∀ i ∈ Finset.Icc 0 5, sigma2OddTwoCoeff p i = 0) ∧
      sigma2OddTwoCoeff 2 0 = 0 ∧
      sigma2OddTwoCoeff 2 1 = 1155 / 16632 ∧
      sigma2OddTwoCoeff 2 2 = 110 / 16632 ∧
      sigma2OddTwoCoeff 2 3 = 0 ∧
      sigma2OddTwoCoeff 2 4 = 0 ∧
      sigma2OddTwoCoeff 2 5 = -(5 / 16632) := by
  have heval (p i : ℕ) (hp : p ∈ Finset.Icc 2 10) (hi : i ≤ 5) :
      sigma2OddTwoCoeff p i =
        ((if p = 2 then sigma2OddTwoTarget i else 0 : ℤ) : ℚ) / sigma2CommonDen := by
    rw [sigma2OddTwoCoeff_eq_div hi]
    have hrow := sigma2OddTwoRow_eq p hp
    have hget := congrArg (fun l ↦ l[i]?) hrow
    have hi6 : i < 6 := by omega
    by_cases hp2 : p = 2
    · subst hp2
      simp only [sigma2OddTwoRow, ↓reduceIte, List.getElem?_map, List.getElem?_range, hi6,
        Option.map_some, Option.some.injEq] at hget
      simp only [↓reduceIte, hget]
    · simp only [sigma2OddTwoRow, hp2, ↓reduceIte, List.getElem?_map, List.getElem?_range, hi6,
        Option.map_some] at hget
      interval_cases i <;>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hget <;>
        simp only [hp2, ↓reduceIte, hget, Int.cast_zero]
  refine ⟨fun p hp i hi ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hp' := Finset.mem_Icc.mp hp
    have hi' := Finset.mem_Icc.mp hi
    rw [heval p i (Finset.mem_Icc.mpr ⟨by omega, hp'.2⟩) hi'.2, ite_eq_right (by omega),
      Int.cast_zero, zero_div]
  · rw [heval 2 0 (by decide) (by omega)]; norm_num [sigma2OddTwoTarget, sigma2CommonDen]
  · rw [heval 2 1 (by decide) (by omega)]; norm_num [sigma2OddTwoTarget, sigma2CommonDen]
  · rw [heval 2 2 (by decide) (by omega)]; norm_num [sigma2OddTwoTarget, sigma2CommonDen]
  · rw [heval 2 3 (by decide) (by omega)]; norm_num [sigma2OddTwoTarget, sigma2CommonDen]
  · rw [heval 2 4 (by decide) (by omega)]; norm_num [sigma2OddTwoTarget, sigma2CommonDen]
  · rw [heval 2 5 (by decide) (by omega)]; norm_num [sigma2OddTwoTarget, sigma2CommonDen]

private lemma rat_cast_outer_prod (b1 b2 : ℚ) (c1 c2 c3 c4 : ℕ) (s : ℚ) :
    ((b1 * b2 * (c1 : ℚ) * (c2 : ℚ) * (c3 : ℚ) * (c4 : ℚ) * s : ℚ) : ℝ) =
      (b1 : ℝ) * (b2 : ℝ) * (c1 : ℝ) * (c2 : ℝ) * (c3 : ℝ) * (c4 : ℝ) * (s : ℝ) := by
  push_cast; rfl

private lemma rat_cast_alpha_prod (a : ℤ) (e o : ℚ) :
    (((a : ℚ) * (e + o) : ℚ) : ℝ) = (a : ℝ) * ((e : ℝ) + (o : ℝ)) := by
  push_cast; rfl

private lemma rat_cast_even_summand (sg : ℕ) (b : ℤ) (n1 n2 n3 n4 n5 ch : ℕ) (sc : ℚ) :
    ((negOnePowQ sg * (b : ℚ) *
        (((n1 : ℚ) * (n2 : ℚ)) / ((2 : ℚ) ^ n3 * (n4 : ℚ) * (n5 : ℚ))) *
        (ch : ℚ) * sc : ℚ) : ℝ) =
      (-1 : ℝ) ^ sg * (b : ℝ) *
        (((n1 : ℝ) * (n2 : ℝ)) / ((2 : ℝ) ^ n3 * (n4 : ℝ) * (n5 : ℝ))) *
        (ch : ℝ) * (sc : ℝ) := by
  rw [negOnePowQ_eq]; push_cast; rfl

private lemma rat_cast_odd_summand (sg : ℕ) (b : ℤ) (n2 n3 n4 n5 ch : ℕ) (sc : ℚ) :
    ((negOnePowQ sg * (b : ℚ) *
        ((n2 : ℚ) / ((2 : ℚ) ^ n3 * (n4 : ℚ) * (n5 : ℚ))) *
        (ch : ℚ) * sc : ℚ) : ℝ) =
      (-1 : ℝ) ^ sg * (b : ℝ) *
        ((n2 : ℝ) / ((2 : ℝ) ^ n3 * (n4 : ℝ) * (n5 : ℝ))) *
        (ch : ℝ) * (sc : ℝ) := by
  rw [negOnePowQ_eq]; push_cast; rfl

private noncomputable def sigma2InnerReal (m₁ m₂ i : ℕ) : ℝ :=
  ∑ α ∈ Finset.Icc 1 (m₁ + 1),
    (alkanCoeffFast m₁ α : ℝ) *
      ((∑ β ∈ (Finset.Icc 1 (m₂ + 1)).filter (fun β ↦ Even (α + β)),
          ∑ c ∈ Finset.Icc 0 ((α + β) / 2),
            ∑ d ∈ Finset.Icc 0 ((α + β - 2 * c) / 2),
              (-1 : ℝ) ^ (c + d + (α + β) / 2) *
                (alkanCoeffFast m₂ β : ℝ) *
                (((α + β : ℕ) : ℝ) * ((α + β - c - 1).factorial : ℝ) /
                  ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                    ((α + β - 2 * c).factorial : ℝ))) *
                (((α + β - 2 * c) / 2).choose d : ℝ) *
                (sinCoeff ((α + β - 2 * d) / 2) i : ℝ)) +
       (∑ β ∈ (Finset.Icc 1 (m₂ + 1)).filter (fun β ↦ ¬ Even (α + β)),
          ∑ e ∈ Finset.Icc 0 ((α + β - 1) / 2),
            ∑ f ∈ Finset.Icc 0 ((α + β - 2 * e - 1) / 2),
              (-1 : ℝ) ^ (e + f + (α + β + 1) / 2) *
                (alkanCoeffFast m₂ β : ℝ) *
                (((α + β - e - 1).factorial : ℝ) /
                  ((2 : ℝ) ^ (2 * e + 1) * (e.factorial : ℝ) *
                    ((α + β - 2 * e - 1).factorial : ℝ))) *
                (((α + β - 2 * e - 1) / 2).choose f : ℝ) *
                (sinCoeff ((α + β - 2 * f - 1) / 2) i : ℝ)))

private lemma sigma2_inner_real_eq_rat_cast (m₁ m₂ i : ℕ) :
    sigma2InnerReal m₁ m₂ i =
      ((∑ α ∈ Finset.Icc 1 (m₁ + 1),
        (alkanCoeffFast m₁ α : ℚ) *
          ((∑ β ∈ (Finset.Icc 1 (m₂ + 1)).filter (fun β ↦ Even (α + β)),
              ∑ c ∈ Finset.Icc 0 ((α + β) / 2),
                ∑ d ∈ Finset.Icc 0 ((α + β - 2 * c) / 2),
                  negOnePowQ (c + d + (α + β) / 2) *
                    (alkanCoeffFast m₂ β : ℚ) *
                    (((α + β : ℕ) : ℚ) * ((α + β - c - 1).factorial : ℚ) /
                      ((2 : ℚ) ^ (2 * c + 1) * (c.factorial : ℚ) *
                        ((α + β - 2 * c).factorial : ℚ))) *
                    (Nat.choose ((α + β - 2 * c) / 2) d : ℚ) *
                    sinCoeff ((α + β - 2 * d) / 2) i) +
           (∑ β ∈ (Finset.Icc 1 (m₂ + 1)).filter (fun β ↦ ¬ Even (α + β)),
              ∑ e ∈ Finset.Icc 0 ((α + β - 1) / 2),
                ∑ f ∈ Finset.Icc 0 ((α + β - 2 * e - 1) / 2),
                  negOnePowQ (e + f + (α + β + 1) / 2) *
                    (alkanCoeffFast m₂ β : ℚ) *
                    (((α + β - e - 1).factorial : ℚ) /
                      ((2 : ℚ) ^ (2 * e + 1) * (e.factorial : ℚ) *
                        ((α + β - 2 * e - 1).factorial : ℚ))) *
                    (Nat.choose ((α + β - 2 * e - 1) / 2) f : ℚ) *
                    sinCoeff ((α + β - 2 * f - 1) / 2) i)) : ℚ) : ℝ) := by
  unfold sigma2InnerReal
  simp only [Rat.cast_sum]
  refine Finset.sum_congr rfl fun (α : ℕ) _ ↦ ?_
  rw [rat_cast_alpha_prod, Rat.cast_sum, Rat.cast_sum]
  congr 1
  congr 1
  · simp only [Rat.cast_sum]
    refine Finset.sum_congr rfl fun (β : ℕ) _ ↦ Finset.sum_congr rfl fun (c : ℕ) _ ↦
      Finset.sum_congr rfl fun (d : ℕ) _ ↦ ?_
    exact (rat_cast_even_summand _ _ _ _ _ _ _ _ _).symm
  · simp only [Rat.cast_sum]
    refine Finset.sum_congr rfl fun (β : ℕ) _ ↦ Finset.sum_congr rfl fun (e : ℕ) _ ↦
      Finset.sum_congr rfl fun (f : ℕ) _ ↦ ?_
    exact (rat_cast_odd_summand _ _ _ _ _ _ _ _).symm

/-- Individual $(q_1, q_2, j, s, p, i)$-summand of $\Sigma_2(k, 2)$ after expanding
$\mathrm{SIN}$ into the Jordan totient basis. -/
private noncomputable def sigma2OddTwoTerm (k q₁ q₂ j s p i : ℕ) : ℝ :=
  if q₁ = 3 then 0 else if q₂ = 3 then 0
  else if q₁ + q₂ + j + s = p then
    (bernoulliFast q₁ : ℝ) * (bernoulliFast q₂ : ℝ) *
      ((5 : ℕ).choose q₁ : ℝ) * ((5 : ℕ).choose q₂ : ℝ) *
      ((5 - q₁).choose j : ℝ) * ((5 - q₂).choose s : ℝ) *
      sigma2InnerReal (5 - q₁ - j) (5 - q₂ - s) i *
      (k : ℝ) ^ (-(10 : ℤ) + p) * jordanBasis k i
  else 0

private lemma sigma2Odd_two_step1 {k : ℕ} (hk : 3 ≤ k) :
    sigma2Odd k 2 =
      ∑ q₁ ∈ Finset.Icc 0 4, ∑ q₂ ∈ Finset.Icc 0 4,
        ∑ j ∈ Finset.Icc 1 (5 - q₁), ∑ s ∈ Finset.Icc 1 (5 - q₂),
          ∑ p ∈ Finset.Icc 2 10, ∑ i ∈ Finset.Icc 0 5,
            sigma2OddTwoTerm k q₁ q₂ j s p i := by
  rw [sigma2Odd_def]
  have h4 : 2 * 2 = 4 := rfl
  have h5 : 2 * 2 + 1 = 5 := rfl
  have h6 : 2 * 2 + 2 = 6 := rfl
  rw [h4, h5, h6]
  refine Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.sum_congr rfl fun q₂ hq₂ ↦
    Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  have hq₁_icc := hq₁
  have hq₂_icc := hq₂
  simp only [Finset.mem_Icc] at hq₁ hq₂ hj hs
  by_cases hq₁3 : q₁ = 3
  · subst hq₁3
    have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)
    simp [sigma2OddTwoTerm, hb3]
  by_cases hq₂3 : q₂ = 3
  · subst hq₂3
    have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)
    simp [sigma2OddTwoTerm, hq₁3, hb3]
  have hp_mem : q₁ + q₂ + j + s ∈ Finset.Icc 2 10 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.sum_eq_single (q₁ + q₂ + j + s)
    (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [sigma2OddTwoTerm, hq₁3, hq₂3, Ne.symm hb])
    (fun h ↦ absurd hp_mem h)]
  have hite_x (x : ℕ) :
      sigma2OddTwoTerm k q₁ q₂ j s (q₁ + q₂ + j + s) x =
        (bernoulliFast q₁ : ℝ) * (bernoulliFast q₂ : ℝ) *
          ((5 : ℕ).choose q₁ : ℝ) * ((5 : ℕ).choose q₂ : ℝ) *
          ((5 - q₁).choose j : ℝ) * ((5 - q₂).choose s : ℝ) *
          sigma2InnerReal (5 - q₁ - j) (5 - q₂ - s) x *
          (k : ℝ) ^ (-(10 : ℤ) + (q₁ + q₂ + j + s : ℕ)) * jordanBasis k x := by
    dsimp only [sigma2OddTwoTerm]
    rw [ite_eq_right (fun h ↦ absurd h hq₁3), ite_eq_right (fun h ↦ absurd h hq₂3),
      ite_eq_left (rfl : q₁ + q₂ + j + s = q₁ + q₂ + j + s)]
  rw [Finset.sum_congr rfl fun x _ ↦ hite_x x,
    ← bernoulliFast_eq q₁ hq₁_icc, ← bernoulliFast_eq q₂ hq₂_icc]
  dsimp only [sigma2InnerReal]
  have hm1 : 5 - q₁ - j + 1 = 6 - q₁ - j := by omega
  have hm2 : 5 - q₂ - s + 1 = 6 - q₂ - s := by omega
  rw [hm1, hm2]
  have hsin_even {α β d : ℕ} (hα : α ≤ 6 - q₁ - j) (hβ : β ≤ 6 - q₂ - s)
      (hev : Even (α + β)) :
      sinPowSum k (α + β - 2 * d) =
        ∑ i ∈ Finset.Icc 0 5, (sinCoeff ((α + β - 2 * d) / 2) i : ℝ) * jordanBasis k i := by
    obtain ⟨m, hm⟩ := hev
    have hab : α + β ≤ 10 := by omega
    have hle5 : (α + β - 2 * d) / 2 ≤ 5 := Nat.div_le_of_le_mul (by omega)
    have h2 : α + β - 2 * d = 2 * ((α + β - 2 * d) / 2) := by omega
    rw [h2, sinPowSum_two_mul_eq_sum hk (by omega), Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    have hsub : Finset.Icc 0 ((α + β - 2 * d) / 2) ⊆ Finset.Icc 0 5 := by
      intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
    rw [← Finset.sum_subset hsub]
    intro x hx hnot
    simp only [Finset.mem_Icc] at hx hnot
    have hlt : (α + β - 2 * d) / 2 < x := Nat.lt_of_not_ge (fun hle ↦ hnot ⟨hx.1, hle⟩)
    have hzero : ∀ n ≤ 5, ∀ y ∈ Finset.Icc 0 5, n < y → sinCoeff n y = 0 := by decide
    rw [hzero ((α + β - 2 * d) / 2) hle5 x (Finset.mem_Icc.mpr hx) hlt,
      Rat.cast_zero, zero_mul]
  have hsin_odd {α β f : ℕ} (hα : α ≤ 6 - q₁ - j) (hβ : β ≤ 6 - q₂ - s)
      (hodd : ¬ Even (α + β)) :
      sinPowSum k (α + β - 2 * f - 1) =
        ∑ i ∈ Finset.Icc 0 5,
          (sinCoeff ((α + β - 2 * f - 1) / 2) i : ℝ) * jordanBasis k i := by
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hodd
    have hab : α + β ≤ 10 := by omega
    have hle5 : (α + β - 2 * f - 1) / 2 ≤ 5 := Nat.div_le_of_le_mul (by omega)
    have h2 : α + β - 2 * f - 1 = 2 * ((α + β - 2 * f - 1) / 2) := by omega
    rw [h2, sinPowSum_two_mul_eq_sum hk (by omega), Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    have hsub : Finset.Icc 0 ((α + β - 2 * f - 1) / 2) ⊆ Finset.Icc 0 5 := by
      intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
    rw [← Finset.sum_subset hsub]
    intro x hx hnot
    simp only [Finset.mem_Icc] at hx hnot
    have hlt : (α + β - 2 * f - 1) / 2 < x := Nat.lt_of_not_ge (fun hle ↦ hnot ⟨hx.1, hle⟩)
    have hzero : ∀ n ≤ 5, ∀ y ∈ Finset.Icc 0 5, n < y → sinCoeff n y = 0 := by decide
    rw [hzero ((α + β - 2 * f - 1) / 2) hle5 x (Finset.mem_Icc.mpr hx) hlt,
      Rat.cast_zero, zero_mul]
  conv_rhs =>
    arg 2; ext _; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  rw [Finset.sum_comm (γ := ℕ) (α := ℕ) (β := ℝ) (s := Finset.Icc 0 5)]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα' := Finset.mem_Icc.mp hα
  rw [← alkanCoeffFast_eq (5 - q₁ - j) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩) α
    (Finset.mem_Icc.mpr ⟨hα'.1, by omega⟩)]
  have hexp : -(4 * ((2 : ℕ) : ℤ) + 2) + (q₁ : ℤ) + (q₂ : ℤ) + (j : ℤ) + (s : ℤ) =
      -(10 : ℤ) + ((q₁ + q₂ + j + s : ℕ) : ℤ) := by
    push_cast; ring
  rw [hexp, mul_add]
  conv_rhs => simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · conv_rhs => rw [Finset.sum_comm (γ := ℕ) (α := ℕ) (β := ℝ) (s := Finset.Icc 0 5)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun β hβ ↦ ?_
    have hβ' := Finset.mem_filter.mp hβ
    have hβ_icc := Finset.mem_Icc.mp hβ'.1
    rw [← alkanCoeffFast_eq (5 - q₂ - s) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩) β
      (Finset.mem_Icc.mpr ⟨hβ_icc.1, by omega⟩)]
    conv_rhs => rw [Finset.sum_comm (γ := ℕ) (α := ℕ) (β := ℝ) (s := Finset.Icc 0 5)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun c _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm (γ := ℕ) (α := ℕ) (β := ℝ) (s := Finset.Icc 0 5)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun d _ ↦ ?_
    rw [hsin_even hα'.2 hβ_icc.2 hβ'.2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ by ring
  · conv_rhs => rw [Finset.sum_comm (γ := ℕ) (α := ℕ) (β := ℝ) (s := Finset.Icc 0 5)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun β hβ ↦ ?_
    have hβ' := Finset.mem_filter.mp hβ
    have hβ_icc := Finset.mem_Icc.mp hβ'.1
    rw [← alkanCoeffFast_eq (5 - q₂ - s) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩) β
      (Finset.mem_Icc.mpr ⟨hβ_icc.1, by omega⟩)]
    conv_rhs => rw [Finset.sum_comm (γ := ℕ) (α := ℕ) (β := ℝ) (s := Finset.Icc 0 5)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun e _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm (γ := ℕ) (α := ℕ) (β := ℝ) (s := Finset.Icc 0 5)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun f _ ↦ ?_
    rw [hsin_odd hα'.2 hβ_icc.2 hβ'.2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ by ring

private lemma sigma2Odd_two_step2 (k : ℕ) :
    (∑ q₁ ∈ Finset.Icc 0 4, ∑ q₂ ∈ Finset.Icc 0 4,
        ∑ j ∈ Finset.Icc 1 (5 - q₁), ∑ s ∈ Finset.Icc 1 (5 - q₂),
          ∑ p ∈ Finset.Icc 2 10, ∑ i ∈ Finset.Icc 0 5,
            sigma2OddTwoTerm k q₁ q₂ j s p i) =
      ∑ p ∈ Finset.Icc 2 10, ∑ i ∈ Finset.Icc 0 5,
        (sigma2OddTwoCoeff p i : ℝ) * (k : ℝ) ^ (-(10 : ℤ) + p) * jordanBasis k i := by
  conv_lhs => arg 2; ext _; arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  conv_lhs => arg 2; ext _; arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hq_eq :
      (∑ q₁ ∈ Finset.Icc 0 4,
          ∑ q₂ ∈ Finset.Icc 0 4,
            ∑ j ∈ Finset.Icc 1 (5 - q₁),
              ∑ s ∈ Finset.Icc 1 (5 - q₂),
                (if q₁ = 3 then (0 : ℚ) else if q₂ = 3 then 0
                else if q₁ + q₂ + j + s = p then
                  bernoulliFast q₁ * bernoulliFast q₂ *
                    (Nat.choose 5 q₁ : ℚ) * (Nat.choose 5 q₂ : ℚ) *
                    (Nat.choose (5 - q₁) j : ℚ) * (Nat.choose (5 - q₂) s : ℚ) *
                    ∑ α ∈ Finset.Icc 1 (6 - q₁ - j),
                      (alkanCoeffFast (5 - q₁ - j) α : ℚ) *
                        ((∑ β ∈ (Finset.Icc 1 (6 - q₂ - s)).filter (fun β ↦ Even (α + β)),
                            ∑ c ∈ Finset.Icc 0 ((α + β) / 2),
                              ∑ d ∈ Finset.Icc 0 ((α + β - 2 * c) / 2),
                                negOnePowQ (c + d + (α + β) / 2) *
                                  (alkanCoeffFast (5 - q₂ - s) β : ℚ) *
                                  (((α + β : ℕ) : ℚ) * ((α + β - c - 1).factorial : ℚ) /
                                    ((2 : ℚ) ^ (2 * c + 1) * (c.factorial : ℚ) *
                                      ((α + β - 2 * c).factorial : ℚ))) *
                                  (Nat.choose ((α + β - 2 * c) / 2) d : ℚ) *
                                  sinCoeff ((α + β - 2 * d) / 2) i) +
                         (∑ β ∈ (Finset.Icc 1 (6 - q₂ - s)).filter (fun β ↦ ¬ Even (α + β)),
                            ∑ e ∈ Finset.Icc 0 ((α + β - 1) / 2),
                              ∑ f ∈ Finset.Icc 0 ((α + β - 2 * e - 1) / 2),
                                negOnePowQ (e + f + (α + β + 1) / 2) *
                                  (alkanCoeffFast (5 - q₂ - s) β : ℚ) *
                                  (((α + β - e - 1).factorial : ℚ) /
                                    ((2 : ℚ) ^ (2 * e + 1) * (e.factorial : ℚ) *
                                      ((α + β - 2 * e - 1).factorial : ℚ))) *
                                  (Nat.choose ((α + β - 2 * e - 1) / 2) f : ℚ) *
                                  sinCoeff ((α + β - 2 * f - 1) / 2) i))
                else 0)) = sigma2OddTwoCoeff p i := by
    simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [sum_q_eq_listSum0124]
    congr 1; ext q₁
    rw [sum_q_eq_listSum0124]
    congr 1; ext q₂
    have hmul_ite (c : ℚ) (P : Prop) [Decidable P] (x : ℚ) :
        (if P then c * x else 0) = c * (if P then x else 0) := by
      split_ifs <;> ring
    have hmul_assoc4 (c a b d : ℚ) : c * a * b * d = c * (a * b * d) := by ring
    simp_rw [hmul_assoc4 (bernoulliFast q₁ * bernoulliFast q₂ *
        (Nat.choose 5 q₁ : ℚ) * (Nat.choose 5 q₂ : ℚ)),
      hmul_ite (bernoulliFast q₁ * bernoulliFast q₂ *
        (Nat.choose 5 q₁ : ℚ) * (Nat.choose 5 q₂ : ℚ)),
      ← Finset.mul_sum]
    rw [sum_Icc_eq_listSum]
    congr 1
    refine listSum_congr fun j hj ↦ ?_
    have hj' : 1 ≤ j ∧ j ≤ 5 - q₁ := by
      rw [listIcc, List.mem_range'] at hj; omega
    by_cases hrange : q₁ + q₂ + j < p ∧ p ≤ q₁ + q₂ + j + (5 - q₂)
    · rw [ite_eq_left hrange]
      simp_rw [sum_Icc_eq_listSum, sum_Icc_filter_prop_eq_listSum]
      refine listSum_congr fun s hs ↦ ?_
      split_ifs with hp_eq
      · congr 1
        refine listSum_congr fun α hα ↦ ?_
        rw [listIcc, List.mem_range'] at hs hα
        congr 1
        congr 1
        · refine listSum_congr fun β hβ ↦ ?_
          rw [listIcc, List.mem_filter, List.mem_range'] at hβ
          refine listSum_congr fun c hc ↦ ?_
          rw [listIcc, List.mem_range'] at hc
          refine listSum_congr fun d _ ↦ ?_
          rw [← factFast_eq (α + β - c - 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩),
            ← pow2Fast_eq (2 * c + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩),
            ← factFast_eq c (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩),
            ← factFast_eq (α + β - 2 * c) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)]
        · refine listSum_congr fun β hβ ↦ ?_
          rw [listIcc, List.mem_filter, List.mem_range'] at hβ
          refine listSum_congr fun e he ↦ ?_
          rw [listIcc, List.mem_range'] at he
          refine listSum_congr fun f _ ↦ ?_
          rw [← factFast_eq (α + β - e - 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩),
            ← pow2Fast_eq (2 * e + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩),
            ← factFast_eq e (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩),
            ← factFast_eq (α + β - 2 * e - 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)]
      · rfl
    · rw [ite_eq_right hrange]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs' := Finset.mem_Icc.mp hs
      rw [ite_eq_right (by omega : q₁ + q₂ + j + s ≠ p)]
  rw [← hq_eq]
  simp only [Rat.cast_sum]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun (q₁ : ℕ) hq₁ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun (q₂ : ℕ) hq₂ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun (j : ℕ) hj ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun (s : ℕ) hs ↦ ?_
  simp only [Finset.mem_Icc] at hq₁ hq₂ hj hs
  dsimp only [sigma2OddTwoTerm]
  by_cases h1 : q₁ = 3
  · simp [h1]
  by_cases h2 : q₂ = 3
  · simp [h1, h2]
  by_cases hp : q₁ + q₂ + j + s = p
  · simp only [h1, h2, hp, ↓reduceIte]
    have hm1 : 6 - q₁ - j = (5 - q₁ - j) + 1 := by omega
    have hm2 : 6 - q₂ - s = (5 - q₂ - s) + 1 := by omega
    rw [rat_cast_outer_prod]
    congr 3
    rw [hm1, hm2]
    exact sigma2_inner_real_eq_rat_cast (5 - q₁ - j) (5 - q₂ - s) i
  · simp [h1, h2, hp]

/-- **Section 3.3, line 605** (`arXiv:2307.01889`): for $k \ge 3$,
$$\Sigma_2(k, 2) = -\frac{5}{16632 k^8} \bigl(J_{10}(k) - 22 J_4(k) - 231 J_2(k)\bigr).$$ -/
theorem sigma2Odd_two {k : ℕ} (hk : 3 ≤ k) :
    sigma2Odd k 2 =
      -(5 / (16632 * (k : ℝ) ^ 8)) *
        ((ArithmeticFunction.jordanTotient 10 k : ℝ) -
          22 * (ArithmeticFunction.jordanTotient 4 k : ℝ) -
          231 * (ArithmeticFunction.jordanTotient 2 k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sigma2Odd_two_step1 hk, sigma2Odd_two_step2 k]
  have hIcc_p : Finset.Icc 2 10 = insert 2 (Finset.Icc 3 10) := by decide
  rw [hIcc_p, Finset.sum_insert (by decide)]
  have hvanish :
      (∑ p ∈ Finset.Icc 3 10,
          ∑ i ∈ Finset.Icc 0 5,
            (sigma2OddTwoCoeff p i : ℝ) * (k : ℝ) ^ (-(10 : ℤ) + p) * jordanBasis k i) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun i hi ↦ ?_
    rw [sigma2OddTwoCoeff_spec.1 p hp i hi]
    simp
  rw [hvanish, add_zero]
  obtain ⟨_, hc0, hc1, hc2, hc3, hc4, hc5⟩ := sigma2OddTwoCoeff_spec
  have hIcc_i : Finset.Icc 0 5 = insert 0 (insert 1 (insert 2 (insert 3 (insert 4 {5})))) := by
    decide
  rw [hIcc_i, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, hc0, hc1, hc2, hc3, hc4, hc5]
  simp only [jordanBasis_zero, jordanBasis_succ, Rat.cast_zero, zero_mul,
    zero_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg]
  have hzpow : (k : ℝ) ^ (-(10 : ℤ) + (2 : ℕ)) = ((k : ℝ) ^ 8)⁻¹ := by
    have hexp : -(10 : ℤ) + (2 : ℕ) = -(8 : ℤ) := by norm_num
    rw [hexp, zpow_neg]
    rfl
  rw [hzpow]
  field_simp
  ring

/-- Local classical decidability for odd Dirichlet characters modulo `k`. -/
noncomputable local instance instDecidablePredOddExample (k : ℕ) :
    DecidablePred (fun χ : DirichletCharacter ℂ k ↦ χ.Odd) :=
  Classical.decPred _

/-- **Section 3.3, line 608** (`arXiv:2307.01889`): for $k \ge 3$,
$$\sum_{\substack{\chi \pmod{k} \\ \chi \text{ odd}}} |L(5, \chi)|^2 =
\frac{\pi^{10}\phi(k)}{187110 \, k^{10}}\bigl(J_{10}(k) - 22 J_4(k) - 231 J_2(k)\bigr).$$ -/
theorem sum_normSq_dirichletLFunction_five {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ.Odd),
        ‖χ.LFunction 5‖ ^ 2) =
      (Real.pi ^ 10 * (k.totient : ℝ) / (187110 * (k : ℝ) ^ 10)) *
        ((ArithmeticFunction.jordanTotient 10 k : ℝ) -
          22 * (ArithmeticFunction.jordanTotient 4 k : ℝ) -
          231 * (ArithmeticFunction.jordanTotient 2 k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h5 : (5 : ℂ) = 2 * (2 : ℕ) + 1 := by norm_num
  rw [h5, sum_normSq_dirichletLFunction_odd hk (by omega : 1 ≤ 2), sigma2Odd_two hk]
  have hfac : ((2 * 2 + 1).factorial : ℝ) = 120 := by norm_num
  rw [hfac]
  field_simp
  ring

end OddMeanSquareExample

section EvenMeanSquareExample

/-- Computable rational coefficient of $k^{p - 12} J_{2i}(k)$ in $\Sigma'_2(k, 3)$, where
$p = q_1 + q_2 + j + s \in \{2, \dots, 12\}$ and $i \in \{0, \dots, 6\}$. -/
private def sigma2EvenThreeCoeff (p i : ℕ) : ℚ :=
  listSum [0, 1, 2, 4] fun q₁ ↦
    listSum [0, 1, 2, 4] fun q₂ ↦
      bernoulliFast q₁ * bernoulliFast q₂ * (Nat.choose 6 q₁ : ℚ) * (Nat.choose 6 q₂ : ℚ) *
        listSum (listIcc 1 (6 - q₁)) fun j ↦
          if q₁ + q₂ + j < p ∧ p ≤ q₁ + q₂ + j + (6 - q₂) then
            listSum (listIcc 1 (6 - q₂)) fun s ↦
              if q₁ + q₂ + j + s = p then
                (Nat.choose (6 - q₁) j : ℚ) * (Nat.choose (6 - q₂) s : ℚ) *
                  listSum (listIcc 1 (7 - q₁ - j)) fun α ↦
                    (alkanCoeffFast (6 - q₁ - j) α : ℚ) *
                      ((listSum ((listIcc 1 (7 - q₂ - s)).filter (fun β ↦ decide (Even (α + β))))
                          fun β ↦
                            listSum (listIcc 0 ((α + β) / 2)) fun c ↦
                              listSum (listIcc 0 ((α + β - 2 * c) / 2)) fun d ↦
                                negOnePowQ (c + d + (α + β) / 2) *
                                  (alkanCoeffFast (6 - q₂ - s) β : ℚ) *
                                  (((α + β : ℕ) : ℚ) * factFast (α + β - c - 1) /
                                    (pow2Fast (2 * c + 1) * factFast c *
                                      factFast (α + β - 2 * c))) *
                                  (Nat.choose ((α + β - 2 * c) / 2) d : ℚ) *
                                  sinCoeff ((α + β - 2 * d) / 2) i) +
                       (listSum ((listIcc 1 (7 - q₂ - s)).filter (fun β ↦ decide (¬ Even (α + β))))
                          fun β ↦
                            listSum (listIcc 0 ((α + β - 1) / 2)) fun e ↦
                              listSum (listIcc 0 ((α + β - 2 * e - 1) / 2)) fun f ↦
                                negOnePowQ (e + f + (α + β + 1) / 2) *
                                  (alkanCoeffFast (6 - q₂ - s) β : ℚ) *
                                  (factFast (α + β - e - 1) /
                                    (pow2Fast (2 * e + 1) * factFast e *
                                      factFast (α + β - 2 * e - 1))) *
                                  (Nat.choose ((α + β - 2 * e - 1) / 2) f : ℚ) *
                                  sinCoeff ((α + β - 2 * f - 1) / 2) i))
              else 0
          else 0

/-- Pure-integer numerator of `sigma2EvenThreeCoeff p i` over `sigma2CommonDen`. -/
private def sigma2EvenThreeCoeffNum (p i : ℕ) : ℤ :=
  listSumZ [0, 1, 2, 4] fun q₁ ↦
    listSumZ [0, 1, 2, 4] fun q₂ ↦
      bernoulliNum5 q₁ * bernoulliNum5 q₂ * (Nat.choose 6 q₁ : ℤ) * (Nat.choose 6 q₂ : ℤ) *
        listSumZ (listIcc 1 (6 - q₁)) fun j ↦
          if q₁ + q₂ + j < p ∧ p ≤ q₁ + q₂ + j + (6 - q₂) then
            listSumZ (listIcc 1 (6 - q₂)) fun s ↦
              if q₁ + q₂ + j + s = p then
                (Nat.choose (6 - q₁) j : ℤ) * (Nat.choose (6 - q₂) s : ℤ) *
                  listSumZ (listIcc 1 (7 - q₁ - j)) fun α ↦
                    alkanCoeffFast (6 - q₁ - j) α *
                      ((listSumZ ((listIcc 1 (7 - q₂ - s)).filter (fun β ↦ decide (Even (α + β))))
                          fun β ↦
                            listSumZ (listIcc 0 ((α + β) / 2)) fun c ↦
                              listSumZ (listIcc 0 ((α + β - 2 * c) / 2)) fun d ↦
                                negOnePowZ (c + d + (α + β) / 2) * alkanCoeffFast (6 - q₂ - s) β *
                                  ((α + β : ℕ) : ℤ) * ((α + β - c - 1).factorial : ℤ) *
                                  pow2Inv13 (2 * c + 1) * factInv6 c * factInv12 (α + β - 2 * c) *
                                  (Nat.choose ((α + β - 2 * c) / 2) d : ℤ) *
                                  sinCoeffNum6 ((α + β - 2 * d) / 2) i) +
                       (listSumZ ((listIcc 1 (7 - q₂ - s)).filter
                            (fun β ↦ decide (¬ Even (α + β))))
                          fun β ↦
                            listSumZ (listIcc 0 ((α + β - 1) / 2)) fun e ↦
                              listSumZ (listIcc 0 ((α + β - 2 * e - 1) / 2)) fun f ↦
                                negOnePowZ (e + f + (α + β + 1) / 2) *
                                  alkanCoeffFast (6 - q₂ - s) β *
                                  ((α + β - e - 1).factorial : ℤ) *
                                  pow2Inv13 (2 * e + 1) * factInv6 e *
                                  factInv12 (α + β - 2 * e - 1) *
                                  (Nat.choose ((α + β - 2 * e - 1) / 2) f : ℤ) *
                                  sinCoeffNum6 ((α + β - 2 * f - 1) / 2) i))
              else 0
          else 0

private lemma sigma2EvenThreeCoeff_eq_div {p i : ℕ} (hi : i ≤ 6) :
    sigma2EvenThreeCoeff p i = (sigma2EvenThreeCoeffNum p i : ℚ) / sigma2CommonDen := by
  unfold sigma2EvenThreeCoeff sigma2EvenThreeCoeffNum sigma2CommonDen
  refine listSum_eq_div_listSumZ_of fun q₁ hq₁ ↦ ?_
  have hq₁_le : q₁ ≤ 4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₁
    rcases hq₁ with rfl | rfl | rfl | rfl <;> omega
  refine listSum_eq_div_listSumZ_of fun q₂ hq₂ ↦ ?_
  have hq₂_le : q₂ ≤ 4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₂
    rcases hq₂ with rfl | rfl | rfl | rfl <;> omega
  rw [bernoulliFast_eq_div q₁ (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hq₁_le⟩),
    bernoulliFast_eq_div q₂ (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hq₂_le⟩)]
  have hdiv6 : ∀ (a b c d e f : ℚ),
      e = f / (8192 * 720 * 479001600 * 638512875) →
      (a / 30) * (b / 30) * c * d * e =
        (a * b * c * d * f) / (30 * 30 * 8192 * 720 * 479001600 * 638512875) := by
    intro a b c d e f h; rw [h]; ring
  simp only [Int.cast_mul, Int.cast_natCast]
  refine hdiv6 _ _ _ _ _ _ ?_
  refine listSum_eq_div_listSumZ_of fun j hj ↦ ?_
  rw [listIcc, List.mem_range'] at hj
  split_ifs with hcond
  · refine listSum_eq_div_listSumZ_of fun s hs ↦ ?_
    rw [listIcc, List.mem_range'] at hs
    split_ifs with hp_eq
    · have hm₁ : 7 - q₁ - j = 6 - q₁ - j + 1 := by omega
      have hm₂ : 7 - q₂ - s = 6 - q₂ - s + 1 := by omega
      rw [hm₁, hm₂,
        sigma2_inner_eq_div (m₁ := 6 - q₁ - j) (m₂ := 6 - q₂ - s) (by omega) (by omega) hi,
        Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, mul_div_assoc]
    · simp
  · simp

private def sigma2EvenThreeTarget : ℕ → ℤ
  | 1 => 573300 * 62208000 * 30 * 720 * 479001600
  | 2 => 63063 * 62208000 * 30 * 720 * 479001600
  | 3 => 2860 * 62208000 * 30 * 720 * 479001600
  | 6 => 691 * 62208000 * 30 * 720 * 479001600
  | _ => 0

private def sigma2EvenThreeRow (p : ℕ) : List ℤ :=
  (List.range 7).map (sigma2EvenThreeCoeffNum p)

private lemma sigma2EvenThreeRow_eq :
    ∀ p ∈ Finset.Icc 2 12,
      sigma2EvenThreeRow p =
        if p = 2 then (List.range 7).map sigma2EvenThreeTarget else [0, 0, 0, 0, 0, 0, 0] := by
  decide

private lemma sigma2EvenThreeCoeff_spec :
    (∀ p ∈ Finset.Icc 3 12, ∀ i ∈ Finset.Icc 0 6, sigma2EvenThreeCoeff p i = 0) ∧
      sigma2EvenThreeCoeff 2 0 = 0 ∧
      sigma2EvenThreeCoeff 2 1 = 573300 / 2522520 ∧
      sigma2EvenThreeCoeff 2 2 = 63063 / 2522520 ∧
      sigma2EvenThreeCoeff 2 3 = 2860 / 2522520 ∧
      sigma2EvenThreeCoeff 2 4 = 0 ∧
      sigma2EvenThreeCoeff 2 5 = 0 ∧
      sigma2EvenThreeCoeff 2 6 = 691 / 2522520 := by
  have heval (p i : ℕ) (hp : p ∈ Finset.Icc 2 12) (hi : i ≤ 6) :
      sigma2EvenThreeCoeff p i =
        ((if p = 2 then sigma2EvenThreeTarget i else 0 : ℤ) : ℚ) / sigma2CommonDen := by
    rw [sigma2EvenThreeCoeff_eq_div hi]
    have hrow := sigma2EvenThreeRow_eq p hp
    have hget := congrArg (fun l ↦ l[i]?) hrow
    have hi7 : i < 7 := by omega
    by_cases hp2 : p = 2
    · subst hp2
      simp only [sigma2EvenThreeRow, ↓reduceIte, List.getElem?_map, List.getElem?_range, hi7,
        Option.map_some, Option.some.injEq] at hget
      simp only [↓reduceIte, hget]
    · simp only [sigma2EvenThreeRow, hp2, ↓reduceIte, List.getElem?_map, List.getElem?_range, hi7,
        Option.map_some] at hget
      interval_cases i <;>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hget <;>
        simp only [hp2, ↓reduceIte, hget, Int.cast_zero]
  refine ⟨fun p hp i hi ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hp' := Finset.mem_Icc.mp hp
    have hi' := Finset.mem_Icc.mp hi
    rw [heval p i (Finset.mem_Icc.mpr ⟨by omega, hp'.2⟩) hi'.2, ite_eq_right (by omega),
      Int.cast_zero, zero_div]
  all_goals
    rw [heval 2 _ (by decide) (by omega)]
    norm_num [sigma2EvenThreeTarget, sigma2CommonDen]

/-- Individual $(q_1, q_2, j, s, p, i)$-summand of $\Sigma'_2(k, 3)$ after expanding
$\mathrm{SIN}$ into the Jordan totient basis. -/
private noncomputable def sigma2EvenThreeTerm (k q₁ q₂ j s p i : ℕ) : ℝ :=
  if q₁ = 3 then 0 else if q₂ = 3 then 0
  else if q₁ + q₂ + j + s = p then
    (bernoulliFast q₁ : ℝ) * (bernoulliFast q₂ : ℝ) *
      ((6 : ℕ).choose q₁ : ℝ) * ((6 : ℕ).choose q₂ : ℝ) *
      ((6 - q₁).choose j : ℝ) * ((6 - q₂).choose s : ℝ) *
      sigma2InnerReal (6 - q₁ - j) (6 - q₂ - s) i *
      (k : ℝ) ^ (-(12 : ℤ) + p) * jordanBasis k i
  else 0

private lemma sigma2Even_three_step1 {k : ℕ} (hk : 3 ≤ k) :
    sigma2Even k 3 =
      ∑ q₁ ∈ Finset.Icc 0 4, ∑ q₂ ∈ Finset.Icc 0 4,
        ∑ j ∈ Finset.Icc 1 (6 - q₁), ∑ s ∈ Finset.Icc 1 (6 - q₂),
          ∑ p ∈ Finset.Icc 2 12, ∑ i ∈ Finset.Icc 0 6,
            sigma2EvenThreeTerm k q₁ q₂ j s p i := by
  rw [sigma2Even_def]
  have h4 : 2 * 3 - 2 = 4 := rfl
  have h6 : 2 * 3 = 6 := rfl
  rw [h4, h6]
  refine Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.sum_congr rfl fun q₂ hq₂ ↦
    Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  have hq₁_icc := hq₁
  have hq₂_icc := hq₂
  simp only [Finset.mem_Icc] at hq₁ hq₂ hj hs
  by_cases hq₁3 : q₁ = 3
  · subst hq₁3
    have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)
    simp [sigma2EvenThreeTerm, hb3]
  by_cases hq₂3 : q₂ = 3
  · subst hq₂3
    have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)
    simp [sigma2EvenThreeTerm, hq₁3, hb3]
  have hp_mem : q₁ + q₂ + j + s ∈ Finset.Icc 2 12 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.sum_eq_single (q₁ + q₂ + j + s)
    (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [sigma2EvenThreeTerm, hq₁3, hq₂3, Ne.symm hb])
    (fun h ↦ absurd hp_mem h)]
  have hite_x (x : ℕ) :
      sigma2EvenThreeTerm k q₁ q₂ j s (q₁ + q₂ + j + s) x =
        (bernoulliFast q₁ : ℝ) * (bernoulliFast q₂ : ℝ) *
          ((6 : ℕ).choose q₁ : ℝ) * ((6 : ℕ).choose q₂ : ℝ) *
          ((6 - q₁).choose j : ℝ) * ((6 - q₂).choose s : ℝ) *
          sigma2InnerReal (6 - q₁ - j) (6 - q₂ - s) x *
          (k : ℝ) ^ (-(12 : ℤ) + (q₁ + q₂ + j + s : ℕ)) * jordanBasis k x := by
    dsimp only [sigma2EvenThreeTerm]
    rw [ite_eq_right (fun h ↦ absurd h hq₁3), ite_eq_right (fun h ↦ absurd h hq₂3),
      ite_eq_left (rfl : q₁ + q₂ + j + s = q₁ + q₂ + j + s)]
  rw [Finset.sum_congr rfl fun x _ ↦ hite_x x,
    ← bernoulliFast_eq q₁ hq₁_icc, ← bernoulliFast_eq q₂ hq₂_icc]
  dsimp only [sigma2InnerReal]
  have hlim1 : 6 - q₁ - j + 1 = 7 - q₁ - j := by omega
  have hlim2 : 6 - q₂ - s + 1 = 7 - q₂ - s := by omega
  rw [hlim1, hlim2]
  have hsin_aux {m : ℕ} (hm : m ≤ 6) :
      sinPowSum k (2 * m) = ∑ i ∈ Finset.Icc 0 6, (sinCoeff m i : ℝ) * jordanBasis k i := by
    rw [sinPowSum_two_mul_eq_sum hk hm]
    have hsub : Finset.Icc 0 m ⊆ Finset.Icc 0 6 := fun x hx ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, by have := (Finset.mem_Icc.mp hx).2; omega⟩
    rw [← Finset.sum_subset hsub]
    intro x hx hnot
    simp only [Finset.mem_Icc] at hx hnot
    have hzero : ∀ n ≤ 6, ∀ y ∈ Finset.Icc 0 6, n < y → sinCoeff n y = 0 := by decide
    rw [hzero m hm x (Finset.mem_Icc.mpr hx) (by omega), Rat.cast_zero, zero_mul]
  have hsin_even {α β d : ℕ} (hα : α ≤ 7 - q₁ - j) (hβ : β ≤ 7 - q₂ - s)
      (hev : Even (α + β)) :
      sinPowSum k (α + β - 2 * d) =
        ∑ i ∈ Finset.Icc 0 6, (sinCoeff ((α + β - 2 * d) / 2) i : ℝ) * jordanBasis k i := by
    obtain ⟨m, hm⟩ := hev
    have h2 : α + β - 2 * d = 2 * ((α + β - 2 * d) / 2) := by omega
    have hle : α + β - 2 * d ≤ 2 * 6 := by omega
    conv_lhs => rw [h2]
    exact hsin_aux (Nat.div_le_of_le_mul hle)
  have hsin_odd {α β f : ℕ} (hα : α ≤ 7 - q₁ - j) (hβ : β ≤ 7 - q₂ - s)
      (hodd : ¬ Even (α + β)) :
      sinPowSum k (α + β - 2 * f - 1) =
        ∑ i ∈ Finset.Icc 0 6,
          (sinCoeff ((α + β - 2 * f - 1) / 2) i : ℝ) * jordanBasis k i := by
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hodd
    have h2 : α + β - 2 * f - 1 = 2 * ((α + β - 2 * f - 1) / 2) := by omega
    have hle : α + β - 2 * f - 1 ≤ 2 * 6 := by omega
    conv_lhs => rw [h2]
    exact hsin_aux (Nat.div_le_of_le_mul hle)
  conv_rhs =>
    arg 2; ext _; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  rw [Finset.sum_comm (γ := ℕ) (α := ℕ) (β := ℝ) (s := Finset.Icc 0 6)]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα' := Finset.mem_Icc.mp hα
  rw [← alkanCoeffFast_eq (6 - q₁ - j) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩) α
    (Finset.mem_Icc.mpr ⟨hα'.1, by omega⟩)]
  have hexp : -(4 * ((3 : ℕ) : ℤ)) + (q₁ : ℤ) + (q₂ : ℤ) + (j : ℤ) + (s : ℤ) =
      -(12 : ℤ) + ((q₁ + q₂ + j + s : ℕ) : ℤ) := by push_cast; ring
  rw [hexp, mul_add]
  conv_rhs => simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · conv_rhs => rw [Finset.sum_comm (γ := ℕ) (α := ℕ) (β := ℝ) (s := Finset.Icc 0 6)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun β hβ ↦ ?_
    have hβ' := Finset.mem_filter.mp hβ
    have hβ_icc := Finset.mem_Icc.mp hβ'.1
    rw [← alkanCoeffFast_eq (6 - q₂ - s) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩) β
      (Finset.mem_Icc.mpr ⟨hβ_icc.1, by omega⟩)]
    conv_rhs => rw [Finset.sum_comm (γ := ℕ) (α := ℕ) (β := ℝ) (s := Finset.Icc 0 6)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun c _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm (γ := ℕ) (α := ℕ) (β := ℝ) (s := Finset.Icc 0 6)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun d _ ↦ ?_
    rw [hsin_even hα'.2 hβ_icc.2 hβ'.2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ by ring
  · conv_rhs => rw [Finset.sum_comm (γ := ℕ) (α := ℕ) (β := ℝ) (s := Finset.Icc 0 6)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun β hβ ↦ ?_
    have hβ' := Finset.mem_filter.mp hβ
    have hβ_icc := Finset.mem_Icc.mp hβ'.1
    rw [← alkanCoeffFast_eq (6 - q₂ - s) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩) β
      (Finset.mem_Icc.mpr ⟨hβ_icc.1, by omega⟩)]
    conv_rhs => rw [Finset.sum_comm (γ := ℕ) (α := ℕ) (β := ℝ) (s := Finset.Icc 0 6)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun e _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm (γ := ℕ) (α := ℕ) (β := ℝ) (s := Finset.Icc 0 6)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun f _ ↦ ?_
    rw [hsin_odd hα'.2 hβ_icc.2 hβ'.2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ by ring

private lemma sigma2Even_three_step2 (k : ℕ) :
    (∑ q₁ ∈ Finset.Icc 0 4, ∑ q₂ ∈ Finset.Icc 0 4,
        ∑ j ∈ Finset.Icc 1 (6 - q₁), ∑ s ∈ Finset.Icc 1 (6 - q₂),
          ∑ p ∈ Finset.Icc 2 12, ∑ i ∈ Finset.Icc 0 6,
            sigma2EvenThreeTerm k q₁ q₂ j s p i) =
      ∑ p ∈ Finset.Icc 2 12, ∑ i ∈ Finset.Icc 0 6,
        (sigma2EvenThreeCoeff p i : ℝ) * (k : ℝ) ^ (-(12 : ℤ) + p) * jordanBasis k i := by
  conv_lhs => arg 2; ext _; arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  conv_lhs => arg 2; ext _; arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hq_eq :
      (∑ q₁ ∈ Finset.Icc 0 4,
          ∑ q₂ ∈ Finset.Icc 0 4,
            ∑ j ∈ Finset.Icc 1 (6 - q₁),
              ∑ s ∈ Finset.Icc 1 (6 - q₂),
                (if q₁ = 3 then (0 : ℚ) else if q₂ = 3 then 0
                else if q₁ + q₂ + j + s = p then
                  bernoulliFast q₁ * bernoulliFast q₂ *
                    (Nat.choose 6 q₁ : ℚ) * (Nat.choose 6 q₂ : ℚ) *
                    (Nat.choose (6 - q₁) j : ℚ) * (Nat.choose (6 - q₂) s : ℚ) *
                    ∑ α ∈ Finset.Icc 1 (7 - q₁ - j),
                      (alkanCoeffFast (6 - q₁ - j) α : ℚ) *
                        ((∑ β ∈ (Finset.Icc 1 (7 - q₂ - s)).filter (fun β ↦ Even (α + β)),
                            ∑ c ∈ Finset.Icc 0 ((α + β) / 2),
                              ∑ d ∈ Finset.Icc 0 ((α + β - 2 * c) / 2),
                                negOnePowQ (c + d + (α + β) / 2) *
                                  (alkanCoeffFast (6 - q₂ - s) β : ℚ) *
                                  (((α + β : ℕ) : ℚ) * ((α + β - c - 1).factorial : ℚ) /
                                    ((2 : ℚ) ^ (2 * c + 1) * (c.factorial : ℚ) *
                                      ((α + β - 2 * c).factorial : ℚ))) *
                                  (Nat.choose ((α + β - 2 * c) / 2) d : ℚ) *
                                  sinCoeff ((α + β - 2 * d) / 2) i) +
                         (∑ β ∈ (Finset.Icc 1 (7 - q₂ - s)).filter (fun β ↦ ¬ Even (α + β)),
                            ∑ e ∈ Finset.Icc 0 ((α + β - 1) / 2),
                              ∑ f ∈ Finset.Icc 0 ((α + β - 2 * e - 1) / 2),
                                negOnePowQ (e + f + (α + β + 1) / 2) *
                                  (alkanCoeffFast (6 - q₂ - s) β : ℚ) *
                                  (((α + β - e - 1).factorial : ℚ) /
                                    ((2 : ℚ) ^ (2 * e + 1) * (e.factorial : ℚ) *
                                      ((α + β - 2 * e - 1).factorial : ℚ))) *
                                  (Nat.choose ((α + β - 2 * e - 1) / 2) f : ℚ) *
                                  sinCoeff ((α + β - 2 * f - 1) / 2) i))
                else 0)) = sigma2EvenThreeCoeff p i := by
    simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [sum_q_eq_listSum0124]; congr 1; ext q₁
    rw [sum_q_eq_listSum0124]; congr 1; ext q₂
    have hmul_ite (c : ℚ) (P : Prop) [Decidable P] (x : ℚ) :
        (if P then c * x else 0) = c * (if P then x else 0) := by split_ifs <;> ring
    have hmul_assoc4 (c a b d : ℚ) : c * a * b * d = c * (a * b * d) := by ring
    simp_rw [hmul_assoc4 (bernoulliFast q₁ * bernoulliFast q₂ *
        (Nat.choose 6 q₁ : ℚ) * (Nat.choose 6 q₂ : ℚ)),
      hmul_ite (bernoulliFast q₁ * bernoulliFast q₂ *
        (Nat.choose 6 q₁ : ℚ) * (Nat.choose 6 q₂ : ℚ)),
      ← Finset.mul_sum]
    rw [sum_Icc_eq_listSum]; congr 1
    refine listSum_congr fun j hj ↦ ?_
    have hj' : 1 ≤ j ∧ j ≤ 6 - q₁ := by rw [listIcc, List.mem_range'] at hj; omega
    by_cases hrange : q₁ + q₂ + j < p ∧ p ≤ q₁ + q₂ + j + (6 - q₂)
    · rw [ite_eq_left hrange]
      simp_rw [sum_Icc_eq_listSum, sum_Icc_filter_prop_eq_listSum]
      refine listSum_congr fun s hs ↦ ?_
      split_ifs with hp_eq
      · congr 1
        refine listSum_congr fun α hα ↦ ?_
        rw [listIcc, List.mem_range'] at hs hα
        congr 1
        congr 1
        · refine listSum_congr fun β hβ ↦ ?_
          rw [listIcc, List.mem_filter, List.mem_range'] at hβ
          refine listSum_congr fun c hc ↦ ?_
          rw [listIcc, List.mem_range'] at hc
          refine listSum_congr fun d _ ↦ ?_
          rw [← factFast_eq (α + β - c - 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩),
            ← pow2Fast_eq (2 * c + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩),
            ← factFast_eq c (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩),
            ← factFast_eq (α + β - 2 * c) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)]
        · refine listSum_congr fun β hβ ↦ ?_
          rw [listIcc, List.mem_filter, List.mem_range'] at hβ
          refine listSum_congr fun e he ↦ ?_
          rw [listIcc, List.mem_range'] at he
          refine listSum_congr fun f _ ↦ ?_
          rw [← factFast_eq (α + β - e - 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩),
            ← pow2Fast_eq (2 * e + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩),
            ← factFast_eq e (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩),
            ← factFast_eq (α + β - 2 * e - 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)]
      · rfl
    · rw [ite_eq_right hrange]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs' := Finset.mem_Icc.mp hs
      rw [ite_eq_right (by omega : q₁ + q₂ + j + s ≠ p)]
  rw [← hq_eq]
  simp only [Rat.cast_sum]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun (q₁ : ℕ) hq₁ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun (q₂ : ℕ) hq₂ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun (j : ℕ) hj ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun (s : ℕ) hs ↦ ?_
  simp only [Finset.mem_Icc] at hq₁ hq₂ hj hs
  dsimp only [sigma2EvenThreeTerm]
  by_cases h1 : q₁ = 3
  · simp [h1]
  by_cases h2 : q₂ = 3
  · simp [h1, h2]
  by_cases hp : q₁ + q₂ + j + s = p
  · simp only [h1, h2, hp, ↓reduceIte]
    have hm1 : 7 - q₁ - j = (6 - q₁ - j) + 1 := by omega
    have hm2 : 7 - q₂ - s = (6 - q₂ - s) + 1 := by omega
    rw [rat_cast_outer_prod]
    congr 3
    rw [hm1, hm2]
    exact sigma2_inner_real_eq_rat_cast (6 - q₁ - j) (6 - q₂ - s) i
  · simp [h1, h2, hp]

/-- **Section 3.3, line 614** (`arXiv:2307.01889`): for $k \ge 3$,
$$\Sigma'_2(k, 3) = \frac{1}{2522520 k^{10}}
\bigl(691 J_{12}(k) + 2860 J_6(k) + 63063 J_4(k) + 573300 J_2(k)\bigr).$$ -/
theorem sigma2Even_three {k : ℕ} (hk : 3 ≤ k) :
    sigma2Even k 3 =
      (1 / (2522520 * (k : ℝ) ^ 10)) *
        (691 * (ArithmeticFunction.jordanTotient 12 k : ℝ) +
          2860 * (ArithmeticFunction.jordanTotient 6 k : ℝ) +
          63063 * (ArithmeticFunction.jordanTotient 4 k : ℝ) +
          573300 * (ArithmeticFunction.jordanTotient 2 k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sigma2Even_three_step1 hk, sigma2Even_three_step2 k]
  have hIcc_p : Finset.Icc 2 12 = insert 2 (Finset.Icc 3 12) := by decide
  rw [hIcc_p, Finset.sum_insert (by decide)]
  have hvanish :
      (∑ p ∈ Finset.Icc 3 12,
          ∑ i ∈ Finset.Icc 0 6,
            (sigma2EvenThreeCoeff p i : ℝ) * (k : ℝ) ^ (-(12 : ℤ) + p) * jordanBasis k i) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun i hi ↦ ?_
    rw [sigma2EvenThreeCoeff_spec.1 p hp i hi]
    simp
  rw [hvanish, add_zero]
  obtain ⟨_, hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ := sigma2EvenThreeCoeff_spec
  have hIcc_i : Finset.Icc 0 6 =
      insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 {6}))))) := by decide
  rw [hIcc_i, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6]
  simp only [jordanBasis_zero, jordanBasis_succ, Rat.cast_zero, zero_mul,
    zero_add, Rat.cast_div, Rat.cast_ofNat]
  have hzpow : (k : ℝ) ^ (-(12 : ℤ) + (2 : ℕ)) = ((k : ℝ) ^ 10)⁻¹ := by
    have hexp : -(12 : ℤ) + (2 : ℕ) = -(10 : ℤ) := by norm_num
    rw [hexp, zpow_neg]
    rfl
  rw [hzpow]
  field_simp
  ring

/-- Local classical decidability for even Dirichlet characters modulo `k`. -/
noncomputable local instance instDecidablePredEvenExample (k : ℕ) :
    DecidablePred (fun χ : DirichletCharacter ℂ k ↦ χ.Even) :=
  Classical.decPred _

/-- **Section 3.3, line 616** (`arXiv:2307.01889`): for $k \ge 3$,
$$\sum_{\substack{\chi \pmod{k} \\ \chi \text{ even}}} |L(6, \chi)|^2 =
\frac{\pi^{12}\phi(k)}{1277025750 \, k^{12}}
\bigl(691 J_{12}(k) + 2860 J_6(k) + 63063 J_4(k) + 573300 J_2(k)\bigr).$$ -/
theorem sum_normSq_dirichletLFunction_six {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ.Even),
        ‖χ.LFunction 6‖ ^ 2) =
      (Real.pi ^ 12 * (k.totient : ℝ) / (1277025750 * (k : ℝ) ^ 12)) *
        (691 * (ArithmeticFunction.jordanTotient 12 k : ℝ) +
          2860 * (ArithmeticFunction.jordanTotient 6 k : ℝ) +
          63063 * (ArithmeticFunction.jordanTotient 4 k : ℝ) +
          573300 * (ArithmeticFunction.jordanTotient 2 k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h6 : (6 : ℂ) = 2 * (3 : ℕ) := by norm_num
  rw [h6, sum_normSq_dirichletLFunction_even hk (by omega : 2 ≤ 3), sigma2Even_three hk]
  have hfac : ((2 * 3).factorial : ℝ) = 720 := by norm_num
  rw [hfac]
  field_simp
  ring

end EvenMeanSquareExample

end Papers.arxiv_2307_01889
