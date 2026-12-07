module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Elizabeth Thomas, K Vishnu
   Namboothiri, "A computable formula for evaluating the mean square sum of $L$-functions",
   arXiv:2307.01889, https://arxiv.org/abs/2307.01889v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01889.Defs
public import Papers.arxiv_2307_01889.LValueAndSineRecursion

/-!
# Explicit Evaluations of Sine Inverse-Power Sums (Section 3.3, Items 1–6)

This module formalizes the six explicit closed-form evaluations of the sine inverse-power sums
$\mathrm{SIN}(2n)$ for $n = 1, \dots, 6$ in Subsection 3.3 (*Examples*, lines 593–602) of Neha
Elizabeth Thomas and K Vishnu Namboothiri, *A computable formula for evaluating the mean square sum
of $L$-functions* (`arXiv:2307.01889`):

- `Papers.arxiv_2307_01889.sinPowSum_two`: $\mathrm{SIN}(2) = \frac{1}{3} J_2(k)$.
- `Papers.arxiv_2307_01889.sinPowSum_four`:
  $\mathrm{SIN}(4) = \frac{1}{45} J_4(k) + \frac{2}{9} J_2(k)$.
- `Papers.arxiv_2307_01889.sinPowSum_six`:
  $\mathrm{SIN}(6) = \frac{2}{945} J_6(k) + \frac{1}{45} J_4(k) + \frac{8}{45} J_2(k)$.
- `Papers.arxiv_2307_01889.sinPowSum_eight`:
  $\mathrm{SIN}(8) = \frac{1}{4725} J_8(k) + \frac{8}{2835} J_6(k) + \frac{14}{675} J_4(k) +
  \frac{16}{105} J_2(k)$.
- `Papers.arxiv_2307_01889.sinPowSum_ten`:
  $\mathrm{SIN}(10) = \frac{2}{93555} J_{10}(k) + \frac{1}{2835} J_8(k) + \frac{26}{8505} J_6(k) +
  \frac{164}{8505} J_4(k) + \frac{128}{945} J_2(k)$.
- `Papers.arxiv_2307_01889.sinPowSum_twelve`:
  $\mathrm{SIN}(12) = \frac{1382}{638512875} J_{12}(k) + \frac{4}{93555} J_{10}(k) +
  \frac{31}{70875} J_8(k) + \frac{556}{178605} J_6(k) + \frac{3832}{212625} J_4(k) +
  \frac{256}{2079} J_2(k)$.

## Source correspondence (`main.tex`, `arXiv:2307.01889`)

- Section 3.3 (items 1–6, lines 593–602): `sinPowSum_two`, `sinPowSum_four`, `sinPowSum_six`,
  `sinPowSum_eight`, `sinPowSum_ten`, `sinPowSum_twelve`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01889

open Finset
open scoped Real

section ComputableSineCoefficients

/-- Jordan totient basis element $J_{2i}(k)$ in $\mathbb{R}$ for $i \ge 1$, with
$J_0(k) := \varphi(k)$ representing $\mathrm{SIN}(0)$. -/
noncomputable def jordanBasis (k i : ℕ) : ℝ :=
  if i = 0 then (k.totient : ℝ) else (ArithmeticFunction.jordanTotient (2 * i) k : ℝ)

/-- Reduction of `jordanBasis` at index `0` to Euler's totient $\varphi(k)$. -/
@[simp]
lemma jordanBasis_zero (k : ℕ) : jordanBasis k 0 = (k.totient : ℝ) := rfl

/-- Reduction of `jordanBasis` at successor index `i + 1` to Jordan's totient $J_{2(i+1)}(k)$. -/
@[simp]
lemma jordanBasis_succ (k i : ℕ) :
    jordanBasis k (i + 1) = (ArithmeticFunction.jordanTotient (2 * (i + 1)) k : ℝ) := rfl

/-- Computable rational coefficient of $J_{2i}(k)$ in $\mathrm{SIN}(2n)$ for $0 \le n \le 6$ and
$0 \le i \le 6$. -/
def sinCoeff : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 1, 1 => 1 / 3
  | 2, 1 => 2 / 9
  | 2, 2 => 1 / 45
  | 3, 1 => 8 / 45
  | 3, 2 => 1 / 45
  | 3, 3 => 2 / 945
  | 4, 1 => 16 / 105
  | 4, 2 => 14 / 675
  | 4, 3 => 8 / 2835
  | 4, 4 => 1 / 4725
  | 5, 1 => 128 / 945
  | 5, 2 => 164 / 8505
  | 5, 3 => 26 / 8505
  | 5, 4 => 1 / 2835
  | 5, 5 => 2 / 93555
  | 6, 1 => 256 / 2079
  | 6, 2 => 3832 / 212625
  | 6, 3 => 556 / 178605
  | 6, 4 => 31 / 70875
  | 6, 5 => 4 / 93555
  | 6, 6 => 1382 / 638512875
  | _, _ => 0

/-- Unfolded evaluation table of `sinCoeff` for $0 \le n, i \le 6$. -/
theorem sinCoeff_def (n i : ℕ) :
    sinCoeff n i =
      match n, i with
      | 0, 0 => 1
      | 1, 1 => 1 / 3
      | 2, 1 => 2 / 9
      | 2, 2 => 1 / 45
      | 3, 1 => 8 / 45
      | 3, 2 => 1 / 45
      | 3, 3 => 2 / 945
      | 4, 1 => 16 / 105
      | 4, 2 => 14 / 675
      | 4, 3 => 8 / 2835
      | 4, 4 => 1 / 4725
      | 5, 1 => 128 / 945
      | 5, 2 => 164 / 8505
      | 5, 3 => 26 / 8505
      | 5, 4 => 1 / 2835
      | 5, 5 => 2 / 93555
      | 6, 1 => 256 / 2079
      | 6, 2 => 3832 / 212625
      | 6, 3 => 556 / 178605
      | 6, 4 => 31 / 70875
      | 6, 5 => 4 / 93555
      | 6, 6 => 1382 / 638512875
      | _, _ => 0 := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;>
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> rfl

/-- Memoized table of `bernoulli q` for `0 ≤ q ≤ 12` for fast kernel evaluation. -/
private def bernoulliFast12 : ℕ → ℚ
  | 0 => 1
  | 1 => -1 / 2
  | 2 => 1 / 6
  | 4 => -1 / 30
  | 6 => 1 / 42
  | 8 => -1 / 30
  | 10 => 5 / 66
  | 12 => -691 / 2730
  | _ => 0

private lemma bernoulli_of_pred_sum {r : ℕ} (hr : 2 ≤ r) {val : ℚ}
    (hval : (∑ q ∈ Finset.Icc 0 (r - 1), (Nat.choose r q : ℝ) * (bernoulli q : ℝ)) =
      (r : ℝ) * ((bernoulli (r - 1) : ℝ) - (val : ℝ))) :
    bernoulli (r - 1) = val := by
  have h := sum_choose_mul_bernoulli_Icc_pred hr
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hreal : (bernoulli (r - 1) : ℝ) = (val : ℝ) := by
    have hmul : (r : ℝ) * ((bernoulli (r - 1) : ℝ) - (val : ℝ)) = 0 := hval.symm.trans h
    rcases mul_eq_zero.mp hmul with hr0 | hdiff
    · exact absurd hr0 hr_ne
    · exact sub_eq_zero.mp hdiff
  exact_mod_cast hreal

private lemma bernoulli_odd_three : bernoulli 3 = 0 :=
  bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)

private lemma bernoulli_odd_five : bernoulli 5 = 0 :=
  bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by omega)

private lemma bernoulli_odd_seven : bernoulli 7 = 0 :=
  bernoulli_eq_zero_of_odd ⟨3, rfl⟩ (by omega)

private lemma bernoulli_odd_nine : bernoulli 9 = 0 :=
  bernoulli_eq_zero_of_odd ⟨4, rfl⟩ (by omega)

private lemma bernoulli_odd_eleven : bernoulli 11 = 0 :=
  bernoulli_eq_zero_of_odd ⟨5, rfl⟩ (by omega)

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  apply bernoulli_of_pred_sum (r := 5) (by omega)
  rw [show Finset.Icc 0 4 = insert 0 (insert 1 (insert 2 (insert 3 {4}))) by decide]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_odd_three, Nat.choose]; ring

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  apply bernoulli_of_pred_sum (r := 7) (by omega)
  rw [show Finset.Icc 0 6 =
    insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 {6}))))) by decide]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_odd_three,
    bernoulli_four_eq, bernoulli_odd_five, Nat.choose]; ring

private lemma bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  apply bernoulli_of_pred_sum (r := 9) (by omega)
  rw [show Finset.Icc 0 8 = insert 0 (insert 1 (insert 2 (insert 3 (insert 4
    (insert 5 (insert 6 (insert 7 {8}))))))) by decide]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_odd_three,
    bernoulli_four_eq, bernoulli_odd_five, bernoulli_six_eq, bernoulli_odd_seven, Nat.choose]; ring

private lemma bernoulli_ten_eq : bernoulli 10 = 5 / 66 := by
  apply bernoulli_of_pred_sum (r := 11) (by omega)
  rw [show Finset.Icc 0 10 = insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5
    (insert 6 (insert 7 (insert 8 (insert 9 {10}))))))))) by decide]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_odd_three,
    bernoulli_four_eq, bernoulli_odd_five, bernoulli_six_eq, bernoulli_odd_seven,
    bernoulli_eight_eq, bernoulli_odd_nine, Nat.choose]; ring

private lemma bernoulli_twelve_eq : bernoulli 12 = -691 / 2730 := by
  apply bernoulli_of_pred_sum (r := 13) (by omega)
  rw [show Finset.Icc 0 12 = insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5
    (insert 6 (insert 7 (insert 8 (insert 9 (insert 10 (insert 11 {12}))))))))))) by decide]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_odd_three,
    bernoulli_four_eq, bernoulli_odd_five, bernoulli_six_eq, bernoulli_odd_seven,
    bernoulli_eight_eq, bernoulli_odd_nine, bernoulli_ten_eq, bernoulli_odd_eleven, Nat.choose]
  ring

private lemma bernoulliFast12_eq :
    ∀ q ∈ Finset.Icc 0 12, bernoulliFast12 q = bernoulli q := by
  intro q hq
  obtain ⟨_, hq12⟩ := Finset.mem_Icc.mp hq
  interval_cases q
  · exact bernoulli_zero.symm
  · rw [bernoulli_one]; norm_num [bernoulliFast12]
  · rw [bernoulli_two]; norm_num [bernoulliFast12]
  · exact bernoulli_odd_three.symm
  · exact bernoulli_four_eq.symm
  · exact bernoulli_odd_five.symm
  · exact bernoulli_six_eq.symm
  · exact bernoulli_odd_seven.symm
  · exact bernoulli_eight_eq.symm
  · exact bernoulli_odd_nine.symm
  · exact bernoulli_ten_eq.symm
  · exact bernoulli_odd_eleven.symm
  · exact bernoulli_twelve_eq.symm

/-- Memoized table of `(n.factorial : ℚ)` for `0 ≤ n ≤ 12`. -/
private def factFast12 : ℕ → ℚ
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 6 | 4 => 24 | 5 => 120 | 6 => 720
  | 7 => 5040 | 8 => 40320 | 9 => 362880 | 10 => 3628800 | 11 => 39916800 | 12 => 479001600
  | _ => 1

private lemma factFast12_eq :
    ∀ n ∈ Finset.Icc 0 12, factFast12 n = (n.factorial : ℚ) := by
  decide

/-- Memoized table of `(2 : ℚ) ^ n` for `0 ≤ n ≤ 13`. -/
private def pow2Fast13 : ℕ → ℚ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64
  | 7 => 128 | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192
  | _ => 1

private lemma pow2Fast13_eq :
    ∀ n ∈ Finset.Icc 0 13, pow2Fast13 n = (2 : ℚ) ^ n := by
  decide

private def listIccEx (a b : ℕ) : List ℕ :=
  List.range' a (b + 1 - a)

private def listSumEx {α : Type*} (l : List α) (f : α → ℚ) : ℚ :=
  l.foldl (fun acc x ↦ acc + f x) 0

private def listSumZ {α : Type*} (l : List α) (f : α → ℤ) : ℤ :=
  l.foldl (fun acc x ↦ acc + f x) 0

private lemma sum_Icc_eq_listSumEx (a b : ℕ) (f : ℕ → ℚ) :
    ∑ x ∈ Finset.Icc a b, f x = listSumEx (listIccEx a b) f := by
  have hval : (Finset.Icc a b).val = ↑(listIccEx a b) := rfl
  rw [Finset.sum, hval, Multiset.map_coe, Multiset.sum_coe, List.sum_eq_foldl, listSumEx,
    List.foldl_map]

private lemma sum_Icc_filter_eq_listSumEx (a b : ℕ) (p : ℕ → Bool) (f : ℕ → ℚ) :
    ∑ x ∈ (Finset.Icc a b).filter (fun x ↦ p x = true), f x =
      listSumEx ((listIccEx a b).filter p) f := by
  have hval :
      ((Finset.Icc a b).filter (fun x ↦ p x = true)).val = ↑((listIccEx a b).filter p) := rfl
  rw [Finset.sum, hval, Multiset.map_coe, Multiset.sum_coe, List.sum_eq_foldl, listSumEx,
    List.foldl_map]

private lemma listSumEx_eq_div_listSumZ {α : Type*} (l : List α) (f : α → ℤ) (d : ℚ) :
    listSumEx l (fun x ↦ (f x : ℚ) / d) = (listSumZ l f : ℚ) / d := by
  unfold listSumEx listSumZ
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

/-- Fast recursive table of `alkanCoeff q j` for `0 ≤ q ≤ 11` and `1 ≤ j ≤ 12`. -/
private def alkanCoeffRec : ℕ → ℕ → ℤ
  | _, 0 => 0
  | 0, 1 => 1
  | 0, _ + 2 => 0
  | q + 1, j => -(j : ℤ) * alkanCoeffRec q j - (j - 1 : ℤ) * alkanCoeffRec q (j - 1)

private lemma alkanCoeffRec_eq :
    ∀ q ∈ Finset.Icc 0 11, ∀ j ∈ Finset.Icc 1 12, alkanCoeffRec q j = alkanCoeff q j := by
  decide

private def evenWeightFast (α : ℕ) : ℕ :=
  if α % 2 = 0 then α else 1

private lemma evenWeightFast_eq (α : ℕ) : evenWeightFast α = evenParityWeight α := by
  rw [evenParityWeight_def]
  simp [evenWeightFast, Nat.even_iff]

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

private def bernoulliNum12 : ℕ → ℤ
  | 0 => 30030
  | 1 => -15015
  | 2 => 5005
  | 4 => -1001
  | 6 => 715
  | 8 => -1001
  | 10 => 2275
  | 12 => -7601
  | _ => 0

private lemma bernoulliFast12_eq_div :
    ∀ q ∈ Finset.Icc 0 12, bernoulliFast12 q = (bernoulliNum12 q : ℚ) / 30030 := by
  intro q hq
  obtain ⟨_, hq12⟩ := Finset.mem_Icc.mp hq
  interval_cases q <;> norm_num [bernoulliFast12, bernoulliNum12]

private def sinCoeffNum : ℕ → ℕ → ℤ
  | 0, 0 => 467775
  | 1, 1 => 155925
  | 2, 1 => 103950
  | 2, 2 => 10395
  | 3, 1 => 83160
  | 3, 2 => 10395
  | 3, 3 => 990
  | 4, 1 => 71280
  | 4, 2 => 9702
  | 4, 3 => 1320
  | 4, 4 => 99
  | 5, 1 => 63360
  | 5, 2 => 9020
  | 5, 3 => 1430
  | 5, 4 => 165
  | 5, 5 => 10
  | _, _ => 0

private lemma sinCoeff_eq_div :
    ∀ m ∈ Finset.Icc 0 5, ∀ i ∈ Finset.Icc 0 6,
      sinCoeff m i = (sinCoeffNum m i : ℚ) / 467775 := by
  intro m hm i hi
  obtain ⟨_, hm5⟩ := Finset.mem_Icc.mp hm
  obtain ⟨_, hi6⟩ := Finset.mem_Icc.mp hi
  interval_cases m <;> interval_cases i <;> norm_num [sinCoeff, sinCoeffNum]

private def factInv12 : ℕ → ℤ
  | 0 => 479001600 | 1 => 479001600 | 2 => 239500800 | 3 => 79833600
  | 4 => 19958400 | 5 => 3991680 | 6 => 665280 | 7 => 95040
  | 8 => 11880 | 9 => 1320 | 10 => 132 | 11 => 12 | 12 => 1
  | _ => 0

private lemma factFast12_inv_eq :
    ∀ n ∈ Finset.Icc 0 12, 1 / factFast12 n = (factInv12 n : ℚ) / 479001600 := by
  intro n hn
  obtain ⟨_, hn12⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;> norm_num [factFast12, factInv12]

private def factInv6 : ℕ → ℤ
  | 0 => 720 | 1 => 720 | 2 => 360 | 3 => 120 | 4 => 30 | 5 => 6 | 6 => 1
  | _ => 0

private lemma factFast6_inv_eq :
    ∀ n ∈ Finset.Icc 0 6, 1 / factFast12 n = (factInv6 n : ℚ) / 720 := by
  intro n hn
  obtain ⟨_, hn6⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;> norm_num [factFast12, factInv6]

private def pow2Inv13 : ℕ → ℤ
  | 0 => 8192 | 1 => 4096 | 2 => 2048 | 3 => 1024 | 4 => 512 | 5 => 256 | 6 => 128
  | 7 => 64 | 8 => 32 | 9 => 16 | 10 => 8 | 11 => 4 | 12 => 2 | 13 => 1
  | _ => 0

private lemma pow2Fast13_inv_eq :
    ∀ n ∈ Finset.Icc 0 13, 1 / pow2Fast13 n = (pow2Inv13 n : ℚ) / 8192 := by
  intro n hn
  obtain ⟨_, hn13⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;> norm_num [pow2Fast13, pow2Inv13]

private def sinCoeffCommonDen : ℚ :=
  479001600 * 30030 * 8192 * 720 * 479001600 * 467775

/-- Pure-integer numerator of `sinCoeffFull n m i` over `sinCoeffCommonDen`. -/
private def sinCoeffFullNum (n m i : ℕ) : ℤ :=
  let r := 2 * n
  (if m = 0 ∧ i = n then
    negOnePowZ (n + 1) * (2 ^ r : ℕ) * bernoulliNum12 r * factInv12 r *
      8192 * 720 * 479001600 * 467775
  else 0) +
  negOnePowZ n * (2 ^ r : ℕ) * factInv12 r *
    listSumZ (listIccEx 0 m) fun q ↦
      if m + 1 ≤ r then
        let j := m + 1 - q
        (Nat.choose r q : ℤ) * bernoulliNum12 q * (Nat.choose (r - q) j : ℤ) *
          listSumZ (listIccEx 1 (r - q - j + 1)) fun α ↦
            alkanCoeffRec (r - q - j) α * (evenWeightFast α : ℤ) *
              listSumZ (listIccEx 0 (α / 2)) fun c ↦
                negOnePowZ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℤ) *
                  pow2Inv13 (2 * c + 1) * factInv6 c * factInv12 (2 * (α / 2) - 2 * c) *
                  listSumZ ((listIccEx 0 (α / 2 - c)).filter (fun d ↦ decide (α - 2 * d ≠ r)))
                    fun d ↦
                      negOnePowZ d * (Nat.choose (α / 2 - c) d : ℤ) *
                        (if α / 2 - d < n then sinCoeffNum (α / 2 - d) i else 0)
      else 0

/-- Computable rational coefficient of $k^m J_{2i}(k)$ in the full unsimplified recursion of
Lemma 3.3 (`sinPowSum_even_rec`) for $n \ge 1$. -/
private def sinCoeffFull (n m i : ℕ) : ℚ :=
  let r := 2 * n
  (if m = 0 ∧ i = n then
    negOnePowQ (n + 1) * pow2Fast13 r * bernoulliFast12 r / factFast12 r
  else 0) +
  (negOnePowQ n * pow2Fast13 r / factFast12 r) *
    listSumEx (listIccEx 0 r) fun q ↦
      if q ≤ m ∧ m + 1 ≤ r then
        let j := m + 1 - q
        (Nat.choose r q : ℚ) * bernoulliFast12 q * (Nat.choose (r - q) j : ℚ) *
          listSumEx (listIccEx 1 (r - q - j + 1)) fun α ↦
            (alkanCoeffRec (r - q - j) α : ℚ) * (evenWeightFast α : ℚ) *
              listSumEx (listIccEx 0 (α / 2)) fun c ↦
                (negOnePowQ (c + (α + 1) / 2) * factFast12 (α - c - 1) /
                  (pow2Fast13 (2 * c + 1) * factFast12 c *
                    factFast12 (2 * (α / 2) - 2 * c))) *
                  listSumEx ((listIccEx 0 (α / 2 - c)).filter (fun d ↦ decide (α - 2 * d ≠ r)))
                    fun d ↦
                      negOnePowQ d * (Nat.choose (α / 2 - c) d : ℚ) *
                        (if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0)
      else 0

private lemma sinCoeffFull_eq_div {n m i : ℕ} (hn1 : 1 ≤ n) (hn6 : n ≤ 6) (hm : m ≤ 2 * n - 1)
    (hi : i ≤ n) :
    sinCoeffFull n m i = (sinCoeffFullNum n m i : ℚ) / sinCoeffCommonDen := by
  have hm1 : m + 1 ≤ 2 * n := by omega
  have hq_split :
      (listSumEx (listIccEx 0 (2 * n)) fun q ↦
        if q ≤ m ∧ m + 1 ≤ 2 * n then
          let j := m + 1 - q
          (Nat.choose (2 * n) q : ℚ) * bernoulliFast12 q * (Nat.choose (2 * n - q) j : ℚ) *
            listSumEx (listIccEx 1 (2 * n - q - j + 1)) fun α ↦
              (alkanCoeffRec (2 * n - q - j) α : ℚ) * (evenWeightFast α : ℚ) *
                listSumEx (listIccEx 0 (α / 2)) fun c ↦
                  (negOnePowQ (c + (α + 1) / 2) * factFast12 (α - c - 1) /
                    (pow2Fast13 (2 * c + 1) * factFast12 c *
                      factFast12 (2 * (α / 2) - 2 * c))) *
                    listSumEx ((listIccEx 0 (α / 2 - c)).filter
                        (fun d ↦ decide (α - 2 * d ≠ 2 * n)))
                      fun d ↦
                        negOnePowQ d * (Nat.choose (α / 2 - c) d : ℚ) *
                          (if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0)
        else 0) =
      listSumEx (listIccEx 0 m) fun q ↦
        if m + 1 ≤ 2 * n then
          let j := m + 1 - q
          (Nat.choose (2 * n) q : ℚ) * bernoulliFast12 q * (Nat.choose (2 * n - q) j : ℚ) *
            listSumEx (listIccEx 1 (2 * n - q - j + 1)) fun α ↦
              (alkanCoeffRec (2 * n - q - j) α : ℚ) * (evenWeightFast α : ℚ) *
                listSumEx (listIccEx 0 (α / 2)) fun c ↦
                  (negOnePowQ (c + (α + 1) / 2) * factFast12 (α - c - 1) /
                    (pow2Fast13 (2 * c + 1) * factFast12 c *
                      factFast12 (2 * (α / 2) - 2 * c))) *
                    listSumEx ((listIccEx 0 (α / 2 - c)).filter
                        (fun d ↦ decide (α - 2 * d ≠ 2 * n)))
                      fun d ↦
                        negOnePowQ d * (Nat.choose (α / 2 - c) d : ℚ) *
                          (if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0)
        else 0 := by
    rw [← sum_Icc_eq_listSumEx, ← sum_Icc_eq_listSumEx]
    have hsub : Finset.Icc 0 m ⊆ Finset.Icc 0 (2 * n) := by
      intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq' := (Finset.mem_Icc.mp hq).2
      simp only [hq', true_and]
    · intro x hx hnot
      simp only [Finset.mem_Icc] at hx hnot
      exact ite_eq_right (by omega)
  unfold sinCoeffFull sinCoeffFullNum
  dsimp only
  rw [hq_split]
  have hf2n := factFast12_inv_eq (2 * n) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  have hp2n := pow2Fast13_eq (2 * n) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  have hb2n := bernoulliFast12_eq_div (2 * n) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  have hinner_num :
      (listSumEx (listIccEx 0 m) fun q ↦
        if m + 1 ≤ 2 * n then
          let j := m + 1 - q
          (Nat.choose (2 * n) q : ℚ) * bernoulliFast12 q * (Nat.choose (2 * n - q) j : ℚ) *
            listSumEx (listIccEx 1 (2 * n - q - j + 1)) fun α ↦
              (alkanCoeffRec (2 * n - q - j) α : ℚ) * (evenWeightFast α : ℚ) *
                listSumEx (listIccEx 0 (α / 2)) fun c ↦
                  (negOnePowQ (c + (α + 1) / 2) * factFast12 (α - c - 1) /
                    (pow2Fast13 (2 * c + 1) * factFast12 c *
                      factFast12 (2 * (α / 2) - 2 * c))) *
                    listSumEx ((listIccEx 0 (α / 2 - c)).filter
                        (fun d ↦ decide (α - 2 * d ≠ 2 * n)))
                      fun d ↦
                        negOnePowQ d * (Nat.choose (α / 2 - c) d : ℚ) *
                          (if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0)
        else 0) =
      ((listSumZ (listIccEx 0 m) fun q ↦
        if m + 1 ≤ 2 * n then
          let j := m + 1 - q
          (Nat.choose (2 * n) q : ℤ) * bernoulliNum12 q * (Nat.choose (2 * n - q) j : ℤ) *
            listSumZ (listIccEx 1 (2 * n - q - j + 1)) fun α ↦
              alkanCoeffRec (2 * n - q - j) α * (evenWeightFast α : ℤ) *
                listSumZ (listIccEx 0 (α / 2)) fun c ↦
                  negOnePowZ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℤ) *
                    pow2Inv13 (2 * c + 1) * factInv6 c * factInv12 (2 * (α / 2) - 2 * c) *
                    listSumZ ((listIccEx 0 (α / 2 - c)).filter
                        (fun d ↦ decide (α - 2 * d ≠ 2 * n)))
                      fun d ↦
                        negOnePowZ d * (Nat.choose (α / 2 - c) d : ℤ) *
                          (if α / 2 - d < n then sinCoeffNum (α / 2 - d) i else 0)
        else 0 : ℤ) : ℚ) / (30030 * 8192 * 720 * 479001600 * 467775) := by
    rw [← listSumEx_eq_div_listSumZ, ← sum_Icc_eq_listSumEx, ← sum_Icc_eq_listSumEx]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq' := (Finset.mem_Icc.mp hq).2
    rw [ite_eq_left hm1, ite_eq_left hm1]
    dsimp only
    set j := m + 1 - q
    have hbq := bernoulliFast12_eq_div q (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    rw [hbq]
    have hα_sum :
        (listSumEx (listIccEx 1 (2 * n - q - j + 1)) fun α ↦
          (alkanCoeffRec (2 * n - q - j) α : ℚ) * (evenWeightFast α : ℚ) *
            listSumEx (listIccEx 0 (α / 2)) fun c ↦
              (negOnePowQ (c + (α + 1) / 2) * factFast12 (α - c - 1) /
                (pow2Fast13 (2 * c + 1) * factFast12 c *
                  factFast12 (2 * (α / 2) - 2 * c))) *
                listSumEx ((listIccEx 0 (α / 2 - c)).filter
                    (fun d ↦ decide (α - 2 * d ≠ 2 * n)))
                  fun d ↦
                    negOnePowQ d * (Nat.choose (α / 2 - c) d : ℚ) *
                      (if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0)) =
        ((listSumZ (listIccEx 1 (2 * n - q - j + 1)) fun α ↦
          alkanCoeffRec (2 * n - q - j) α * (evenWeightFast α : ℤ) *
            listSumZ (listIccEx 0 (α / 2)) fun c ↦
              negOnePowZ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℤ) *
                pow2Inv13 (2 * c + 1) * factInv6 c * factInv12 (2 * (α / 2) - 2 * c) *
                listSumZ ((listIccEx 0 (α / 2 - c)).filter
                    (fun d ↦ decide (α - 2 * d ≠ 2 * n)))
                  fun d ↦
                    negOnePowZ d * (Nat.choose (α / 2 - c) d : ℤ) *
                      (if α / 2 - d < n then sinCoeffNum (α / 2 - d) i else 0) : ℤ) : ℚ) /
          (8192 * 720 * 479001600 * 467775) := by
      rw [← listSumEx_eq_div_listSumZ, ← sum_Icc_eq_listSumEx, ← sum_Icc_eq_listSumEx]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hα' := Finset.mem_Icc.mp hα
      push_cast
      rw [mul_div_assoc, ← listSumEx_eq_div_listSumZ (l := listIccEx 0 (α / 2)),
        ← sum_Icc_eq_listSumEx, ← sum_Icc_eq_listSumEx]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc' := Finset.mem_Icc.mp hc
      have hf_ac := factFast12_eq (α - c - 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
      have hp_c := pow2Fast13_inv_eq (2 * c + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
      have hf_c := factFast6_inv_eq c (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
      have hf_2c := factFast12_inv_eq (2 * (α / 2) - 2 * c)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
      push_cast
      conv_rhs => enter [2]; rw [mul_div_assoc]
      rw [← listSumEx_eq_div_listSumZ
          (l := (listIccEx 0 (α / 2 - c)).filter (fun d ↦ decide (α - 2 * d ≠ 2 * n))),
        ← sum_Icc_filter_eq_listSumEx, ← sum_Icc_filter_eq_listSumEx]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd' := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      rw [← negOnePowZ_cast, ← negOnePowZ_cast, hf_ac]
      have hsin_d :
          (if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0) =
            ((if α / 2 - d < n then sinCoeffNum (α / 2 - d) i else 0 : ℤ) : ℚ) / 467775 := by
        split_ifs with hlt
        · exact sinCoeff_eq_div (α / 2 - d) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
            i (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
        · simp
      rw [hsin_d]
      have hdiv_c :
          ((negOnePowZ (c + (α + 1) / 2) : ℚ) * ((α - c - 1).factorial : ℚ) /
              (pow2Fast13 (2 * c + 1) * factFast12 c * factFast12 (2 * (α / 2) - 2 * c))) =
            (negOnePowZ (c + (α + 1) / 2) : ℚ) * ((α - c - 1).factorial : ℚ) *
              (1 / pow2Fast13 (2 * c + 1)) * (1 / factFast12 c) *
              (1 / factFast12 (2 * (α / 2) - 2 * c)) := by ring
      rw [hdiv_c, hp_c, hf_c, hf_2c]
      push_cast
      ring
    rw [hα_sum]
    push_cast
    ring
  rw [hinner_num, ← negOnePowZ_cast, ← negOnePowZ_cast, hp2n, hb2n]
  have hdiv_n :
      (negOnePowZ n : ℚ) * (2 : ℚ) ^ (2 * n) / factFast12 (2 * n) =
        (negOnePowZ n : ℚ) * (2 : ℚ) ^ (2 * n) * (1 / factFast12 (2 * n)) := by ring
  rw [hdiv_n, hf2n]
  by_cases h0n : m = 0 ∧ i = n
  · rw [ite_eq_left h0n, ite_eq_left h0n]
    have hdiv_n1 :
        (negOnePowZ (n + 1) : ℚ) * (2 : ℚ) ^ (2 * n) * ((bernoulliNum12 (2 * n) : ℚ) / 30030) /
          factFast12 (2 * n) =
        (negOnePowZ (n + 1) : ℚ) * (2 : ℚ) ^ (2 * n) * ((bernoulliNum12 (2 * n) : ℚ) / 30030) *
          (1 / factFast12 (2 * n)) := by ring
    rw [hdiv_n1, hf2n]
    unfold sinCoeffCommonDen
    push_cast
    ring
  · rw [ite_eq_right h0n, ite_eq_right h0n]
    unfold sinCoeffCommonDen
    push_cast
    ring

private lemma sinCoeff_eq_zero_of_lt {m x : ℕ} (hm : m ≤ 6) (hx : x ≤ 6) (h : m < x) :
    sinCoeff m x = 0 := by
  interval_cases m <;> interval_cases x <;> first | omega | decide

private lemma sinPowSum_step_expand {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) (hn6 : n ≤ 6)
    (ih : ∀ m < n, sinPowSum k (2 * m) =
      ∑ i ∈ Finset.Icc 0 m, (sinCoeff m i : ℝ) * jordanBasis k i) :
    sinPowSum k (2 * n) =
      ∑ m ∈ Finset.Icc 0 (2 * n - 1),
        ∑ i ∈ Finset.Icc 0 n, (sinCoeffFull n m i : ℝ) * (k : ℝ) ^ m * jordanBasis k i := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrec := sinPowSum_even_rec (k := k) (r := 2 * n) hk (by omega) ⟨n, by ring⟩
  have hdiv : (2 * n) / 2 = n := by omega
  rw [hdiv] at hrec
  rw [hrec]
  have hsub_sin (q : ℕ) (hq : q ∈ Finset.Icc 0 (2 * n)) (j : ℕ) (hj : j ∈ Finset.Icc 1 (2 * n - q))
      (α : ℕ) (hα : α ∈ Finset.Icc 1 (2 * n - q - j + 1)) (c : ℕ)
      (hc : c ∈ Finset.Icc 0 (α / 2)) (d : ℕ)
      (hd : d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ 2 * n)) :
      sinPowSum k (2 * (α / 2) - 2 * d) =
        ∑ i ∈ Finset.Icc 0 n,
          ((if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0 : ℚ) : ℝ) *
            jordanBasis k i := by
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq hj hα hc hd
    have hlt : α / 2 - d < n := by omega
    have hsub_eq : 2 * (α / 2) - 2 * d = 2 * (α / 2 - d) := by omega
    rw [hsub_eq, ih (α / 2 - d) hlt]
    have hsub_set : Finset.Icc 0 (α / 2 - d) ⊆ Finset.Icc 0 n := by
      intro x hx
      simp only [Finset.mem_Icc] at hx ⊢
      omega
    rw [← Finset.sum_subset hsub_set]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ite_eq_left hlt]
    · intro x hx hnot
      simp only [Finset.mem_Icc] at hx hnot
      have hlt_x : α / 2 - d < x := by omega
      rw [ite_eq_left hlt, sinCoeff_eq_zero_of_lt (by omega) (by omega) hlt_x,
        Rat.cast_zero, zero_mul]
  have hpart_qj :
      (∑ q ∈ Finset.Icc 0 (2 * n),
          (Nat.choose (2 * n) q : ℝ) * ((bernoulli q : ℝ) / (k : ℝ) ^ (2 * n - q)) *
            ∑ j ∈ Finset.Icc 1 (2 * n - q),
              (Nat.choose (2 * n - q) j : ℝ) * (k : ℝ) ^ j *
                ∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
                  (alkanCoeff (2 * n - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                    ∑ c ∈ Finset.Icc 0 (α / 2),
                      ((-1 : ℝ) ^ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℝ) /
                        ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                          ((2 * (α / 2) - 2 * c).factorial : ℝ))) *
                        ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ 2 * n),
                          (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                            sinPowSum k (2 * (α / 2) - 2 * d)) =
        ∑ m ∈ Finset.Icc 0 (2 * n - 1),
          ((1 / (k : ℝ) ^ (2 * n - 1)) * (k : ℝ) ^ m) *
            ∑ q ∈ Finset.Icc 0 (2 * n),
              ∑ j ∈ Finset.Icc 1 (2 * n - q),
                if q + j - 1 = m then
                  (Nat.choose (2 * n) q : ℝ) * (bernoulliFast12 q : ℝ) *
                    (Nat.choose (2 * n - q) j : ℝ) *
                    ∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
                      (alkanCoeff (2 * n - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                        ∑ c ∈ Finset.Icc 0 (α / 2),
                          ((-1 : ℝ) ^ (c + (α + 1) / 2) * (factFast12 (α - c - 1) : ℝ) /
                            ((pow2Fast13 (2 * c + 1) : ℝ) * (factFast12 c : ℝ) *
                              (factFast12 (2 * (α / 2) - 2 * c) : ℝ))) *
                            ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter
                              (fun d ↦ α - 2 * d ≠ 2 * n),
                              (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                                ∑ i ∈ Finset.Icc 0 n,
                                  ((if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0 : ℚ) : ℝ) *
                                    jordanBasis k i
                else 0 := by
    conv_lhs =>
      enter [2, q]
      rw [Finset.mul_sum]
    have hswap1 :
        (∑ q ∈ Finset.Icc 0 (2 * n),
            ∑ j ∈ Finset.Icc 1 (2 * n - q),
              (Nat.choose (2 * n) q : ℝ) * ((bernoulli q : ℝ) / (k : ℝ) ^ (2 * n - q)) *
                ((Nat.choose (2 * n - q) j : ℝ) * (k : ℝ) ^ j *
                  ∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
                    (alkanCoeff (2 * n - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                      ∑ c ∈ Finset.Icc 0 (α / 2),
                        ((-1 : ℝ) ^ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℝ) /
                          ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                            ((2 * (α / 2) - 2 * c).factorial : ℝ))) *
                          ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ 2 * n),
                            (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                              sinPowSum k (2 * (α / 2) - 2 * d))) =
          ∑ q ∈ Finset.Icc 0 (2 * n),
            ∑ j ∈ Finset.Icc 1 (2 * n - q),
              ∑ m ∈ Finset.Icc 0 (2 * n - 1),
                if q + j - 1 = m then
                  ((1 / (k : ℝ) ^ (2 * n - 1)) * (k : ℝ) ^ m) *
                    ((Nat.choose (2 * n) q : ℝ) * (bernoulliFast12 q : ℝ) *
                      (Nat.choose (2 * n - q) j : ℝ) *
                      ∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
                        (alkanCoeff (2 * n - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                          ∑ c ∈ Finset.Icc 0 (α / 2),
                            ((-1 : ℝ) ^ (c + (α + 1) / 2) * (factFast12 (α - c - 1) : ℝ) /
                              ((pow2Fast13 (2 * c + 1) : ℝ) * (factFast12 c : ℝ) *
                                (factFast12 (2 * (α / 2) - 2 * c) : ℝ))) *
                              ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter
                                (fun d ↦ α - 2 * d ≠ 2 * n),
                                (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                                  ∑ i ∈ Finset.Icc 0 n,
                                    ((if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0 : ℚ) :
                                      ℝ) *
                                      jordanBasis k i)
                else 0 := by
      refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hq' := Finset.mem_Icc.mp hq
      have hj' := Finset.mem_Icc.mp hj
      have hm_mem : q + j - 1 ∈ Finset.Icc 0 (2 * n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single (q + j - 1)
        (fun b _ hb ↦ ite_eq_right (Ne.symm hb))
        (fun h ↦ absurd hm_mem h), ite_eq_left rfl]
      rw [← bernoulliFast12_eq q (Finset.mem_Icc.mpr ⟨hq'.1, by omega⟩)]
      have hk_rel :
          (1 / (k : ℝ) ^ (2 * n - q)) * (k : ℝ) ^ j =
            (1 / (k : ℝ) ^ (2 * n - 1)) * (k : ℝ) ^ (q + j - 1) := by
        have hne1 : (k : ℝ) ^ (2 * n - q) ≠ 0 := pow_ne_zero _ hk_ne
        have hne2 : (k : ℝ) ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ hk_ne
        field_simp
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      have hinner_eq :
          (∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
              (alkanCoeff (2 * n - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                ∑ c ∈ Finset.Icc 0 (α / 2),
                  ((-1 : ℝ) ^ (c + (α + 1) / 2) * ((α - c - 1).factorial : ℝ) /
                    ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                      ((2 * (α / 2) - 2 * c).factorial : ℝ))) *
                    ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ 2 * n),
                      (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                        sinPowSum k (2 * (α / 2) - 2 * d)) =
            ∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
              (alkanCoeff (2 * n - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                ∑ c ∈ Finset.Icc 0 (α / 2),
                  ((-1 : ℝ) ^ (c + (α + 1) / 2) * (factFast12 (α - c - 1) : ℝ) /
                    ((pow2Fast13 (2 * c + 1) : ℝ) * (factFast12 c : ℝ) *
                      (factFast12 (2 * (α / 2) - 2 * c) : ℝ))) *
                    ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ 2 * n),
                      (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                        ∑ i ∈ Finset.Icc 0 n,
                          ((if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0 : ℚ) : ℝ) *
                            jordanBasis k i := by
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        have hα' := Finset.mem_Icc.mp hα
        congr 1
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hc' := Finset.mem_Icc.mp hc
        have h1 := factFast12_eq (α - c - 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
        have h2 := pow2Fast13_eq (2 * c + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
        have h3 := factFast12_eq c (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
        have h4 := factFast12_eq (2 * (α / 2) - 2 * c)
          (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
        have h1r : (factFast12 (α - c - 1) : ℝ) = ((α - c - 1).factorial : ℝ) := by
          exact_mod_cast h1
        have h2r : (pow2Fast13 (2 * c + 1) : ℝ) = (2 : ℝ) ^ (2 * c + 1) := by exact_mod_cast h2
        have h3r : (factFast12 c : ℝ) = (c.factorial : ℝ) := by exact_mod_cast h3
        have h4r : (factFast12 (2 * (α / 2) - 2 * c) : ℝ) =
            ((2 * (α / 2) - 2 * c).factorial : ℝ) := by exact_mod_cast h4
        rw [h1r, h2r, h3r, h4r]
        congr 1
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [hsub_sin q hq j hj α hα c hc d hd]
      rw [hinner_eq]
      set innerSum := ∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
        (alkanCoeff (2 * n - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
          ∑ c ∈ Finset.Icc 0 (α / 2),
            ((-1 : ℝ) ^ (c + (α + 1) / 2) * (factFast12 (α - c - 1) : ℝ) /
              ((pow2Fast13 (2 * c + 1) : ℝ) * (factFast12 c : ℝ) *
                (factFast12 (2 * (α / 2) - 2 * c) : ℝ))) *
              ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ 2 * n),
                (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                  ∑ i ∈ Finset.Icc 0 n,
                    ((if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0 : ℚ) : ℝ) *
                      jordanBasis k i
      calc
        (Nat.choose (2 * n) q : ℝ) * ((bernoulliFast12 q : ℝ) / (k : ℝ) ^ (2 * n - q)) *
            ((Nat.choose (2 * n - q) j : ℝ) * (k : ℝ) ^ j * innerSum)
          = ((1 / (k : ℝ) ^ (2 * n - q)) * (k : ℝ) ^ j) *
              ((Nat.choose (2 * n) q : ℝ) * (bernoulliFast12 q : ℝ) *
                (Nat.choose (2 * n - q) j : ℝ) * innerSum) := by
              ring
        _ = ((1 / (k : ℝ) ^ (2 * n - 1)) * (k : ℝ) ^ (q + j - 1)) *
              ((Nat.choose (2 * n) q : ℝ) * (bernoulliFast12 q : ℝ) *
                (Nat.choose (2 * n - q) j : ℝ) * innerSum) := by
              rw [hk_rel]
    rw [hswap1]
    have hswap_jm :
        (∑ q ∈ Finset.Icc 0 (2 * n),
            ∑ j ∈ Finset.Icc 1 (2 * n - q),
              ∑ m ∈ Finset.Icc 0 (2 * n - 1),
                if q + j - 1 = m then
                  ((1 / (k : ℝ) ^ (2 * n - 1)) * (k : ℝ) ^ m) *
                    ((Nat.choose (2 * n) q : ℝ) * (bernoulliFast12 q : ℝ) *
                      (Nat.choose (2 * n - q) j : ℝ) *
                      ∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
                        (alkanCoeff (2 * n - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                          ∑ c ∈ Finset.Icc 0 (α / 2),
                            ((-1 : ℝ) ^ (c + (α + 1) / 2) * (factFast12 (α - c - 1) : ℝ) /
                              ((pow2Fast13 (2 * c + 1) : ℝ) * (factFast12 c : ℝ) *
                                (factFast12 (2 * (α / 2) - 2 * c) : ℝ))) *
                              ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter
                                (fun d ↦ α - 2 * d ≠ 2 * n),
                                (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                                  ∑ i ∈ Finset.Icc 0 n,
                                    ((if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0 : ℚ) :
                                      ℝ) *
                                      jordanBasis k i)
                else 0) =
          ∑ q ∈ Finset.Icc 0 (2 * n),
            ∑ m ∈ Finset.Icc 0 (2 * n - 1),
              ∑ j ∈ Finset.Icc 1 (2 * n - q),
                if q + j - 1 = m then
                  ((1 / (k : ℝ) ^ (2 * n - 1)) * (k : ℝ) ^ m) *
                    ((Nat.choose (2 * n) q : ℝ) * (bernoulliFast12 q : ℝ) *
                      (Nat.choose (2 * n - q) j : ℝ) *
                      ∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
                        (alkanCoeff (2 * n - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                          ∑ c ∈ Finset.Icc 0 (α / 2),
                            ((-1 : ℝ) ^ (c + (α + 1) / 2) * (factFast12 (α - c - 1) : ℝ) /
                              ((pow2Fast13 (2 * c + 1) : ℝ) * (factFast12 c : ℝ) *
                                (factFast12 (2 * (α / 2) - 2 * c) : ℝ))) *
                              ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter
                                (fun d ↦ α - 2 * d ≠ 2 * n),
                                (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                                  ∑ i ∈ Finset.Icc 0 n,
                                    ((if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0 : ℚ) :
                                      ℝ) *
                                      jordanBasis k i)
                else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap_jm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hpart_qj]
  have hb2n : (bernoulliFast12 (2 * n) : ℝ) = (bernoulli (2 * n) : ℝ) := by
    exact_mod_cast bernoulliFast12_eq (2 * n) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  have hp2n : (pow2Fast13 (2 * n) : ℝ) = (2 : ℝ) ^ (2 * n) := by
    exact_mod_cast pow2Fast13_eq (2 * n) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  have hf2n : (factFast12 (2 * n) : ℝ) = ((2 * n).factorial : ℝ) := by
    exact_mod_cast factFast12_eq (2 * n) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  rw [← hb2n, ← hp2n, ← hf2n]
  have hIcc_m : Finset.Icc 0 (2 * n - 1) = insert 0 (Finset.Icc 1 (2 * n - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc_m, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hcancel_k :
      ((-1 : ℝ) ^ n * (pow2Fast13 (2 * n) : ℝ) * (k : ℝ) ^ (2 * n - 1) / (factFast12 (2 * n) : ℝ)) *
        ((1 / (k : ℝ) ^ (2 * n - 1)) * (k : ℝ) ^ 0) =
      (-1 : ℝ) ^ n * (pow2Fast13 (2 * n) : ℝ) / (factFast12 (2 * n) : ℝ) := by
    have hk1_ne : (k : ℝ) ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ hk_ne
    field_simp
  have hpull_i (m : ℕ) :
      (∑ q ∈ Finset.Icc 0 (2 * n),
          ∑ j ∈ Finset.Icc 1 (2 * n - q),
            if q + j - 1 = m then
              (Nat.choose (2 * n) q : ℝ) * (bernoulliFast12 q : ℝ) *
                (Nat.choose (2 * n - q) j : ℝ) *
                ∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
                  (alkanCoeff (2 * n - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                    ∑ c ∈ Finset.Icc 0 (α / 2),
                      ((-1 : ℝ) ^ (c + (α + 1) / 2) * (factFast12 (α - c - 1) : ℝ) /
                        ((pow2Fast13 (2 * c + 1) : ℝ) * (factFast12 c : ℝ) *
                          (factFast12 (2 * (α / 2) - 2 * c) : ℝ))) *
                        ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ 2 * n),
                          (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                            ∑ i ∈ Finset.Icc 0 n,
                              ((if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0 : ℚ) : ℝ) *
                                jordanBasis k i
            else 0) =
        ∑ i ∈ Finset.Icc 0 n,
          (∑ q ∈ Finset.Icc 0 (2 * n),
            ∑ j ∈ Finset.Icc 1 (2 * n - q),
              if q + j - 1 = m then
                (Nat.choose (2 * n) q : ℝ) * (bernoulliFast12 q : ℝ) *
                  (Nat.choose (2 * n - q) j : ℝ) *
                  ∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
                    (alkanCoeff (2 * n - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                      ∑ c ∈ Finset.Icc 0 (α / 2),
                        ((-1 : ℝ) ^ (c + (α + 1) / 2) * (factFast12 (α - c - 1) : ℝ) /
                          ((pow2Fast13 (2 * c + 1) : ℝ) * (factFast12 c : ℝ) *
                            (factFast12 (2 * (α / 2) - 2 * c) : ℝ))) *
                          ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ 2 * n),
                            (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                              ((if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0 : ℚ) : ℝ)
              else 0) * jordanBasis k i := by
    have hite_sum (q j : ℕ) :
        (if q + j - 1 = m then
          (Nat.choose (2 * n) q : ℝ) * (bernoulliFast12 q : ℝ) *
            (Nat.choose (2 * n - q) j : ℝ) *
            ∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
              (alkanCoeff (2 * n - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                ∑ c ∈ Finset.Icc 0 (α / 2),
                  ((-1 : ℝ) ^ (c + (α + 1) / 2) * (factFast12 (α - c - 1) : ℝ) /
                    ((pow2Fast13 (2 * c + 1) : ℝ) * (factFast12 c : ℝ) *
                      (factFast12 (2 * (α / 2) - 2 * c) : ℝ))) *
                    ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ 2 * n),
                      (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                        ∑ i ∈ Finset.Icc 0 n,
                          ((if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0 : ℚ) : ℝ) *
                            jordanBasis k i
        else 0) =
        ∑ i ∈ Finset.Icc 0 n,
          (if q + j - 1 = m then
            (Nat.choose (2 * n) q : ℝ) * (bernoulliFast12 q : ℝ) *
              (Nat.choose (2 * n - q) j : ℝ) *
              ∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
                (alkanCoeff (2 * n - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                  ∑ c ∈ Finset.Icc 0 (α / 2),
                    ((-1 : ℝ) ^ (c + (α + 1) / 2) * (factFast12 (α - c - 1) : ℝ) /
                      ((pow2Fast13 (2 * c + 1) : ℝ) * (factFast12 c : ℝ) *
                        (factFast12 (2 * (α / 2) - 2 * c) : ℝ))) *
                      ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ 2 * n),
                        (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                          ((if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0 : ℚ) : ℝ)
          else 0) * jordanBasis k i := by
      split_ifs
      · simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]
      · simp
    simp_rw [hite_sum]
    have hswap_ji :
        (∑ q ∈ Finset.Icc 0 (2 * n),
            ∑ j ∈ Finset.Icc 1 (2 * n - q),
              ∑ i ∈ Finset.Icc 0 n,
                (if q + j - 1 = m then
                  (Nat.choose (2 * n) q : ℝ) * (bernoulliFast12 q : ℝ) *
                    (Nat.choose (2 * n - q) j : ℝ) *
                    ∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
                      (alkanCoeff (2 * n - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                        ∑ c ∈ Finset.Icc 0 (α / 2),
                          ((-1 : ℝ) ^ (c + (α + 1) / 2) * (factFast12 (α - c - 1) : ℝ) /
                            ((pow2Fast13 (2 * c + 1) : ℝ) * (factFast12 c : ℝ) *
                              (factFast12 (2 * (α / 2) - 2 * c) : ℝ))) *
                            ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter
                              (fun d ↦ α - 2 * d ≠ 2 * n),
                              (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                                ((if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0 : ℚ) : ℝ)
                else 0) * jordanBasis k i) =
          ∑ q ∈ Finset.Icc 0 (2 * n),
            ∑ i ∈ Finset.Icc 0 n,
              ∑ j ∈ Finset.Icc 1 (2 * n - q),
                (if q + j - 1 = m then
                  (Nat.choose (2 * n) q : ℝ) * (bernoulliFast12 q : ℝ) *
                    (Nat.choose (2 * n - q) j : ℝ) *
                    ∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
                      (alkanCoeff (2 * n - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                        ∑ c ∈ Finset.Icc 0 (α / 2),
                          ((-1 : ℝ) ^ (c + (α + 1) / 2) * (factFast12 (α - c - 1) : ℝ) /
                            ((pow2Fast13 (2 * c + 1) : ℝ) * (factFast12 c : ℝ) *
                              (factFast12 (2 * (α / 2) - 2 * c) : ℝ))) *
                            ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter
                              (fun d ↦ α - 2 * d ≠ 2 * n),
                              (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                                ((if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0 : ℚ) : ℝ)
                else 0) * jordanBasis k i :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap_ji, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← Finset.sum_mul]
  have hcast_sum (m i : ℕ) :
      (∑ q ∈ Finset.Icc 0 (2 * n),
          ∑ j ∈ Finset.Icc 1 (2 * n - q),
            if q + j - 1 = m then
              (Nat.choose (2 * n) q : ℝ) * (bernoulliFast12 q : ℝ) *
                (Nat.choose (2 * n - q) j : ℝ) *
                ∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
                  (alkanCoeff (2 * n - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                    ∑ c ∈ Finset.Icc 0 (α / 2),
                      ((-1 : ℝ) ^ (c + (α + 1) / 2) * (factFast12 (α - c - 1) : ℝ) /
                        ((pow2Fast13 (2 * c + 1) : ℝ) * (factFast12 c : ℝ) *
                          (factFast12 (2 * (α / 2) - 2 * c) : ℝ))) *
                        ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ 2 * n),
                          (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                            ((if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0 : ℚ) : ℝ)
            else 0) =
        ((listSumEx (listIccEx 0 (2 * n)) fun q ↦
            if q ≤ m ∧ m + 1 ≤ 2 * n then
              let j := m + 1 - q
              (Nat.choose (2 * n) q : ℚ) * bernoulliFast12 q * (Nat.choose (2 * n - q) j : ℚ) *
                listSumEx (listIccEx 1 (2 * n - q - j + 1)) fun α ↦
                  (alkanCoeffRec (2 * n - q - j) α : ℚ) * (evenWeightFast α : ℚ) *
                    listSumEx (listIccEx 0 (α / 2)) fun c ↦
                      (negOnePowQ (c + (α + 1) / 2) * factFast12 (α - c - 1) /
                        (pow2Fast13 (2 * c + 1) * factFast12 c *
                          factFast12 (2 * (α / 2) - 2 * c))) *
                        listSumEx
                          ((listIccEx 0 (α / 2 - c)).filter (fun d ↦ decide (α - 2 * d ≠ 2 * n)))
                          fun d ↦
                            negOnePowQ d * (Nat.choose (α / 2 - c) d : ℚ) *
                              (if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0)
            else 0 : ℚ) : ℝ) := by
    have hq_rat :
        (∑ q ∈ Finset.Icc 0 (2 * n),
            if q ≤ m ∧ m + 1 ≤ 2 * n then
              let j := m + 1 - q
              (Nat.choose (2 * n) q : ℚ) * bernoulliFast12 q * (Nat.choose (2 * n - q) j : ℚ) *
                ∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
                  (alkanCoeffRec (2 * n - q - j) α : ℚ) * (evenWeightFast α : ℚ) *
                    ∑ c ∈ Finset.Icc 0 (α / 2),
                      (negOnePowQ (c + (α + 1) / 2) * factFast12 (α - c - 1) /
                        (pow2Fast13 (2 * c + 1) * factFast12 c *
                          factFast12 (2 * (α / 2) - 2 * c))) *
                        ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ 2 * n),
                          negOnePowQ d * (Nat.choose (α / 2 - c) d : ℚ) *
                            (if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0)
            else 0) =
          listSumEx (listIccEx 0 (2 * n)) fun q ↦
            if q ≤ m ∧ m + 1 ≤ 2 * n then
              let j := m + 1 - q
              (Nat.choose (2 * n) q : ℚ) * bernoulliFast12 q * (Nat.choose (2 * n - q) j : ℚ) *
                listSumEx (listIccEx 1 (2 * n - q - j + 1)) fun α ↦
                  (alkanCoeffRec (2 * n - q - j) α : ℚ) * (evenWeightFast α : ℚ) *
                    listSumEx (listIccEx 0 (α / 2)) fun c ↦
                      (negOnePowQ (c + (α + 1) / 2) * factFast12 (α - c - 1) /
                        (pow2Fast13 (2 * c + 1) * factFast12 c *
                          factFast12 (2 * (α / 2) - 2 * c))) *
                        listSumEx
                          ((listIccEx 0 (α / 2 - c)).filter (fun d ↦ decide (α - 2 * d ≠ 2 * n)))
                          fun d ↦
                            negOnePowQ d * (Nat.choose (α / 2 - c) d : ℚ) *
                              (if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0)
            else 0 := by
      have hfilt : ∀ a b (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℚ),
          ∑ x ∈ (Finset.Icc a b).filter p, f x =
            listSumEx ((listIccEx a b).filter (fun x ↦ decide (p x))) f :=
        fun a b p _ f ↦ sum_Icc_filter_eq_listSumEx a b (fun x ↦ decide (p x)) f
      simp_rw [sum_Icc_eq_listSumEx, hfilt]
    rw [← hq_rat]
    push_cast
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq' := Finset.mem_Icc.mp hq
    have hlhs :
        (∑ j ∈ Finset.Icc 1 (2 * n - q),
            if q + j - 1 = m then
              (Nat.choose (2 * n) q : ℝ) * (bernoulliFast12 q : ℝ) *
                (Nat.choose (2 * n - q) j : ℝ) *
                ∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
                  (alkanCoeff (2 * n - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                    ∑ c ∈ Finset.Icc 0 (α / 2),
                      ((-1 : ℝ) ^ (c + (α + 1) / 2) * (factFast12 (α - c - 1) : ℝ) /
                        ((pow2Fast13 (2 * c + 1) : ℝ) * (factFast12 c : ℝ) *
                          (factFast12 (2 * (α / 2) - 2 * c) : ℝ))) *
                        ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ 2 * n),
                          (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                            ((if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0 : ℚ) : ℝ)
            else 0) =
          if q ≤ m ∧ m + 1 ≤ 2 * n then
            let j := m + 1 - q
            (Nat.choose (2 * n) q : ℝ) * (bernoulliFast12 q : ℝ) *
              (Nat.choose (2 * n - q) j : ℝ) *
              ∑ α ∈ Finset.Icc 1 (2 * n - q - j + 1),
                (alkanCoeff (2 * n - q - j) α : ℝ) * (evenParityWeight α : ℝ) *
                  ∑ c ∈ Finset.Icc 0 (α / 2),
                    ((-1 : ℝ) ^ (c + (α + 1) / 2) * (factFast12 (α - c - 1) : ℝ) /
                      ((pow2Fast13 (2 * c + 1) : ℝ) * (factFast12 c : ℝ) *
                        (factFast12 (2 * (α / 2) - 2 * c) : ℝ))) *
                      ∑ d ∈ (Finset.Icc 0 (α / 2 - c)).filter (fun d ↦ α - 2 * d ≠ 2 * n),
                        (-1 : ℝ) ^ d * (Nat.choose (α / 2 - c) d : ℝ) *
                          ((if α / 2 - d < n then sinCoeff (α / 2 - d) i else 0 : ℚ) : ℝ)
          else 0 := by
      by_cases hcond : q ≤ m ∧ m + 1 ≤ 2 * n
      · rw [ite_eq_left hcond, Finset.sum_eq_single (m + 1 - q)
          (fun b hb hb_ne ↦ by
            have hb' := Finset.mem_Icc.mp hb
            exact ite_eq_right (by omega))
          (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h), ite_eq_left (by omega)]
      · rw [ite_eq_right hcond]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hb' := Finset.mem_Icc.mp hb
        exact ite_eq_right (by omega)
    rw [hlhs]
    by_cases hcond : q ≤ m ∧ m + 1 ≤ 2 * n
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      dsimp only
      set j := m + 1 - q
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hα' := Finset.mem_Icc.mp hα
      have halk : alkanCoeff (2 * n - q - j) α = alkanCoeffRec (2 * n - q - j) α :=
        (alkanCoeffRec_eq (2 * n - q - j) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
          α (Finset.mem_Icc.mpr ⟨hα'.1, by omega⟩)).symm
      rw [halk, ← evenWeightFast_eq α]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hneg1 : ((negOnePowQ (c + (α + 1) / 2) : ℚ) : ℝ) = (-1 : ℝ) ^ (c + (α + 1) / 2) := by
        rw [negOnePowQ_eq]
        push_cast
        rfl
      rw [hneg1]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hneg2 : ((negOnePowQ d : ℚ) : ℝ) = (-1 : ℝ) ^ d := by
        rw [negOnePowQ_eq]
        push_cast
        rfl
      rw [hneg2]
    · rw [ite_eq_right hcond, ite_eq_right hcond, Rat.cast_zero]
  rw [hpull_i 0, mul_add]
  have hn_mem : n ∈ Finset.Icc 0 n := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hlead :
      ((-1 : ℝ) ^ (n + 1) * (pow2Fast13 (2 * n) : ℝ) * (bernoulliFast12 (2 * n) : ℝ) /
          (factFast12 (2 * n) : ℝ)) *
        (ArithmeticFunction.jordanTotient (2 * n) k : ℝ) =
      ∑ i ∈ Finset.Icc 0 n,
        (if i = n then
          (-1 : ℝ) ^ (n + 1) * (pow2Fast13 (2 * n) : ℝ) * (bernoulliFast12 (2 * n) : ℝ) /
            (factFast12 (2 * n) : ℝ)
        else 0) * jordanBasis k i := by
    rw [Finset.sum_eq_single n
      (fun b _ hb ↦ by rw [ite_eq_right hb, zero_mul])
      (fun h ↦ absurd hn_mem h), ite_eq_left rfl, jordanBasis,
      ite_eq_right (by omega : n ≠ 0)]
  rw [hlead, ← add_assoc, ← mul_assoc, hcancel_k, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hneg_n1 : ((negOnePowQ (n + 1) : ℚ) : ℝ) = (-1 : ℝ) ^ (n + 1) := by
    rw [negOnePowQ_eq]
    push_cast
    rfl
  have hneg_n : ((negOnePowQ n : ℚ) : ℝ) = (-1 : ℝ) ^ n := by
    rw [negOnePowQ_eq]
    push_cast
    rfl
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcast_sum 0 i, ← mul_assoc, ← add_mul]
    simp only [pow_zero, mul_one]
    congr 1
    simp only [sinCoeffFull, true_and, Rat.cast_add, Rat.cast_div,
      Rat.cast_mul, hneg_n]
    rw [apply_ite (Rat.cast : ℚ → ℝ)]
    simp only [Rat.cast_zero, Rat.cast_div, Rat.cast_mul, hneg_n1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_ne : m ≠ 0 := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    rw [hpull_i m, ← mul_assoc]
    refine Eq.trans (Finset.mul_sum (Finset.Icc 0 n) _ _) ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcast_sum m j]
    have hk1_ne : (k : ℝ) ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ hk_ne
    have hm_false : ¬ (m = 0 ∧ j = n) := fun h ↦ hm_ne h.1
    simp only [sinCoeffFull, hm_false, ↓reduceIte, zero_add,
      Rat.cast_mul, Rat.cast_div, hneg_n]
    field_simp

private def sinCoeffFullNumRow (n m : ℕ) : List ℤ :=
  (List.range (n + 1)).map (sinCoeffFullNum n m)

private def sinCoeffTargetZ : ℕ → ℕ → ℤ
  | 1, 1 => (155925 : ℤ) * 479001600 * 30030 * 8192 * 720 * 479001600
  | 2, 1 => (103950 : ℤ) * 479001600 * 30030 * 8192 * 720 * 479001600
  | 2, 2 => (10395 : ℤ) * 479001600 * 30030 * 8192 * 720 * 479001600
  | 3, 1 => (83160 : ℤ) * 479001600 * 30030 * 8192 * 720 * 479001600
  | 3, 2 => (10395 : ℤ) * 479001600 * 30030 * 8192 * 720 * 479001600
  | 3, 3 => (990 : ℤ) * 479001600 * 30030 * 8192 * 720 * 479001600
  | 4, 1 => (71280 : ℤ) * 479001600 * 30030 * 8192 * 720 * 479001600
  | 4, 2 => (9702 : ℤ) * 479001600 * 30030 * 8192 * 720 * 479001600
  | 4, 3 => (1320 : ℤ) * 479001600 * 30030 * 8192 * 720 * 479001600
  | 4, 4 => (99 : ℤ) * 479001600 * 30030 * 8192 * 720 * 479001600
  | 5, 1 => (63360 : ℤ) * 479001600 * 30030 * 8192 * 720 * 479001600
  | 5, 2 => (9020 : ℤ) * 479001600 * 30030 * 8192 * 720 * 479001600
  | 5, 3 => (1430 : ℤ) * 479001600 * 30030 * 8192 * 720 * 479001600
  | 5, 4 => (165 : ℤ) * 479001600 * 30030 * 8192 * 720 * 479001600
  | 5, 5 => (10 : ℤ) * 479001600 * 30030 * 8192 * 720 * 479001600
  | 6, 1 => (57600 : ℤ) * 479001600 * 30030 * 8192 * 720 * 479001600
  | 6, 2 => (253164912 : ℤ) * 479001600 * 8192 * 720 * 479001600
  | 6, 3 => (43729400 : ℤ) * 479001600 * 8192 * 720 * 479001600
  | 6, 4 => (6144138 : ℤ) * 479001600 * 8192 * 720 * 479001600
  | 6, 5 => (20 : ℤ) * 479001600 * 30030 * 8192 * 720 * 479001600
  | 6, 6 => (30404 : ℤ) * 479001600 * 8192 * 720 * 479001600
  | _, _ => 0

private def sinCoeffTargetRow (n m : ℕ) : List ℤ :=
  if m = 0 then (List.range (n + 1)).map (sinCoeffTargetZ n)
  else List.replicate (n + 1) 0

private lemma sinCoeffFullNumRow_eq_target :
    ∀ n ∈ Finset.Icc 1 6, ∀ m ∈ Finset.Icc 0 (2 * n - 1),
      sinCoeffFullNumRow n m = sinCoeffTargetRow n m := by
  decide

private lemma sinCoeff_div_commonDen :
    ∀ n ∈ Finset.Icc 1 6, ∀ i ∈ Finset.Icc 0 6,
      (sinCoeffTargetZ n i : ℚ) / sinCoeffCommonDen = sinCoeff n i := by
  intro n hn i hi
  obtain ⟨_, hn6⟩ := Finset.mem_Icc.mp hn
  obtain ⟨_, hi6⟩ := Finset.mem_Icc.mp hi
  interval_cases n <;> interval_cases i <;>
    norm_num [sinCoeffTargetZ, sinCoeffCommonDen, sinCoeff]

private lemma sinCoeffFull_matches_up_to_six :
    ∀ n ∈ Finset.Icc 1 6, ∀ i ∈ Finset.Icc 0 n,
      sinCoeffFull n 0 i = sinCoeff n i ∧
        ∀ m ∈ Finset.Icc 1 (2 * n - 1), sinCoeffFull n m i = 0 := by
  intro n hn i hi
  have hn' := Finset.mem_Icc.mp hn
  have hi' := Finset.mem_Icc.mp hi
  have hi_lt : i < n + 1 := Nat.lt_succ_of_le hi'.2
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [sinCoeffFull_eq_div hn'.1 hn'.2 (by omega) hi'.2]
    have hrow0 := sinCoeffFullNumRow_eq_target n hn 0 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hget0 := congrArg (fun l ↦ l[i]?) hrow0
    simp only [sinCoeffFullNumRow, sinCoeffTargetRow, ↓reduceIte, List.getElem?_map,
      List.getElem?_range, hi_lt, Option.map_some, Option.some.injEq] at hget0
    rw [hget0]
    exact sinCoeff_div_commonDen n hn i (Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩)
  · have hm' := Finset.mem_Icc.mp hm
    rw [sinCoeffFull_eq_div hn'.1 hn'.2 hm'.2 hi'.2]
    have hrowm := sinCoeffFullNumRow_eq_target n hn m (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm'.2⟩)
    have hm0 : m ≠ 0 := by omega
    have hrep : sinCoeffFullNumRow n m = List.replicate (n + 1) 0 := by
      simpa [sinCoeffTargetRow, hm0] using hrowm
    have hget := congrArg (fun l ↦ l[i]?) hrep
    simp only [sinCoeffFullNumRow, List.getElem?_map, List.getElem?_range, List.getElem?_replicate,
      hi_lt, ↓reduceIte, Option.map_some, Option.some.injEq] at hget
    rw [hget, Int.cast_zero, zero_div]

/-- Expansion of $\mathrm{SIN}(2n)$ in the Jordan totient basis $\{J_{2i}(k)\}_{0 \le i \le n}$
with rational coefficients `sinCoeff n i` for $0 \le n \le 6$ and $k \ge 3$. -/
theorem sinPowSum_two_mul_eq_sum {k n : ℕ} (hk : 3 ≤ k) (hn : n ≤ 6) :
    sinPowSum k (2 * n) = ∑ i ∈ Finset.Icc 0 n, (sinCoeff n i : ℝ) * jordanBasis k i := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [sinPowSum_zero (by omega : 1 ≤ k), sinCoeff]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hn_mem : n ∈ Finset.Icc 1 6 := Finset.mem_Icc.mpr ⟨hn1, hn⟩
      rw [sinPowSum_step_expand hk hn1 hn (fun m hm ↦ ih m hm (by omega))]
      have hIcc_m : Finset.Icc 0 (2 * n - 1) = insert 0 (Finset.Icc 1 (2 * n - 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc_m, Finset.sum_insert (by simp)]
      have hrest :
          (∑ m ∈ Finset.Icc 1 (2 * n - 1),
              ∑ i ∈ Finset.Icc 0 n,
                (sinCoeffFull n m i : ℝ) * (k : ℝ) ^ m * jordanBasis k i) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun i hi ↦ ?_
        rw [(sinCoeffFull_matches_up_to_six n hn_mem i hi).2 m hm]
        simp
      rw [hrest, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(sinCoeffFull_matches_up_to_six n hn_mem i hi).1]
      simp

end ComputableSineCoefficients

/-! ### Explicit values of $\mathrm{SIN}(2n)$ for $n = 1, \dots, 6$ (Section 3.3, items 1–6) -/

section SineExamples

/-- **Section 3.3, item 1** (`arXiv:2307.01889`, line 594): for $k \ge 3$,
$$\mathrm{SIN}(2) = \frac{1}{3} J_2(k).$$ -/
theorem sinPowSum_two {k : ℕ} (hk : 3 ≤ k) :
    sinPowSum k 2 = (1 / 3 : ℝ) * (ArithmeticFunction.jordanTotient 2 k : ℝ) := by
  have h := sinPowSum_two_mul_eq_sum (k := k) (n := 1) hk (by omega)
  have hcoeff0 : sinCoeff 1 0 = 0 := rfl
  have hcoeff1 : sinCoeff 1 1 = 1 / 3 := rfl
  have hIcc : Finset.Icc 0 1 = {0, 1} := by decide
  rw [h, hIcc, Finset.sum_pair (by decide), hcoeff0, hcoeff1]
  simp [jordanBasis]

/-- **Section 3.3, item 2** (`arXiv:2307.01889`, line 595): for $k \ge 3$,
$$\mathrm{SIN}(4) = \frac{1}{45} J_4(k) + \frac{2}{9} J_2(k).$$ -/
theorem sinPowSum_four {k : ℕ} (hk : 3 ≤ k) :
    sinPowSum k 4 =
      (1 / 45 : ℝ) * (ArithmeticFunction.jordanTotient 4 k : ℝ) +
        (2 / 9 : ℝ) * (ArithmeticFunction.jordanTotient 2 k : ℝ) := by
  have h := sinPowSum_two_mul_eq_sum (k := k) (n := 2) hk (by omega)
  have hc0 : sinCoeff 2 0 = 0 := rfl
  have hc1 : sinCoeff 2 1 = 2 / 9 := rfl
  have hc2 : sinCoeff 2 2 = 1 / 45 := rfl
  have hIcc : Finset.Icc 0 2 = insert 0 (insert 1 {2}) := by decide
  rw [h, hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, hc0, hc1, hc2]
  simp only [jordanBasis, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Rat.cast_zero, zero_mul,
    zero_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
  ring

/-- **Section 3.3, item 3** (`arXiv:2307.01889`, line 596): for $k \ge 3$,
$$\mathrm{SIN}(6) = \frac{2}{945} J_6(k) + \frac{1}{45} J_4(k) + \frac{8}{45} J_2(k).$$ -/
theorem sinPowSum_six {k : ℕ} (hk : 3 ≤ k) :
    sinPowSum k 6 =
      (2 / 945 : ℝ) * (ArithmeticFunction.jordanTotient 6 k : ℝ) +
        (1 / 45 : ℝ) * (ArithmeticFunction.jordanTotient 4 k : ℝ) +
        (8 / 45 : ℝ) * (ArithmeticFunction.jordanTotient 2 k : ℝ) := by
  have h := sinPowSum_two_mul_eq_sum (k := k) (n := 3) hk (by omega)
  have hc0 : sinCoeff 3 0 = 0 := rfl
  have hc1 : sinCoeff 3 1 = 8 / 45 := rfl
  have hc2 : sinCoeff 3 2 = 1 / 45 := rfl
  have hc3 : sinCoeff 3 3 = 2 / 945 := rfl
  have hIcc : Finset.Icc 0 3 = insert 0 (insert 1 (insert 2 {3})) := by decide
  rw [h, hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, hc0, hc1, hc2, hc3]
  simp only [jordanBasis, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Rat.cast_zero, zero_mul,
    zero_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
  ring

/-- **Section 3.3, item 4** (`arXiv:2307.01889`, line 597): for $k \ge 3$,
$$\mathrm{SIN}(8) = \frac{1}{4725} J_8(k) + \frac{8}{2835} J_6(k) + \frac{14}{675} J_4(k) +
\frac{16}{105} J_2(k).$$ -/
theorem sinPowSum_eight {k : ℕ} (hk : 3 ≤ k) :
    sinPowSum k 8 =
      (1 / 4725 : ℝ) * (ArithmeticFunction.jordanTotient 8 k : ℝ) +
        (8 / 2835 : ℝ) * (ArithmeticFunction.jordanTotient 6 k : ℝ) +
        (14 / 675 : ℝ) * (ArithmeticFunction.jordanTotient 4 k : ℝ) +
        (16 / 105 : ℝ) * (ArithmeticFunction.jordanTotient 2 k : ℝ) := by
  have h := sinPowSum_two_mul_eq_sum (k := k) (n := 4) hk (by omega)
  have hc0 : sinCoeff 4 0 = 0 := rfl
  have hc1 : sinCoeff 4 1 = 16 / 105 := rfl
  have hc2 : sinCoeff 4 2 = 14 / 675 := rfl
  have hc3 : sinCoeff 4 3 = 8 / 2835 := rfl
  have hc4 : sinCoeff 4 4 = 1 / 4725 := rfl
  have hIcc : Finset.Icc 0 4 = insert 0 (insert 1 (insert 2 (insert 3 {4}))) := by decide
  rw [h, hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hc0, hc1, hc2, hc3, hc4]
  simp only [jordanBasis, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Rat.cast_zero, zero_mul,
    zero_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
  ring

/-- **Section 3.3, item 5** (`arXiv:2307.01889`, line 598): for $k \ge 3$,
$$\mathrm{SIN}(10) = \frac{2}{93555} J_{10}(k) + \frac{1}{2835} J_8(k) + \frac{26}{8505} J_6(k) +
\frac{164}{8505} J_4(k) + \frac{128}{945} J_2(k).$$ -/
theorem sinPowSum_ten {k : ℕ} (hk : 3 ≤ k) :
    sinPowSum k 10 =
      (2 / 93555 : ℝ) * (ArithmeticFunction.jordanTotient 10 k : ℝ) +
        (1 / 2835 : ℝ) * (ArithmeticFunction.jordanTotient 8 k : ℝ) +
        (26 / 8505 : ℝ) * (ArithmeticFunction.jordanTotient 6 k : ℝ) +
        (164 / 8505 : ℝ) * (ArithmeticFunction.jordanTotient 4 k : ℝ) +
        (128 / 945 : ℝ) * (ArithmeticFunction.jordanTotient 2 k : ℝ) := by
  have h := sinPowSum_two_mul_eq_sum (k := k) (n := 5) hk (by omega)
  have hc0 : sinCoeff 5 0 = 0 := rfl
  have hc1 : sinCoeff 5 1 = 128 / 945 := rfl
  have hc2 : sinCoeff 5 2 = 164 / 8505 := rfl
  have hc3 : sinCoeff 5 3 = 26 / 8505 := rfl
  have hc4 : sinCoeff 5 4 = 1 / 2835 := rfl
  have hc5 : sinCoeff 5 5 = 2 / 93555 := rfl
  have hIcc : Finset.Icc 0 5 = insert 0 (insert 1 (insert 2 (insert 3 (insert 4 {5})))) := by
    decide
  rw [h, hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, hc0, hc1, hc2, hc3, hc4, hc5]
  simp only [jordanBasis, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Rat.cast_zero, zero_mul,
    zero_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
  ring

/-- **Section 3.3, item 6** (`arXiv:2307.01889`, line 600): for $k \ge 3$,
$$\mathrm{SIN}(12) = \frac{1382}{638512875} J_{12}(k) + \frac{4}{93555} J_{10}(k) +
\frac{31}{70875} J_8(k) + \frac{556}{178605} J_6(k) + \frac{3832}{212625} J_4(k) +
\frac{256}{2079} J_2(k).$$ -/
theorem sinPowSum_twelve {k : ℕ} (hk : 3 ≤ k) :
    sinPowSum k 12 =
      (1382 / 638512875 : ℝ) * (ArithmeticFunction.jordanTotient 12 k : ℝ) +
        (4 / 93555 : ℝ) * (ArithmeticFunction.jordanTotient 10 k : ℝ) +
        (31 / 70875 : ℝ) * (ArithmeticFunction.jordanTotient 8 k : ℝ) +
        (556 / 178605 : ℝ) * (ArithmeticFunction.jordanTotient 6 k : ℝ) +
        (3832 / 212625 : ℝ) * (ArithmeticFunction.jordanTotient 4 k : ℝ) +
        (256 / 2079 : ℝ) * (ArithmeticFunction.jordanTotient 2 k : ℝ) := by
  have h := sinPowSum_two_mul_eq_sum (k := k) (n := 6) hk (by omega)
  have hc0 : sinCoeff 6 0 = 0 := rfl
  have hc1 : sinCoeff 6 1 = 256 / 2079 := rfl
  have hc2 : sinCoeff 6 2 = 3832 / 212625 := rfl
  have hc3 : sinCoeff 6 3 = 556 / 178605 := rfl
  have hc4 : sinCoeff 6 4 = 31 / 70875 := rfl
  have hc5 : sinCoeff 6 5 = 4 / 93555 := rfl
  have hc6 : sinCoeff 6 6 = 1382 / 638512875 := rfl
  have hIcc : Finset.Icc 0 6 =
      insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 {6}))))) := by decide
  rw [h, hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, hc0, hc1, hc2, hc3, hc4, hc5, hc6]
  simp only [jordanBasis, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Rat.cast_zero, zero_mul,
    zero_add, Rat.cast_div, Rat.cast_ofNat]
  ring

end SineExamples

end Papers.arxiv_2307_01889
