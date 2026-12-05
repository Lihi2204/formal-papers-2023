module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyang Xiao, Xiwang Cao, "New
   Constructions of Mutually Orthogonal Complementary Sets and Z-Complementary Code Sets Based
   on Extended Boolean Functions", arXiv:2308.04676 (v1), https://arxiv.org/abs/2308.04676v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04676.SequenceCorrelation

/-!
# Base-$q$ Digit Calculus, Shifts, and Extended Boolean Functions (`arXiv:2308.04676v1`)

This module formalizes base-$q$ digit expansions on `Fin (q ^ m)`, single-digit modular shift
bijections $i \mapsto i^{(t)}$, interval and block-preservation invariants under single-digit
shifts, and Extended Boolean Functions (EBFs) `ExtendedBooleanFun q m := (Fin m → ZMod q) → ZMod q`
along with their truncated sequences `ebfSeq q m L f : Fin L → ZMod q` and balancedness criteria
from Sections 2.3 and 3 of `arXiv:2308.04676v1`.

## Main declarations

* `Papers.arxiv_2308_04676.qDigit`, `Papers.arxiv_2308_04676.qDigits`,
  `Papers.arxiv_2308_04676.qEval`, `Papers.arxiv_2308_04676.qDigitsEquiv`: base-$q$ digit
  extraction, positional evaluation, and the canonical equivalence
  `Fin (q ^ m) ≃ (Fin m → ZMod q)` for `1 < q`.
* `Papers.arxiv_2308_04676.qShiftDigit`, `Papers.arxiv_2308_04676.qShiftDigit_eq_add_int`,
  `Papers.arxiv_2308_04676.qShiftDigit_lt_of_dvd`,
  `Papers.arxiv_2308_04676.qShiftDigit_mem_Ico`,
  `Papers.arxiv_2308_04676.qDigit_eq_zero_of_lt_add_pow`: single-digit modular shift $i^{(t)}$,
  exact integer displacement formula, preservation of `[0, L)` when `q ^ u ∣ L` and
  `[B, B + q ^ u)` when `q ^ u ∣ B`, and vanishing of non-support digits.
* `Papers.arxiv_2308_04676.ExtendedBooleanFun`, `Papers.arxiv_2308_04676.ebfSeq`,
  `Papers.arxiv_2308_04676.ebfFullSeq`, `Papers.arxiv_2308_04676.sum_phaseChar_ebfSeq_eq_zero`:
  Extended Boolean functions, sequence generation, and full-period balancedness.

## Source correspondence

* `cc.tex` (`arXiv:2308.04676v1`, Sections 2.3 and 3):
  - Section 2.3 (lines 156–160): `qDigit`, `qDigits`, `qEval`, `qDigitsEquiv`,
    `ExtendedBooleanFun`, `ebfSeq`, `ebfFullSeq`.
  - Section 3 (lines 178–216): `qShiftDigit`, block/interval invariants, and
    `sum_phaseChar_ebfSeq_eq_zero`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2308_04676

/-! ### Base-$q$ Digit Extraction and Positional Evaluation -/

section BaseQDigits

/-- The $s$-th base-$q$ digit `(i / q ^ s) % q` of `i : ℕ`, viewed in `ZMod q`. -/
def qDigit (q i s : ℕ) : ZMod q :=
  ((i / q ^ s : ℕ) : ZMod q)

/-- The $m$-tuple of base-$q$ digits `(i₀, …, i_{m-1})` of `i : ℕ`. -/
def qDigits (q m i : ℕ) : Fin m → ZMod q :=
  fun s ↦ qDigit q i s.val

/-- Positional base-$q$ evaluation `∑ s : Fin m, (x s).val * q ^ s.val`. -/
def qEval (q m : ℕ) (x : Fin m → ZMod q) : ℕ :=
  ∑ s : Fin m, (x s).val * q ^ s.val

/-- Definitional unfolding equation for `qDigit`. -/
theorem qDigit_def (q i s : ℕ) : qDigit q i s = ((i / q ^ s : ℕ) : ZMod q) := by
  unfold qDigit
  rfl

/-- Definitional unfolding equation for `qDigits`. -/
theorem qDigits_def (q m i : ℕ) : qDigits q m i = fun s : Fin m ↦ qDigit q i s.val := by
  unfold qDigits
  rfl

/-- Pointwise evaluation equation for `qDigits`. -/
@[simp]
theorem qDigits_apply (q m i : ℕ) (s : Fin m) : qDigits q m i s = qDigit q i s.val := by
  rw [qDigits_def]

/-- Definitional unfolding equation for `qEval`. -/
theorem qEval_def (q m : ℕ) (x : Fin m → ZMod q) :
    qEval q m x = ∑ s : Fin m, (x s).val * q ^ s.val := by
  unfold qEval
  rfl

/-- Value of `qDigit q i s` in `ℕ` is `(i / q ^ s) % q`. -/
theorem val_qDigit (q i s : ℕ) : (qDigit q i s).val = (i / q ^ s) % q := by
  rw [qDigit_def, ZMod.val_natCast]

/-- Positional base-$q$ evaluation of any `x : Fin m → ZMod q` is strictly less than `q ^ m`. -/
theorem qEval_lt {q m : ℕ} (hq : 0 < q) (x : Fin m → ZMod q) : qEval q m x < q ^ m := by
  have : NeZero q := ⟨by omega⟩
  induction m with
  | zero =>
    simp [qEval_def]
  | succ m ih =>
    rw [qEval_def, Fin.sum_univ_castSucc, pow_succ]
    have hlt : qEval q m (fun s : Fin m ↦ x s.castSucc) < q ^ m := ih _
    have hlast : (x (Fin.last m)).val ≤ q - 1 := Nat.le_pred_of_lt (ZMod.val_lt _)
    have hmul : (x (Fin.last m)).val * q ^ m ≤ (q - 1) * q ^ m :=
      Nat.mul_le_mul_right _ hlast
    have hsub : (q - 1) * q ^ m + q ^ m = q ^ m * q := by
      calc
        (q - 1) * q ^ m + q ^ m = ((q - 1) + 1) * q ^ m := by rw [add_mul, one_mul]
        _ = q * q ^ m := by rw [Nat.sub_add_cancel hq]
        _ = q ^ m * q := mul_comm q (q ^ m)
    change qEval q m (fun s : Fin m ↦ x s.castSucc) + (x (Fin.last m)).val * q ^ m < q ^ m * q
    omega

/-- Extracting the $s$-th base-$q$ digit of `qEval q m x` recovers `x s` when `1 < q`. -/
theorem qDigit_qEval {q m : ℕ} (hq : 1 < q) (x : Fin m → ZMod q) (s : Fin m) :
    qDigit q (qEval q m x) s.val = x s := by
  have : NeZero q := ⟨by omega⟩
  induction m with
  | zero =>
    exact s.elim0
  | succ m ih =>
    rw [qEval_def, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun k ↦ ?_) s
    · rw [Fin.val_last, qDigit_def]
      have hpos : 0 < q ^ m := pow_pos (by omega) m
      have hlt' : (∑ i : Fin m, (x i.castSucc).val * q ^ i.castSucc.val) < q ^ m := by
        simp only [Fin.val_castSucc]
        exact qEval_lt (by omega) (fun j : Fin m ↦ x j.castSucc)
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt', zero_add, ZMod.natCast_zmod_val]
    · rw [Fin.val_castSucc, qDigit_def]
      have hk : k.val < m := k.isLt
      have hsplit : m = (m - 1 - k.val) + 1 + k.val := by omega
      have hterm : (x (Fin.last m)).val * q ^ (Fin.last m).val =
          ((x (Fin.last m)).val * q ^ (m - 1 - k.val) * q) * q ^ k.val := by
        rw [Fin.val_last]
        calc
          (x (Fin.last m)).val * q ^ m
            = (x (Fin.last m)).val * (q ^ (m - 1 - k.val) * q * q ^ k.val) := by
              rw [← pow_succ, ← pow_add, ← hsplit]
          _ = ((x (Fin.last m)).val * q ^ (m - 1 - k.val) * q) * q ^ k.val := by ring
      have hpos : 0 < q ^ k.val := pow_pos (by omega) k.val
      rw [hterm, Nat.add_mul_div_right _ _ hpos, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        ZMod.natCast_self, mul_zero, add_zero]
      exact ih (fun j : Fin m ↦ x j.castSucc) k

/-- Reconstructing an integer `i < q ^ m` from its $m$-tuple of base-$q$ digits returns `i`. -/
theorem qEval_qDigits {q m i : ℕ} (hi : i < q ^ m) :
    qEval q m (qDigits q m i) = i := by
  induction m generalizing i with
  | zero =>
    rw [pow_zero] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [qEval_def]
  | succ m ih =>
    rw [qEval_def, Fin.sum_univ_succ, Fin.val_zero]
    have h0 : (qDigits q (m + 1) i 0).val * q ^ 0 = i % q := by
      change (qDigit q i (0 : Fin (m + 1)).val).val * q ^ 0 = i % q
      rw [Fin.val_zero, pow_zero, mul_one, val_qDigit, pow_zero, Nat.div_one]
    have htail : (∑ s : Fin m, (qDigits q (m + 1) i s.succ).val * q ^ s.succ.val) =
        (i / q) * q := by
      have hcongr : (∑ s : Fin m, (qDigits q (m + 1) i s.succ).val * q ^ s.succ.val) =
          (∑ s : Fin m, (qDigits q m (i / q) s).val * q ^ s.val) * q := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [qDigits_def, Fin.val_succ, val_qDigit, pow_succ]
        have hdiv : i / (q ^ s.val * q) = (i / q) / q ^ s.val := by
          rw [mul_comm, ← Nat.div_div_eq_div_mul]
        rw [hdiv]
        ring
      rw [hcongr]
      have hdiv_lt : i / q < q ^ m := by
        rw [pow_succ'] at hi
        exact Nat.div_lt_of_lt_mul hi
      rw [← qEval_def, ih hdiv_lt]
    rw [h0, htail, add_comm, mul_comm, Nat.div_add_mod]

/-- Canonical bijection between `Fin (q ^ m)` and `Fin m → ZMod q` for `1 < q`. -/
def qDigitsEquiv {q m : ℕ} (hq : 1 < q) : Fin (q ^ m) ≃ (Fin m → ZMod q) where
  toFun i := qDigits q m i.val
  invFun x := ⟨qEval q m x, qEval_lt (by omega) x⟩
  left_inv i := Fin.ext (qEval_qDigits i.isLt)
  right_inv x := funext fun s ↦ qDigit_qEval hq x s

/-- Adding a multiple of `q ^ k` does not change base-$q$ digits at positions `s < k`. -/
theorem qDigit_add_mul_pow {q i a k s : ℕ} (hsk : s < k) :
    qDigit q (i + a * q ^ k) s = qDigit q i s := by
  rw [qDigit_def, qDigit_def]
  have hsplit : k = (k - 1 - s) + 1 + s := by omega
  have hterm : a * q ^ k = (a * q ^ (k - 1 - s) * q) * q ^ s := by
    calc
      a * q ^ k = a * (q ^ (k - 1 - s) * q * q ^ s) := by
        rw [← pow_succ, ← pow_add, ← hsplit]
      _ = (a * q ^ (k - 1 - s) * q) * q ^ s := by ring
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hkpos : 0 < k := by omega
    rw [zero_pow (by omega), mul_zero, add_zero]
  · have hpos : 0 < q ^ s := pow_pos hq s
    rw [hterm, Nat.add_mul_div_right _ _ hpos, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      ZMod.natCast_self, mul_zero, add_zero]

/-- Adding a multiple of `q ^ k` on the left does not change base-$q$ digits at
positions `s < k`. -/
theorem qDigit_mul_pow_add {q a b k s : ℕ} (hsk : s < k) :
    qDigit q (a * q ^ k + b) s = qDigit q b s := by
  rw [add_comm]
  exact qDigit_add_mul_pow hsk

/-- Base-$q$ digits of `i < q ^ s` vanish at positions `≥ s`. -/
theorem qDigit_eq_zero_of_lt {q i s : ℕ} (hi : i < q ^ s) : qDigit q i s = 0 := by
  rw [qDigit_def, Nat.div_eq_of_lt hi, Nat.cast_zero]

end BaseQDigits

/-! ### Single-Digit Modular Shift $i^{(t)}$ and Interval Invariants -/

section SingleDigitShift

/-- Single-digit modular shift $i^{(t)}$ replacing the $s$-th base-$q$ digit `i_s` of `i` by
`i_s + t` in `ZMod q` and re-evaluating in `ℕ`. -/
def qShiftDigit (q m i : ℕ) (s : Fin m) (t : ZMod q) : ℕ :=
  qEval q m (Function.update (qDigits q m i) s (qDigit q i s.val + t))

/-- Definitional unfolding equation for `qShiftDigit`. -/
theorem qShiftDigit_def (q m i : ℕ) (s : Fin m) (t : ZMod q) :
    qShiftDigit q m i s t =
      qEval q m (Function.update (qDigits q m i) s (qDigit q i s.val + t)) := by
  unfold qShiftDigit
  rfl

/-- `qShiftDigit q m i s t` is strictly less than `q ^ m` whenever `1 < q`. -/
theorem qShiftDigit_lt {q m i : ℕ} (hq : 1 < q) (s : Fin m) (t : ZMod q) :
    qShiftDigit q m i s t < q ^ m :=
  qEval_lt (by omega) _

/-- At the shifted position `s`,
`qShiftDigit q m i s t` has base-$q$ digit `qDigit q i s.val + t`. -/
@[simp]
theorem qDigit_qShiftDigit_self {q m i : ℕ} (hq : 1 < q) (s : Fin m) (t : ZMod q) :
    qDigit q (qShiftDigit q m i s t) s.val = qDigit q i s.val + t := by
  rw [qShiftDigit_def, qDigit_qEval hq, Function.update_self]

/-- At any position `s' ≠ s`, `qShiftDigit q m i s t` preserves the base-$q$ digit of `i`. -/
theorem qDigit_qShiftDigit_ne {q m i : ℕ} (hq : 1 < q) {s s' : Fin m} (hne : s' ≠ s)
    (t : ZMod q) :
    qDigit q (qShiftDigit q m i s t) s'.val = qDigit q i s'.val := by
  rw [qShiftDigit_def, qDigit_qEval hq, Function.update_of_ne hne, qDigits_def]

/-- Shifting by `0 : ZMod q` leaves `i < q ^ m` unchanged. -/
@[simp]
theorem qShiftDigit_zero {q m i : ℕ} (hi : i < q ^ m) (s : Fin m) :
    qShiftDigit q m i s 0 = i := by
  rw [qShiftDigit_def, add_zero]
  have hupd : Function.update (qDigits q m i) s (qDigit q i s.val) = qDigits q m i := by
    ext k
    by_cases hk : k = s
    · subst hk; simp [qDigits_def]
    · simp [hk]
  rw [hupd, qEval_qDigits hi]

/-- Iterating single-digit shifts at the same coordinate `s` adds the shifts in `ZMod q`. -/
theorem qShiftDigit_add {q m i : ℕ} (hq : 1 < q) (s : Fin m) (t₁ t₂ : ZMod q) :
    qShiftDigit q m (qShiftDigit q m i s t₁) s t₂ = qShiftDigit q m i s (t₁ + t₂) := by
  have hlt : qShiftDigit q m (qShiftDigit q m i s t₁) s t₂ < q ^ m := qShiftDigit_lt hq s t₂
  have hlt' : qShiftDigit q m i s (t₁ + t₂) < q ^ m := qShiftDigit_lt hq s (t₁ + t₂)
  rw [← qEval_qDigits hlt, ← qEval_qDigits hlt']
  congr 1
  ext k
  rw [qDigits_def, qDigits_def]
  dsimp only
  by_cases hk : k = s
  · subst hk
    rw [qDigit_qShiftDigit_self hq, qDigit_qShiftDigit_self hq, qDigit_qShiftDigit_self hq,
      add_assoc]
  · rw [qDigit_qShiftDigit_ne hq hk, qDigit_qShiftDigit_ne hq hk, qDigit_qShiftDigit_ne hq hk]

/-- Exact integer displacement `(i^{(t)} : ℤ) - (i : ℤ) = ((i_s + t).val - i_s.val) * q ^ s`
for `i < q ^ m`. -/
theorem qShiftDigit_eq_add_int {q m i : ℕ} (hi : i < q ^ m) (s : Fin m)
    (t : ZMod q) :
    (qShiftDigit q m i s t : ℤ) - (i : ℤ) =
      (((qDigit q i s.val + t).val : ℤ) - ((qDigit q i s.val).val : ℤ)) * (q ^ s.val : ℤ) := by
  have hi_eq : i = qEval q m (qDigits q m i) := (qEval_qDigits hi).symm
  rw [qShiftDigit_def]
  conv_lhs => rhs; rw [hi_eq]
  rw [qEval_def, qEval_def]
  push_cast
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin m,
      (((Function.update (qDigits q m i) s (qDigit q i s.val + t) k).val : ℤ) * (q ^ k.val : ℤ) -
        ((qDigits q m i k).val : ℤ) * (q ^ k.val : ℤ)) =
      if k = s then
        (((qDigit q i s.val + t).val : ℤ) - ((qDigit q i s.val).val : ℤ)) * (q ^ s.val : ℤ)
      else 0 := by
    intro k
    by_cases hk : k = s
    · subst hk
      rw [ite_eq_left rfl, Function.update_self, qDigits_def]
      ring
    · rw [ite_eq_right hk, Function.update_of_ne hk, sub_self]
  simp_rw [hterm]
  simp

/-- Euclidean block decomposition of `qShiftDigit q m i s t` modulo `q ^ u` when `s.val < u`. -/
theorem qShiftDigit_eq_div_mul_add {q m i u : ℕ} (hq : 1 < q) (hi : i < q ^ m) (s : Fin m)
    (hsu : s.val < u) (t : ZMod q) :
    qShiftDigit q m i s t =
      (i / q ^ u) * q ^ u + qShiftDigit q u (i % q ^ u) ⟨s.val, hsu⟩ t := by
  have hpos : 0 < q ^ u := pow_pos (by omega) u
  have hmod : i % q ^ u < q ^ u := Nat.mod_lt i hpos
  have himod : i = (i / q ^ u) * q ^ u + i % q ^ u := by
    rw [mul_comm]
    exact (Nat.div_add_mod i (q ^ u)).symm
  have hdig : qDigit q i s.val = qDigit q (i % q ^ u) s.val := by
    conv_lhs => rw [himod]
    exact qDigit_mul_pow_add hsu
  have h1 := qShiftDigit_eq_add_int hi s t
  have h2 := qShiftDigit_eq_add_int hmod ⟨s.val, hsu⟩ t
  change (qShiftDigit q u (i % q ^ u) ⟨s.val, hsu⟩ t : ℤ) - ((i % q ^ u : ℕ) : ℤ) =
    (((qDigit q (i % q ^ u) s.val + t).val : ℤ) -
      ((qDigit q (i % q ^ u) s.val).val : ℤ)) * (q ^ s.val : ℤ) at h2
  rw [← hdig] at h2
  have himodZ : (i : ℤ) = ((i / q ^ u : ℕ) : ℤ) * (q ^ u : ℤ) + ((i % q ^ u : ℕ) : ℤ) := by
    have hmul : ((i / q ^ u : ℕ) : ℤ) * (q ^ u : ℤ) = (((i / q ^ u) * q ^ u : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [hmul, ← Nat.cast_add, ← himod]
  have hz : (qShiftDigit q m i s t : ℤ) =
      ((i / q ^ u : ℕ) : ℤ) * (q ^ u : ℤ) + (qShiftDigit q u (i % q ^ u) ⟨s.val, hsu⟩ t : ℤ) := by
    omega
  exact_mod_cast hz

/-- If `1 < q`, `i < L`, `i < q ^ m`, `s.val < u`, and `q ^ u ∣ L`, then
`qShiftDigit q m i s t < L`. -/
theorem qShiftDigit_lt_of_dvd {q m L i u : ℕ} (hq : 1 < q) (hiL : i < L) (him : i < q ^ m)
    (s : Fin m) (hsu : s.val < u) (hdvd : q ^ u ∣ L) (t : ZMod q) :
    qShiftDigit q m i s t < L := by
  rw [qShiftDigit_eq_div_mul_add hq him s hsu t]
  rcases hdvd with ⟨K, rfl⟩
  have hpos : 0 < q ^ u := pow_pos (by omega) u
  have hdiv : i / q ^ u < K := Nat.div_lt_of_lt_mul hiL
  have hrem : qShiftDigit q u (i % q ^ u) ⟨s.val, hsu⟩ t < q ^ u :=
    qShiftDigit_lt hq ⟨s.val, hsu⟩ t
  have hmul : (i / q ^ u + 1) * q ^ u ≤ q ^ u * K := by
    rw [mul_comm (q ^ u) K]
    exact Nat.mul_le_mul_right _ hdiv
  calc
    (i / q ^ u) * q ^ u + qShiftDigit q u (i % q ^ u) ⟨s.val, hsu⟩ t
      < (i / q ^ u) * q ^ u + q ^ u := Nat.add_lt_add_left hrem _
    _ = (i / q ^ u + 1) * q ^ u := by rw [Nat.succ_mul]
    _ ≤ q ^ u * K := hmul

/-- Shifted-block interval invariance: if `B ≤ i < B + q ^ u`, `q ^ u ∣ B`, `B + q ^ u ≤ q ^ m`,
and `s.val < u`, then `B ≤ qShiftDigit q m i s t < B + q ^ u`. -/
theorem qShiftDigit_mem_Ico {q m B u i : ℕ} (hq : 1 < q) (hBi : B ≤ i) (hiB : i < B + q ^ u)
    (hBm : B + q ^ u ≤ q ^ m) (hdvd : q ^ u ∣ B) (s : Fin m) (hsu : s.val < u) (t : ZMod q) :
    B ≤ qShiftDigit q m i s t ∧ qShiftDigit q m i s t < B + q ^ u := by
  have him : i < q ^ m := by omega
  rw [qShiftDigit_eq_div_mul_add hq him s hsu t]
  rcases hdvd with ⟨K, rfl⟩
  have hpos : 0 < q ^ u := pow_pos (by omega) u
  have hdiv : (q ^ u * K + (i - q ^ u * K)) / q ^ u = K := by
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), add_zero]
  have hi_eq : i = q ^ u * K + (i - q ^ u * K) := (Nat.add_sub_cancel' hBi).symm
  have hdiv_i : i / q ^ u = K := by
    conv_lhs => rw [hi_eq]
    exact hdiv
  rw [hdiv_i, mul_comm K (q ^ u)]
  have hrem : qShiftDigit q u (i % q ^ u) ⟨s.val, hsu⟩ t < q ^ u :=
    qShiftDigit_lt hq ⟨s.val, hsu⟩ t
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hrem _⟩

private lemma exists_lt_pow {q : ℕ} (hq : 1 < q) (x : ℕ) : ∃ n : ℕ, x < q ^ n := by
  induction x with
  | zero =>
    refine ⟨1, ?_⟩
    rw [pow_one]
    omega
  | succ x ih =>
    rcases ih with ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    rw [pow_succ]
    have h1 : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
    nlinarith

/-- Two natural numbers with identical base-$q$ digits at all positions (`1 < q`) are equal. -/
theorem eq_of_qDigit_eq {q X Y : ℕ} (hq : 1 < q)
    (hdig : ∀ k : ℕ, qDigit q X k = qDigit q Y k) : X = Y := by
  obtain ⟨M, hXM⟩ := exists_lt_pow hq X
  obtain ⟨N, hYN⟩ := exists_lt_pow hq Y
  let K := max M N
  have hXK : X < q ^ K := lt_of_lt_of_le hXM (Nat.pow_le_pow_right (by omega) (le_max_left M N))
  have hYK : Y < q ^ K := lt_of_lt_of_le hYN (Nat.pow_le_pow_right (by omega) (le_max_right M N))
  rw [← qEval_qDigits hXK, ← qEval_qDigits hYK]
  congr 1
  ext s
  exact hdig s.val

/-- If `1 < q`, `q ^ u ∣ B`, `i < B + q ^ u`, and every position `k ≥ u` where `qDigit q B k ≠ 0`
satisfies `qDigit q i k = qDigit q B k`, then `qDigit q i s = 0` for every `s ≥ u` with
`qDigit q B s = 0`. -/
theorem qDigit_eq_zero_of_lt_add_pow {q B u i s : ℕ} (hq : 1 < q) (hdvd : q ^ u ∣ B)
    (hi : i < B + q ^ u) (hmatch : ∀ k : ℕ, u ≤ k → qDigit q B k ≠ 0 → qDigit q i k = qDigit q B k)
    (hus : u ≤ s) (hBs : qDigit q B s = 0) :
    qDigit q i s = 0 := by
  by_contra hne
  obtain ⟨M, hiM⟩ := exists_lt_pow hq i
  obtain ⟨N, hBN⟩ := exists_lt_pow hq B
  let K := max M (max N (s + 1))
  have hiK : i < q ^ K :=
    lt_of_lt_of_le hiM (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hBK : B < q ^ K :=
    lt_of_lt_of_le hBN
      (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
  let bad := (Finset.range K).filter (fun k ↦ u ≤ k ∧ qDigit q B k = 0 ∧ qDigit q i k ≠ 0)
  have hs_mem : s ∈ bad := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_lt_of_le (Nat.lt_succ_self s)
      (le_trans (le_max_right _ _) (le_max_right _ _)), hus, hBs, hne⟩
  have hbad_ne : bad.Nonempty := ⟨s, hs_mem⟩
  let s₀ := bad.max' hbad_ne
  have hs₀_mem := Finset.max'_mem bad hbad_ne
  rw [Finset.mem_filter, Finset.mem_range] at hs₀_mem
  rcases hs₀_mem with ⟨hs₀K, hus₀, hBs₀, his₀⟩
  have habove : ∀ k : ℕ, s₀ < k → qDigit q i k = qDigit q B k := by
    intro k hk
    by_cases hkK : k < K
    · by_cases hBk : qDigit q B k = 0
      · by_contra hne_k
        rw [hBk] at hne_k
        have hk_mem : k ∈ bad := by
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨hkK, by omega, hBk, hne_k⟩
        have hle := Finset.le_max' bad k hk_mem
        omega
      · exact hmatch k (by omega) hBk
    · have hk_ge : K ≤ k := by omega
      have hpowK : q ^ K ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk_ge
      rw [qDigit_eq_zero_of_lt (lt_of_lt_of_le hiK hpowK),
        qDigit_eq_zero_of_lt (lt_of_lt_of_le hBK hpowK)]
  have hdiv_eq : i / q ^ (s₀ + 1) = B / q ^ (s₀ + 1) := by
    apply eq_of_qDigit_eq hq
    intro k
    have hq1 : qDigit q (i / q ^ (s₀ + 1)) k = qDigit q i (s₀ + 1 + k) := by
      rw [qDigit_def, qDigit_def, Nat.div_div_eq_div_mul, ← pow_add q (s₀ + 1) k]
    have hq2 : qDigit q (B / q ^ (s₀ + 1)) k = qDigit q B (s₀ + 1 + k) := by
      rw [qDigit_def, qDigit_def, Nat.div_div_eq_div_mul, ← pow_add q (s₀ + 1) k]
    rw [hq1, hq2]
    exact habove (s₀ + 1 + k) (by omega)
  have hB_mod0 : (B / q ^ s₀) % q = 0 := by
    rwa [qDigit_def, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at hBs₀
  have hi_mod_pos : 0 < (i / q ^ s₀) % q := by
    apply Nat.pos_of_ne_zero
    intro h0
    apply his₀
    rw [qDigit_def, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    exact h0
  have hB_div_eq : B / q ^ s₀ = (B / q ^ (s₀ + 1)) * q := by
    have hm := Nat.div_add_mod (B / q ^ s₀) q
    rw [hB_mod0, add_zero, Nat.div_div_eq_div_mul, ← pow_succ, mul_comm q] at hm
    exact hm.symm
  have hi_div_eq : i / q ^ s₀ = (i / q ^ (s₀ + 1)) * q + (i / q ^ s₀) % q := by
    have hm := Nat.div_add_mod (i / q ^ s₀) q
    rw [Nat.div_div_eq_div_mul, ← pow_succ, mul_comm q] at hm
    exact hm.symm
  have hdiv_ge : B / q ^ s₀ + 1 ≤ i / q ^ s₀ := by
    rw [hB_div_eq, hi_div_eq, hdiv_eq]
    omega
  have hpow_pos : 0 < q ^ s₀ := pow_pos (by omega) s₀
  have hpow_u_pos : 0 < q ^ u := pow_pos (by omega) u
  have hdvd_s₀ : q ^ u ∣ q ^ s₀ := Nat.pow_dvd_pow q hus₀
  have hdvd_mod : q ^ u ∣ B % q ^ s₀ := (Nat.dvd_mod_iff hdvd_s₀).mpr hdvd
  have hmod_lt : B % q ^ s₀ < q ^ s₀ := Nat.mod_lt B hpow_pos
  have hmod_add : B % q ^ s₀ + q ^ u ≤ q ^ s₀ := by
    rcases hdvd_mod with ⟨r, hr⟩
    rcases hdvd_s₀ with ⟨t, ht⟩
    rw [hr, ht] at hmod_lt ⊢
    have hrt : r < t := Nat.lt_of_mul_lt_mul_left hmod_lt
    rw [← mul_add_one]
    exact Nat.mul_le_mul_left (q ^ u) hrt
  have hB_decomp : B = (B / q ^ s₀) * q ^ s₀ + B % q ^ s₀ := by
    rw [mul_comm, Nat.div_add_mod]
  have hi_ge_mul : (B / q ^ s₀ + 1) * q ^ s₀ ≤ i := by
    calc
      (B / q ^ s₀ + 1) * q ^ s₀ ≤ (i / q ^ s₀) * q ^ s₀ := Nat.mul_le_mul_right _ hdiv_ge
      _ ≤ i := Nat.div_mul_le_self i (q ^ s₀)
  have hBu_le : B + q ^ u ≤ (B / q ^ s₀ + 1) * q ^ s₀ := by
    rw [Nat.succ_mul]
    omega
  omega

/-- If `i, j < q ^ m` agree at coordinate `s`, then `j^{(t)} - i^{(t)} = j - i` in `ℤ`. -/
theorem qShiftDigit_sub_eq_of_qDigit_eq {q m i j : ℕ} (hi : i < q ^ m)
    (hj : j < q ^ m) (s : Fin m) (heq : qDigit q i s.val = qDigit q j s.val) (t : ZMod q) :
    (qShiftDigit q m j s t : ℤ) - (qShiftDigit q m i s t : ℤ) = (j : ℤ) - (i : ℤ) := by
  have h1 := qShiftDigit_eq_add_int hi s t
  have h2 := qShiftDigit_eq_add_int hj s t
  rw [heq] at h1
  omega

end SingleDigitShift

/-! ### Extended Boolean Functions and Truncated Sequences -/

section ExtendedBooleanFunctions

/-- An Extended Boolean Function (EBF) in $m$ variables over $\mathbb{Z}/q\mathbb{Z}$. -/
abbrev ExtendedBooleanFun (q m : ℕ) : Type :=
  (Fin m → ZMod q) → ZMod q

/-- Truncated sequence `ebfSeq q m L f : Fin L → ZMod q` of length $L$ generated by an EBF `f`,
whose `i`-th entry is `f (qDigits q m i)`. -/
def ebfSeq (q m L : ℕ) (f : ExtendedBooleanFun q m) : Fin L → ZMod q :=
  fun i ↦ f (qDigits q m i.val)

/-- Full length-$q^m$ sequence `ebfFullSeq q m f : Fin (q ^ m) → ZMod q` generated by an EBF `f`. -/
def ebfFullSeq (q m : ℕ) (f : ExtendedBooleanFun q m) : Fin (q ^ m) → ZMod q :=
  ebfSeq q m (q ^ m) f

/-- Definitional unfolding equation for `ebfSeq`. -/
theorem ebfSeq_def (q m L : ℕ) (f : ExtendedBooleanFun q m) :
    ebfSeq q m L f = fun i : Fin L ↦ f (qDigits q m i.val) := by
  unfold ebfSeq
  rfl

/-- Pointwise evaluation equation for `ebfSeq`. -/
@[simp]
theorem ebfSeq_apply (q m L : ℕ) (f : ExtendedBooleanFun q m) (i : Fin L) :
    ebfSeq q m L f i = f (qDigits q m i.val) := by
  unfold ebfSeq
  rfl

/-- Definitional unfolding equation for `ebfFullSeq`. -/
theorem ebfFullSeq_def (q m : ℕ) (f : ExtendedBooleanFun q m) :
    ebfFullSeq q m f = ebfSeq q m (q ^ m) f := by
  unfold ebfFullSeq
  rfl

/-- Balancedness of a linear-plus-independent EBF on any prefix of length `L` divisible by
`q ^ (s + 1)` when `L ≤ q ^ m`. -/
theorem sum_phaseChar_ebfSeq_eq_zero {q m L : ℕ} [NeZero q] (hq : 1 < q) (hLm : L ≤ q ^ m)
    (s : Fin m) (hdvd : q ^ (s.val + 1) ∣ L) (c : ZMod q) (hc : c ≠ 0)
    (g : ExtendedBooleanFun q m)
    (hg : ∀ x y : Fin m → ZMod q, (∀ s' : Fin m, s' ≠ s → x s' = y s') → g x = g y) :
    ∑ i : Fin L, phaseChar q (ebfSeq q m L (fun x ↦ c * x s + g x) i) = 0 := by
  have h10 : (1 : ZMod q) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt hq, ZMod.val_zero] at hv
    exact one_ne_zero hv
  have : Nontrivial (ZMod q) := ⟨⟨1, 0, h10⟩⟩
  have hstep : ∀ t : ZMod q,
      phaseChar q (c * t) *
        (∑ i : Fin L, phaseChar q (ebfSeq q m L (fun x ↦ c * x s + g x) i)) =
        ∑ i : Fin L, phaseChar q (ebfSeq q m L (fun x ↦ c * x s + g x) i) := by
    intro t
    rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun i _ ↦ ⟨qShiftDigit q m i.val s t,
        qShiftDigit_lt_of_dvd hq i.isLt (lt_of_lt_of_le i.isLt hLm) s
          (Nat.lt_succ_self s.val) hdvd t⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      have hval : qShiftDigit q m i₁.val s t = qShiftDigit q m i₂.val s t := Fin.mk.inj h
      have hback : qShiftDigit q m (qShiftDigit q m i₁.val s t) s (-t) =
          qShiftDigit q m (qShiftDigit q m i₂.val s t) s (-t) := by rw [hval]
      rw [qShiftDigit_add hq, qShiftDigit_add hq, add_neg_cancel,
        qShiftDigit_zero (lt_of_lt_of_le i₁.isLt hLm),
        qShiftDigit_zero (lt_of_lt_of_le i₂.isLt hLm)] at hback
      exact Fin.ext hback
    · intro j _
      have hj_lt : qShiftDigit q m j.val s (-t) < L :=
        qShiftDigit_lt_of_dvd hq j.isLt (lt_of_lt_of_le j.isLt hLm) s
          (Nat.lt_succ_self s.val) hdvd (-t)
      refine ⟨⟨qShiftDigit q m j.val s (-t), hj_lt⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      dsimp
      rw [qShiftDigit_add hq, neg_add_cancel, qShiftDigit_zero (lt_of_lt_of_le j.isLt hLm)]
    · intro i _
      simp only [ebfSeq_apply]
      have hdig_self : qDigits q m (qShiftDigit q m i.val s t) s =
          qDigits q m i.val s + t := by
        rw [qDigits_def, qDigits_def]
        exact qDigit_qShiftDigit_self hq s t
      have hg_eq : g (qDigits q m (qShiftDigit q m i.val s t)) = g (qDigits q m i.val) := by
        apply hg
        intro s' hs'
        rw [qDigits_def, qDigits_def]
        exact qDigit_qShiftDigit_ne hq hs' t
      rw [hdig_self, hg_eq, ← phaseChar_add]
      congr 1
      ring
  set S : ℂ := ∑ i : Fin L, phaseChar q (ebfSeq q m L (fun x ↦ c * x s + g x) i)
  have hsum : (∑ t : ZMod q, phaseChar q (c * t)) * S = (q : ℂ) * S := by
    rw [Finset.sum_mul]
    have hconst : (∑ x : ZMod q, S) = (q : ℂ) * S := by
      simp [Finset.card_univ, ZMod.card]
    rw [← hconst]
    refine Finset.sum_congr rfl fun t _ ↦ hstep t
  have hchar0 : ∑ t : ZMod q, phaseChar q (c * t) = 0 :=
    sum_phaseChar_mul_eq_zero hc
  rw [hchar0, zero_mul] at hsum
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  exact (mul_eq_zero.mp hsum.symm).resolve_left hq0

end ExtendedBooleanFunctions

end Papers.arxiv_2308_04676
