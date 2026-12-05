module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Belousov, S. Derkachov, S. Kharchev, S.
   Khoroshkin, "Hypergeometric identities related to Ruijsenaars systems", arXiv:2303.07350,
   https://arxiv.org/abs/2303.07350, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.033.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/-
Copyright (c) 2026 The Formal Papers contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

/-!
# Symmetric and Elliptic $q$-Pochhammer Symbols

This module develops the symmetric $q$-Pochhammer symbol $[z; q]_m$ over an arbitrary field `K`
(parameterized by square-root variables `sz sq : K` representing $z^{1/2}$ and $q^{1/2}$ to avoid
branch-cut ambiguities) together with its integer-index extension $[z; q]_n$ for $n \in \mathbb{Z}$,
its comparison with `TauCeti.qPochhammer`, and the elliptic $q$-Pochhammer symbol $(z; p, q)_k$
built from `TauCeti.qTheta`.

## Main declarations

* `Papers.arxiv_2303_07350.symQPochhammerNat`: natural-number symmetric $q$-Pochhammer symbol
  `∏ r ∈ Finset.range m, (sq ^ r * sz - (sq ^ r * sz)⁻¹)`.
* `Papers.arxiv_2303_07350.symQPochhammer`: integer-indexed extension of the symmetric
  $q$-Pochhammer symbol using negative exponents `sq ^ (-(r + 1 : ℤ))` for negative indices.
* `Papers.arxiv_2303_07350.symQPochhammerPaperNeg`,
  `Papers.arxiv_2303_07350.symQPochhammerPaperNeg_not_shift_mul`: negative-index formula with
  positive exponents `sq ^ (r + 1)` and explicit counterexample on `ℚ` showing failure of the
  shift identity at negative index `n - p = -1`, contrasted with
  `Papers.arxiv_2303_07350.symQPochhammer`.
* `Papers.arxiv_2303_07350.symQPochhammerNat_eq_qPochhammer`,
  `Papers.arxiv_2303_07350.symQPochhammerNat_div_eq_qPochhammer_div`: conversion between
  `symQPochhammerNat` (and its ratios) and `TauCeti.qPochhammer`.
* `Papers.arxiv_2303_07350.symQPochhammerNat_inv`,
  `Papers.arxiv_2303_07350.symQPochhammerNat_inv_shift`,
  `Papers.arxiv_2303_07350.symQPochhammerNat_eq_zero_iff`: inversion symmetry and vanishing
  criterion for `symQPochhammerNat`.
* `Papers.arxiv_2303_07350.symQPochhammerNat_shift_mul`,
  `Papers.arxiv_2303_07350.symQPochhammer_shift_mul`,
  `Papers.arxiv_2303_07350.symQPochhammerNat_reflect_mul`,
  `Papers.arxiv_2303_07350.symQPochhammer_reflect_mul`: shift and reflection identities for both
  natural-number and integer indices.
* `Papers.arxiv_2303_07350.ellipticQPochhammer`: elliptic $q$-Pochhammer product
  `∏ r ∈ Finset.range k, TauCeti.qTheta p (q ^ r * z)` on `ℂ`.
* `Papers.arxiv_2303_07350.qTheta_inv`,
  `Papers.arxiv_2303_07350.ellipticQPochhammer_mul_p`,
  `Papers.arxiv_2303_07350.ellipticQPochhammer_inv`,
  `Papers.arxiv_2303_07350.ellipticQPochhammer_eq_zero_iff`,
  `Papers.arxiv_2303_07350.ellipticQPochhammer_ne_zero`,
  `Papers.arxiv_2303_07350.differentiableOn_ellipticQPochhammer`,
  `Papers.arxiv_2303_07350.analyticAt_ellipticQPochhammer`,
  `Papers.arxiv_2303_07350.ellipticQPochhammer_shift_mul`,
  `Papers.arxiv_2303_07350.ellipticQPochhammer_ratio_reflect`: quasi-periodicity, inversion,
  zero criterion, holomorphy, analyticity, shift identity, and ratio reflection identity for the
  elliptic $q$-Pochhammer symbol.

## Source correspondence

* `\label{Id1}` (`arXiv:2303.07350`): `Papers.arxiv_2303_07350.symQPochhammerNat`,
  `Papers.arxiv_2303_07350.symQPochhammerNat_def`,
  `Papers.arxiv_2303_07350.symQPochhammerNat_eq_qPochhammer`,
  `Papers.arxiv_2303_07350.symQPochhammerNat_div_eq_qPochhammer_div`.
* `\label{p8a}` (`arXiv:2303.07350`): `Papers.arxiv_2303_07350.symQPochhammerNat_shift_mul`,
  `Papers.arxiv_2303_07350.symQPochhammer_shift_mul`.
* `\label{p8}` (`arXiv:2303.07350`): `Papers.arxiv_2303_07350.symQPochhammerNat_reflect_mul`,
  `Papers.arxiv_2303_07350.symQPochhammer_reflect_mul`.
* `\label{p9}` (`arXiv:2303.07350`): `Papers.arxiv_2303_07350.symQPochhammer`,
  `Papers.arxiv_2303_07350.symQPochhammerPaperNeg`,
  `Papers.arxiv_2303_07350.symQPochhammerPaperNeg_not_shift_mul`.
* `\label{A4}`, `\label{A5}` (`arXiv:2303.07350`):
  `Papers.arxiv_2303_07350.ellipticQPochhammer`,
  `Papers.arxiv_2303_07350.ellipticQPochhammer_def`,
  `Papers.arxiv_2303_07350.ellipticQPochhammer_mul_p`,
  `Papers.arxiv_2303_07350.ellipticQPochhammer_inv`,
  `Papers.arxiv_2303_07350.ellipticQPochhammer_shift_mul`,
  `Papers.arxiv_2303_07350.ellipticQPochhammer_ratio_reflect`.

## Formalization Notes

In `main.tex`, the negative-index definition of
$[z; q]_{-n}$ writes positive exponents $q^{r/2} z^{1/2} - q^{-r/2} z^{-1/2}$ ($1 \le r \le n$).
With those positive exponents, the shift identity `\label{p8a}` fails whenever negative indices
occur (disproved on `ℚ` by `symQPochhammerPaperNeg_not_shift_mul`). Using negative exponents
$q^{-r/2} z^{1/2} - q^{r/2} z^{-1/2}$ (`symQPochhammer`) restores both `\label{p8a}` and
`\label{p8}` for all integers $m, n, p \in \mathbb{Z}$.
-/

@[expose] public section

namespace Papers.arxiv_2303_07350

/-! ### Symmetric q-Pochhammer symbol over a field -/

section Field

variable {K : Type*} [Field K]

/-- The natural-number symmetric $q$-Pochhammer symbol
$[z; q]_m = \prod_{r=0}^{m-1} (q^{r/2} z^{1/2} - q^{-r/2} z^{-1/2})$ over a field `K`,
parameterized by `sz = z^{1/2}` and `sq = q^{1/2}`. -/
def symQPochhammerNat (sz sq : K) (m : ℕ) : K :=
  ∏ r ∈ Finset.range m, (sq ^ r * sz - (sq ^ r * sz)⁻¹)

/-- Explicit finite-product expansion of `symQPochhammerNat`. -/
theorem symQPochhammerNat_def (sz sq : K) (m : ℕ) :
    symQPochhammerNat sz sq m = ∏ r ∈ Finset.range m, (sq ^ r * sz - (sq ^ r * sz)⁻¹) :=
  rfl

/-- At index `0`, `symQPochhammerNat sz sq 0 = 1`. -/
@[simp, grind =]
theorem symQPochhammerNat_zero (sz sq : K) : symQPochhammerNat sz sq 0 = 1 := by
  simp [symQPochhammerNat_def]

/-- At index `1`, `symQPochhammerNat sz sq 1 = sz - sz⁻¹`. -/
@[simp, grind =]
theorem symQPochhammerNat_one (sz sq : K) : symQPochhammerNat sz sq 1 = sz - sz⁻¹ := by
  simp [symQPochhammerNat_def]

/-- Rightward recurrence for `symQPochhammerNat`. -/
theorem symQPochhammerNat_succ (sz sq : K) (m : ℕ) :
    symQPochhammerNat sz sq (m + 1) =
      symQPochhammerNat sz sq m * (sq ^ m * sz - (sq ^ m * sz)⁻¹) := by
  rw [symQPochhammerNat_def, symQPochhammerNat_def, Finset.prod_range_succ]

/-- Leftward shift recurrence for `symQPochhammerNat`. -/
theorem symQPochhammerNat_succ_left (sz sq : K) (m : ℕ) :
    symQPochhammerNat sz sq (m + 1) = (sz - sz⁻¹) * symQPochhammerNat (sq * sz) sq m := by
  rw [symQPochhammerNat_def, symQPochhammerNat_def, Finset.prod_range_succ', pow_zero, one_mul,
    mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [pow_succ, mul_assoc]

/-- Addition law `[z; q]_{m + n} = [z; q]_m [q^m z; q]_n` for `symQPochhammerNat`. -/
theorem symQPochhammerNat_add (sz sq : K) (m n : ℕ) :
    symQPochhammerNat sz sq (m + n) =
      symQPochhammerNat sz sq m * symQPochhammerNat (sq ^ m * sz) sq n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, symQPochhammerNat_succ, ih, symQPochhammerNat_succ, mul_assoc]
    congr 2
    have hpow : sq ^ (m + n) * sz = sq ^ n * (sq ^ m * sz) := by ring
    rw [hpow]

/-- Integer-indexed symmetric $q$-Pochhammer symbol $[z; q]_k$ over `K`, extending
`symQPochhammerNat` to negative indices via
$[z; q]_{-n} = \prod_{r=1}^n (q^{-r/2} z^{1/2} - q^{r/2} z^{-1/2})^{-1}$. -/
def symQPochhammer (sz sq : K) : ℤ → K
  | Int.ofNat m => symQPochhammerNat sz sq m
  | Int.negSucc m =>
    (∏ r ∈ Finset.range (m + 1), (sq ^ (-(r + 1 : ℤ)) * sz - (sq ^ (-(r + 1 : ℤ)) * sz)⁻¹))⁻¹

/-- Literal negative-index formula with positive exponents `sq ^ (r + 1)` from the source text. -/
def symQPochhammerPaperNeg (sz sq : K) (n : ℕ) : K :=
  (∏ r ∈ Finset.range n, (sq ^ (r + 1) * sz - (sq ^ (r + 1) * sz)⁻¹))⁻¹

/-- Evaluation of `symQPochhammer` on natural-number casts. -/
@[simp, grind =]
theorem symQPochhammer_natCast (sz sq : K) (m : ℕ) :
    symQPochhammer sz sq (m : ℤ) = symQPochhammerNat sz sq m :=
  rfl

/-- At index `0 : ℤ`, `symQPochhammer sz sq 0 = 1`. -/
@[simp, grind =]
theorem symQPochhammer_zero (sz sq : K) : symQPochhammer sz sq 0 = 1 := by
  rw [← Int.natCast_zero, symQPochhammer_natCast, symQPochhammerNat_zero]

/-- At index `1 : ℤ`, `symQPochhammer sz sq 1 = sz - sz⁻¹`. -/
@[simp, grind =]
theorem symQPochhammer_one (sz sq : K) : symQPochhammer sz sq 1 = sz - sz⁻¹ := by
  rw [← Int.natCast_one, symQPochhammer_natCast, symQPochhammerNat_one]

/-- Evaluation of `symQPochhammer` on negative integer casts `-(n : ℤ)`. -/
theorem symQPochhammer_neg_natCast (sz sq : K) (n : ℕ) :
    symQPochhammer sz sq (-(n : ℤ)) =
      (∏ r ∈ Finset.range n,
        (sq ^ (-(r + 1 : ℤ)) * sz - (sq ^ (-(r + 1 : ℤ)) * sz)⁻¹))⁻¹ := by
  cases n with
  | zero => simp
  | succ n => rfl

/-- Comparison between `symQPochhammerNat` and `TauCeti.qPochhammer` for nonzero `sz` and `sq`. -/
theorem symQPochhammerNat_eq_qPochhammer {sz sq : K} (hsz : sz ≠ 0) (hsq : sq ≠ 0) (m : ℕ) :
    symQPochhammerNat sz sq m =
      (-1 : K) ^ m * sz⁻¹ ^ m * sq⁻¹ ^ (m * (m - 1) / 2) *
        TauCeti.qPochhammer (sz ^ 2) (sq ^ 2) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have htri : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
      rcases Nat.even_mul_pred_self m with ⟨k, hk⟩
      rw [hk, ← two_mul, Nat.mul_div_right k two_pos]
      have hsucc : (m + 1) * m = 2 * (k + m) := by
        calc
          (m + 1) * m = m * (m - 1) + 2 * m := by
            cases m with
            | zero => simp
            | succ m => simp only [Nat.add_sub_cancel]; ring
          _ = 2 * k + 2 * m := by rw [hk, ← two_mul]
          _ = 2 * (k + m) := by ring
      rw [hsucc, Nat.mul_div_right _ two_pos]
    have hstep : sq ^ m * sz - (sq ^ m * sz)⁻¹ =
        (-1 : K) * sz⁻¹ * sq⁻¹ ^ m * (1 - sz ^ 2 * (sq ^ 2) ^ m) := by
      have hsqpow : sq ^ m ≠ 0 := pow_ne_zero m hsq
      rw [inv_pow, ← pow_mul]
      field_simp
      ring
    rw [symQPochhammerNat_succ, ih, hstep, TauCeti.qPochhammer_succ]
    simp only [Nat.add_sub_cancel]
    rw [← htri, pow_succ (-1 : K), pow_succ sz⁻¹, pow_add sq⁻¹]
    ring

/-- Ratio conversion between `symQPochhammerNat` and `TauCeti.qPochhammer`. -/
theorem symQPochhammerNat_div_eq_qPochhammer_div {sa sz sq : K} (hsa : sa ≠ 0) (hsz : sz ≠ 0)
    (hsq : sq ≠ 0) (m : ℕ) :
    symQPochhammerNat (sa * sz) sq m / symQPochhammerNat sz sq m =
      sa⁻¹ ^ m *
        (TauCeti.qPochhammer (sa ^ 2 * sz ^ 2) (sq ^ 2) m /
          TauCeti.qPochhammer (sz ^ 2) (sq ^ 2) m) := by
  rw [symQPochhammerNat_eq_qPochhammer (mul_ne_zero hsa hsz) hsq m,
    symQPochhammerNat_eq_qPochhammer hsz hsq m]
  have hc : (-1 : K) ^ m * sz⁻¹ ^ m * sq⁻¹ ^ (m * (m - 1) / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero m (inv_ne_zero hsz))) (pow_ne_zero _ (inv_ne_zero hsq))
  have hpow : (sa * sz)⁻¹ ^ m = sa⁻¹ ^ m * sz⁻¹ ^ m := by rw [mul_inv, mul_pow]
  have hsq2 : (sa * sz) ^ 2 = sa ^ 2 * sz ^ 2 := mul_pow sa sz 2
  rw [hpow, hsq2]
  have hnum : (-1 : K) ^ m * (sa⁻¹ ^ m * sz⁻¹ ^ m) * sq⁻¹ ^ (m * (m - 1) / 2) *
      TauCeti.qPochhammer (sa ^ 2 * sz ^ 2) (sq ^ 2) m =
      ((-1 : K) ^ m * sz⁻¹ ^ m * sq⁻¹ ^ (m * (m - 1) / 2)) *
        (sa⁻¹ ^ m * TauCeti.qPochhammer (sa ^ 2 * sz ^ 2) (sq ^ 2) m) := by
    ring
  rw [hnum, mul_div_mul_left _ _ hc, mul_div_assoc']

/-- Inversion identity for `symQPochhammerNat` under `sz ↦ sq ^ (-(m - 1 : ℤ)) * sz⁻¹`. -/
theorem symQPochhammerNat_inv {sz sq : K} (hsq : sq ≠ 0) (m : ℕ) :
    symQPochhammerNat (sq ^ (-(m - 1 : ℤ)) * sz⁻¹) sq m =
      (-1 : K) ^ m * symQPochhammerNat sz sq m := by
  rw [symQPochhammerNat_def, symQPochhammerNat_def]
  nth_rw 2 [← Finset.prod_range_reflect]
  have hsign : (-1 : K) ^ m = ∏ _r ∈ Finset.range m, (-1 : K) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hsign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hexp : sq ^ r * (sq ^ (-(m - 1 : ℤ)) * sz⁻¹) = (sq ^ (m - 1 - r) * sz)⁻¹ := by
    have hrle : r ≤ m - 1 := Nat.le_pred_of_lt hr
    have hzpow : (r : ℤ) + -(m - 1 : ℤ) = -((m - 1 - r : ℕ) : ℤ) := by omega
    calc
      sq ^ r * (sq ^ (-(m - 1 : ℤ)) * sz⁻¹)
          = (sq ^ (r : ℤ) * sq ^ (-(m - 1 : ℤ))) * sz⁻¹ := by rw [zpow_natCast, mul_assoc]
      _ = sq ^ ((r : ℤ) + -(m - 1 : ℤ)) * sz⁻¹ := by rw [← zpow_add₀ hsq]
      _ = sq ^ (-((m - 1 - r : ℕ) : ℤ)) * sz⁻¹ := by rw [hzpow]
      _ = (sq ^ (m - 1 - r))⁻¹ * sz⁻¹ := by rw [zpow_neg, zpow_natCast]
      _ = (sq ^ (m - 1 - r) * sz)⁻¹ := by rw [mul_inv, mul_comm]
  rw [hexp, inv_inv]
  ring

/-- Shifted-exponent form of the inversion identity for `symQPochhammerNat`. -/
theorem symQPochhammerNat_inv_shift {sz sq : K} (hsq : sq ≠ 0) (m : ℕ) :
    symQPochhammerNat (sq ^ (1 - (m : ℤ)) * sz⁻¹) sq m =
      (-1 : K) ^ m * symQPochhammerNat sz sq m := by
  have hexp : (1 - (m : ℤ)) = -(m - 1 : ℤ) := by ring
  rw [hexp]
  exact symQPochhammerNat_inv hsq m

/-- Vanishing criterion for `symQPochhammerNat` at nonzero `sz` and `sq`. -/
theorem symQPochhammerNat_eq_zero_iff {sz sq : K} (hsz : sz ≠ 0) (hsq : sq ≠ 0) {m : ℕ} :
    symQPochhammerNat sz sq m = 0 ↔ ∃ r < m, sq ^ (2 * r) * sz ^ 2 = 1 := by
  rw [symQPochhammerNat_def, Finset.prod_eq_zero_iff]
  refine exists_congr fun r ↦ ?_
  rw [Finset.mem_range]
  refine and_congr_right fun _ ↦ ?_
  have hne : sq ^ r * sz ≠ 0 := mul_ne_zero (pow_ne_zero r hsq) hsz
  rw [sub_eq_zero]
  constructor
  · intro h
    calc
      sq ^ (2 * r) * sz ^ 2 = (sq ^ r * sz) * (sq ^ r * sz) := by rw [two_mul, pow_add]; ring
      _ = (sq ^ r * sz) * (sq ^ r * sz)⁻¹ := by nth_rw 2 [h]
      _ = 1 := mul_inv_cancel₀ hne
  · intro h
    have hsq1 : (sq ^ r * sz) * (sq ^ r * sz) = 1 := by
      calc
        (sq ^ r * sz) * (sq ^ r * sz) = sq ^ (2 * r) * sz ^ 2 := by rw [two_mul, pow_add]; ring
        _ = 1 := h
    exact eq_inv_of_mul_eq_one_right hsq1

/-- Natural-number shift identity for `symQPochhammerNat` with no nonvanishing assumption on
`su`. -/
theorem symQPochhammerNat_shift_mul {su sq : K} (hsq : sq ≠ 0) {m n : ℕ} {p : ℤ}
    (hm : 0 ≤ (m : ℤ) + p) (hn : 0 ≤ (n : ℤ) - p) :
    symQPochhammerNat (sq ^ p * su) sq m * symQPochhammerNat su sq n =
      symQPochhammerNat (sq ^ p * su) sq ((n : ℤ) - p).toNat *
        symQPochhammerNat su sq ((m : ℤ) + p).toNat := by
  rcases le_or_gt 0 p with hp | hp
  · lift p to ℕ using hp
    obtain ⟨d, hd⟩ : ∃ d : ℕ, n = p + d := ⟨((n : ℤ) - (p : ℤ)).toNat, by omega⟩
    have hnd : ((n : ℤ) - (p : ℤ)).toNat = d := by omega
    have hmp : ((m : ℤ) + (p : ℤ)).toNat = p + m := by omega
    rw [hnd, hmp, hd, zpow_natCast, symQPochhammerNat_add, symQPochhammerNat_add]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = -(k : ℤ) := ⟨(-p).toNat, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d : ℕ, m = k + d := ⟨((m : ℤ) + -(k : ℤ)).toNat, by omega⟩
    have hmd : ((m : ℤ) + -(k : ℤ)).toNat = d := by omega
    have hnp : ((n : ℤ) - -(k : ℤ)).toNat = k + n := by omega
    have hcancel : sq ^ k * (sq ^ (-(k : ℤ)) * su) = su := by
      rw [← mul_assoc, ← zpow_natCast sq k, ← zpow_add₀ hsq, add_neg_cancel, zpow_zero, one_mul]
    rw [hmd, hnp, hd, symQPochhammerNat_add, hcancel, symQPochhammerNat_add, hcancel]
    ring

/-- Natural-number reflection identity for `symQPochhammerNat` with no extra nonvanishing
assumptions beyond `sq ≠ 0`. -/
theorem symQPochhammerNat_reflect_mul {su sq : K} (hsq : sq ≠ 0) {m n : ℕ} {p : ℤ}
    (hm : 0 ≤ (m : ℤ) + p) (hn : 0 ≤ (n : ℤ) - p) :
    symQPochhammerNat (sq * su) sq m * symQPochhammerNat (sq ^ (-((m : ℤ) + p)) * su⁻¹) sq n =
      (-1 : K) ^ p * symQPochhammerNat (sq * su) sq ((m : ℤ) + p).toNat *
        symQPochhammerNat (sq ^ (-(m : ℤ)) * su⁻¹) sq ((n : ℤ) - p).toNat := by
  have aux : ∀ (m₀ n₀ k : ℕ), n₀ ≥ k →
      symQPochhammerNat (sq * su) sq m₀ *
          symQPochhammerNat (sq ^ (-((m₀ : ℤ) + (k : ℤ))) * su⁻¹) sq n₀ =
        (-1 : K) ^ (k : ℤ) * symQPochhammerNat (sq * su) sq (m₀ + k) *
          symQPochhammerNat (sq ^ (-(m₀ : ℤ)) * su⁻¹) sq (n₀ - k) := by
    intro m₀ n₀ k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hcancel : sq ^ k * (sq ^ (-((m₀ : ℤ) + (k : ℤ))) * su⁻¹) = sq ^ (-(m₀ : ℤ)) * su⁻¹ := by
      rw [← mul_assoc, ← zpow_natCast sq k, ← zpow_add₀ hsq]
      congr 2
      ring
    have hshift : sq ^ (1 - (k : ℤ)) * (sq ^ ((m₀ : ℤ) + 1) * su)⁻¹ =
        sq ^ (-((m₀ : ℤ) + (k : ℤ))) * su⁻¹ := by
      rw [mul_inv, ← zpow_neg, ← mul_assoc, ← zpow_add₀ hsq]
      congr 2
      ring
    have hinv := symQPochhammerNat_inv_shift (sz := sq ^ ((m₀ : ℤ) + 1) * su) hsq k
    rw [hshift] at hinv
    have hpow : sq ^ m₀ * (sq * su) = sq ^ ((m₀ : ℤ) + 1) * su := by
      rw [← zpow_natCast sq m₀, ← mul_assoc]
      nth_rw 2 [← zpow_one sq]
      rw [← zpow_add₀ hsq]
    rw [symQPochhammerNat_add, hcancel, hinv, zpow_natCast, Nat.add_sub_cancel_left]
    have hreord : symQPochhammerNat (sq * su) sq m₀ *
        ((-1 : K) ^ k * symQPochhammerNat (sq ^ ((m₀ : ℤ) + 1) * su) sq k *
          symQPochhammerNat (sq ^ (-(m₀ : ℤ)) * su⁻¹) sq d) =
        (-1 : K) ^ k * (symQPochhammerNat (sq * su) sq m₀ *
          symQPochhammerNat (sq ^ m₀ * (sq * su)) sq k) *
          symQPochhammerNat (sq ^ (-(m₀ : ℤ)) * su⁻¹) sq d := by
      rw [hpow]
      ring
    rw [hreord, ← symQPochhammerNat_add]
  rcases le_or_gt 0 p with hp | hp
  · lift p to ℕ using hp
    have hmp : ((m : ℤ) + (p : ℤ)).toNat = m + p := by omega
    have hnp : ((n : ℤ) - (p : ℤ)).toNat = n - p := by omega
    rw [hmp, hnp]
    exact aux m n p (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = -(k : ℤ) := ⟨(-p).toNat, by omega⟩
    set m' := ((m : ℤ) + -(k : ℤ)).toNat
    set n' := ((n : ℤ) - -(k : ℤ)).toNat
    have hm' : m' + k = m := by omega
    have hn' : n' - k = n := by omega
    have h := aux m' n' k (by omega)
    rw [hm', hn'] at h
    have hm_neg : -((m : ℤ) + -(k : ℤ)) = -(m' : ℤ) := by omega
    rw [hm_neg]
    have hsign : (-1 : K) ^ (-(k : ℤ)) * (-1 : K) ^ (k : ℤ) = 1 := by
      rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), neg_add_cancel, zpow_zero]
    calc
      symQPochhammerNat (sq * su) sq m * symQPochhammerNat (sq ^ (-(m' : ℤ)) * su⁻¹) sq n
          = (-1 : K) ^ (-(k : ℤ)) *
              ((-1 : K) ^ (k : ℤ) * symQPochhammerNat (sq * su) sq m *
                symQPochhammerNat (sq ^ (-(m' : ℤ)) * su⁻¹) sq n) := by
            rw [← mul_assoc, ← mul_assoc, hsign, one_mul]
      _ = (-1 : K) ^ (-(k : ℤ)) *
            (symQPochhammerNat (sq * su) sq m' *
              symQPochhammerNat (sq ^ (-((m' : ℤ) + (k : ℤ))) * su⁻¹) sq n') := by rw [← h]
      _ = (-1 : K) ^ (-(k : ℤ)) *
            (symQPochhammerNat (sq * su) sq m' *
              symQPochhammerNat (sq ^ (-(m : ℤ)) * su⁻¹) sq n') := by rw [← Nat.cast_add, hm']
      _ = _ := by ring

private theorem symQPochhammer_succ_int {sz sq : K}
    (hne : ∀ k : ℤ, sq ^ k * sz ≠ (sq ^ k * sz)⁻¹) (n : ℤ) :
    symQPochhammer sz sq (n + 1) =
      symQPochhammer sz sq n * (sq ^ n * sz - (sq ^ n * sz)⁻¹) := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, ← Int.natCast_succ, symQPochhammer_natCast, symQPochhammer_natCast,
      symQPochhammerNat_succ, zpow_natCast]
  | negSucc m =>
    cases m with
    | zero =>
      change symQPochhammer sz sq 0 =
        symQPochhammer sz sq (-(1 : ℕ)) * (sq ^ (-1 : ℤ) * sz - (sq ^ (-1 : ℤ) * sz)⁻¹)
      rw [symQPochhammer_zero, symQPochhammer_neg_natCast]
      simp only [Finset.prod_range_one, Nat.cast_zero, zero_add]
      have hfac : sq ^ (-1 : ℤ) * sz - (sq ^ (-1 : ℤ) * sz)⁻¹ ≠ 0 := sub_ne_zero.mpr (hne (-1))
      exact (inv_mul_cancel₀ hfac).symm
    | succ m =>
      have h1 : Int.negSucc (m + 1) + 1 = -((m + 1 : ℕ) : ℤ) := by omega
      have h2 : Int.negSucc (m + 1) = -((m + 2 : ℕ) : ℤ) := by omega
      rw [h1, h2, symQPochhammer_neg_natCast, symQPochhammer_neg_natCast]
      nth_rw 2 [Finset.prod_range_succ]
      rw [mul_inv, mul_assoc]
      have hexp : -(↑(m + 1) + 1 : ℤ) = Int.negSucc (m + 1) := by omega
      have hexp2 : -((m + 2 : ℕ) : ℤ) = Int.negSucc (m + 1) := by omega
      have hfac : sq ^ (Int.negSucc (m + 1)) * sz - (sq ^ (Int.negSucc (m + 1)) * sz)⁻¹ ≠ 0 :=
        sub_ne_zero.mpr (hne (Int.negSucc (m + 1)))
      rw [hexp, hexp2, inv_mul_cancel₀ hfac, mul_one]

private theorem symQPochhammer_ne_zero {sz sq : K}
    (hne : ∀ k : ℤ, sq ^ k * sz ≠ (sq ^ k * sz)⁻¹) (n : ℤ) :
    symQPochhammer sz sq n ≠ 0 := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, symQPochhammer_natCast, symQPochhammerNat_def,
      Finset.prod_ne_zero_iff]
    intro r _
    rw [← zpow_natCast]
    exact sub_ne_zero.mpr (hne r)
  | negSucc m =>
    have hm : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
    rw [hm, symQPochhammer_neg_natCast]
    refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_)
    exact sub_ne_zero.mpr (hne _)

private theorem symQPochhammer_eq_of_succ {F G c : ℤ → K} (h0 : F 0 = G 0)
    (hF : ∀ k : ℤ, F (k + 1) = F k * c k) (hG : ∀ k : ℤ, G (k + 1) = G k * c k)
    (hc : ∀ k : ℤ, c k ≠ 0) (n : ℤ) : F n = G n := by
  induction n using Int.induction_on with
  | zero => exact h0
  | succ i ih => rw [hF, hG, ih]
  | pred i ih =>
    have hFi := hF (-(i : ℤ) - 1)
    have hGi := hG (-(i : ℤ) - 1)
    have hsub : -(i : ℤ) - 1 + 1 = -(i : ℤ) := by omega
    rw [hsub, ih] at hFi
    rw [hsub] at hGi
    exact mul_right_cancel₀ (hc (-(i : ℤ) - 1)) (hFi.symm.trans hGi)

/-- Integer-index addition law `[z; q]_{a + b} = [z; q]_a [q^a z; q]_b`. -/
theorem symQPochhammer_add {sz sq : K} (hsq : sq ≠ 0)
    (hne : ∀ k : ℤ, sq ^ k * sz ≠ (sq ^ k * sz)⁻¹) (a b : ℤ) :
    symQPochhammer sz sq (a + b) =
      symQPochhammer sz sq a * symQPochhammer (sq ^ a * sz) sq b := by
  have hne_shift : ∀ k : ℤ, sq ^ k * (sq ^ a * sz) ≠ (sq ^ k * (sq ^ a * sz))⁻¹ := by
    intro k
    rw [← mul_assoc, ← zpow_add₀ hsq]
    exact hne (k + a)
  refine symQPochhammer_eq_of_succ (F := fun b ↦ symQPochhammer sz sq (a + b))
    (G := fun b ↦ symQPochhammer sz sq a * symQPochhammer (sq ^ a * sz) sq b)
    (c := fun k ↦ sq ^ (a + k) * sz - (sq ^ (a + k) * sz)⁻¹)
    (by simp [add_zero]) ?_ ?_ (fun k ↦ sub_ne_zero.mpr (hne (a + k))) b
  · intro k
    rw [show a + (k + 1) = (a + k) + 1 by omega]
    exact symQPochhammer_succ_int hne (a + k)
  · intro k
    rw [symQPochhammer_succ_int hne_shift k, mul_assoc]
    congr 2
    rw [← mul_assoc, ← zpow_add₀ hsq, add_comm k a]

private theorem symQPochhammer_inv_int {su sq : K} (hsq : sq ≠ 0)
    (hne : ∀ k : ℤ, sq ^ k * su ≠ (sq ^ k * su)⁻¹) (a b : ℤ) :
    symQPochhammer (sq ^ a * su⁻¹) sq b =
      (-1 : K) ^ b *
        (symQPochhammer su sq (1 - a) / symQPochhammer su sq (1 - a - b)) := by
  have hne_inv : ∀ k : ℤ,
      sq ^ k * (sq ^ a * su⁻¹) ≠ (sq ^ k * (sq ^ a * su⁻¹))⁻¹ := by
    intro k h
    have hk : sq ^ (-(k + a)) * su = (sq ^ (-(k + a)) * su)⁻¹ := by
      have h1 : (sq ^ (-(k + a)) * su)⁻¹ = sq ^ k * (sq ^ a * su⁻¹) := by
        rw [mul_inv, ← zpow_neg, neg_neg, zpow_add₀ hsq, mul_assoc]
      calc
        sq ^ (-(k + a)) * su = (sq ^ (-(k + a)) * su)⁻¹⁻¹ := (inv_inv _).symm
        _ = (sq ^ k * (sq ^ a * su⁻¹))⁻¹ := by rw [h1]
        _ = sq ^ k * (sq ^ a * su⁻¹) := h.symm
        _ = (sq ^ (-(k + a)) * su)⁻¹ := h1.symm
    exact hne (-(k + a)) hk
  have hc : ∀ k : ℤ, -(sq ^ (-(a + k)) * su - (sq ^ (-(a + k)) * su)⁻¹) ≠ 0 :=
    fun k ↦ neg_ne_zero.mpr (sub_ne_zero.mpr (hne (-(a + k))))
  refine symQPochhammer_eq_of_succ
    (F := fun b ↦ symQPochhammer (sq ^ a * su⁻¹) sq b)
    (G := fun b ↦ (-1 : K) ^ b *
      (symQPochhammer su sq (1 - a) / symQPochhammer su sq (1 - a - b)))
    (c := fun k ↦ -(sq ^ (-(a + k)) * su - (sq ^ (-(a + k)) * su)⁻¹)) ?_ ?_ ?_ hc b
  · simp [div_self (symQPochhammer_ne_zero hne (1 - a))]
  · intro k
    rw [symQPochhammer_succ_int hne_inv k]
    congr 1
    have h1 : sq ^ k * (sq ^ a * su⁻¹) = (sq ^ (-(a + k)) * su)⁻¹ := by
      rw [mul_inv, ← zpow_neg, neg_neg, ← mul_assoc, ← zpow_add₀ hsq, add_comm k a]
    rw [h1, inv_inv]
    ring
  · intro k
    have hstep := symQPochhammer_succ_int hne (1 - a - (k + 1))
    have hidx : 1 - a - (k + 1) + 1 = 1 - a - k := by omega
    have hexp_eq : sq ^ (1 - a - (k + 1)) * su = sq ^ (-(a + k)) * su := by
      congr 2
      omega
    rw [hidx, hexp_eq] at hstep
    have hne_den : symQPochhammer su sq (1 - a - (k + 1)) ≠ 0 :=
      symQPochhammer_ne_zero hne _
    have hne_fac : sq ^ (-(a + k)) * su - (sq ^ (-(a + k)) * su)⁻¹ ≠ 0 :=
      sub_ne_zero.mpr (hne _)
    rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_one, hstep]
    set fac := sq ^ (-(a + k)) * su - (sq ^ (-(a + k)) * su)⁻¹
    field_simp [hne_den, hne_fac]

/-- Integer-index shift identity `[q^p u; q]_m [u; q]_n = [q^p u; q]_{n - p} [u; q]_{m + p}`. -/
theorem symQPochhammer_shift_mul {su sq : K} (hsq : sq ≠ 0)
    (hne : ∀ k : ℤ, sq ^ k * su ≠ (sq ^ k * su)⁻¹) (m n p : ℤ) :
    symQPochhammer (sq ^ p * su) sq m * symQPochhammer su sq n =
      symQPochhammer (sq ^ p * su) sq (n - p) * symQPochhammer su sq (m + p) := by
  have hp : symQPochhammer su sq p ≠ 0 := symQPochhammer_ne_zero hne p
  have h1 := symQPochhammer_add hsq hne p m
  have h2 := symQPochhammer_add hsq hne p (n - p)
  have hsub : p + (n - p) = n := by omega
  have hadd : p + m = m + p := by omega
  rw [hsub] at h2
  rw [hadd] at h1
  have hm_eq : symQPochhammer (sq ^ p * su) sq m =
      symQPochhammer su sq (m + p) / symQPochhammer su sq p :=
    eq_div_of_mul_eq hp (mul_comm _ _ |>.trans h1.symm)
  have hn_eq : symQPochhammer (sq ^ p * su) sq (n - p) =
      symQPochhammer su sq n / symQPochhammer su sq p :=
    eq_div_of_mul_eq hp (mul_comm _ _ |>.trans h2.symm)
  rw [hm_eq, hn_eq]
  field_simp

/-- Integer-index reflection identity
`[q u; q]_m [q^{-(m+p)} u^{-1}; q]_n = (-1)^p [q u; q]_{m+p} [q^{-m} u^{-1}; q]_{n-p}`. -/
theorem symQPochhammer_reflect_mul {su sq : K} (hsq : sq ≠ 0)
    (hne : ∀ k : ℤ, sq ^ k * su ≠ (sq ^ k * su)⁻¹) (m n p : ℤ) :
    symQPochhammer (sq * su) sq m * symQPochhammer (sq ^ (-(m + p)) * su⁻¹) sq n =
      (-1 : K) ^ p * symQPochhammer (sq * su) sq (m + p) *
        symQPochhammer (sq ^ (-m) * su⁻¹) sq (n - p) := by
  have h1 : symQPochhammer (sq * su) sq m =
      symQPochhammer su sq (1 + m) / symQPochhammer su sq 1 := by
    have hadd := symQPochhammer_add hsq hne 1 m
    rw [zpow_one] at hadd
    exact eq_div_of_mul_eq (symQPochhammer_ne_zero hne 1) (mul_comm _ _ |>.trans hadd.symm)
  have h2 : symQPochhammer (sq * su) sq (m + p) =
      symQPochhammer su sq (1 + (m + p)) / symQPochhammer su sq 1 := by
    have hadd := symQPochhammer_add hsq hne 1 (m + p)
    rw [zpow_one] at hadd
    exact eq_div_of_mul_eq (symQPochhammer_ne_zero hne 1) (mul_comm _ _ |>.trans hadd.symm)
  have h3 := symQPochhammer_inv_int hsq hne (-(m + p)) n
  have h4 := symQPochhammer_inv_int hsq hne (-m) (n - p)
  rw [show 1 - -(m + p) = 1 + (m + p) by omega,
    show 1 + (m + p) - n = 1 + m + p - n by omega] at h3
  rw [show 1 - -m = 1 + m by omega,
    show 1 + m - (n - p) = 1 + m + p - n by omega] at h4
  have hne1 : symQPochhammer su sq 1 ≠ 0 := symQPochhammer_ne_zero hne 1
  have hne2 : symQPochhammer su sq (1 + m + p - n) ≠ 0 := symQPochhammer_ne_zero hne _
  have hsign : (-1 : K) ^ p * (-1 : K) ^ (n - p) = (-1 : K) ^ n := by
    rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
    congr 1
    omega
  rw [h1, h2, h3, h4]
  field_simp
  rw [← hsign]
  ring

end Field

/-- Counterexample showing that the shift identity fails at `(sz, sq, m, n, p) = (2, 3, 1, 0, 1)`
under the literal positive-exponent negative-index formula `symQPochhammerPaperNeg`, whereas it
holds under `symQPochhammer`. -/
theorem symQPochhammerPaperNeg_not_shift_mul :
    symQPochhammerNat ((3 : ℚ) ^ (1 : ℤ) * 2) 3 1 * symQPochhammerNat (2 : ℚ) 3 0 ≠
        symQPochhammerPaperNeg ((3 : ℚ) ^ (1 : ℤ) * 2) 3 1 * symQPochhammerNat (2 : ℚ) 3 2 ∧
      symQPochhammer ((3 : ℚ) ^ (1 : ℤ) * 2) 3 1 * symQPochhammer (2 : ℚ) 3 0 =
        symQPochhammer ((3 : ℚ) ^ (1 : ℤ) * 2) 3 (0 - 1) *
          symQPochhammer (2 : ℚ) 3 (1 + 1) := by
  constructor
  · simp only [symQPochhammerNat, symQPochhammerPaperNeg, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul, pow_zero]
    norm_num
  · have hne : ∀ k : ℤ, (3 : ℚ) ^ k * 2 ≠ ((3 : ℚ) ^ k * 2)⁻¹ := by
      intro k hk
      rcases le_or_gt 0 k with hk0 | hk0
      · lift k to ℕ using hk0
        have h1 : (1 : ℚ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℚ) < (3 : ℚ) ^ (k : ℤ) * 2 := by
          rw [zpow_natCast]
          linarith
        have h3 : ((3 : ℚ) ^ (k : ℤ) * 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
        linarith
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, k = -((j + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
        have h3pow : (3 : ℚ) ≤ 3 ^ (j + 1) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3) (Nat.le_add_left 1 j)
        have h2 : (3 : ℚ) ^ k * 2 < 1 := by
          rw [hj, zpow_neg, zpow_natCast, inv_mul_lt_one₀ (by positivity)]
          linarith
        have hpos : 0 < (3 : ℚ) ^ k * 2 := by positivity
        have h3 : (1 : ℚ) < ((3 : ℚ) ^ k * 2)⁻¹ := (one_lt_inv₀ hpos).mpr h2
        linarith
    exact symQPochhammer_shift_mul (su := (2 : ℚ)) (sq := (3 : ℚ)) (by norm_num) hne 1 0 1

/-! ### Elliptic q-Pochhammer symbol over `ℂ` -/

section Complex

/-- The elliptic $q$-Pochhammer symbol
$(z; p, q)_k = \prod_{r=0}^{k-1} \theta_p(q^r z)$ over `ℂ`, built from `TauCeti.qTheta`. -/
noncomputable def ellipticQPochhammer (z p q : ℂ) (k : ℕ) : ℂ :=
  ∏ r ∈ Finset.range k, TauCeti.qTheta p (q ^ r * z)

/-- Explicit finite-product expansion of `ellipticQPochhammer`. -/
theorem ellipticQPochhammer_def (z p q : ℂ) (k : ℕ) :
    ellipticQPochhammer z p q k = ∏ r ∈ Finset.range k, TauCeti.qTheta p (q ^ r * z) :=
  rfl

/-- At length `0`, `ellipticQPochhammer z p q 0 = 1`. -/
@[simp, grind =]
theorem ellipticQPochhammer_zero (z p q : ℂ) : ellipticQPochhammer z p q 0 = 1 := by
  simp [ellipticQPochhammer_def]

/-- At length `1`, `ellipticQPochhammer z p q 1 = TauCeti.qTheta p z`. -/
@[simp, grind =]
theorem ellipticQPochhammer_one (z p q : ℂ) :
    ellipticQPochhammer z p q 1 = TauCeti.qTheta p z := by
  simp [ellipticQPochhammer_def]

/-- Rightward recurrence for `ellipticQPochhammer`. -/
theorem ellipticQPochhammer_succ (z p q : ℂ) (k : ℕ) :
    ellipticQPochhammer z p q (k + 1) =
      ellipticQPochhammer z p q k * TauCeti.qTheta p (q ^ k * z) := by
  rw [ellipticQPochhammer_def, ellipticQPochhammer_def, Finset.prod_range_succ]

/-- Leftward shift recurrence for `ellipticQPochhammer`. -/
theorem ellipticQPochhammer_succ_left (z p q : ℂ) (k : ℕ) :
    ellipticQPochhammer z p q (k + 1) =
      TauCeti.qTheta p z * ellipticQPochhammer (q * z) p q k := by
  rw [ellipticQPochhammer_def, ellipticQPochhammer_def, Finset.prod_range_succ', pow_zero,
    one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [pow_succ, mul_assoc]

/-- Addition law `(z; p, q)_{m + n} = (z; p, q)_m (q^m z; p, q)_n`. -/
theorem ellipticQPochhammer_add (z p q : ℂ) (m n : ℕ) :
    ellipticQPochhammer z p q (m + n) =
      ellipticQPochhammer z p q m * ellipticQPochhammer (q ^ m * z) p q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, ellipticQPochhammer_succ, ih, ellipticQPochhammer_succ, mul_assoc]
    congr 2
    have hpow : q ^ (m + n) * z = q ^ n * (q ^ m * z) := by ring
    rw [hpow]

/-- Inversion symmetry `θ_p(z⁻¹) = -z⁻¹ θ_p(z)` of `TauCeti.qTheta` for `z ≠ 0`. -/
theorem qTheta_inv {p z : ℂ} (hz : z ≠ 0) :
    TauCeti.qTheta p z⁻¹ = -z⁻¹ * TauCeti.qTheta p z := by
  rw [TauCeti.qTheta_def, TauCeti.qTheta_def, inv_inv]
  have hprod : (∏' n : ℕ, (1 - p ^ (n + 1) * z⁻¹) * (1 - p ^ (n + 1) * z)) =
      ∏' n : ℕ, (1 - p ^ (n + 1) * z) * (1 - p ^ (n + 1) * z⁻¹) :=
    tprod_congr fun n ↦ mul_comm _ _
  rw [hprod, ← mul_assoc]
  congr 1
  field_simp
  ring

/-- Quasi-periodicity `(p z; p, q)_k = (-1)^k z^{-k} q^{-k(k-1)/2} (z; p, q)_k` for `‖p‖ < 1`
with nonzero `p`, `q`, and `z`. -/
theorem ellipticQPochhammer_mul_p {z p q : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0)
    (hz : z ≠ 0) (k : ℕ) :
    ellipticQPochhammer (p * z) p q k =
      (-1 : ℂ) ^ k * z⁻¹ ^ k * q⁻¹ ^ (k * (k - 1) / 2) * ellipticQPochhammer z p q k := by
  rw [ellipticQPochhammer_def, ellipticQPochhammer_def]
  have hmul : (∏ r ∈ Finset.range k, TauCeti.qTheta p (q ^ r * (p * z))) =
      ∏ r ∈ Finset.range k, ((-(q ^ r * z)⁻¹) * TauCeti.qTheta p (q ^ r * z)) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [mul_left_comm]
    exact TauCeti.qTheta_mul_left hp hp₀ (mul_ne_zero (pow_ne_zero r hq) hz)
  rw [hmul, Finset.prod_mul_distrib]
  congr 1
  have hfac : ∀ r ∈ Finset.range k, -(q ^ r * z)⁻¹ = (-1 : ℂ) * z⁻¹ * q⁻¹ ^ r := fun r _ ↦ by
    rw [mul_inv, inv_pow]
    ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum,
    Finset.sum_range_id]

/-- Inversion identity for `ellipticQPochhammer` under `z ↦ q ^ (-(k - 1 : ℤ)) * z⁻¹`. -/
theorem ellipticQPochhammer_inv {z p q : ℂ} (hq : q ≠ 0) (hz : z ≠ 0) (k : ℕ) :
    ellipticQPochhammer (q ^ (-(k - 1 : ℤ)) * z⁻¹) p q k =
      (-1 : ℂ) ^ k * z⁻¹ ^ k * q⁻¹ ^ (k * (k - 1) / 2) * ellipticQPochhammer z p q k := by
  rw [ellipticQPochhammer_def, ellipticQPochhammer_def]
  nth_rw 2 [← Finset.prod_range_reflect]
  have hmul : (∏ r ∈ Finset.range k, TauCeti.qTheta p (q ^ r * (q ^ (-(k - 1 : ℤ)) * z⁻¹))) =
      ∏ r ∈ Finset.range k,
        (-(q ^ (k - 1 - r) * z)⁻¹ * TauCeti.qTheta p (q ^ (k - 1 - r) * z)) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hexp : q ^ r * (q ^ (-(k - 1 : ℤ)) * z⁻¹) = (q ^ (k - 1 - r) * z)⁻¹ := by
      have hrle : r ≤ k - 1 := Nat.le_pred_of_lt hr
      have hzpow : (r : ℤ) + -(k - 1 : ℤ) = -((k - 1 - r : ℕ) : ℤ) := by omega
      calc
        q ^ r * (q ^ (-(k - 1 : ℤ)) * z⁻¹)
            = (q ^ (r : ℤ) * q ^ (-(k - 1 : ℤ))) * z⁻¹ := by rw [zpow_natCast, mul_assoc]
        _ = q ^ ((r : ℤ) + -(k - 1 : ℤ)) * z⁻¹ := by rw [← zpow_add₀ hq]
        _ = q ^ (-((k - 1 - r : ℕ) : ℤ)) * z⁻¹ := by rw [hzpow]
        _ = (q ^ (k - 1 - r))⁻¹ * z⁻¹ := by rw [zpow_neg, zpow_natCast]
        _ = (q ^ (k - 1 - r) * z)⁻¹ := by rw [mul_inv, mul_comm]
    rw [hexp]
    exact qTheta_inv (mul_ne_zero (pow_ne_zero _ hq) hz)
  rw [hmul, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_range_reflect (fun r ↦ -(q ^ r * z)⁻¹) k]
  have hfac : ∀ r ∈ Finset.range k, -(q ^ r * z)⁻¹ = (-1 : ℂ) * z⁻¹ * q⁻¹ ^ r := fun r _ ↦ by
    rw [mul_inv, inv_pow]
    ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum,
    Finset.sum_range_id]

private theorem tprod_eq_zero_of_eq_zero {f : ℕ → ℂ} (hm : Multipliable f) {n : ℕ}
    (hn : f n = 0) : ∏' i : ℕ, f i = 0 := by
  have ht : Filter.Tendsto (fun s : Finset ℕ ↦ ∏ i ∈ s, f i) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop ({n} : Finset ℕ)] with s hs
    exact (Finset.prod_eq_zero (hs (Finset.mem_singleton_self n)) hn).symm
  exact tendsto_nhds_unique hm.hasProd ht

/-- Zero criterion for `TauCeti.qTheta` when `‖p‖ < 1` and `p ≠ 0`. -/
theorem qTheta_eq_zero_iff {p : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (w : ℂ) :
    TauCeti.qTheta p w = 0 ↔ ∃ m : ℤ, w = p ^ m := by
  constructor
  · intro hw
    rw [TauCeti.qTheta_eq_mul_tprod_mul_tprod hp w, mul_eq_zero, mul_eq_zero] at hw
    rcases hw with h1 | (h2 | h3)
    · exact ⟨0, by simp [sub_eq_zero.mp h1]⟩
    · by_contra hno
      push Not at hno
      refine TauCeti.tprod_one_sub_pow_mul_ne_zero hp (fun n hn ↦ ?_) h2
      have hmul : p ^ (n + 1) * w = 1 := (sub_eq_zero.mp hn).symm
      have hw_eq : w = p ^ (-(n + 1 : ℤ)) := by
        rw [zpow_neg, show ((n + 1 : ℤ)) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
        exact eq_inv_of_mul_eq_one_right hmul
      exact hno (-(n + 1 : ℤ)) hw_eq
    · by_contra hno
      push Not at hno
      refine TauCeti.tprod_one_sub_pow_mul_ne_zero hp (fun n hn ↦ ?_) h3
      have hmul : p ^ (n + 1) * w⁻¹ = 1 := (sub_eq_zero.mp hn).symm
      have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hmul
      have hw_eq : w = p ^ (n + 1 : ℤ) := by
        rw [show ((n + 1 : ℤ)) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
        have hinv : w⁻¹ = (p ^ (n + 1))⁻¹ := eq_inv_of_mul_eq_one_right hmul
        exact inv_inj.mp hinv
      exact hno (n + 1 : ℤ) hw_eq
  · rintro ⟨m, rfl⟩
    rw [TauCeti.qTheta_eq_mul_tprod_mul_tprod hp]
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, m = -(n + 1 : ℤ) := ⟨(-m - 1).toNat, by omega⟩
      have hfac : 1 - p ^ (n + 1) * p ^ m = 0 := by
        rw [hn, show -(n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
          mul_inv_cancel₀ (pow_ne_zero _ hp₀), sub_self]
      have hz := tprod_eq_zero_of_eq_zero (TauCeti.multipliable_one_sub_pow_mul hp (p ^ m)) hfac
      rw [hz, zero_mul, mul_zero]
    · simp
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, m = (n + 1 : ℤ) := ⟨(m - 1).toNat, by omega⟩
      have hfac : 1 - p ^ (n + 1) * (p ^ m)⁻¹ = 0 := by
        rw [hn, show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast,
          mul_inv_cancel₀ (pow_ne_zero _ hp₀), sub_self]
      have hz := tprod_eq_zero_of_eq_zero
        (TauCeti.multipliable_one_sub_pow_mul hp (p ^ m)⁻¹) hfac
      rw [hz, mul_zero, mul_zero]

/-- Vanishing criterion for `ellipticQPochhammer` when `‖p‖ < 1` and `p ≠ 0`. -/
theorem ellipticQPochhammer_eq_zero_iff {p : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (z q : ℂ) (k : ℕ) :
    ellipticQPochhammer z p q k = 0 ↔ ∃ r < k, ∃ m : ℤ, q ^ r * z = p ^ m := by
  rw [ellipticQPochhammer_def, Finset.prod_eq_zero_iff]
  refine exists_congr fun r ↦ ?_
  rw [Finset.mem_range]
  exact and_congr_right fun _ ↦ qTheta_eq_zero_iff hp hp₀ (q ^ r * z)

/-- Nonvanishing criterion for `ellipticQPochhammer` when `‖p‖ < 1`. -/
theorem ellipticQPochhammer_ne_zero {z p q : ℂ} {k : ℕ} (hp : ‖p‖ < 1)
    (h : ∀ r < k, ∀ m : ℤ, q ^ r * z ≠ p ^ m) : ellipticQPochhammer z p q k ≠ 0 := by
  rw [ellipticQPochhammer_def, Finset.prod_ne_zero_iff]
  intro r hr
  rw [Finset.mem_range] at hr
  exact TauCeti.qTheta_ne_zero hp (fun m ↦ h r hr m)

/-- For `‖p‖ < 1` and `q ≠ 0`, `z ↦ ellipticQPochhammer z p q k` is holomorphic on `ℂ \ {0}`. -/
theorem differentiableOn_ellipticQPochhammer {p q : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0) (k : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ellipticQPochhammer z p q k) {0}ᶜ := by
  induction k with
  | zero => simp only [ellipticQPochhammer_zero, differentiableOn_const]
  | succ k ih =>
    have hf : DifferentiableOn ℂ (fun z : ℂ ↦ q ^ k * z) {0}ᶜ := by fun_prop
    have hstep : DifferentiableOn ℂ (fun z : ℂ ↦ TauCeti.qTheta p (q ^ k * z)) {0}ᶜ :=
      (TauCeti.differentiableOn_qTheta hp).comp hf fun z hz ↦
        mul_ne_zero (pow_ne_zero k hq) hz
    simpa only [ellipticQPochhammer_succ] using ih.fun_mul hstep

/-- For `‖p‖ < 1`, `q ≠ 0`, and `z ≠ 0`, `w ↦ ellipticQPochhammer w p q k` is analytic at `z`. -/
theorem analyticAt_ellipticQPochhammer {p q z : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0) (hz : z ≠ 0)
    (k : ℕ) : AnalyticAt ℂ (fun w : ℂ ↦ ellipticQPochhammer w p q k) z :=
  (differentiableOn_ellipticQPochhammer hp hq k).analyticAt (isOpen_compl_singleton.mem_nhds hz)

/-- Shift identity `(q^s u; p, q)_m (u; p, q)_n = (q^s u; p, q)_{n - s} (u; p, q)_{m + s}` for
`ellipticQPochhammer`. -/
theorem ellipticQPochhammer_shift_mul {u p q : ℂ} (hq : q ≠ 0) {m n : ℕ} {s : ℤ}
    (hm : 0 ≤ (m : ℤ) + s) (hn : 0 ≤ (n : ℤ) - s) :
    ellipticQPochhammer (q ^ s * u) p q m * ellipticQPochhammer u p q n =
      ellipticQPochhammer (q ^ s * u) p q ((n : ℤ) - s).toNat *
        ellipticQPochhammer u p q ((m : ℤ) + s).toNat := by
  rcases le_or_gt 0 s with hs | hs
  · lift s to ℕ using hs
    obtain ⟨d, hd⟩ : ∃ d : ℕ, n = s + d := ⟨((n : ℤ) - (s : ℤ)).toNat, by omega⟩
    have hnd : ((n : ℤ) - (s : ℤ)).toNat = d := by omega
    have hms : ((m : ℤ) + (s : ℤ)).toNat = s + m := by omega
    rw [hnd, hms, hd, zpow_natCast, ellipticQPochhammer_add, ellipticQPochhammer_add]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, s = -(k : ℤ) := ⟨(-s).toNat, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d : ℕ, m = k + d := ⟨((m : ℤ) + -(k : ℤ)).toNat, by omega⟩
    have hmd : ((m : ℤ) + -(k : ℤ)).toNat = d := by omega
    have hns : ((n : ℤ) - -(k : ℤ)).toNat = k + n := by omega
    have hcancel : q ^ k * (q ^ (-(k : ℤ)) * u) = u := by
      rw [← mul_assoc, ← zpow_natCast q k, ← zpow_add₀ hq, add_neg_cancel, zpow_zero, one_mul]
    rw [hmd, hns, hd, ellipticQPochhammer_add, hcancel, ellipticQPochhammer_add, hcancel]
    ring

private theorem ellipticQPochhammer_reflect_mul {u p q : ℂ} (hu : u ≠ 0) (hq : q ≠ 0)
    {m n : ℕ} {s : ℤ} (hm : 0 ≤ (m : ℤ) + s) (hn : 0 ≤ (n : ℤ) - s) :
    ellipticQPochhammer (q * u) p q m *
        ellipticQPochhammer (q ^ (-((m : ℤ) + s)) * u⁻¹) p q n =
      (-1 : ℂ) ^ s * u ^ (-s) * q ^ (-(s * (2 * (m : ℤ) + s + 1) / 2)) *
        ellipticQPochhammer (q * u) p q ((m : ℤ) + s).toNat *
        ellipticQPochhammer (q ^ (-(m : ℤ)) * u⁻¹) p q ((n : ℤ) - s).toNat := by
  have aux : ∀ (m₀ n₀ k : ℕ), n₀ ≥ k →
      ellipticQPochhammer (q * u) p q m₀ *
          ellipticQPochhammer (q ^ (-((m₀ : ℤ) + (k : ℤ))) * u⁻¹) p q n₀ =
        (-1 : ℂ) ^ (k : ℤ) * u ^ (-(k : ℤ)) *
          q ^ (-((k : ℤ) * (2 * (m₀ : ℤ) + (k : ℤ) + 1) / 2)) *
          ellipticQPochhammer (q * u) p q (m₀ + k) *
          ellipticQPochhammer (q ^ (-(m₀ : ℤ)) * u⁻¹) p q (n₀ - k) := by
    intro m₀ n₀ k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hcancel : q ^ k * (q ^ (-((m₀ : ℤ) + (k : ℤ))) * u⁻¹) = q ^ (-(m₀ : ℤ)) * u⁻¹ := by
      rw [← mul_assoc, ← zpow_natCast q k, ← zpow_add₀ hq]
      congr 2
      ring
    have hshift : q ^ (-(k - 1 : ℤ)) * (q ^ ((m₀ : ℤ) + 1) * u)⁻¹ =
        q ^ (-((m₀ : ℤ) + (k : ℤ))) * u⁻¹ := by
      rw [mul_inv, ← zpow_neg, ← mul_assoc, ← zpow_add₀ hq]
      congr 2
      ring
    have hinv := ellipticQPochhammer_inv (z := q ^ ((m₀ : ℤ) + 1) * u) (p := p) hq
      (mul_ne_zero (zpow_ne_zero _ hq) hu) k
    rw [hshift] at hinv
    have hpow : q ^ m₀ * (q * u) = q ^ ((m₀ : ℤ) + 1) * u := by
      rw [← zpow_natCast q m₀, ← mul_assoc]
      nth_rw 2 [← zpow_one q]
      rw [← zpow_add₀ hq]
    have hqexp : q⁻¹ ^ (k * (k - 1) / 2) * (q ^ ((m₀ : ℤ) + 1))⁻¹ ^ k =
        q ^ (-((k : ℤ) * (2 * (m₀ : ℤ) + (k : ℤ) + 1) / 2)) := by
      rw [inv_pow, inv_pow, ← zpow_natCast q, ← zpow_natCast (q ^ ((m₀ : ℤ) + 1)),
        ← zpow_mul, ← zpow_neg, ← zpow_neg, ← zpow_add₀ hq]
      congr 1
      have hdiv : ((k * (k - 1) / 2 : ℕ) : ℤ) + ((m₀ : ℤ) + 1) * (k : ℤ) =
          (k : ℤ) * (2 * (m₀ : ℤ) + (k : ℤ) + 1) / 2 := by
        have hk2 : ((k * (k - 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) / 2 := by
          rcases Nat.even_mul_pred_self k with ⟨t, ht⟩
          rw [ht, ← two_mul, Nat.mul_div_right t two_pos]
          have hzt : (k : ℤ) * ((k : ℤ) - 1) = 2 * (t : ℤ) := by
            cases k with
            | zero =>
              have ht0 : t = 0 := by omega
              subst ht0
              simp
            | succ k =>
              have ht' : (k + 1) * k = 2 * t := by simpa [two_mul] using ht
              have hcast : ((k + 1) * k : ℤ) = 2 * (t : ℤ) := by exact_mod_cast ht'
              simpa [Nat.cast_add, Nat.cast_one] using hcast
          rw [hzt, Int.mul_ediv_cancel_left _ (by norm_num)]
        have hkm : (2 : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) / 2 + ((m₀ : ℤ) + 1) * k) =
            (k : ℤ) * (2 * (m₀ : ℤ) + (k : ℤ) + 1) := by
          have h2div : 2 ∣ (k : ℤ) * ((k : ℤ) - 1) := by
            rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · push_cast
              exact ⟨(t : ℤ) * (2 * (t : ℤ) - 1), by ring⟩
            · push_cast
              exact ⟨(2 * (t : ℤ) + 1) * (t : ℤ), by ring⟩
          rw [mul_add, Int.mul_ediv_cancel' h2div]
          ring
        rw [hk2, ← hkm, Int.mul_ediv_cancel_left _ (by norm_num)]
      calc
        -(((k * (k - 1) / 2 : ℕ) : ℤ)) + -(((m₀ : ℤ) + 1) * (k : ℤ))
            = -(((k * (k - 1) / 2 : ℕ) : ℤ) + ((m₀ : ℤ) + 1) * (k : ℤ)) := by ring
        _ = -((k : ℤ) * (2 * (m₀ : ℤ) + (k : ℤ) + 1) / 2) := by rw [hdiv]
    have huinv : (q ^ ((m₀ : ℤ) + 1) * u)⁻¹ ^ k = (q ^ ((m₀ : ℤ) + 1))⁻¹ ^ k * u ^ (-(k : ℤ)) := by
      rw [mul_inv, mul_pow]
      congr 1
      rw [inv_pow, ← zpow_natCast u k, ← zpow_neg]
    rw [ellipticQPochhammer_add, hcancel, hinv, huinv, Nat.add_sub_cancel_left]
    have hreord : (-1 : ℂ) ^ k * ((q ^ ((m₀ : ℤ) + 1))⁻¹ ^ k * u ^ (-(k : ℤ))) *
          q⁻¹ ^ (k * (k - 1) / 2) *
          (ellipticQPochhammer (q * u) p q m₀ *
            ellipticQPochhammer (q ^ ((m₀ : ℤ) + 1) * u) p q k) *
          ellipticQPochhammer (q ^ (-(m₀ : ℤ)) * u⁻¹) p q d =
        (-1 : ℂ) ^ (k : ℤ) * u ^ (-(k : ℤ)) *
          (q⁻¹ ^ (k * (k - 1) / 2) * (q ^ ((m₀ : ℤ) + 1))⁻¹ ^ k) *
          (ellipticQPochhammer (q * u) p q m₀ *
            ellipticQPochhammer (q ^ m₀ * (q * u)) p q k) *
          ellipticQPochhammer (q ^ (-(m₀ : ℤ)) * u⁻¹) p q d := by
      rw [hpow, zpow_natCast]
      ring
    calc
      ellipticQPochhammer (q * u) p q m₀ *
          ((-1 : ℂ) ^ k * ((q ^ ((m₀ : ℤ) + 1))⁻¹ ^ k * u ^ (-(k : ℤ))) *
              q⁻¹ ^ (k * (k - 1) / 2) *
            ellipticQPochhammer (q ^ ((m₀ : ℤ) + 1) * u) p q k *
            ellipticQPochhammer (q ^ (-(m₀ : ℤ)) * u⁻¹) p q d)
          = (-1 : ℂ) ^ k * ((q ^ ((m₀ : ℤ) + 1))⁻¹ ^ k * u ^ (-(k : ℤ))) *
              q⁻¹ ^ (k * (k - 1) / 2) *
              (ellipticQPochhammer (q * u) p q m₀ *
                ellipticQPochhammer (q ^ ((m₀ : ℤ) + 1) * u) p q k) *
              ellipticQPochhammer (q ^ (-(m₀ : ℤ)) * u⁻¹) p q d := by ring
      _ = _ := by rw [hreord, hqexp, ← ellipticQPochhammer_add]
  rcases le_or_gt 0 s with hs | hs
  · lift s to ℕ using hs
    have hms : ((m : ℤ) + (s : ℤ)).toNat = m + s := by omega
    have hns : ((n : ℤ) - (s : ℤ)).toNat = n - s := by omega
    rw [hms, hns]
    exact aux m n s (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, s = -(k : ℤ) := ⟨(-s).toNat, by omega⟩
    set m' := ((m : ℤ) + -(k : ℤ)).toNat
    set n' := ((n : ℤ) - -(k : ℤ)).toNat
    have hm' : m' + k = m := by omega
    have hn' : n' - k = n := by omega
    have h := aux m' n' k (by omega)
    rw [hm', hn'] at h
    have hm_neg : -((m : ℤ) + -(k : ℤ)) = -(m' : ℤ) := by omega
    have hexp_eq : -(-(k : ℤ) * (2 * (m : ℤ) + -(k : ℤ) + 1) / 2) =
        ((k : ℤ) * (2 * (m' : ℤ) + (k : ℤ) + 1) / 2) := by
      have hm_cast : (m' : ℤ) = (m : ℤ) - (k : ℤ) := by omega
      rw [hm_cast]
      have hnum_eq : -(k : ℤ) * (2 * (m : ℤ) + -(k : ℤ) + 1) =
          -((k : ℤ) * (2 * ((m : ℤ) - (k : ℤ)) + (k : ℤ) + 1)) := by ring
      have h2div : (2 : ℤ) ∣ (k : ℤ) * (2 * ((m : ℤ) - (k : ℤ)) + (k : ℤ) + 1) := by
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · push_cast
          exact ⟨(t : ℤ) * (2 * ((m : ℤ) - ((t : ℤ) + (t : ℤ))) + ((t : ℤ) + (t : ℤ)) + 1),
            by ring⟩
        · push_cast
          exact ⟨(2 * (t : ℤ) + 1) * ((m : ℤ) - (2 * (t : ℤ) + 1) + (t : ℤ) + 1), by ring⟩
      rw [hnum_eq, Int.neg_ediv_of_dvd h2div, neg_neg]
    rw [hm_neg, hexp_eq, neg_neg]
    have hsign : (-1 : ℂ) ^ (-(k : ℤ)) * (-1 : ℂ) ^ (k : ℤ) = 1 := by
      rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), neg_add_cancel, zpow_zero]
    have hu_cancel : u ^ (k : ℤ) * u ^ (-(k : ℤ)) = 1 := by
      rw [← zpow_add₀ hu, add_neg_cancel, zpow_zero]
    have hq_cancel : q ^ ((k : ℤ) * (2 * (m' : ℤ) + (k : ℤ) + 1) / 2) *
        q ^ (-((k : ℤ) * (2 * (m' : ℤ) + (k : ℤ) + 1) / 2)) = 1 := by
      rw [← zpow_add₀ hq, add_neg_cancel, zpow_zero]
    calc
      ellipticQPochhammer (q * u) p q m * ellipticQPochhammer (q ^ (-(m' : ℤ)) * u⁻¹) p q n
          = (-1 : ℂ) ^ (-(k : ℤ)) * u ^ (k : ℤ) *
              q ^ ((k : ℤ) * (2 * (m' : ℤ) + (k : ℤ) + 1) / 2) *
              ((-1 : ℂ) ^ (k : ℤ) * u ^ (-(k : ℤ)) *
                q ^ (-((k : ℤ) * (2 * (m' : ℤ) + (k : ℤ) + 1) / 2)) *
                ellipticQPochhammer (q * u) p q m *
                ellipticQPochhammer (q ^ (-(m' : ℤ)) * u⁻¹) p q n) := by
            have hconst : (-1 : ℂ) ^ (-(k : ℤ)) * u ^ (k : ℤ) *
                q ^ ((k : ℤ) * (2 * (m' : ℤ) + (k : ℤ) + 1) / 2) *
                ((-1 : ℂ) ^ (k : ℤ) * u ^ (-(k : ℤ)) *
                  q ^ (-((k : ℤ) * (2 * (m' : ℤ) + (k : ℤ) + 1) / 2))) = 1 := by
              calc
                _ = ((-1 : ℂ) ^ (-(k : ℤ)) * (-1 : ℂ) ^ (k : ℤ)) *
                      (u ^ (k : ℤ) * u ^ (-(k : ℤ))) *
                      (q ^ ((k : ℤ) * (2 * (m' : ℤ) + (k : ℤ) + 1) / 2) *
                        q ^ (-((k : ℤ) * (2 * (m' : ℤ) + (k : ℤ) + 1) / 2))) := by ring
                _ = 1 := by rw [hsign, hu_cancel, hq_cancel, one_mul, one_mul]
            rw [← mul_assoc, ← mul_assoc, hconst, one_mul]
      _ = (-1 : ℂ) ^ (-(k : ℤ)) * u ^ (k : ℤ) *
            q ^ ((k : ℤ) * (2 * (m' : ℤ) + (k : ℤ) + 1) / 2) *
            (ellipticQPochhammer (q * u) p q m' *
              ellipticQPochhammer (q ^ (-((m' : ℤ) + (k : ℤ))) * u⁻¹) p q n') := by rw [← h]
      _ = (-1 : ℂ) ^ (-(k : ℤ)) * u ^ (k : ℤ) *
            q ^ ((k : ℤ) * (2 * (m' : ℤ) + (k : ℤ) + 1) / 2) *
            (ellipticQPochhammer (q * u) p q m' *
              ellipticQPochhammer (q ^ (-(m : ℤ)) * u⁻¹) p q n') := by
            rw [← Nat.cast_add, hm']
      _ = _ := by ring

/-- Elliptic ratio reflection identity, eliminating the theta inversion prefactors between the
`t`-shifted numerator and unshifted denominator. -/
theorem ellipticQPochhammer_ratio_reflect {t u p q : ℂ} (ht : t ≠ 0) (hu : u ≠ 0) (hq : q ≠ 0)
    {m n : ℕ} {s : ℤ} (hm : 0 ≤ (m : ℤ) + s) (hn : 0 ≤ (n : ℤ) - s) :
    (ellipticQPochhammer (t * q * u) p q m *
        ellipticQPochhammer (t⁻¹ * q ^ (-((m : ℤ) + s)) * u⁻¹) p q n) /
      (ellipticQPochhammer (q * u) p q m *
        ellipticQPochhammer (q ^ (-((m : ℤ) + s)) * u⁻¹) p q n) =
      t ^ (-s) *
        ((ellipticQPochhammer (t * q * u) p q ((m : ℤ) + s).toNat *
            ellipticQPochhammer (t⁻¹ * q ^ (-(m : ℤ)) * u⁻¹) p q ((n : ℤ) - s).toNat) /
          (ellipticQPochhammer (q * u) p q ((m : ℤ) + s).toNat *
            ellipticQPochhammer (q ^ (-(m : ℤ)) * u⁻¹) p q ((n : ℤ) - s).toNat)) := by
  have hnum := ellipticQPochhammer_reflect_mul (u := t * u) (p := p) (mul_ne_zero ht hu) hq hm hn
  have hden := ellipticQPochhammer_reflect_mul (u := u) (p := p) hu hq hm hn
  have hrw1 : q * (t * u) = t * q * u := by ring
  have hrw2 : q ^ (-((m : ℤ) + s)) * (t * u)⁻¹ = t⁻¹ * q ^ (-((m : ℤ) + s)) * u⁻¹ := by
    rw [mul_inv]
    ring
  have hrw3 : q ^ (-(m : ℤ)) * (t * u)⁻¹ = t⁻¹ * q ^ (-(m : ℤ)) * u⁻¹ := by
    rw [mul_inv]
    ring
  rw [hrw1, hrw2, hrw3] at hnum
  have hc : (-1 : ℂ) ^ s * u ^ (-s) * q ^ (-(s * (2 * (m : ℤ) + s + 1) / 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zpow_ne_zero s (neg_ne_zero.mpr one_ne_zero)) (zpow_ne_zero (-s) hu))
      (zpow_ne_zero _ hq)
  have htu : (t * u) ^ (-s) = t ^ (-s) * u ^ (-s) := mul_zpow t u (-s)
  rw [htu] at hnum
  rw [hnum, hden]
  have hnum' : (-1 : ℂ) ^ s * (t ^ (-s) * u ^ (-s)) * q ^ (-(s * (2 * (m : ℤ) + s + 1) / 2)) *
      ellipticQPochhammer (t * q * u) p q ((m : ℤ) + s).toNat *
      ellipticQPochhammer (t⁻¹ * q ^ (-(m : ℤ)) * u⁻¹) p q ((n : ℤ) - s).toNat =
      ((-1 : ℂ) ^ s * u ^ (-s) * q ^ (-(s * (2 * (m : ℤ) + s + 1) / 2))) *
        (t ^ (-s) * (ellipticQPochhammer (t * q * u) p q ((m : ℤ) + s).toNat *
          ellipticQPochhammer (t⁻¹ * q ^ (-(m : ℤ)) * u⁻¹) p q ((n : ℤ) - s).toNat)) := by
    ring
  have hden' : (-1 : ℂ) ^ s * u ^ (-s) * q ^ (-(s * (2 * (m : ℤ) + s + 1) / 2)) *
      ellipticQPochhammer (q * u) p q ((m : ℤ) + s).toNat *
      ellipticQPochhammer (q ^ (-(m : ℤ)) * u⁻¹) p q ((n : ℤ) - s).toNat =
      ((-1 : ℂ) ^ s * u ^ (-s) * q ^ (-(s * (2 * (m : ℤ) + s + 1) / 2))) *
        (ellipticQPochhammer (q * u) p q ((m : ℤ) + s).toNat *
          ellipticQPochhammer (q ^ (-(m : ℤ)) * u⁻¹) p q ((n : ℤ) - s).toNat) := by
    ring
  rw [hnum', hden', mul_div_mul_left _ _ hc, mul_div_assoc']

/-- Ratio inversion symmetry for `ellipticQPochhammer` under `z ↦ q ^ (-(k - 1 : ℤ)) * z⁻¹`. -/
theorem ellipticQPochhammer_div_inv {a z p q : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) (hq : q ≠ 0)
    (k : ℕ) :
    ellipticQPochhammer (q ^ (-(k - 1 : ℤ)) * (a * z)⁻¹) p q k /
        ellipticQPochhammer (q ^ (-(k - 1 : ℤ)) * z⁻¹) p q k =
      a⁻¹ ^ k * (ellipticQPochhammer (a * z) p q k / ellipticQPochhammer z p q k) := by
  rw [ellipticQPochhammer_inv hq (mul_ne_zero ha hz) k, ellipticQPochhammer_inv hq hz k]
  have hc : (-1 : ℂ) ^ k * z⁻¹ ^ k * q⁻¹ ^ (k * (k - 1) / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero k (inv_ne_zero hz))) (pow_ne_zero _ (inv_ne_zero hq))
  have hpow : (a * z)⁻¹ ^ k = a⁻¹ ^ k * z⁻¹ ^ k := by rw [mul_inv, mul_pow]
  rw [hpow]
  have hnum : (-1 : ℂ) ^ k * (a⁻¹ ^ k * z⁻¹ ^ k) * q⁻¹ ^ (k * (k - 1) / 2) *
      ellipticQPochhammer (a * z) p q k =
      ((-1 : ℂ) ^ k * z⁻¹ ^ k * q⁻¹ ^ (k * (k - 1) / 2)) *
        (a⁻¹ ^ k * ellipticQPochhammer (a * z) p q k) := by
    ring
  rw [hnum, mul_div_mul_left _ _ hc, mul_div_assoc']

end Complex

end Papers.arxiv_2303_07350
