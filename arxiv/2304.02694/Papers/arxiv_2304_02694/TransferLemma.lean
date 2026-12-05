module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, Robert
   Troeger, "Zeros Transfer For Recursively defined Polynomials", arXiv:2304.02694,
   https://arxiv.org/abs/2304.02694v1, DOI: https://doi.org/10.1007/s40993-023-00480-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02694.GeneratingSeries

/-!
# Fundamental Transfer Lemma and Low-Degree Characterizations

Algebraic transfer identities between the general recursively defined polynomials $P_n^{g,h}(X)$
and the Volterra convolution polynomials $Q_n^g(X)$—including the full-range power-series
coefficient comparison, the cleared-$x$ sign-transfer identity, the Fundamental Transfer Lemma
over arbitrary fields and over $\mathbb{C}$, the companion difference-sum representation,
singularity-free `divX` transfer identities valid at $x = 0$ and $y = 0$, and low-degree
($n = 1, 2, 3$) closed forms and sign characterizations—from B. Heim, M. Neuhauser, and R. Tröger,
*Zeros Transfer For Recursively defined Polynomials* (`arXiv:2304.02694v1`,
`HNT_2023_Transfer_04042023.tex`).

## Main declarations
- Fundamental transfer identities:
  `eval_recPoly_eq_sum_range_field`, `vorzeichen_field`, `vorzeichen`,
  `fundamental_transfer_field`, `fundamental_transfer`,
  `divX_fundamental_transfer_field`, `divX_fundamental_transfer_diag_field`,
  `mul_eval_recPoly_sub_eval_volterraPoly`,
  `natCast_mul_eval_hereditaryPoly_sub_eval_volterraPoly`,
  `divX_fundamental_transfer_lhs_eq_sum_sub_field`,
  `fundamental_transfer_lhs_eq_sum_sub_field`, `fundamental_transfer_lhs_eq_sum_sub`.
- Low-degree ($n = 1, 2, 3$) formulas and Volterra sign characterizations:
  `C_mul_recPoly_two_eq_volterraPoly_two`, `mul_eval_recPoly_two`,
  `fundamental_transfer_two`, `volterraPoly_three_of_isNormalizedArith`,
  `eval_volterraPoly_three_neg_apply_two`, `forall_alternating_eval_volterraPoly_two_pos_iff`,
  `forall_eval_volterraPoly_two_neg_iff`, `gt_apply_two_of_volterraPoly_three_neg`.

## Source correspondence
Source file: `HNT_2023_Transfer_04042023.tex`
(`arXiv:2304.02694v1`):
- Section 1.3, Lemma 1.6 (`\label{uebertragung}`, `\eqref{ineq:uebertragung}`, companion sum on
  line 667, and `\eqref{Vorzeichen}` on lines 674–678) together with Section 2.1 (lines 714–765,
  including line 753): `eval_recPoly_eq_sum_range_field`, `vorzeichen_field`, `vorzeichen`,
  `fundamental_transfer_field`, `fundamental_transfer`,
  `divX_fundamental_transfer_field`, `divX_fundamental_transfer_diag_field`,
  `mul_eval_recPoly_sub_eval_volterraPoly`,
  `natCast_mul_eval_hereditaryPoly_sub_eval_volterraPoly`,
  `divX_fundamental_transfer_lhs_eq_sum_sub_field`,
  `fundamental_transfer_lhs_eq_sum_sub_field`, `fundamental_transfer_lhs_eq_sum_sub`.
- Section 2, low-degree base cases for $n = 1, 2$ (lines 685–701):
  `C_mul_recPoly_two_eq_volterraPoly_two`, `mul_eval_recPoly_two`,
  `fundamental_transfer_two`, `forall_alternating_eval_volterraPoly_two_pos_iff`,
  `forall_eval_volterraPoly_two_neg_iff`, `volterraPoly_three_of_isNormalizedArith`,
  `eval_volterraPoly_three_neg_apply_two`, `gt_apply_two_of_volterraPoly_three_neg`.

## Formalization Notes
None.
-/

public section

open Polynomial
open scoped Polynomial PowerSeries

namespace Papers.arxiv_2304_02694

/-! ### Fundamental transfer lemma and companion identities -/

section TransferIdentities
variable {K : Type*} [Field K]

/-- Full-range convolution expansion of `P_n^{g,h}(y)` in terms of `P_k^{g,h}(y)` and
`Q_{n-k}^g(x)` over any field `K`, valid whenever `y ≠ 0` and `h k ≠ 0` for `1 ≤ k ≤ n`
(extending `h` by `0` at `k = 0`). -/
theorem eval_recPoly_eq_sum_range_field (g : ℕ → K) {h : ℕ → K} (x : K) {y : K} (hy : y ≠ 0)
    {n : ℕ} (hh : ∀ k, 1 ≤ k → k ≤ n → h k ≠ 0) :
    (recPoly g h n).eval y =
      ∑ k ∈ Finset.range (n + 1),
        (1 - x * (if k = 0 then 0 else h k) / y) * (recPoly g h k).eval y *
          (volterraPoly g (n - k)).eval x := by
  let h' : ℕ → K := fun k ↦ if k ≤ n then h k else 1
  have hh' : ∀ m, 1 ≤ m → h' m ≠ 0 := by
    intro m hm
    by_cases hmn : m ≤ n
    · simp only [h', hmn, ↓reduceIte]
      exact hh m hm hmn
    · simp only [h', hmn, ↓reduceIte]
      exact one_ne_zero
  have hcongr : ∀ k ≤ n, recPoly g h' k = recPoly g h k := fun k hk ↦
    recPoly_congr (fun _ _ _ ↦ rfl) fun _ _ hjk ↦ ite_eq_left (hjk.trans hk)
  let F : K⟦X⟧ :=
    PowerSeries.mk fun k ↦
      (1 - x * (if k = 0 then 0 else h' k) / y) * (recPoly g h' k).eval y
  have hF : (1 - PowerSeries.C x * arithSeries g) * recPolySeries g h' y = F :=
    one_sub_C_mul_arithSeries_mul_recPolySeries g x hy hh'
  have hser : recPolySeries g h' y = F * volterraSeries g x := by
    calc recPolySeries g h' y
        = 1 * recPolySeries g h' y := (one_mul _).symm
      _ = volterraSeries g x * (1 - PowerSeries.C x * arithSeries g) *
            recPolySeries g h' y := by
          rw [volterraSeries_mul_one_sub_C_mul_arithSeries]
      _ = volterraSeries g x * F := by rw [mul_assoc, hF]
      _ = F * volterraSeries g x := mul_comm _ _
  have hcoeff := congrArg (PowerSeries.coeff n) hser
  rw [coeff_recPolySeries, hcongr n le_rfl, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i F * PowerSeries.coeff j (volterraSeries g x))] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_mk, coeff_volterraSeries, hcongr k hkn]
  simp only [h', hkn, ↓reduceIte]

/-- Cleared-`x` transfer identity over any field `K`: for `1 ≤ n`, `y ≠ 0`, and `h k ≠ 0` on
`1 ≤ k ≤ n`,
$$\frac{x\, h(n)}{y} P_n^{g,h}(y) - Q_n^g(x)
  = \sum_{k=1}^{n-1} \left(1 - \frac{x\, h(k)}{y}\right) P_k^{g,h}(y)\, Q_{n-k}^g(x).$$ -/
theorem vorzeichen_field (g : ℕ → K) {h : ℕ → K} (x : K) {y : K} (hy : y ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (hh : ∀ k, 1 ≤ k → k ≤ n → h k ≠ 0) :
    (x * h n / y) * (recPoly g h n).eval y - (volterraPoly g n).eval x =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (1 - x * h k / y) * (recPoly g h k).eval y * (volterraPoly g (n - k)).eval x := by
  have hev := eval_recPoly_eq_sum_range_field g x hy hh
  have hrange : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 (n - 1) := by simp
  have hn_ne : n ≠ 0 := by omega
  rw [Finset.sum_range_succ, hrange, Finset.sum_insert h0not] at hev
  simp only [↓reduceIte, mul_zero, zero_div, sub_zero, one_mul, recPoly_zero, eval_one,
    Nat.sub_zero, hn_ne, Nat.sub_self, volterraPoly_zero] at hev
  have hsum :
      (∑ k ∈ Finset.Icc 1 (n - 1),
          (1 - x * (if k = 0 then 0 else h k) / y) * (recPoly g h k).eval y *
            (volterraPoly g (n - k)).eval x) =
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (1 - x * h k / y) * (recPoly g h k).eval y * (volterraPoly g (n - k)).eval x := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    rw [ite_eq_right hk0]
  rw [hsum] at hev
  calc (x * h n / y) * (recPoly g h n).eval y - (volterraPoly g n).eval x
      = (recPoly g h n).eval y -
          (1 - x * h n / y) * (recPoly g h n).eval y * 1 - (volterraPoly g n).eval x := by ring
    _ = ∑ k ∈ Finset.Icc 1 (n - 1),
          (1 - x * h k / y) * (recPoly g h k).eval y * (volterraPoly g (n - k)).eval x := by
        nth_rw 1 [hev]; ring

/-- Fundamental transfer identity over any field `K`: for `1 ≤ n`, `x ≠ 0`, `y ≠ 0`, and
`h k ≠ 0` on `1 ≤ k ≤ n`,
$$\frac{h(n)}{y} P_n^{g,h}(y) - \frac{1}{x} Q_n^g(x)
  = \sum_{k=1}^{n-1} \left(\frac{1}{x} - \frac{h(k)}{y}\right) P_k^{g,h}(y)\, Q_{n-k}^g(x).$$ -/
theorem fundamental_transfer_field (g : ℕ → K) {h : ℕ → K} {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (hh : ∀ k, 1 ≤ k → k ≤ n → h k ≠ 0) :
    (h n / y) * (recPoly g h n).eval y - (1 / x) * (volterraPoly g n).eval x =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (1 / x - h k / y) * (recPoly g h k).eval y * (volterraPoly g (n - k)).eval x := by
  have hv := congrArg (fun t ↦ (1 / x) * t) (vorzeichen_field g x hy hn hh)
  have hlhs :
      (1 / x) * ((x * h n / y) * (recPoly g h n).eval y - (volterraPoly g n).eval x) =
        (h n / y) * (recPoly g h n).eval y - (1 / x) * (volterraPoly g n).eval x := by
    field_simp
  rw [hlhs, Finset.mul_sum] at hv
  rw [hv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfactor : (1 / x) * (1 - x * h k / y) = 1 / x - h k / y := by
    field_simp
  rw [← mul_assoc, ← mul_assoc, hfactor]

/-- Singularity-free `divX` form of the fundamental transfer identity over any field `K`, valid for
all `x, y : K` (including `x = 0` and `y = 0`) when `1 ≤ n` and `h k ≠ 0` on `1 ≤ k ≤ n`:
$$h(n)\, (P_n^{g,h} / X)(y) - (Q_n^g / X)(x)
  = \sum_{k=1}^{n-1} (y - x\, h(k))\, (P_k^{g,h} / X)(y)\, (Q_{n-k}^g / X)(x).$$ -/
theorem divX_fundamental_transfer_field (g : ℕ → K) {h : ℕ → K} (x y : K) {n : ℕ} (hn : 1 ≤ n)
    (hh : ∀ k, 1 ≤ k → k ≤ n → h k ≠ 0) :
    h n * (recPoly g h n).divX.eval y - (volterraPoly g n).divX.eval x =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (y - x * h k) * (recPoly g h k).divX.eval y * (volterraPoly g (n - k)).divX.eval x := by
  have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn_not : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  by_cases hy : y = 0
  · subst hy
    rw [eval_zero_divX_recPoly_of_pos g h hn, mul_div_cancel₀ _ (hh n hn le_rfl),
      divX_volterraPoly_of_pos g hn, eval_finsetSum, hIcc, Finset.sum_insert hn_not]
    simp only [Nat.sub_self, volterraPoly_zero, mul_one, eval_C]
    have hsub :
        g n - (g n + ∑ k ∈ Finset.Icc 1 (n - 1), (C (g k) * volterraPoly g (n - k)).eval x) =
          -∑ k ∈ Finset.Icc 1 (n - 1), g k * (volterraPoly g (n - k)).eval x := by
      have hs :
          (∑ k ∈ Finset.Icc 1 (n - 1), (C (g k) * volterraPoly g (n - k)).eval x) =
            ∑ k ∈ Finset.Icc 1 (n - 1), g k * (volterraPoly g (n - k)).eval x :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [eval_mul, eval_C]
      rw [hs]; ring
    rw [hsub, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hnk1 : 1 ≤ n - k := by omega
    have hX := congrArg (eval x) (X_mul_divX_recPoly g (fun _ ↦ (1 : K)) hnk1)
    rw [eval_mul, eval_X, ← volterraPoly_def] at hX
    rw [eval_zero_divX_recPoly_of_pos g h hk1, zero_sub]
    symm
    calc -(x * h k) * (g k / h k) * (volterraPoly g (n - k)).divX.eval x
        = -(h k * (g k / h k)) * (x * (volterraPoly g (n - k)).divX.eval x) := by ring
      _ = -(g k * (volterraPoly g (n - k)).eval x) := by
          rw [mul_div_cancel₀ _ (hh k hk1 (by omega)), hX, neg_mul]
  · by_cases hx : x = 0
    · subst hx
      rw [divX_recPoly_of_pos g h hn, eval_mul, eval_C, ← mul_assoc,
        mul_one_div_cancel (hh n hn le_rfl), one_mul, eval_finsetSum, hIcc,
        Finset.sum_insert hn_not, volterraPoly_def, eval_zero_divX_recPoly_of_pos g _ hn, div_one]
      simp only [Nat.sub_self, recPoly_zero, mul_one, eval_C]
      have hlhs :
          g n + (∑ k ∈ Finset.Icc 1 (n - 1), (C (g k) * recPoly g h (n - k)).eval y) - g n =
            ∑ k ∈ Finset.Icc 1 (n - 1), g k * (recPoly g h (n - k)).eval y := by
        rw [add_sub_cancel_left]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [eval_mul, eval_C]
      rw [hlhs]
      symm
      refine Finset.sum_bij (fun k _ ↦ n - k)
        (fun k hk ↦ by
          obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun a ha b hb hab ↦ by
          obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp ha
          obtain ⟨hb1, hbn⟩ := Finset.mem_Icc.mp hb
          omega)
        (fun j hj ↦ by
          obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
          exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun k hk ↦ ?_)
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      have hnk1 : 1 ≤ n - k := by omega
      have hY := congrArg (eval y) (X_mul_divX_recPoly g h hk1)
      rw [eval_mul, eval_X] at hY
      rw [volterraPoly_def, eval_zero_divX_recPoly_of_pos g _ hnk1, div_one, zero_mul, sub_zero,
        hY, mul_comm, Nat.sub_sub_self (by omega)]
    · rw [eval_divX_recPoly_eq_div g h hn hy, eval_divX_volterraPoly_eq_div g hn hx]
      have hft := fundamental_transfer_field g hx hy hn hh
      have hlhs :
          h n * ((recPoly g h n).eval y / y) - (volterraPoly g n).eval x / x =
            (h n / y) * (recPoly g h n).eval y - (1 / x) * (volterraPoly g n).eval x := by
        ring
      rw [hlhs, hft]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      have hnk1 : 1 ≤ n - k := by omega
      rw [eval_divX_recPoly_eq_div g h hk1 hy, eval_divX_volterraPoly_eq_div g hnk1 hx]
      field_simp

/-- Diagonal (`x = y = z`) singularity-free `divX` transfer identity over any field `K`, valid for
all `z : K` including `z = 0` when `1 ≤ n` and `h k ≠ 0` on `1 ≤ k ≤ n`:
$$h(n)\, (P_n^{g,h} / X)(z) - (Q_n^g / X)(z)
  = \sum_{k=1}^{n-1} (1 - h(k))\, P_k^{g,h}(z)\, (Q_{n-k}^g / X)(z).$$ -/
theorem divX_fundamental_transfer_diag_field (g : ℕ → K) {h : ℕ → K} (z : K) {n : ℕ} (hn : 1 ≤ n)
    (hh : ∀ k, 1 ≤ k → k ≤ n → h k ≠ 0) :
    h n * (recPoly g h n).divX.eval z - (volterraPoly g n).divX.eval z =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (1 - h k) * (recPoly g h k).eval z * (volterraPoly g (n - k)).divX.eval z := by
  rw [divX_fundamental_transfer_field g z z hn hh]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
  have hZ := congrArg (eval z) (X_mul_divX_recPoly g h hk1)
  rw [eval_mul, eval_X] at hZ
  rw [← hZ]
  ring

/-- Diagonal (`x = y`) polynomial evaluation transfer identity over any field `K`, valid for all
`x : K` including `x = 0` when `1 ≤ n` and `h k ≠ 0` on `1 ≤ k ≤ n`:
$$h(n)\, P_n^{g,h}(x) - Q_n^g(x)
  = \sum_{k=1}^{n-1} (1 - h(k))\, P_k^{g,h}(x)\, Q_{n-k}^g(x).$$ -/
theorem mul_eval_recPoly_sub_eval_volterraPoly (g : ℕ → K) {h : ℕ → K} (x : K) {n : ℕ}
    (hn : 1 ≤ n) (hh : ∀ k, 1 ≤ k → k ≤ n → h k ≠ 0) :
    h n * (recPoly g h n).eval x - (volterraPoly g n).eval x =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (1 - h k) * (recPoly g h k).eval x * (volterraPoly g (n - k)).eval x := by
  have hdiag := congrArg (fun t ↦ x * t) (divX_fundamental_transfer_diag_field g x hn hh)
  have hP := congrArg (eval x) (X_mul_divX_recPoly g h hn)
  rw [eval_mul, eval_X] at hP
  have hQ := congrArg (eval x) (X_mul_divX_recPoly g (fun _ ↦ (1 : K)) hn)
  rw [eval_mul, eval_X, ← volterraPoly_def] at hQ
  have hlhs :
      x * (h n * (recPoly g h n).divX.eval x - (volterraPoly g n).divX.eval x) =
        h n * (recPoly g h n).eval x - (volterraPoly g n).eval x := by
    rw [mul_sub, mul_left_comm x (h n), hP, hQ]
  rw [hlhs, Finset.mul_sum] at hdiag
  rw [hdiag]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  have hnk1 : 1 ≤ n - k := by omega
  have hQk := congrArg (eval x) (X_mul_divX_recPoly g (fun _ ↦ (1 : K)) hnk1)
  rw [eval_mul, eval_X, ← volterraPoly_def] at hQk
  calc x * ((1 - h k) * (recPoly g h k).eval x * (volterraPoly g (n - k)).divX.eval x)
      = (1 - h k) * (recPoly g h k).eval x * (x * (volterraPoly g (n - k)).divX.eval x) := by ring
    _ = (1 - h k) * (recPoly g h k).eval x * (volterraPoly g (n - k)).eval x := by rw [hQk]

/-- Specialization of `mul_eval_recPoly_sub_eval_volterraPoly` to hereditary polynomials
`P_n^g(x)` over any characteristic-zero field (`1 ≤ n`), valid for all `x : K` including `x = 0`:
$$n\, P_n^g(x) - Q_n^g(x) = \sum_{k=1}^{n-1} (1 - k)\, P_k^g(x)\, Q_{n-k}^g(x).$$ -/
theorem natCast_mul_eval_hereditaryPoly_sub_eval_volterraPoly [CharZero K] (g : ℕ → K) (x : K)
    {n : ℕ} (hn : 1 ≤ n) :
    (n : K) * (hereditaryPoly g n).eval x - (volterraPoly g n).eval x =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (1 - (k : K)) * (hereditaryPoly g k).eval x * (volterraPoly g (n - k)).eval x := by
  simp only [hereditaryPoly_def]
  exact mul_eval_recPoly_sub_eval_volterraPoly g x hn fun k hk1 _ ↦
    Nat.cast_ne_zero.mpr (by omega)

/-- Singularity-free `divX` companion difference sum over any field `K`, valid for all `x, y : K`
when `1 ≤ n` and `h n ≠ 0`:
$$h(n)\, (P_n^{g,h} / X)(y) - (Q_n^g / X)(x)
  = \sum_{k=1}^{n-1} g(k)\, \bigl(P_{n-k}^{g,h}(y) - Q_{n-k}^g(x)\bigr).$$ -/
theorem divX_fundamental_transfer_lhs_eq_sum_sub_field (g : ℕ → K) {h : ℕ → K} (x y : K)
    {n : ℕ} (hn : 1 ≤ n) (hhn : h n ≠ 0) :
    h n * (recPoly g h n).divX.eval y - (volterraPoly g n).divX.eval x =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        g k * ((recPoly g h (n - k)).eval y - (volterraPoly g (n - k)).eval x) := by
  have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn_not : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [divX_recPoly_of_pos g h hn, eval_mul, eval_C, ← mul_assoc, mul_one_div_cancel hhn, one_mul,
    divX_volterraPoly_of_pos g hn, eval_finsetSum, eval_finsetSum, ← Finset.sum_sub_distrib, hIcc,
    Finset.sum_insert hn_not]
  simp only [Nat.sub_self, recPoly_zero, volterraPoly_zero, mul_one, eval_C, sub_self, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_mul, eval_C, ← mul_sub]

/-- Companion difference sum for the left-hand side of the fundamental transfer identity over any
field `K` (`1 ≤ n`, `x ≠ 0`, `y ≠ 0`, `h n ≠ 0`):
$$\frac{h(n)}{y} P_n^{g,h}(y) - \frac{1}{x} Q_n^g(x)
  = \sum_{k=1}^{n-1} g(k)\, \bigl(P_{n-k}^{g,h}(y) - Q_{n-k}^g(x)\bigr).$$ -/
theorem fundamental_transfer_lhs_eq_sum_sub_field (g : ℕ → K) {h : ℕ → K} {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) {n : ℕ} (hn : 1 ≤ n) (hhn : h n ≠ 0) :
    (h n / y) * (recPoly g h n).eval y - (1 / x) * (volterraPoly g n).eval x =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        g k * ((recPoly g h (n - k)).eval y - (volterraPoly g (n - k)).eval x) := by
  rw [← divX_fundamental_transfer_lhs_eq_sum_sub_field g x y hn hhn,
    eval_divX_recPoly_eq_div g h hn hy, eval_divX_volterraPoly_eq_div g hn hx]
  ring

end TransferIdentities

/-- Complex-analytic cleared-`x` transfer identity for real arithmetic functions `g, h : ℕ → ℝ`
with `h` positive-valued on positive integers (`1 ≤ n`, `y ≠ 0`):
$$\frac{x\, h(n)}{y} P_n^{g,h}(y) - Q_n^g(x)
  = \sum_{k=1}^{n-1} \left(1 - \frac{x\, h(k)}{y}\right) P_k^{g,h}(y)\, Q_{n-k}^g(x).$$ -/
theorem vorzeichen (g : ℕ → ℝ) {h : ℕ → ℝ} (hh : IsPosArith h) (x : ℂ) {y : ℂ} (hy : y ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    (x * (h n : ℂ) / y) * (recPoly (fun k ↦ (g k : ℂ)) (fun k ↦ (h k : ℂ)) n).eval y -
        (volterraPoly (fun k ↦ (g k : ℂ)) n).eval x =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (1 - x * (h k : ℂ) / y) *
          (recPoly (fun m ↦ (g m : ℂ)) (fun m ↦ (h m : ℂ)) k).eval y *
          (volterraPoly (fun m ↦ (g m : ℂ)) (n - k)).eval x :=
  vorzeichen_field (h := fun k ↦ (h k : ℂ)) (fun k ↦ (g k : ℂ)) x hy hn fun _ hk1 _ ↦
    Complex.ofReal_ne_zero.mpr (hh.ne_zero hk1)

/-- **Fundamental transfer lemma** over `ℂ` for real arithmetic functions `g, h : ℕ → ℝ` with `h`
positive-valued on positive integers (`1 ≤ n`, `x ≠ 0`, `y ≠ 0`):
$$\frac{h(n)}{y} P_n^{g,h}(y) - \frac{1}{x} Q_n^g(x)
  = \sum_{k=1}^{n-1} \left(\frac{1}{x} - \frac{h(k)}{y}\right) P_k^{g,h}(y)\, Q_{n-k}^g(x).$$ -/
theorem fundamental_transfer (g : ℕ → ℝ) {h : ℕ → ℝ} (hh : IsPosArith h) {x y : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ((h n : ℂ) / y) * (recPoly (fun k ↦ (g k : ℂ)) (fun k ↦ (h k : ℂ)) n).eval y -
        (1 / x) * (volterraPoly (fun k ↦ (g k : ℂ)) n).eval x =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (1 / x - (h k : ℂ) / y) *
          (recPoly (fun m ↦ (g m : ℂ)) (fun m ↦ (h m : ℂ)) k).eval y *
          (volterraPoly (fun m ↦ (g m : ℂ)) (n - k)).eval x :=
  fundamental_transfer_field (h := fun k ↦ (h k : ℂ)) (fun k ↦ (g k : ℂ)) hx hy hn fun _ hk1 _ ↦
    Complex.ofReal_ne_zero.mpr (hh.ne_zero hk1)

/-- Companion difference-sum representation of the left-hand side of `fundamental_transfer` over
`ℂ` for real arithmetic functions `g, h : ℕ → ℝ` with `IsPosArith h` (`1 ≤ n`, `x ≠ 0`,
`y ≠ 0`):
$$\frac{h(n)}{y} P_n^{g,h}(y) - \frac{1}{x} Q_n^g(x)
  = \sum_{k=1}^{n-1} g(k)\, \bigl(P_{n-k}^{g,h}(y) - Q_{n-k}^g(x)\bigr).$$ -/
theorem fundamental_transfer_lhs_eq_sum_sub (g : ℕ → ℝ) {h : ℕ → ℝ} (hh : IsPosArith h)
    {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ((h n : ℂ) / y) * (recPoly (fun k ↦ (g k : ℂ)) (fun k ↦ (h k : ℂ)) n).eval y -
        (1 / x) * (volterraPoly (fun k ↦ (g k : ℂ)) n).eval x =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (g k : ℂ) *
          ((recPoly (fun m ↦ (g m : ℂ)) (fun m ↦ (h m : ℂ)) (n - k)).eval y -
            (volterraPoly (fun m ↦ (g m : ℂ)) (n - k)).eval x) :=
  fundamental_transfer_lhs_eq_sum_sub_field (h := fun k ↦ (h k : ℂ)) (fun k ↦ (g k : ℂ)) hx hy hn
    (Complex.ofReal_ne_zero.mpr (hh.ne_zero hn))

/-! ### Low-degree ($n = 1, 2, 3$) formulas and Volterra sign characterizations -/

section LowDegreeField
variable {K : Type*} [Field K]

/-- At degree `2`, `C (h 2) * recPoly g h 2 = volterraPoly g 2` whenever `h 1 = 1` and
`h 2 ≠ 0`. -/
theorem C_mul_recPoly_two_eq_volterraPoly_two (g : ℕ → K) {h : ℕ → K}
    (hh1 : IsNormalizedArith h) (hh2 : h 2 ≠ 0) :
    C (h 2) * recPoly g h 2 = volterraPoly g 2 := by
  rw [recPoly_two, volterraPoly_two, isNormalizedArith_iff.mp hh1, div_one, ← mul_assoc,
    ← mul_assoc, ← C_mul, mul_one_div_cancel hh2, C_1, one_mul]

/-- Pointwise evaluation form of `C_mul_recPoly_two_eq_volterraPoly_two`:
`h 2 * P_2^{g,h}(x) = Q_2^g(x)` whenever `h 1 = 1` and `h 2 ≠ 0`. -/
theorem mul_eval_recPoly_two (g : ℕ → K) {h : ℕ → K} (hh1 : IsNormalizedArith h) (hh2 : h 2 ≠ 0)
    (x : K) :
    h 2 * (recPoly g h 2).eval x = (volterraPoly g 2).eval x := by
  have heq := congrArg (eval x) (C_mul_recPoly_two_eq_volterraPoly_two g hh1 hh2)
  rwa [eval_mul, eval_C] at heq

/-- At degree `2`, both sides of the fundamental transfer identity reduce to `y - x` whenever
`g` and `h` are normalized, `h 2 ≠ 0`, `x ≠ 0`, and `y ≠ 0`. -/
theorem fundamental_transfer_two {g h : ℕ → K} (hg : IsNormalizedArith g)
    (hh1 : IsNormalizedArith h) (hh2 : h 2 ≠ 0) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (h 2 / y) * (recPoly g h 2).eval y - (1 / x) * (volterraPoly g 2).eval x = y - x := by
  rw [eval_recPoly_two_of_isNormalizedArith hg hh1, volterraPoly_two_of_isNormalizedArith hg]
  simp only [eval_mul, eval_add, eval_X, eval_C]
  field_simp
  ring

/-- Closed form of the degree-`3` Volterra polynomial when `g` is normalized (`g 1 = 1`):
$$Q_3^g(X) = X \bigl(X^2 + 2\, g(2)\, X + g(3)\bigr).$$ -/
theorem volterraPoly_three_of_isNormalizedArith {g : ℕ → K} (hg : IsNormalizedArith g) :
    volterraPoly g 3 = X * (X ^ 2 + C (2 * g 2) * X + C (g 3)) := by
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [volterraPoly_succ g 2, hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  change X * (C (g 1) * volterraPoly g 2 + (C (g 2) * volterraPoly g 1 +
    C (g 3) * volterraPoly g 0)) = _
  rw [volterraPoly_two_of_isNormalizedArith hg, volterraPoly_one_of_isNormalizedArith hg,
    volterraPoly_zero, isNormalizedArith_iff.mp hg, C_1, one_mul, mul_one, C_mul, C_ofNat]
  ring

/-- Evaluating `Q_3^g` at `-g 2` when `g` is normalized gives `g 2 * (g 2 ^ 2 - g 3)`. -/
theorem eval_volterraPoly_three_neg_apply_two {g : ℕ → K} (hg : IsNormalizedArith g) :
    (volterraPoly g 3).eval (-g 2) = g 2 * (g 2 ^ 2 - g 3) := by
  rw [volterraPoly_three_of_isNormalizedArith hg]
  simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C]
  ring

end LowDegreeField

/-- Necessary and sufficient condition for `(-1)^2 Q_2^g(x) > 0` on `x < -κ` (`0 ≤ κ`) when `g`
is normalized: `g 2 ≤ κ`. -/
theorem forall_alternating_eval_volterraPoly_two_pos_iff {g : ℕ → ℝ} (hg : IsNormalizedArith g)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    (∀ x < -κ, 0 < (-1 : ℝ) ^ 2 * (volterraPoly g 2).eval x) ↔ g 2 ≤ κ := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hpos := h (-g 2) (by linarith)
    rw [volterraPoly_two_of_isNormalizedArith hg] at hpos
    simp only [eval_mul, eval_add, eval_X, eval_C, neg_add_cancel, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hle x hx
    rw [volterraPoly_two_of_isNormalizedArith hg]
    simp only [even_two, Even.neg_pow, one_pow, one_mul, eval_mul, eval_add, eval_X, eval_C]
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- Necessary and sufficient condition for `Q_2^g(x) < 0` on `(μ, 0)` (`μ < 0`) when `g` is
normalized: `-g 2 ≤ μ`. -/
theorem forall_eval_volterraPoly_two_neg_iff {g : ℕ → ℝ} (hg : IsNormalizedArith g) {μ : ℝ}
    (hμ : μ < 0) :
    (∀ x, μ < x → x < 0 → (volterraPoly g 2).eval x < 0) ↔ -g 2 ≤ μ := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    let x : ℝ := (μ + min (-g 2) 0) / 2
    have hmin_gt : μ < min (-g 2) 0 := lt_min hlt hμ
    have hmin_nonpos : min (-g 2) 0 ≤ 0 := min_le_right _ _
    have hmin_le : min (-g 2) 0 ≤ -g 2 := min_le_left _ _
    have hx_gt : μ < x := by dsimp [x]; linarith
    have hx_neg : x < 0 := by dsimp [x]; linarith
    have hx_g2 : x + g 2 < 0 := by dsimp [x]; linarith
    have hneg := h x hx_gt hx_neg
    rw [volterraPoly_two_of_isNormalizedArith hg, eval_mul, eval_add, eval_X, eval_C] at hneg
    exact absurd (mul_pos_of_neg_of_neg hx_neg hx_g2) (not_lt_of_gt hneg)
  · intro hle x hx_gt hx_neg
    rw [volterraPoly_two_of_isNormalizedArith hg, eval_mul, eval_add, eval_X, eval_C]
    exact mul_neg_of_neg_of_pos hx_neg (by linarith)

private lemma continuous_eval_poly (p : ℝ[X]) : Continuous fun x ↦ p.eval x := by
  have heq :
      (fun x ↦ p.eval x) = fun x ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i := by
    ext x
    exact eval_eq_sum_range x
  rw [heq]
  fun_prop

/-- Whenever `g` is normalized, `0 < g 2`, and `g 3 < g 2 ^ 2`, strict positivity of
`(-1)^3 Q_3^g(x)` for all `x < -κ` forces the strict bound `g 2 < κ`. -/
theorem gt_apply_two_of_volterraPoly_three_neg {g : ℕ → ℝ} (hg : IsNormalizedArith g)
    (hg2 : 0 < g 2) (hg3 : g 3 < g 2 ^ 2) {κ : ℝ}
    (hQ3 : ∀ x < -κ, 0 < (-1 : ℝ) ^ 3 * (volterraPoly g 3).eval x) :
    g 2 < κ := by
  by_contra hle
  push Not at hle
  have hev : 0 < (volterraPoly g 3).eval (-g 2) := by
    rw [eval_volterraPoly_three_neg_apply_two hg]
    exact mul_pos hg2 (sub_pos.mpr hg3)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (continuous_eval_poly (volterraPoly g 3)).continuousAt
      ((volterraPoly g 3).eval (-g 2)) hev
  let x : ℝ := -g 2 - δ / 2
  have hdist : dist x (-g 2) < δ := by
    rw [Real.dist_eq]
    have hsub : x - -g 2 = -(δ / 2) := by dsimp [x]; ring
    rw [hsub, abs_neg, abs_of_pos (half_pos hδ_pos)]
    linarith
  have hfx_dist := hδ hdist
  rw [Real.dist_eq] at hfx_dist
  have hfx_pos : 0 < (volterraPoly g 3).eval x := by linarith [(abs_lt.mp hfx_dist).1]
  have hx_lt : x < -κ := by dsimp [x]; linarith
  have hQ_pos := hQ3 x hx_lt
  have hpow : (-1 : ℝ) ^ 3 = -1 := by norm_num
  rw [hpow, neg_one_mul] at hQ_pos
  linarith

end Papers.arxiv_2304_02694
