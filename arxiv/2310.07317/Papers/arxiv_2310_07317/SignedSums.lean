module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Aicardi, "Fuss-Catalan
   Triangles", arXiv:2310.07317 (v2), https://arxiv.org/abs/2310.07317v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_2310_07317.TriangleFormula

/-!
# Signed Row Sums of Fuss–Catalan Triangles (`arXiv:2310.07317v2`, Section 3.2)

Formalization of Section 3.2 of Francesca Aicardi, *"Fuss-Catalan Triangles"*
(`arXiv:2310.07317v2`), concerning the alternating row sums
$$S^p_n = \sum_{k=0}^n (-1)^{n+k+1} T^p(n, k).$$

## Main declarations

- `signedSum`: alternating row sum $\sum_{k=0}^n (-1)^{n+k+1} T^p(n, k)$.
- `signedSum_zero`: evaluates `signedSum p 0 = -1` for every `p`, establishing the indexing
  slip in Section 3.2 (the paper prints $n \ge 0$ while listing $n = 1, \dots, 20$).
- `signedSum_one`, `signedSum_param_one`: closed formulas at $n = 1$ and $p = 1$.
- `signedSum_conv_raneyCatalan`, `signedSum_add_two_mul_conv_eq_raneyCatalan`: general
  convolution recurrence relating `signedSum p` to `Nat.raneyCatalan p` via
  $(2 G_p(X) - 1) (-S_p(X)) = G_p(X)$.
- `signedSum_two_add_two_mul_succ`: Fine-number recurrence (OEIS A000957)
  $S^2_n + 2 S^2_{n+1} = C_n$ for $p = 2$.
- `triangleRow`, `signedSumSeq`: linear-step dynamic program computing rows of $T^p$ via
  iterated partial sums, proved equal to `(List.range N).map (fun i ↦ signedSum p (i + 1))`.
- `signedSum_seq_1` .. `signedSum_seq_10`: exact verification of all ten 20-term sequences
  ($1 \le p \le 10$, $1 \le n \le 20$) listed in Section 3.2, plus `triangle_five_rows` for the
  $p = 5$ table ($0 \le n \le 10$) in Section 2.

## Formalization Notes

- Section 3.2 states $n \ge 0$ before printing the 20-term sequences starting at `1, ...`; in
  fact $n = 0$ evaluates to `-1` (`signedSum_zero`), and all ten printed sequences correspond to
  $1 \le n \le 20$ (`signedSum_seq_1` .. `signedSum_seq_10`).
- In the Section 2 $p = 5$ table, row $n = 10$ stops at $k = 9$ (omitting the diagonal zero
  $T^5(10, 10) = 0$).
-/

public section

namespace Papers.arxiv_2310_07317

open Finset PowerSeries

/-! ### Alternating Row Sums and General Generating-Function Recurrence -/

/-- Alternating row sum $\sum_{k=0}^n (-1)^{n+k+1} T^p(n, k)$. -/
def signedSum (p n : ℕ) : ℤ :=
  ∑ k ∈ range (n + 1), (-1 : ℤ) ^ (n + k + 1) * (fussCatalanTriangle p n k : ℤ)

/-- Unfolding definition of `signedSum`. -/
theorem signedSum_def (p n : ℕ) :
    signedSum p n =
      ∑ k ∈ range (n + 1), (-1 : ℤ) ^ (n + k + 1) * (fussCatalanTriangle p n k : ℤ) := by
  rfl

/-- At `n = 0`, `signedSum p 0 = -1` for every `p`. -/
@[simp]
theorem signedSum_zero (p : ℕ) : signedSum p 0 = -1 := by
  simp [signedSum_def]

/-- At `n = 1`, `signedSum p 1 = 1` for every `p`. -/
@[simp]
theorem signedSum_one (p : ℕ) : signedSum p 1 = 1 := by
  rw [signedSum_def, sum_range_succ, sum_range_one]
  simp

/-- For `p = 1`, `signedSum 1 n = (-1) ^ (n + 1)` for all `n`. -/
theorem signedSum_param_one (n : ℕ) : signedSum 1 n = (-1 : ℤ) ^ (n + 1) := by
  rw [signedSum_def, sum_eq_single 0]
  · simp
  · intro k hk hk0
    rw [fussCatalanTriangle_one_of_pos n (Nat.pos_of_ne_zero hk0), Nat.cast_zero, mul_zero]
  · simp

private lemma signedSum_eq_neg_coeff_geom {p : ℕ} (hp : 1 ≤ p) {n m : ℕ} (hmn : m ≤ n) :
    signedSum p m =
      -coeff m (∑ i ∈ range (n + 1),
          (-(X * ((raneyCatalanSeries p).map (Nat.castRingHom ℤ)) ^ (p - 1))) ^ i) := by
  let G : ℤ⟦X⟧ := (raneyCatalanSeries p).map (Nat.castRingHom ℤ)
  let U : ℤ⟦X⟧ := X * G ^ (p - 1)
  change signedSum p m = -coeff m (∑ i ∈ range (n + 1), (-U) ^ i)
  rw [map_sum]
  have hsub : range (m + 1) ⊆ range (n + 1) := fun i hi ↦ by
    rw [mem_range] at hi ⊢; omega
  have htrunc :
      ∑ i ∈ range (n + 1), coeff m ((-U) ^ i) =
        ∑ i ∈ range (m + 1), coeff m ((-U) ^ i) := by
    rw [← sum_subset hsub]
    intro i hi hni
    rw [mem_range] at hi hni
    have hpow : (-U) ^ i = X ^ i * (C ((-1 : ℤ) ^ i) * G ^ ((p - 1) * i)) := by
      dsimp only [U]
      rw [neg_eq_neg_one_mul, mul_pow, mul_pow, ← pow_mul]
      have hneg1 : (-1 : ℤ⟦X⟧) ^ i = C ((-1 : ℤ) ^ i) := by
        rw [map_pow, map_neg, map_one]
      rw [hneg1]
      ring
    rw [hpow, coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [htrunc, signedSum_def, ← sum_neg_distrib]
  refine sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_range] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ h; rw [mem_range] at hk₁ hk₂; omega
  · intro i hi; rw [mem_range] at hi; exact ⟨m - i, mem_range.mpr (by omega), by omega⟩
  · intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpow : (-U) ^ (m - k) =
        C ((-1 : ℤ) ^ (m - k)) * (X ^ (m - k) * G ^ ((p - 1) * (m - k))) := by
      dsimp only [U]
      rw [neg_eq_neg_one_mul, mul_pow, mul_pow, ← pow_mul]
      have hneg1 : (-1 : ℤ⟦X⟧) ^ (m - k) = C ((-1 : ℤ) ^ (m - k)) := by
        rw [map_pow, map_neg, map_one]
      rw [hneg1]
    rw [hpow, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by omega : m - k ≤ m),
      show m - (m - k) = k by omega, fussCatalanTriangle_eq_coeff_raneyCatalanSeries_pow hp hkm]
    have hcoeffG : coeff k (G ^ ((p - 1) * (m - k))) =
        ((coeff k ((raneyCatalanSeries p : ℕ⟦X⟧) ^ ((p - 1) * (m - k))) : ℕ) : ℤ) := by
      dsimp only [G]; rw [← map_pow, coeff_map]; rfl
    rw [hcoeffG]
    have hsign : (-1 : ℤ) ^ (m + k + 1) = -((-1 : ℤ) ^ (m - k)) := by
      have hm1 : (-1 : ℤ) ^ (m + k + 1) = -((-1 : ℤ) ^ (m + k)) := by
        rw [pow_succ]; ring
      have hpar : (-1 : ℤ) ^ (m + k) = (-1 : ℤ) ^ (m - k) := by
        rw [show m + k = (m - k) + 2 * k by omega, pow_add, pow_mul]
        norm_num
      rw [hm1, hpar]
    rw [hsign]
    ring

/-- Convolution identity for `signedSum p` and `Nat.raneyCatalan p`:
for all `p ≥ 1` and `n : ℕ`,
$$2 \sum_{i=0}^n A^p_i S^p_{n-i} - S^p_n = -A^p_n.$$ -/
theorem signedSum_conv_raneyCatalan {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    2 * ∑ i ∈ range (n + 1), (Nat.raneyCatalan p i : ℤ) * signedSum p (n - i) - signedSum p n =
      -(Nat.raneyCatalan p n : ℤ) := by
  let G : ℤ⟦X⟧ := (raneyCatalanSeries p).map (Nat.castRingHom ℤ)
  have hG : G = 1 + X * G ^ p := by
    simpa [G, map_add, map_mul, map_pow] using
      congrArg (map (Nat.castRingHom ℤ)) (raneyCatalanSeries_eq_one_add_X_mul_pow p)
  let U : ℤ⟦X⟧ := X * G ^ (p - 1)
  let Q : ℤ⟦X⟧ := ∑ i ∈ range (n + 1), (-U) ^ i
  have hGU : G * (1 - U) = 1 := by
    have hpow : G * U = X * G ^ p := by
      dsimp only [U]
      conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
      ring
    rw [mul_sub, mul_one, hpow]
    calc
      G - X * G ^ p = (1 + X * G ^ p) - X * G ^ p := by conv_lhs => lhs; rw [hG]
      _ = 1 := by ring
  have hgeom : (1 + U) * Q = 1 - (-U) ^ (n + 1) := by
    have hmg := mul_geom_sum (R := ℤ⟦X⟧) (-U) (n + 1)
    calc
      (1 + U) * Q = -((-U - 1) * ∑ i ∈ range (n + 1), (-U) ^ i) := by
        dsimp only [Q]; ring
      _ = -((-U) ^ (n + 1) - 1) := by rw [hmg]
      _ = 1 - (-U) ^ (n + 1) := by ring
  have hrel : (2 * G - 1) * Q = G - G * (-U) ^ (n + 1) := by
    have h2G : 2 * G - 1 = G * (1 + U) := by
      calc
        2 * G - 1 = 2 * G - G * (1 - U) := by rw [hGU]
        _ = G * (1 + U) := by ring
    rw [h2G, mul_assoc, hgeom, mul_sub, mul_one]
  have hcoeff := congrArg (coeff n) hrel
  have htail : coeff n (G * (-U) ^ (n + 1)) = 0 := by
    have hrew : G * (-U) ^ (n + 1) =
        X ^ (n + 1) * (G * C ((-1 : ℤ) ^ (n + 1)) * G ^ ((p - 1) * (n + 1))) := by
      dsimp only [U]
      rw [neg_eq_neg_one_mul, mul_pow, mul_pow, ← pow_mul]
      have hneg1 : (-1 : ℤ⟦X⟧) ^ (n + 1) = C ((-1 : ℤ) ^ (n + 1)) := by
        rw [map_pow, map_neg, map_one]
      rw [hneg1]
      ring
    rw [hrew, coeff_X_pow_mul', ite_eq_right (by omega)]
  have hQ_coeff : ∀ {m : ℕ}, m ≤ n → coeff m Q = -signedSum p m := fun {m} hm ↦ by
    have h := signedSum_eq_neg_coeff_geom hp hm
    dsimp only [Q, U, G]
    linarith
  have hlhs : coeff n ((2 * G - 1) * Q) =
      -(2 * ∑ i ∈ range (n + 1), (Nat.raneyCatalan p i : ℤ) * signedSum p (n - i) -
        signedSum p n) := by
    rw [sub_mul, one_mul, map_sub, two_mul, add_mul, map_add, coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ coeff x G * coeff y Q)]
    have hsumG : ∑ i ∈ range (n + 1), coeff i G * coeff (n - i) Q =
        -∑ i ∈ range (n + 1), (Nat.raneyCatalan p i : ℤ) * signedSum p (n - i) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hGi : coeff i G = (Nat.raneyCatalan p i : ℤ) := by simp [G, coeff_map]
      rw [hGi, hQ_coeff (by omega)]
      ring
    rw [hsumG, hQ_coeff le_rfl]
    ring
  have hrhs : coeff n (G - G * (-U) ^ (n + 1)) = (Nat.raneyCatalan p n : ℤ) := by
    rw [map_sub, htail, sub_zero]
    simp [G, coeff_map]
  rw [hlhs, hrhs] at hcoeff
  linarith

/-- For `p ≥ 1` and `n ≥ 1`, `signedSum p n` satisfies
$$S^p_n + 2 \sum_{i=1}^{n-1} A^p_i S^p_{n-i} = A^p_n.$$ -/
theorem signedSum_add_two_mul_conv_eq_raneyCatalan {p : ℕ} (hp : 1 ≤ p) {n : ℕ}
    (hn : 1 ≤ n) :
    signedSum p n +
        2 * ∑ i ∈ Icc 1 (n - 1), (Nat.raneyCatalan p i : ℤ) * signedSum p (n - i) =
      (Nat.raneyCatalan p n : ℤ) := by
  have h := signedSum_conv_raneyCatalan hp n
  have hsplit : range (n + 1) = insert 0 (insert n (Icc 1 (n - 1))) := by
    ext i
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.sub_self, Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty, mul_zero, add_zero,
      signedSum_one, Nat.raneyCatalan_def]
    norm_num
  · have h0_not : (0 : ℕ) ∉ insert n (Icc 1 (n - 1)) := by
      simp only [mem_insert, mem_Icc]; omega
    have hn_not : n ∉ Icc 1 (n - 1) := by
      simp only [mem_Icc]; omega
    rw [hsplit, sum_insert h0_not, sum_insert hn_not] at h
    simp only [Nat.raneyCatalan_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, Nat.sub_self,
      signedSum_zero, mul_neg, mul_one] at h
    linarith

/-- For `p = 2`, `signedSum 2` satisfies the Fine-number recurrence (OEIS A000957):
$S^2_n + 2 S^2_{n+1} = C_n$ for every $n \in \mathbb{N}$. -/
theorem signedSum_two_add_two_mul_succ (n : ℕ) :
    signedSum 2 n + 2 * signedSum 2 (n + 1) = (catalan n : ℤ) := by
  let G : ℤ⟦X⟧ := (raneyCatalanSeries 2).map (Nat.castRingHom ℤ)
  have hG : G = 1 + X * G ^ 2 := by
    simpa [G, map_add, map_mul, map_pow] using
      congrArg (map (Nat.castRingHom ℤ)) (raneyCatalanSeries_eq_one_add_X_mul_pow 2)
  let U : ℤ⟦X⟧ := X * G
  let Q : ℤ⟦X⟧ := ∑ i ∈ range (n + 2), (-U) ^ i
  have hGU : G - X * G ^ 2 = 1 := by
    calc
      G - X * G ^ 2 = (1 + X * G ^ 2) - X * G ^ 2 := by conv_lhs => lhs; rw [hG]
      _ = 1 := by ring
  have hfac : (2 - U) * (1 + U) = 2 + X := by
    calc
      (2 - U) * (1 + U) = 2 + X * G - X ^ 2 * G ^ 2 := by dsimp only [U]; ring
      _ = 2 + X * (G - X * G ^ 2) := by ring
      _ = 2 + X := by rw [hGU, mul_one]
  have hgeom : (1 + U) * Q = 1 - (-U) ^ (n + 2) := by
    have hmg := mul_geom_sum (R := ℤ⟦X⟧) (-U) (n + 2)
    calc
      (1 + U) * Q = -((-U - 1) * ∑ i ∈ range (n + 2), (-U) ^ i) := by
        dsimp only [Q]; ring
      _ = -((-U) ^ (n + 2) - 1) := by rw [hmg]
      _ = 1 - (-U) ^ (n + 2) := by ring
  have hrel : (2 + X) * Q = (2 - U) - (2 - U) * (-U) ^ (n + 2) := by
    calc
      (2 + X) * Q = (2 - U) * ((1 + U) * Q) := by rw [← hfac, mul_assoc]
      _ = (2 - U) * (1 - (-U) ^ (n + 2)) := by rw [hgeom]
      _ = (2 - U) - (2 - U) * (-U) ^ (n + 2) := by ring
  have hcoeff := congrArg (coeff (n + 1)) hrel
  have htail : coeff (n + 1) ((2 - U) * (-U) ^ (n + 2)) = 0 := by
    have hrew : (2 - U) * (-U) ^ (n + 2) =
        X ^ (n + 2) * ((2 - U) * C ((-1 : ℤ) ^ (n + 2)) * G ^ (n + 2)) := by
      dsimp only [U]
      rw [neg_eq_neg_one_mul, mul_pow, mul_pow]
      have hneg1 : (-1 : ℤ⟦X⟧) ^ (n + 2) = C ((-1 : ℤ) ^ (n + 2)) := by
        rw [map_pow, map_neg, map_one]
      rw [hneg1]
      ring
    rw [hrew, coeff_X_pow_mul', ite_eq_right (by omega)]
  have hQ_coeff : ∀ {m : ℕ}, m ≤ n + 1 → coeff m Q = -signedSum 2 m := fun {m} hm ↦ by
    have h := signedSum_eq_neg_coeff_geom (p := 2) (by decide) (n := n + 1) hm
    simp only [Nat.sub_one, Nat.pred_succ, pow_one] at h
    dsimp only [Q, U, G]
    linarith
  have hlhs : coeff (n + 1) ((2 + X) * Q) = -(signedSum 2 n + 2 * signedSum 2 (n + 1)) := by
    rw [add_mul, map_add, ← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul', ite_eq_left (by omega),
      Nat.add_sub_cancel, show (2 : ℤ⟦X⟧) * Q = C 2 * Q by simp, coeff_C_mul,
      hQ_coeff (Nat.le_succ n), hQ_coeff le_rfl]
    ring
  have hrhs : coeff (n + 1) ((2 - U) - (2 - U) * (-U) ^ (n + 2)) = -(catalan n : ℤ) := by
    rw [map_sub, htail, sub_zero, map_sub]
    have h2 : coeff (n + 1) (2 : ℤ⟦X⟧) = 0 := by
      rw [show (2 : ℤ⟦X⟧) = C 2 by simp, coeff_C, ite_eq_right (by omega)]
    have hU : coeff (n + 1) U = (catalan n : ℤ) := by
      dsimp only [U]
      rw [← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel]
      simp [G, coeff_map]
    rw [h2, hU, zero_sub]
  rw [hlhs, hrhs] at hcoeff
  linarith

/-! ### Fast Row-DP Verification of Section 3.2 Sequences and Section 2 Table -/

/-- Auxiliary accumulator pass for cumulative list sums. -/
def partialSumsAux (acc : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (acc + x) :: partialSumsAux (acc + x) xs

/-- Prefix-sum transform `xs ↦ [xs₀, xs₀ + xs₁, ...]` preserving length. -/
def partialSums : List ℕ → List ℕ :=
  partialSumsAux 0

/-- Single-row step for `fussCatalanTriangle p` using `(p - 1)` iterated partial sums. -/
def triangleRowStep (p : ℕ) (row : List ℕ) : List ℕ :=
  partialSums^[p - 1] row ++ [0]

/-- Row `n` of `fussCatalanTriangle p` (`[T^p(n, 0), ..., T^p(n, n)]`) as a `List ℕ`. -/
def triangleRow (p : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => triangleRowStep p (triangleRow p n)

/-- Alternating sum `[r₀, r₁, ...] ↦ r₀ - r₁ + r₂ - ...` over `ℤ`. -/
def altSumPos : List ℕ → ℤ
  | [] => 0
  | x :: xs => (x : ℤ) - altSumPos xs

/-- Fast computation of `[signedSum p 1, ..., signedSum p N]`. -/
def signedSumSeqAux (p : ℕ) : ℕ → ℕ → List ℕ → List ℤ
  | 0, _, _ => []
  | k + 1, n, row =>
    let next := triangleRowStep p row
    ((-1 : ℤ) ^ (n + 2) * altSumPos next) :: signedSumSeqAux p k (n + 1) next

/-- List `[signedSum p 1, ..., signedSum p N]` computed by row-DP. -/
def signedSumSeq (p N : ℕ) : List ℤ :=
  signedSumSeqAux p N 0 [1]

private lemma partialSumsAux_length (acc : ℕ) (xs : List ℕ) :
    (partialSumsAux acc xs).length = xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [partialSumsAux, ih]

private lemma partialSumsAux_getD (acc : ℕ) (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    (partialSumsAux acc xs).getD i 0 = acc + ∑ j ∈ range (i + 1), xs.getD j 0 := by
  induction xs generalizing acc i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [partialSumsAux]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simp only [partialSumsAux, List.getD_cons_succ, ih (acc + x) hi', sum_range_succ',
        List.getD_cons_zero]
      ring

private lemma partialSums_length (xs : List ℕ) : (partialSums xs).length = xs.length :=
  partialSumsAux_length 0 xs

private lemma partialSums_iter_length (m : ℕ) (xs : List ℕ) :
    (partialSums^[m] xs).length = xs.length := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', partialSums_length, ih]

private lemma multichoose_succ_succ_eq (m d : ℕ) :
    Nat.multichoose (m + 1) (d + 1) =
      Nat.multichoose m (d + 1) + Nat.multichoose (m + 1) d := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq, Nat.multichoose_eq]
  have h1 : m + 1 + (d + 1) - 1 = m + d + 1 := by omega
  have h2 : m + (d + 1) - 1 = m + d := by omega
  have h3 : m + 1 + d - 1 = m + d := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ, add_comm]

private lemma sum_multichoose_eq (m D : ℕ) :
    ∑ r ∈ range (D + 1), Nat.multichoose m r = Nat.multichoose (m + 1) D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_range_succ, ih, add_comm, multichoose_succ_succ_eq]

private lemma partialSums_iter_getD (m : ℕ) (xs : List ℕ) {k : ℕ} (hk : k < xs.length) :
    (partialSums^[m] xs).getD k 0 =
      ∑ j ∈ range (k + 1), Nat.multichoose m (k - j) * xs.getD j 0 := by
  induction m generalizing k with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    rw [sum_eq_single k]
    · simp
    · intro j hj hjk
      have hj_lt : j < k := by rw [mem_range] at hj; omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hj_lt)
      rw [hd, Nat.multichoose_zero_succ, zero_mul]
    · simp
  | succ m ih =>
    have hlen : (partialSums^[m] xs).length = xs.length := partialSums_iter_length m xs
    have hk' : k < (partialSums^[m] xs).length := by omega
    rw [Function.iterate_succ_apply']
    change (partialSumsAux 0 (partialSums^[m] xs)).getD k 0 = _
    rw [partialSumsAux_getD 0 (partialSums^[m] xs) hk', zero_add]
    have hinner :
        ∑ r ∈ range (k + 1), (partialSums^[m] xs).getD r 0 =
          ∑ r ∈ range (k + 1), ∑ j ∈ range (k + 1),
            if j ≤ r then Nat.multichoose m (r - j) * xs.getD j 0 else 0 := by
      refine sum_congr rfl fun r hr ↦ ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
      rw [ih (by omega)]
      have hsub : range (r + 1) ⊆ range (k + 1) := fun j hj ↦ by
        rw [mem_range] at hj ⊢; omega
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun j hj ↦ ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [ite_eq_left hjr]
      · intro j hj hnj
        rw [mem_range] at hj hnj
        rw [ite_eq_right (by omega)]
    rw [hinner, sum_comm]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsum_j :
        (∑ r ∈ range (k + 1),
            if j ≤ r then Nat.multichoose m (r - j) * xs.getD j 0 else 0) =
          (∑ r ∈ Icc j k, Nat.multichoose m (r - j)) * xs.getD j 0 := by
      rw [sum_mul]
      have hsub : Icc j k ⊆ range (k + 1) := fun r hr ↦ by
        rw [mem_Icc] at hr; rw [mem_range]; omega
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun r hr ↦ ?_
        rw [ite_eq_left (mem_Icc.mp hr).1]
      · intro r hr hnr
        rw [mem_range] at hr
        rw [mem_Icc] at hnr
        rw [ite_eq_right (by omega)]
    rw [hsum_j]
    congr 1
    rw [← sum_multichoose_eq m (k - j)]
    refine sum_bij (fun r _ ↦ r - j) ?_ ?_ ?_ ?_
    · intro r hr; rw [mem_Icc] at hr; rw [mem_range]; omega
    · intro r₁ hr₁ r₂ hr₂ h; rw [mem_Icc] at hr₁ hr₂; omega
    · intro d hd; rw [mem_range] at hd; exact ⟨j + d, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl

private lemma triangleRow_length (p n : ℕ) : (triangleRow p n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [triangleRow, triangleRowStep, partialSums_iter_length, ih]

private lemma triangleRow_getD (p n : ℕ) {k : ℕ} (hk : k < n + 1) :
    (triangleRow p n).getD k 0 = fussCatalanTriangle p n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    simp [triangleRow]
  | succ n ih =>
    have hlen : (partialSums^[p - 1] (triangleRow p n)).length = n + 1 := by
      rw [partialSums_iter_length, triangleRow_length]
    have hlen_step : (triangleRow p (n + 1)).length = n + 2 := triangleRow_length p (n + 1)
    have hstep : triangleRow p (n + 1) = partialSums^[p - 1] (triangleRow p n) ++ [0] := by rfl
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [hstep]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · rw [List.getElem_append_left (by omega),
        ← List.getD_eq_getElem _ _ (by omega),
        partialSums_iter_getD (p - 1) (triangleRow p n) (by rw [triangleRow_length]; exact hlt),
        fussCatalanTriangle_succ_eq_sum_multichoose p n hlt]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n + 1 := by rw [mem_range] at hj; omega
      rw [ih hj_lt]
    · rw [List.getElem_append_right (by omega)]
      simp only [hlen, Nat.sub_self, List.getElem_singleton,
        fussCatalanTriangle_self_of_pos p (Nat.succ_pos n)]

/-- Exact correspondence between `triangleRow p n` and `List.ofFn (fussCatalanTriangle p n ·)`. -/
theorem triangleRow_eq_ofFn (p n : ℕ) :
    triangleRow p n = List.ofFn fun k : Fin (n + 1) ↦ fussCatalanTriangle p n k.1 := by
  refine List.ext_getElem (by rw [triangleRow_length, List.length_ofFn]) fun i hi _ ↦ ?_
  have hi' : i < n + 1 := by rw [triangleRow_length] at hi; exact hi
  rw [← List.getD_eq_getElem _ _ hi, triangleRow_getD p n hi', List.getElem_ofFn]

private lemma altSumPos_eq (xs : List ℕ) :
    altSumPos xs = ∑ k ∈ range xs.length, (-1 : ℤ) ^ k * (xs.getD k 0 : ℤ) := by
  induction xs with
  | nil => simp [altSumPos]
  | cons x xs ih =>
    rw [altSumPos, ih, List.length_cons, sum_range_succ']
    simp only [pow_zero, one_mul, List.getD_cons_zero, List.getD_cons_succ]
    rw [sub_eq_add_neg, add_comm, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
    ring

private lemma signedSumSeqAux_eq (p k n : ℕ) :
    signedSumSeqAux p k n (triangleRow p n) =
      (List.range k).map fun i ↦ signedSum p (n + 1 + i) := by
  induction k generalizing n with
  | zero => simp [signedSumSeqAux]
  | succ k ih =>
    rw [signedSumSeqAux, List.range_succ_eq_map, List.map_cons, List.map_map]
    have hstep : triangleRowStep p (triangleRow p n) = triangleRow p (n + 1) := by rfl
    rw [hstep, ih (n + 1)]
    congr 1
    · rw [altSumPos_eq, triangleRow_length, signedSum_def, mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' : j < n + 2 := mem_range.mp hj
      rw [triangleRow_getD p (n + 1) hj']
      have hsign : (-1 : ℤ) ^ (n + 2) * (-1 : ℤ) ^ j = (-1 : ℤ) ^ (n + 1 + j + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [← mul_assoc, hsign]
    · simp only [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- `signedSumSeq p N` computes `[signedSum p 1, ..., signedSum p N]`. -/
theorem signedSumSeq_eq_map (p N : ℕ) :
    signedSumSeq p N = (List.range N).map fun i ↦ signedSum p (i + 1) := by
  have h0 : triangleRow p 0 = [1] := by rfl
  rw [signedSumSeq, ← h0, signedSumSeqAux_eq p N 0]
  simp only [Nat.zero_add, Nat.add_comm 1]

/-- First `20` terms (`1 ≤ n ≤ 20`) of `signedSum 1 n`. -/
theorem signedSum_seq_1 :
    (List.range 20).map (fun i ↦ signedSum 1 (i + 1)) =
      [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1] := by
  rw [← signedSumSeq_eq_map]
  decide

/-- Verified first 20 terms (`1 ≤ n ≤ 20`) of `signedSum 2 n` (OEIS A000957). -/
theorem signedSum_seq_2 :
    (List.range 20).map (fun i ↦ signedSum 2 (i + 1)) =
      [1, 0, 1, 2, 6, 18, 57, 186, 622, 2120, 7338, 25724, 91144, 325878, 1174281,
        4260282, 15548694, 57048048, 210295326, 778483932] := by
  rw [← signedSumSeq_eq_map]
  decide

/-- Verified first 20 terms (`1 ≤ n ≤ 20`) of `signedSum 3 n` (OEIS A121545). -/
theorem signedSum_seq_3 :
    (List.range 20).map (fun i ↦ signedSum 3 (i + 1)) =
      [1, 1, 4, 17, 81, 412, 2192, 12049, 67891, 390041, 2276176, 13455356, 80402284,
        484865032, 2947107384, 18036248337, 111046920567, 687345582787, 4274642610932,
        26697307240777] := by
  rw [← signedSumSeq_eq_map]
  decide

/-- Verified first 20 terms (`1 ≤ n ≤ 20`) of `signedSum 4 n`. -/
theorem signedSum_seq_4 :
    (List.range 20).map (fun i ↦ signedSum 4 (i + 1)) =
      [1, 2, 10, 60, 401, 2864, 21400, 165220, 1307620, 10552302, 86499898, 718258092,
        6028798270, 51069425360, 436027711460, 3748369529060, 32417585857772,
        281855861501960, 2462233783684360, 21601019155153160] := by
  rw [← signedSumSeq_eq_map]
  decide

/-- Verified first 20 terms (`1 ≤ n ≤ 20`) of `signedSum 5 n`. -/
theorem signedSum_seq_5 :
    (List.range 20).map (fun i ↦ signedSum 5 (i + 1)) =
      [1, 3, 19, 147, 1266, 11649, 112120, 1114899, 11363779, 118094918, 1246589202,
        13329000273, 144060795984, 1571321660184, 17274285045024, 191207254734611,
        2129186692124169, 23835659616939801, 268097631543422205, 3028297833564071142] := by
  rw [← signedSumSeq_eq_map]
  decide

/-- Verified first 20 terms (`1 ≤ n ≤ 20`) of `signedSum 6 n`. -/
theorem signedSum_seq_6 :
    (List.range 20).map (fun i ↦ signedSum 6 (i + 1)) =
      [1, 4, 31, 294, 3101, 34930, 411454, 5006462, 62435002, 793804504, 10250825256,
        134081332728, 1772711804059, 23652022623548, 318057452070956, 4306309389830270,
        58654896651059898, 803161037803720456, 11049671703743489677,
        152662559948684096794] := by
  rw [← signedSumSeq_eq_map]
  decide

/-- Verified first 20 terms (`1 ≤ n ≤ 20`) of `signedSum 7 n`. -/
theorem signedSum_seq_7 :
    (List.range 20).map (fun i ↦ signedSum 7 (i + 1)) =
      [1, 5, 46, 517, 6456, 86054, 1199192, 17259269, 254564065, 3827611400, 58451445218,
        904085802598, 14134199260676, 222988679854904, 3545629711151376, 56762260319982341,
        914155220284080247, 14800452986865247637, 240754641356101075792,
        3932851435052726675272] := by
  rw [← signedSumSeq_eq_map]
  decide

/-- Verified first 20 terms (`1 ≤ n ≤ 20`) of `signedSum 8 n`. -/
theorem signedSum_seq_8 :
    (List.range 20).map (fun i ↦ signedSum 8 (i + 1)) =
      [1, 6, 64, 832, 12006, 184848, 2974644, 49431816, 841737889, 14610802796,
        257565095316, 4598660646472, 82987181003624, 1511233062645312, 27735977030373144,
        512513462764716936, 9526999968453976488, 178031888229562475262,
        3342570896269418935944, 63022232949507822412392] := by
  rw [← signedSumSeq_eq_map]
  decide

/-- Verified first 20 terms (`1 ≤ n ≤ 20`) of `signedSum 9 n`. -/
theorem signedSum_seq_9 :
    (List.range 20).map (fun i ↦ signedSum 9 (i + 1)) =
      [1, 7, 85, 1255, 20551, 358915, 6550279, 123430375, 2383118590, 46899735857,
        937329679716, 18972826484515, 388147257987230, 8012971961953665,
        166715436675313360, 3492227597228944871, 73589192430662773815,
        1558880084609150482930, 33177952185404603834690, 709111018877519274538705] := by
  rw [← signedSumSeq_eq_map]
  decide

/-- Verified first 20 terms (`1 ≤ n ≤ 20`) of `signedSum 10 n`. -/
theorem signedSum_seq_10 :
    (List.range 20).map (fun i ↦ signedSum 10 (i + 1)) =
      [1, 8, 109, 1802, 33016, 644930, 13162171, 277323266, 5986509067, 131716300848,
        2942973888251, 66594588347396, 1523025237247008, 35148006960677962,
        817473524614463614, 19141969237892705538, 450900300072682301930,
        10677226925045765840624, 254022383016749006834713,
        6068915034389074878940072] := by
  rw [← signedSumSeq_eq_map]
  decide

/-- Rows `0 ≤ n ≤ 10` of `fussCatalanTriangle 5`. -/
theorem triangle_five_rows :
    (List.range 11).map (fun n ↦ List.ofFn fun k : Fin (n + 1) ↦ fussCatalanTriangle 5 n k.1) =
      [ [1],
        [1, 0],
        [1, 4, 0],
        [1, 8, 26, 0],
        [1, 12, 68, 204, 0],
        [1, 16, 126, 616, 1771, 0],
        [1, 20, 200, 1300, 5850, 16380, 0],
        [1, 24, 290, 2320, 13485, 57536, 158224, 0],
        [1, 28, 396, 3740, 26180, 141372, 581196, 1577532, 0],
        [1, 32, 518, 5624, 45695, 292448, 1498796, 5995184, 16112057, 0],
        [1, 36, 656, 8036, 74046, 543004, 3258024, 16057404, 62891499, 167710664, 0] ] := by
  have h : (List.range 11).map (fun n ↦ List.ofFn fun k : Fin (n + 1) ↦
      fussCatalanTriangle 5 n k.1) = (List.range 11).map (triangleRow 5) :=
    List.map_congr_left fun n _ ↦ (triangleRow_eq_ofFn 5 n).symm
  rw [h]
  decide

end Papers.arxiv_2310_07317
