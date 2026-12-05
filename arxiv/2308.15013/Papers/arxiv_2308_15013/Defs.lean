module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   on degenerate harmonic and degenerate higher-order harmonic numbers", arXiv:2308.15013,
   https://arxiv.org/abs/2308.15013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Definitions for Degenerate Harmonic Numbers and Polylogarithms

Core definitions from Section 1 and Section 2 of Taekyun Kim and Dae San Kim, *"Some identities
on degenerate harmonic and degenerate higher-order harmonic numbers"* (`arXiv:2308.15013`,
`main.tex`).

All definitions are built on canonical `Mathlib` and `PaperLib` carriers (`Real.rpow`,
`Complex.cpow`, `ascPochhammer`, `Ring.choose`, `intervalIntegral`, `tsum`, and
`degenerateDescFactorial`) and reside strictly inside `namespace Papers.arxiv_2308_15013`.

## Main declarations

- `degenRising`, `degenBinom`: degenerate rising factorials $\langle x \rangle_{n,\lambda}$ and
  degenerate binomial coefficients $\binom{x}{n}_\lambda$ (`main.tex:350`, `main.tex:382`), linked
  to canonical `degenerateDescFactorial` for falling factorials $(x)_{n,\lambda}$ (`eq. (7)`).
- `degenCoeff`: normalized polylogarithm/zeta coefficients
  $\frac{(-\lambda)^n (1)_{n+1, 1/\lambda}}{n!}$ (`eq. (9)`, `eq. (12)`).
- `degenLog`: degenerate logarithm $\log_\lambda(t)$ (`main.tex:98`).
- `degenPolylog`: degenerate polylogarithm $\mathrm{Li}_{k,\lambda}(t)$ (`eq. (9)`).
- `degenHarmonic`, `degenHigherHarmonic`: degenerate harmonic numbers $H_{n,\lambda}$ (`eq. (11)`)
  and degenerate higher-order harmonic numbers $H_{n,\lambda}^{(k)}$ (`eq. (14)`).
- `degenZeta`, `degenHurwitzZeta`: degenerate zeta function $\zeta_\lambda(s)$ (`eq. (12)`) and
  degenerate Hurwitz zeta function $\zeta_\lambda^*(k, x)$ (`main.tex:365`).
- `polylogMoment`: moments $I_\lambda(r, p) = \int_0^1 x^{r-1} \mathrm{Li}_{p,\lambda}(x)\,dx$
  (`eq. (16)`).
- `degenHarmonicProd`: finite composition sums $H_{k,p,\lambda}$ (`eq. (40)`).

## Source correspondence

- `main.tex:95-109` (`\label{7}`--`\label{9}`): `degenerateDescFactorial` (canonical carrier),
  `degenLog`, `degenPolylog`.
- `main.tex:110-132` (`\label{10}`--`\label{14}`): `degenHarmonic`, `degenZeta`,
  `degenHigherHarmonic`.
- `main.tex:140-143`: `polylogMoment`.
- `main.tex:312-316`, `main.tex:350`, `main.tex:363-384`:
  `degenHarmonicProd`, `degenRising`, `degenHurwitzZeta`, `degenBinom`.

## Formalization Notes

None in definitions (the prose typo `$H_0 = 1$` at `main.tex:76` is noted in
`README.md#formalization-notes`;
Mathlib's `harmonic 0 = 0` is used in `Section1.lean`).
-/

public section

namespace Papers.arxiv_2308_15013

open Finset

/-! ### Degenerate rising factorials and binomial coefficients -/

/-- Degenerate rising factorial $\langle x \rangle_{n,\lambda} = \prod_{i=0}^{n-1} (x + i\lambda)$
(`main.tex:350`), with $\langle x \rangle_{0,\lambda} = 1$. -/
def degenRising (x : ℝ) (n : ℕ) (lam : ℝ) : ℝ :=
  ∏ i ∈ Finset.range n, (x + (i : ℝ) * lam)

theorem degenRising_def (x : ℝ) (n : ℕ) (lam : ℝ) :
    degenRising x n lam = ∏ i ∈ Finset.range n, (x + (i : ℝ) * lam) := by
  rfl

@[simp]
theorem degenRising_zero (x lam : ℝ) : degenRising x 0 lam = 1 := by
  simp [degenRising_def]

@[simp]
theorem degenRising_succ (x : ℝ) (n : ℕ) (lam : ℝ) :
    degenRising x (n + 1) lam = degenRising x n lam * (x + (n : ℝ) * lam) := by
  simp [degenRising_def, Finset.prod_range_succ]

/-- Positivity of `degenRising` when `0 < x` and `0 ≤ lam`. -/
theorem degenRising_pos {x lam : ℝ} (hx : 0 < x) (hlam : 0 ≤ lam) (n : ℕ) :
    0 < degenRising x n lam := by
  rw [degenRising_def]
  exact Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg hx (mul_nonneg (Nat.cast_nonneg i) hlam)

/-- Degenerate rising factorial in terms of Mathlib's `ascPochhammer`. -/
theorem degenRising_eq_ascPochhammer {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) (n : ℕ) :
    degenRising x n lam = lam ^ n * (ascPochhammer ℝ n).eval (x / lam) := by
  rw [degenRising_def]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, ascPochhammer_succ_eval, pow_succ]
    field_simp [hlam]

/-- Degenerate rising factorial equals a shifted degenerate falling factorial. -/
theorem degenRising_eq_degenerateDescFactorial (x : ℝ) (n : ℕ) (lam : ℝ) :
    degenRising x n lam = degenerateDescFactorial lam (x + ((n - 1 : ℕ) : ℝ) * lam) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [degenRising_def, degenerateDescFactorial_def]
    rw [← Finset.prod_range_reflect
      (fun i => x + ((n - 1 : ℕ) : ℝ) * lam - (i : ℝ) * lam) n]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hcast : ((n - 1 - i : ℕ) : ℝ) = (n - 1 : ℕ) - (i : ℝ) := by
      have : i ≤ n - 1 := Nat.le_pred_of_lt hi_lt
      simp [Nat.cast_sub this]
    rw [hcast]
    ring

/-- Degenerate rising factorial equals the degenerate falling factorial with negated step
`-lam`. -/
theorem degenRising_eq_degenerateDescFactorial_neg (x : ℝ) (n : ℕ) (lam : ℝ) :
    degenRising x n lam = degenerateDescFactorial (-lam) x n := by
  simp [degenRising_def, degenerateDescFactorial_def, mul_neg, sub_neg_eq_add]

/-- Degenerate binomial coefficient $\binom{x}{n}_\lambda = \frac{(x)_{n,\lambda}}{n!}$
(`main.tex:382`). -/
noncomputable def degenBinom (x : ℝ) (n : ℕ) (lam : ℝ) : ℝ :=
  degenerateDescFactorial lam x n / (n.factorial : ℝ)

theorem degenBinom_def (x : ℝ) (n : ℕ) (lam : ℝ) :
    degenBinom x n lam = degenerateDescFactorial lam x n / (n.factorial : ℝ) := by
  rfl

/-- At $\lambda = 1$, `degenBinom x n 1` agrees with Mathlib's `Ring.choose x n`. -/
theorem degenBinom_one_eq_ringChoose (x : ℝ) (n : ℕ) :
    degenBinom x n 1 = Ring.choose x n := by
  rw [degenBinom_def, degenerateDescFactorial_one_left, Ring.choose_eq_smul, smul_eq_mul,
    inv_mul_eq_div]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
    simp [nsmul_eq_mul]

/-! ### Normalized coefficients and degenerate special functions -/

/-- Normalized $(n+1)$-st coefficient
$\frac{(-\lambda)^n (1)_{n+1, 1/\lambda}}{n!}$ appearing in $\mathrm{Li}_{k,\lambda}(t)$,
$H_{n,\lambda}^{(k)}$, and $\zeta_\lambda(s)$ (`eq. (9)`, `eq. (12)`, `eq. (14)`). -/
noncomputable def degenCoeff (lam : ℝ) (n : ℕ) : ℝ :=
  (-lam) ^ n * degenerateDescFactorial lam⁻¹ 1 (n + 1) / (n.factorial : ℝ)

theorem degenCoeff_def (lam : ℝ) (n : ℕ) :
    degenCoeff lam n =
      (-lam) ^ n * degenerateDescFactorial lam⁻¹ 1 (n + 1) / (n.factorial : ℝ) := by
  rfl

@[simp]
theorem degenCoeff_zero (lam : ℝ) : degenCoeff lam 0 = 1 := by
  simp [degenCoeff_def]

theorem degenCoeff_succ {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    degenCoeff lam (n + 1) = degenCoeff lam n * (((n + 1 : ℝ) - lam) / (n + 1 : ℝ)) := by
  rw [degenCoeff_def, degenCoeff_def, degenerateDescFactorial_succ, pow_succ,
    Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp [hlam]
  ring

/-- Product representation `degenCoeff lam n = ∏ j ∈ Finset.range n, (1 - lam / (j + 1))`. -/
theorem degenCoeff_eq_prod_one_sub {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    degenCoeff lam n = ∏ j ∈ Finset.range n, (1 - lam / (j + 1 : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenCoeff_succ hlam, ih, Finset.prod_range_succ]
    congr 1
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hn]

/-- Binomial-coefficient identity `degenCoeff lam n = (-1)^n * Ring.choose (lam - 1) n`. -/
theorem degenCoeff_eq_neg_one_pow_mul_ringChoose {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    degenCoeff lam n = (-1) ^ n * Ring.choose (lam - 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenCoeff_succ hlam, ih]
    simp_rw [← degenBinom_one_eq_ringChoose, degenBinom_def, degenerateDescFactorial_succ,
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hn]
    ring

/-- Dual binomial-coefficient identity `degenCoeff lam n = Ring.choose (n - lam) n`. -/
theorem degenCoeff_eq_ringChoose {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    degenCoeff lam n = Ring.choose ((n : ℝ) - lam) n := by
  rw [degenCoeff_eq_neg_one_pow_mul_ringChoose hlam,
    show (n : ℝ) - lam = -(lam - (n : ℝ)) by ring, Ring.choose_neg,
    Int.negOnePow_def, zpow_natCast]
  simp [Units.smul_def, zsmul_eq_mul]

/-- Degenerate logarithm $\log_\lambda(t) = \frac{t^\lambda - 1}{\lambda}$ (`main.tex:98`), the
compositional inverse of $e_\lambda(t) = e_\lambda^1(t)$ on $(0, \infty)$. -/
noncomputable def degenLog (lam t : ℝ) : ℝ :=
  (t ^ lam - 1) / lam

theorem degenLog_def (lam t : ℝ) : degenLog lam t = (t ^ lam - 1) / lam := by
  rfl

/-- Degenerate polylogarithm $\mathrm{Li}_{k,\lambda}(t) =
\sum_{n=1}^\infty \frac{(-\lambda)^{n-1}(1)_{n,1/\lambda}}{(n-1)! n^k} t^n$ (`eq. (9)`). -/
noncomputable def degenPolylog (k : ℤ) (lam t : ℝ) : ℝ :=
  ∑' n : ℕ, degenCoeff lam n / ((n + 1 : ℝ) ^ k) * t ^ (n + 1)

theorem degenPolylog_def (k : ℤ) (lam t : ℝ) :
    degenPolylog k lam t = ∑' n : ℕ, degenCoeff lam n / ((n + 1 : ℝ) ^ k) * t ^ (n + 1) := by
  rfl

@[simp]
theorem degenPolylog_apply_zero (k : ℤ) (lam : ℝ) : degenPolylog k lam 0 = 0 := by
  simp [degenPolylog_def]

/-- Degenerate harmonic number $H_{n,\lambda} = \sum_{k=1}^n \frac{(-\lambda)^{k-1}
(1)_{k,1/\lambda}}{k!}$ (`eq. (11)`), with $H_{0,\lambda} = 0$. -/
noncomputable def degenHarmonic (n : ℕ) (lam : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, degenCoeff lam k / (k + 1 : ℝ)

theorem degenHarmonic_def (n : ℕ) (lam : ℝ) :
    degenHarmonic n lam = ∑ k ∈ Finset.range n, degenCoeff lam k / (k + 1 : ℝ) := by
  rfl

@[simp]
theorem degenHarmonic_zero (lam : ℝ) : degenHarmonic 0 lam = 0 := by
  simp [degenHarmonic_def]

@[simp]
theorem degenHarmonic_succ (n : ℕ) (lam : ℝ) :
    degenHarmonic (n + 1) lam = degenHarmonic n lam + degenCoeff lam n / (n + 1 : ℝ) := by
  simp [degenHarmonic_def, Finset.sum_range_succ]

/-- Degenerate higher-order harmonic number $H_{n,\lambda}^{(k)} =
\sum_{l=1}^n \frac{(-\lambda)^{l-1}(1)_{l,1/\lambda}}{l^k (l-1)!}$ (`eq. (14)`), with
$H_{0,\lambda}^{(k)} = 0$. -/
noncomputable def degenHigherHarmonic (n k : ℕ) (lam : ℝ) : ℝ :=
  ∑ l ∈ Finset.range n, degenCoeff lam l / ((l + 1 : ℝ) ^ k)

theorem degenHigherHarmonic_def (n k : ℕ) (lam : ℝ) :
    degenHigherHarmonic n k lam = ∑ l ∈ Finset.range n, degenCoeff lam l / ((l + 1 : ℝ) ^ k) := by
  rfl

@[simp]
theorem degenHigherHarmonic_zero (k : ℕ) (lam : ℝ) : degenHigherHarmonic 0 k lam = 0 := by
  simp [degenHigherHarmonic_def]

@[simp]
theorem degenHigherHarmonic_succ (n k : ℕ) (lam : ℝ) :
    degenHigherHarmonic (n + 1) k lam =
      degenHigherHarmonic n k lam + degenCoeff lam n / ((n + 1 : ℝ) ^ k) := by
  simp [degenHigherHarmonic_def, Finset.sum_range_succ]

@[simp]
theorem degenHigherHarmonic_one (n : ℕ) (lam : ℝ) :
    degenHigherHarmonic n 1 lam = degenHarmonic n lam := by
  simp [degenHigherHarmonic_def, degenHarmonic_def]

/-- Degenerate zeta function $\zeta_\lambda(s) =
\sum_{n=1}^\infty \frac{(-\lambda)^{n-1}(1)_{n,1/\lambda}}{(n-1)! n^s}$ (`eq. (12)`). -/
noncomputable def degenZeta (lam : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, (degenCoeff lam n : ℂ) / ((n + 1 : ℂ) ^ s)

theorem degenZeta_def (lam : ℝ) (s : ℂ) :
    degenZeta lam s = ∑' n : ℕ, (degenCoeff lam n : ℂ) / ((n + 1 : ℂ) ^ s) := by
  rfl

/-- Integral moment $I_\lambda(r, p) = \int_0^1 x^{r-1} \mathrm{Li}_{p,\lambda}(x)\,dx$
(`eq. (16)`). -/
noncomputable def polylogMoment (lam : ℝ) (r p : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (r - 1) * degenPolylog (p : ℤ) lam x

theorem polylogMoment_def (lam : ℝ) (r p : ℕ) :
    polylogMoment lam r p = ∫ x in (0 : ℝ)..1, x ^ (r - 1) * degenPolylog (p : ℤ) lam x := by
  rfl

/-- Composition product sum $H_{k,p,\lambda} =
\sum_{k_1 + \cdots + k_p = k,\; k_i \ge 1} H_{k_1,\lambda} \cdots H_{k_p,\lambda}$
(`eq. (40)`). -/
noncomputable def degenHarmonicProd (k p : ℕ) (lam : ℝ) : ℝ :=
  ∑ c ∈ (Fintype.piFinset fun _ : Fin p => Finset.Icc 1 k).filter
      (fun c => ∑ i, c i = k), ∏ i, degenHarmonic (c i) lam

theorem degenHarmonicProd_def (k p : ℕ) (lam : ℝ) :
    degenHarmonicProd k p lam =
      ∑ c ∈ (Fintype.piFinset fun _ : Fin p => Finset.Icc 1 k).filter
          (fun c => ∑ i, c i = k), ∏ i, degenHarmonic (c i) lam := by
  rfl

@[simp]
theorem degenHarmonicProd_zero_right (k : ℕ) (lam : ℝ) :
    degenHarmonicProd k 0 lam = if k = 0 then 1 else 0 := by
  rw [degenHarmonicProd_def]
  split_ifs with hk
  · subst hk
    simp
  · have hmem : (Fintype.piFinset fun _ : Fin 0 => Finset.Icc 1 k).filter
        (fun c => ∑ i, c i = k) = ∅ := by
      ext c
      simp only [Finset.notMem_empty, iff_false, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_Icc, Fintype.sum_empty, not_and]
      intro _ hsum
      exact hk hsum.symm
    rw [hmem, Finset.sum_empty]

theorem degenHarmonicProd_eq_zero_of_lt {k p : ℕ} (h : k < p) (lam : ℝ) :
    degenHarmonicProd k p lam = 0 := by
  rw [degenHarmonicProd_def]
  have hmem : (Fintype.piFinset fun _ : Fin p => Finset.Icc 1 k).filter
      (fun c => ∑ i, c i = k) = ∅ := by
    ext c
    simp only [Finset.notMem_empty, iff_false, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_Icc, not_and]
    intro hc hsum
    have hle : p ≤ ∑ i : Fin p, c i := by
      calc p = ∑ _i : Fin p, 1 := by simp
        _ ≤ ∑ i : Fin p, c i := Finset.sum_le_sum fun i _ => (hc i).1
    omega
  rw [hmem, Finset.sum_empty]

@[simp]
theorem degenHarmonicProd_one_right {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) :
    degenHarmonicProd k 1 lam = degenHarmonic k lam := by
  rw [degenHarmonicProd_def]
  have hmem : (Fintype.piFinset fun _ : Fin 1 => Finset.Icc 1 k).filter
      (fun c => ∑ i, c i = k) = {fun _ => k} := by
    ext c
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_one,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, hc⟩
      ext i
      fin_cases i
      exact hc
    · rintro rfl
      exact ⟨fun _ => ⟨hk, le_rfl⟩, rfl⟩
  rw [hmem, Finset.sum_singleton, Fin.prod_univ_one]

/-- Degenerate Hurwitz zeta function $\zeta_\lambda^*(k, x) = \sum_{m=0}^\infty
\frac{1}{\langle m + x \rangle_{k,\lambda}}$ (`main.tex:365`). -/
noncomputable def degenHurwitzZeta (k : ℕ) (x lam : ℝ) : ℝ :=
  ∑' m : ℕ, (degenRising ((m : ℝ) + x) k lam)⁻¹

theorem degenHurwitzZeta_def (k : ℕ) (x lam : ℝ) :
    degenHurwitzZeta k x lam = ∑' m : ℕ, (degenRising ((m : ℝ) + x) k lam)⁻¹ := by
  rfl

end Papers.arxiv_2308_15013
