module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvári, "Covering shrinking
   polynomials by quasi progressions", arXiv:2302.00408, https://arxiv.org/abs/2302.00408, DOI:
   https://doi.org/10.1007/s11139-024-00997-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00408/README.md.
-/

public import Papers.arxiv_2302_00408.Defs
public import Papers.arxiv_2302_00408.QuasiProgSquares
public import Papers.arxiv_2302_00408.ShrinkingDefs
public import Papers.arxiv_2302_00408.ShrinkingExamples

import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Formalization Notes Counterexamples (`arXiv:2302.00408`)

This module provides machine-checked counterexamples on genuine carriers witnessing statement
and proof discrepancies in Norbert Hegyvári,
*Covering shrinking polynomials by quasi progressions* (`arXiv:2302.00408`,
`main.tex`).

## Main declarations

- `counterexample_lemma1_3_k_eq_one`: boundary violation at $k_0 = 1$ of the
  divisor-constrained square-intersection bound.
- `counterexample_proof_line189_dyadic_omission`: witnesses at $N = 6$ ($T = \lfloor \log_2 6
  \rfloor = 2$) that $1 \in \mathcal{Q}_6$ is missed by every dyadic interval $[6/2^i,
  6/2^{i-1}]$ ($1 \le i \le T$).
- `counterexample_proof_line209_factor`: witnesses at $N = 1024$ ($D_1 = \lfloor \sqrt{23}
  \rfloor = 4$) that $23^2$ is the least square in $\mathcal{Q}_{1024} \cap [512, 1024]$,
  exhibits a genuine `IsStepPairQuasiProg D₁ X₁` cover inside $[512, 1024]$, and proves
  $\frac{\sqrt[4]{3}}{2}(N/2)^{3/4} < |X_1|$ for every `CP-{D₁, D₁ + 1}` quasi-progression
  covering $\mathcal{Q}_{1024} \cap [512, 1024]$.
- `counterexample_thm3_1_neg_leadingCoeff`: shrinking polynomial $-X^2$ with negative
  leading coefficient violating the quasi-progression covering lower bound.
- `counterexample_thm3_1_mu_gt_one`: monic polynomial $X$ satisfying the
  $(1/2, 2)$-shrinking condition (without $\mu \le 1$) and violating the covering lower bound.
- `counterexample_proof_line294_nonmonic`: nonmonic shrinking polynomial $2X^2$ whose
  value-set count is asymptotically below $(4/5) N^{1/d}$, refuting the $(1 + o(1)) N^{1/d}$
  lower bound when $\mathrm{lc}(f) \ge 2$.
- `counterexample_proof_line273_primorial`: primorial construction exhibiting a genuine
  $s$-term progression $Z \subseteq [1, N]$ of step $D = \prod_{p \le \frac{3}{5}\log N} p$
  ($1 + (s - 1) D \le N$, `IsBoundedStepPairQuasiProg D (Real.log N ^ A) Z`) with
  $\eta \pi(\sqrt{s}) - \omega(D) < 0$ at $s = \lceil \log^2 N \rceil$ for $\eta = 1/2$.

## Source correspondence

- `main.tex` Section 1 (lines 130–135):
  `counterexample_lemma1_3_k_eq_one`.
- `main.tex` Section 2 (lines 189, 205–209):
  `counterexample_proof_line189_dyadic_omission`, `counterexample_proof_line209_factor`.
- `main.tex` Section 3 (lines 241–246):
  `counterexample_thm3_1_neg_leadingCoeff`, `counterexample_thm3_1_mu_gt_one`.
- `main.tex` Section 3 (line 273):
  `counterexample_proof_line273_primorial`.
- `main.tex` Section 3 (line 294):
  `counterexample_proof_line294_nonmonic`.

## Formalization Notes

- At progression length $k_0 = 1$, $\log k_0 = 0$ causes $2\sqrt{K}\sqrt{k_0 \log k_0} = 0$, while
  a single-element progression $\{1\}$ contains $1^2 \in \mathcal{Q}_4$.
- In Section 2 (lines 189 and 209), taking $T = \lfloor \log_2 N \rfloor$ leaves $1^2 = 1$
  uncovered when $N / 2^T > 1$ (e.g. $N = 6$, $T = 2$), and placing $\sqrt[4]{3}/2$ before
  $\sum_{i=1}^T (N/2^i)^{3/4}$ makes the $i = 1$ summand strictly smaller than the block size
  $|X_1|$ on $I_1 = [N/2, N]$ (e.g. $N = 1024$).
- In Section 3 (lines 241–246), the polynomial covering lower bound omits the hypotheses of
  positive leading coefficient ($-X^2$ has empty natural value set and cost $1$) and $\mu \le 1$
  ($X$ is $(1/2, 2)$-shrinking with cost at most $N < c N^2 / \log^3 N$).
- In Section 3 (line 294), the intermediate claim $|f_N| \ge (1 + o(1)) N^{1/d}$ omits division by
  $\mathrm{lc}(f)^{1/d}$ and fails for $2X^2$, where $|f_N| \sim (N/2)^{1/2}$.
- In Section 3 (line 273), at the smallest block length $s = \lceil \log^2 N \rceil$, a
  primorial modulus $D = \prod_{p \le \frac{3}{5}\log N} p$ satisfies $1 + (s - 1) D \le N$ and
  $\omega(D) > \frac{1}{2}\pi(\sqrt{s})$ for all large $N$, so $\eta\pi(\sqrt{s}) - \omega(D)$ is
  negative rather than $\gg \sqrt{s}/\log s$.
-/

@[expose] public section

namespace Papers.arxiv_2302_00408

open Polynomial

/-- Boundary counterexample at $k_0 = 1$ to the divisor-constrained square-intersection bound:
taking $m = (1, 1)$, $k = (1, 1)$, $r = (0, 3)$ yields a valid progression cover of
$\mathcal{Q}_4 = \{1, 4\}$ with $\tau(m_i) \le 1$, yet the first progression meets
$1 \in \mathcal{Q}_4$ while $2\sqrt{1}\sqrt{k_0 \log k_0} = 0$. -/
theorem counterexample_lemma1_3_k_eq_one :
    let m : Fin 2 → ℕ := ![1, 1]
    let k : Fin 2 → ℕ := ![1, 1]
    let r : Fin 2 → ℤ := ![0, 3]
    IsSquareArithProgCover 4 2 m k r ∧ (∀ i, (m i).divisors.card ≤ 1) ∧
      2 * Real.sqrt (1 : ℝ) * Real.sqrt ((k 0 : ℝ) * Real.log (k 0 : ℝ)) <
        (((arithProg (m 0) (r 0) (k 0)).filter
          (fun z ↦ ∃ q ∈ squaresUpTo 4, (q : ℤ) = z)).card : ℝ) := by
  dsimp only
  have hm : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i = 1 := fun i ↦ by fin_cases i <;> rfl
  have hk : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i = 1 := fun i ↦ by fin_cases i <;> rfl
  have hprog0 : arithProg ((![1, 1] : Fin 2 → ℕ) 0) ((![0, 3] : Fin 2 → ℤ) 0)
      ((![1, 1] : Fin 2 → ℕ) 0) = {1} := by
    change arithProg 1 0 1 = {1}
    rw [arithProg_one_len]
    norm_num
  have hprog1 : arithProg ((![1, 1] : Fin 2 → ℕ) 1) ((![0, 3] : Fin 2 → ℤ) 1)
      ((![1, 1] : Fin 2 → ℕ) 1) = {4} := by
    change arithProg 1 3 1 = {4}
    rw [arithProg_one_len]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [isSquareArithProgCover_iff]
    refine ⟨by decide, fun i ↦ by rw [hm i], fun i ↦ by rw [hk i], ?_, ?_⟩
    · intro i
      fin_cases i
      · change arithProg 1 0 1 ⊆ Finset.Icc 1 4
        rw [arithProg_one_len]
        norm_num
      · change arithProg 1 3 1 ⊆ Finset.Icc 1 4
        rw [arithProg_one_len]
        norm_num
    · intro q hq
      rw [squaresUpTo_four] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact ⟨0, hprog0 ▸ Finset.mem_singleton_self _⟩
      · exact ⟨1, hprog1 ▸ Finset.mem_singleton_self _⟩
  · intro i
    rw [hm i]
    decide
  · have hfilt : (arithProg ((![1, 1] : Fin 2 → ℕ) 0) ((![0, 3] : Fin 2 → ℤ) 0)
        ((![1, 1] : Fin 2 → ℕ) 0)).filter
        (fun z ↦ ∃ q ∈ squaresUpTo 4, (q : ℤ) = z) = {1} := by
      rw [hprog0]
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ ⟨hz, 1, ?_, hz.symm⟩⟩
      rw [squaresUpTo_four]
      simp
    rw [hfilt, Finset.card_singleton, hk 0]
    norm_num



private lemma sum_le_length_mul_of_forall_le {M : ℕ} :
    ∀ l : List ℕ, (∀ g ∈ l, g ≤ M) → l.sum ≤ l.length * M
  | [], _ => by simp
  | g :: gs, hM => by
    have ih := sum_le_length_mul_of_forall_le gs (fun u hu ↦ hM u (by simp [hu]))
    have hg : g ≤ M := hM g (by simp)
    simp only [List.length_cons, List.sum_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Dyadic-cover omission counterexample (`main.tex` Section 2, line 189): at $N = 6$ with
$T = \lfloor \log_2 6 \rfloor = 2$, $1^2 = 1 \in \mathcal{Q}_6$ lies outside every dyadic
interval $[6 / 2^i, 6 / 2^{i - 1}]$ for $1 \le i \le T$. -/
theorem counterexample_proof_line189_dyadic_omission :
    let N : ℕ := 6
    let T : ℕ := ⌊Real.logb 2 (N : ℝ)⌋₊
    1 ∈ squaresUpTo N ∧
      ∀ i ∈ Finset.Icc 1 T,
        ¬ ((N : ℝ) / (2 : ℝ) ^ i ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ (i - 1)) := by
  dsimp only
  have hmem : 1 ∈ squaresUpTo 6 :=
    mem_squaresUpTo.mpr ⟨1, le_rfl, Nat.le_sqrt'.mpr (by norm_num), by norm_num⟩
  have hT : ⌊Real.logb 2 ((6 : ℕ) : ℝ)⌋₊ = 2 := by
    have hlo : ((2 : ℕ) : ℝ) ≤ Real.logb 2 ((6 : ℕ) : ℝ) :=
      (Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)).mpr (by norm_num)
    have hhi : Real.logb 2 ((6 : ℕ) : ℝ) < ((2 : ℕ) : ℝ) + 1 := by
      have h3 : Real.logb 2 ((6 : ℕ) : ℝ) < (3 : ℝ) :=
        (Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)).mpr (by norm_num)
      rw [show ((2 : ℕ) : ℝ) + 1 = (3 : ℝ) by norm_num]
      exact h3
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg 2).trans hlo)).mpr ⟨hlo, hhi⟩
  refine ⟨hmem, fun i hi ↦ ?_⟩
  rw [hT, Finset.mem_Icc] at hi
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> norm_num

/-- Genuine-carrier counterexample to the line-209 factor slip (`main.tex` Section 2, lines
194–209): at $N = 1024$ on $I_1 = [512, 1024]$, $23^2 = 529$ is the least square in
$\mathcal{Q}_{1024} \cap I_1$, giving $D_1 = \lfloor \sqrt{23} \rfloor = 4$; there exists a
`CP-{D_1, D_1 + 1}` quasi-progression $X_1 \subseteq I_1$ covering $\mathcal{Q}_{1024} \cap I_1$;
and every `CP-{D_1, D_1 + 1}` quasi-progression covering $\mathcal{Q}_{1024} \cap I_1$ satisfies
$\frac{\sqrt[4]{3}}{2}(N/2)^{3/4} < |X_1|$. -/
theorem counterexample_proof_line209_factor :
    let N : ℕ := 1024
    let D₁ : ℕ := Nat.sqrt 23
    (23 ^ 2 ∈ squaresUpTo N ∩ Finset.Icc (N / 2) N ∧
      ∀ m : ℕ, m ^ 2 ∈ squaresUpTo N ∩ Finset.Icc (N / 2) N → 23 ≤ m) ∧
    (∃ X₁ : Finset ℕ, IsStepPairQuasiProg D₁ X₁ ∧ X₁ ⊆ Finset.Icc (N / 2) N ∧
      squaresUpTo N ∩ Finset.Icc (N / 2) N ⊆ X₁) ∧
    (∀ X₁ : Finset ℕ, IsStepPairQuasiProg D₁ X₁ →
      squaresUpTo N ∩ Finset.Icc (N / 2) N ⊆ X₁ →
      ((3 : ℝ) ^ (1 / 4 : ℝ) / 2) * ((N : ℝ) / 2) ^ (3 / 4 : ℝ) < (X₁.card : ℝ)) := by
  dsimp only
  have hD1 : Nat.sqrt 23 = 4 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num)))
      (Nat.le_sqrt'.mpr (by norm_num))
  have h529 : 23 ^ 2 ∈ squaresUpTo 1024 ∩ Finset.Icc (1024 / 2) 1024 := by
    refine Finset.mem_inter.mpr
      ⟨mem_squaresUpTo.mpr ⟨23, by norm_num, Nat.le_sqrt'.mpr (by norm_num), rfl⟩, ?_⟩
    rw [Finset.mem_Icc]
    norm_num
  have h1024 : 32 ^ 2 ∈ squaresUpTo 1024 ∩ Finset.Icc (1024 / 2) 1024 := by
    refine Finset.mem_inter.mpr
      ⟨mem_squaresUpTo.mpr ⟨32, by norm_num, Nat.le_sqrt'.mpr (by norm_num), rfl⟩, ?_⟩
    rw [Finset.mem_Icc]
    norm_num
  have hmin_sq : ∀ m : ℕ, m ^ 2 ∈ squaresUpTo 1024 ∩ Finset.Icc (1024 / 2) 1024 → 23 ≤ m := by
    intro m hm
    have hicc := Finset.mem_Icc.mp (Finset.mem_inter.mp hm).2
    by_contra hlt
    have hm22 : m ≤ 22 := by omega
    have hsq : m ^ 2 ≤ 22 ^ 2 := Nat.pow_le_pow_left hm22 2
    omega
  refine ⟨⟨h529, hmin_sq⟩, ?_, ?_⟩
  · have hstep : ∀ m : ℕ, 1024 / 2 ≤ m ^ 2 → (m + 1) ^ 2 ≤ 1024 →
        Nat.sqrt 23 * Nat.sqrt 23 ≤ 2 * m + 1 := by
      intro m hm1 _
      have hm23 : 23 ≤ m := by
        by_contra hlt
        have hm22 : m ≤ 22 := by omega
        have hsq : m ^ 2 ≤ 22 ^ 2 := Nat.pow_le_pow_left hm22 2
        omega
      rw [hD1]
      omega
    obtain ⟨X₁, hsubI, _, hqp, hcov, _⟩ := exists_isStepPairQuasiProg_cover_squares_Icc
      (N := 1024) (A := 1024 / 2) (B := 1024) (D := Nat.sqrt 23)
      (by norm_num) (by norm_num) le_rfl (by rw [hD1]; norm_num) hstep
    refine ⟨X₁, hqp, hsubI, fun q hq ↦ ?_⟩
    obtain ⟨hq_sq, hq_icc⟩ := Finset.mem_inter.mp hq
    rw [Finset.mem_Icc] at hq_icc
    exact hcov q hq_sq hq_icc.1 hq_icc.2
  · intro X₁ hqp hcov
    have h529X : 23 ^ 2 ∈ X₁ := hcov h529
    have h1024X : 32 ^ 2 ∈ X₁ := hcov h1024
    have hne : X₁.Nonempty := hqp.1
    have hmin_le : X₁.min' hne ≤ 23 ^ 2 := Finset.min'_le X₁ (23 ^ 2) h529X
    have hmax_ge : 32 ^ 2 ≤ X₁.max' hne := Finset.le_max' X₁ (32 ^ 2) h1024X
    have hsum_le : (consecutiveGaps X₁).sum ≤ (X₁.card - 1) * (Nat.sqrt 23 + 1) := by
      rw [← length_consecutiveGaps X₁]
      refine sum_le_length_mul_of_forall_le (consecutiveGaps X₁) fun g hg ↦ ?_
      rcases hqp.2 g hg with rfl | rfl <;> omega
    have htel := min'_add_sum_consecutiveGaps hne
    have hcard_ge : 100 ≤ X₁.card := by
      rw [hD1] at hsum_le
      omega
    have h3_lt : (3 : ℝ) ^ (1 / 4 : ℝ) < 7 / 5 := by
      have hpow := Real.rpow_lt_rpow (by norm_num) (show (3 : ℝ) < (7 / 5 : ℝ) ^ (4 : ℕ) by
        norm_num) (by norm_num : (0 : ℝ) < 1 / 4)
      have hr : ((7 / 5 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 7 / 5 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have h512_lt : ((1024 : ℝ) / 2) ^ (3 / 4 : ℝ) < 125 := by
      have hpow := Real.rpow_lt_rpow (by norm_num) (show ((1024 : ℝ) / 2) < (5 : ℝ) ^ (4 : ℕ) by
        norm_num) (by norm_num : (0 : ℝ) < 3 / 4)
      have hr : ((5 : ℝ) ^ (4 : ℕ)) ^ (3 / 4 : ℝ) = 125 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hlhs : ((3 : ℝ) ^ (1 / 4 : ℝ) / 2) * ((1024 : ℝ) / 2) ^ (3 / 4 : ℝ) < 88 := by
      have h1 : (3 : ℝ) ^ (1 / 4 : ℝ) / 2 < 7 / 10 := by linarith
      have hpos1 : 0 ≤ (3 : ℝ) ^ (1 / 4 : ℝ) / 2 := by positivity
      have hpos2 : 0 ≤ ((1024 : ℝ) / 2) ^ (3 / 4 : ℝ) := by positivity
      calc
        ((3 : ℝ) ^ (1 / 4 : ℝ) / 2) * ((1024 : ℝ) / 2) ^ (3 / 4 : ℝ)
            < (7 / 10 : ℝ) * 125 := mul_lt_mul' h1.le h512_lt hpos2 (by norm_num)
        _ < 88 := by norm_num
    have hcard_real : (100 : ℝ) ≤ (X₁.card : ℝ) := by exact_mod_cast hcard_ge
    linarith



private lemma card_modPrimeValueSet_C_mul_le (c : ℤ) (f : ℤ[X]) (p : ℕ) :
    (modPrimeValueSet (Polynomial.C c * f) p).card ≤ (modPrimeValueSet f p).card := by
  classical
  have hsub : modPrimeValueSet (Polynomial.C c * f) p ⊆
      (modPrimeValueSet f p).image (fun y : ZMod p ↦ (c : ZMod p) * y) := by
    intro y hy
    rw [mem_modPrimeValueSet] at hy
    obtain ⟨hp, x, hxy⟩ := hy
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, eq_intCast] at hxy
    refine Finset.mem_image.mpr ⟨f.eval₂ (Int.castRingHom (ZMod p)) x, ?_, hxy⟩
    exact mem_modPrimeValueSet.mpr ⟨hp, x, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma exists_mul_log_rpow_three_lt (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N ∧ C * Real.log (N : ℝ) ^ ((1 : ℝ) + 2) < (N : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((64 * max C 1) ^ 4)
  refine ⟨max K 2, fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_right K 2).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg h1N
  have hlog_le : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_rpow_div hN_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have hexp3 : Real.log (N : ℝ) ^ ((1 : ℝ) + 2) = Real.log (N : ℝ) ^ (3 : ℕ) := by
    rw [show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hcube : Real.log (N : ℝ) ^ (3 : ℕ) ≤ 64 * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hpow := pow_le_pow_left₀ hlog_nonneg hlog_le 3
    have h34 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (3 : ℕ) = (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      norm_num
    calc
      Real.log (N : ℝ) ^ (3 : ℕ) ≤ (4 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ (3 : ℕ) := hpow
      _ = 64 * ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (3 : ℕ) := by ring
      _ = 64 * (N : ℝ) ^ (3 / 4 : ℝ) := by rw [h34]
  have hM_nonneg : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right C 1)
  have hN14_gt : 64 * max C 1 < (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hKN : (64 * max C 1) ^ (4 : ℕ) < (N : ℝ) :=
      hK.trans_le (by exact_mod_cast (le_max_left K 2).trans hN)
    have hpow := Real.rpow_lt_rpow (by positivity) hKN (by norm_num : (0 : ℝ) < 1 / 4)
    have hlhs : ((64 * max C 1) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 64 * max C 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hC_le : C ≤ max C 1 := le_max_left C 1
  have hN34_pos : 0 < (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hN_pos _
  have hN14_34 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_add hN_pos]
    norm_num
  refine ⟨hN2, ?_⟩
  rw [hexp3]
  calc
    C * Real.log (N : ℝ) ^ (3 : ℕ) ≤ max C 1 * Real.log (N : ℝ) ^ (3 : ℕ) :=
      mul_le_mul_of_nonneg_right hC_le (pow_nonneg hlog_nonneg 3)
    _ ≤ max C 1 * (64 * (N : ℝ) ^ (3 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hcube hM_nonneg
    _ = (64 * max C 1) * (N : ℝ) ^ (3 / 4 : ℝ) := by ring
    _ < (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) :=
      mul_lt_mul_of_pos_right hN14_gt hN34_pos
    _ = (N : ℝ) := hN14_34

/-- Counterexample without positive leading coefficient: $f = -X^2$ has degree $2$, is
$(1/2, 3/4)$-shrinking and shrinking, yet $f_N = \emptyset$ gives $H_{1, 2}(f_N) = 1$ for all
$N \ge 1$, violating the asymptotic lower bound for all large $N$. -/
theorem counterexample_thm3_1_neg_leadingCoeff :
    let f : ℤ[X] := -Polynomial.X ^ 2
    f.natDegree = 2 ∧ IsEtaMuShrinkingPoly (1 / 2) (3 / 4) f ∧ IsShrinkingPoly f ∧
      (∀ N : ℕ, 1 ≤ N → quasiProgPolyCoverCost 1 f N = 1) ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        (quasiProgPolyCoverCost 1 f N : ℝ) <
          (1 / 2 : ℝ) *
            ((((1 - (3 / 4 : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ 2 / 200) *
              (N : ℝ) ^ ((2 : ℝ) / (f.natDegree : ℝ))) /
              Real.log N ^ ((1 : ℝ) + 2)) := by
  dsimp only
  have hdeg : (-Polynomial.X ^ 2 : ℤ[X]).natDegree = 2 := by
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
  have hshrink : IsEtaMuShrinkingPoly (1 / 2) (3 / 4) (-Polynomial.X ^ 2 : ℤ[X]) := by
    obtain ⟨P, hP, p₀, hp₀⟩ :=
      isEtaMuShrinkingPoly_X_pow_two (η := 1 / 2) (μ := 3 / 4)
        (by norm_num) (by norm_num) (by norm_num)
    rw [isEtaMuShrinkingPoly_iff]
    refine ⟨P, hP, p₀, fun p hp hge ↦ ?_⟩
    have hcard : (modPrimeValueSet (-Polynomial.X ^ 2 : ℤ[X]) p).card ≤
        (modPrimeValueSet (Polynomial.X ^ 2 : ℤ[X]) p).card := by
      have heq : (-Polynomial.X ^ 2 : ℤ[X]) = Polynomial.C (-1) * Polynomial.X ^ 2 := by
        simp
      rw [heq]
      exact card_modPrimeValueSet_C_mul_le (-1) (Polynomial.X ^ 2) p
    exact (Nat.cast_le.mpr hcard).trans_lt (hp₀ p hp hge)
  have hcost : ∀ N : ℕ, 1 ≤ N →
      quasiProgPolyCoverCost 1 (-Polynomial.X ^ 2 : ℤ[X]) N = 1 := by
    intro N hN
    refine quasiProgPolyCoverCost_eq_one_of_empty 1 (-Polynomial.X ^ 2) hN ?_
    ext n
    simp only [mem_natValueSetUpTo, Polynomial.eval_neg, Polynomial.eval_pow,
      Polynomial.eval_X, Finset.notMem_empty, iff_false, not_and, not_exists]
    intro hn1 _ x hsq
    have hle : -((x : ℤ) ^ 2) ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
    omega
  refine ⟨hdeg, hshrink, hshrink.isShrinkingPoly (by norm_num), hcost, ?_⟩
  let c : ℝ := (1 / 2 : ℝ) * ((1 - (3 / 4 : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ 2 / 200)
  obtain ⟨N₀, hN₀⟩ := exists_mul_log_rpow_three_lt (1 / c)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hN2, hlt⟩ := hN₀ N hN
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hpow_pos : 0 < Real.log (N : ℝ) ^ ((1 : ℝ) + 2) := Real.rpow_pos_of_pos hlog_pos _
  have hc_pos : 0 < c := by norm_num [c]
  have hcost1 : (quasiProgPolyCoverCost 1 (-Polynomial.X ^ 2 : ℤ[X]) N : ℝ) = 1 := by
    exact_mod_cast hcost N (by omega)
  have hrpow1 : (N : ℝ) ^ ((2 : ℝ) / ((-Polynomial.X ^ 2 : ℤ[X]).natDegree : ℝ)) = (N : ℝ) := by
    rw [hdeg]
    norm_num
  have h1_lt : 1 < c * (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) + 2) := by
    rw [lt_div_iff₀ hpow_pos, one_mul]
    have hmul := mul_lt_mul_of_pos_left hlt hc_pos
    rwa [← mul_assoc, mul_one_div_cancel hc_pos.ne', one_mul] at hmul
  have hrhs : (1 / 2 : ℝ) *
      ((((1 - (3 / 4 : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ 2 / 200) * (N : ℝ)) /
        Real.log (N : ℝ) ^ ((1 : ℝ) + 2)) =
      c * (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) + 2) := by
    simp only [c]; ring
  rw [hcost1, hrpow1, hrhs]
  exact h1_lt

/-- Counterexample without the hypothesis $\mu \le 1$: the monic polynomial $f = X$ of degree $1$
is $(1/2, 2)$-shrinking with covering cost $H_{1, 1}(f_N) \le N$, falling strictly below the
asymptotic $N^2 / \log^3 N$ bound for all large $N$. -/
theorem counterexample_thm3_1_mu_gt_one :
    let f : ℤ[X] := Polynomial.X
    f.natDegree = 1 ∧ f.Monic ∧ IsEtaMuShrinkingPoly (1 / 2) 2 f ∧
      (∀ N : ℕ, quasiProgPolyCoverCost 1 f N ≤ N) ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        (quasiProgPolyCoverCost 1 f N : ℝ) <
          (1 / 2 : ℝ) *
            ((((1 - (2 : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ 2 / 200) *
              (N : ℝ) ^ ((2 : ℝ) / (f.natDegree : ℝ))) /
              Real.log N ^ ((1 : ℝ) + 2)) := by
  dsimp only
  have hshrink : IsEtaMuShrinkingPoly (1 / 2) 2 (Polynomial.X : ℤ[X]) := by
    rw [isEtaMuShrinkingPoly_iff]
    refine ⟨{p : ℕ | p.Prime}, isEtaDensePrimeSet_primes (by norm_num) (by norm_num),
      2, fun p hp _ ↦ ?_⟩
    have hle : ((modPrimeValueSet (Polynomial.X : ℤ[X]) p).card : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast card_modPrimeValueSet_le Polynomial.X p
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    linarith
  refine ⟨Polynomial.natDegree_X, Polynomial.monic_X, hshrink,
    fun N ↦ quasiProgPolyCoverCost_le_self 1 Polynomial.X N, ?_⟩
  let c : ℝ := (1 / 2 : ℝ) * ((1 - (2 : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ 2 / 200)
  obtain ⟨N₀, hN₀⟩ := exists_mul_log_rpow_three_lt (1 / c)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hN2, hlt⟩ := hN₀ N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hpow_pos : 0 < Real.log (N : ℝ) ^ ((1 : ℝ) + 2) := Real.rpow_pos_of_pos hlog_pos _
  have hc_pos : 0 < c := by norm_num [c]
  have hcost_le : (quasiProgPolyCoverCost 1 (Polynomial.X : ℤ[X]) N : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast quasiProgPolyCoverCost_le_self 1 Polynomial.X N
  have hrpow2 : (N : ℝ) ^ ((2 : ℝ) / ((Polynomial.X : ℤ[X]).natDegree : ℝ)) = (N : ℝ) ^ 2 := by
    rw [Polynomial.natDegree_X]
    norm_num
  have hN_lt : (N : ℝ) < c * (N : ℝ) ^ 2 / Real.log (N : ℝ) ^ ((1 : ℝ) + 2) := by
    rw [lt_div_iff₀ hpow_pos]
    have hmul := mul_lt_mul_of_pos_left hlt hc_pos
    rw [← mul_assoc, mul_one_div_cancel hc_pos.ne', one_mul] at hmul
    have hmulN := mul_lt_mul_of_pos_right hmul hN_pos
    nlinarith [hmulN]
  rw [hrpow2]
  have hrhs : (1 / 2 : ℝ) *
      ((((1 - (2 : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ 2 / 200) * (N : ℝ) ^ 2) /
        Real.log (N : ℝ) ^ ((1 : ℝ) + 2)) =
      c * (N : ℝ) ^ 2 / Real.log (N : ℝ) ^ ((1 : ℝ) + 2) := by
    simp only [c]; ring
  rw [hrhs]
  exact hcost_le.trans_lt hN_lt

/-- Counterexample to the monic value-set asymptotic $|f_N| \ge (1 + o(1)) N^{1/d}$ when
$\mathrm{lc}(f) \ge 2$: $f = 2X^2$ is shrinking of degree $2$ with positive leading coefficient
$2$, yet $|f_N| < \frac{4}{5} N^{1/2}$ for all sufficiently large $N$. -/
theorem counterexample_proof_line294_nonmonic :
    let f : ℤ[X] := 2 * Polynomial.X ^ 2
    f.natDegree = 2 ∧ 0 < f.leadingCoeff ∧
      IsEtaMuShrinkingPoly (1 / 2) (3 / 4) f ∧ IsShrinkingPoly f ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ((natValueSetUpTo f N).card : ℝ) <
          (4 / 5 : ℝ) * (N : ℝ) ^ (1 / (f.natDegree : ℝ)) := by
  dsimp only
  have hf_eq : (2 * Polynomial.X ^ 2 : ℤ[X]) = Polynomial.C 2 * Polynomial.X ^ 2 := by simp
  have hdeg : (2 * Polynomial.X ^ 2 : ℤ[X]).natDegree = 2 := by
    rw [hf_eq, Polynomial.natDegree_C_mul_X_pow 2 2 (by decide)]
  have hlead : (2 * Polynomial.X ^ 2 : ℤ[X]).leadingCoeff = 2 := by
    rw [hf_eq, Polynomial.leadingCoeff_C_mul_X_pow]
  have hlead_pos : 0 < (2 * Polynomial.X ^ 2 : ℤ[X]).leadingCoeff := by omega
  have hshrink : IsEtaMuShrinkingPoly (1 / 2) (3 / 4) (2 * Polynomial.X ^ 2 : ℤ[X]) := by
    obtain ⟨P, hP, p₀, hp₀⟩ :=
      isEtaMuShrinkingPoly_X_pow_two (η := 1 / 2) (μ := 3 / 4)
        (by norm_num) (by norm_num) (by norm_num)
    rw [isEtaMuShrinkingPoly_iff]
    refine ⟨P, hP, p₀, fun p hp hge ↦ ?_⟩
    have hcard : (modPrimeValueSet (2 * Polynomial.X ^ 2 : ℤ[X]) p).card ≤
        (modPrimeValueSet (Polynomial.X ^ 2 : ℤ[X]) p).card := by
      rw [hf_eq]
      exact card_modPrimeValueSet_C_mul_le 2 (Polynomial.X ^ 2) p
    exact (Nat.cast_le.mpr hcard).trans_lt (hp₀ p hp hge)
  refine ⟨hdeg, hlead_pos, hshrink, hshrink.isShrinkingPoly (by norm_num), ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_card_natValueSetUpTo_bounds
    (2 * Polynomial.X ^ 2) (by omega) hlead_pos (1 / 10) (by norm_num)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hup := (hN₀ N ((le_max_left N₀ 1).trans hN)).2
  rw [hlead, hdeg] at hup
  rw [hdeg]
  have hdiv : ((N : ℝ) / (2 : ℤ)) ^ (1 / ((2 : ℕ) : ℝ)) =
      (N : ℝ) ^ (1 / (2 : ℝ)) * (1 / 2 : ℝ) ^ (1 / (2 : ℝ)) := by
    rw [Int.cast_ofNat, Nat.cast_ofNat, div_eq_mul_one_div,
      Real.mul_rpow hN_pos.le (by norm_num)]
  have hconst : (1 + (1 / 10 : ℝ)) * (1 / 2 : ℝ) ^ (1 / (2 : ℝ)) < 4 / 5 := by
    have hsq : ((1 + (1 / 10 : ℝ)) * (1 / 2 : ℝ) ^ (1 / (2 : ℝ))) ^ (2 : ℕ) < (4 / 5 : ℝ) ^ 2 := by
      have hhalf : ((1 / 2 : ℝ) ^ (1 / (2 : ℝ))) ^ (2 : ℕ) = 1 / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [mul_pow, hhalf]
      norm_num
    nlinarith [sq_nonneg ((1 + (1 / 10 : ℝ)) * (1 / 2 : ℝ) ^ (1 / (2 : ℝ)) - 4 / 5),
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 / 2 : ℝ)]
  have hrpow_pos : 0 < (N : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) := Real.rpow_pos_of_pos hN_pos _
  rw [hdiv] at hup
  have hmul : (1 + (1 / 10 : ℝ)) * ((N : ℝ) ^ (1 / (2 : ℝ)) * (1 / 2 : ℝ) ^ (1 / (2 : ℝ))) <
      (4 / 5 : ℝ) * (N : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) := by
    have h1 : (1 + (1 / 10 : ℝ)) * ((N : ℝ) ^ (1 / (2 : ℝ)) * (1 / 2 : ℝ) ^ (1 / (2 : ℝ))) =
        ((1 + (1 / 10 : ℝ)) * (1 / 2 : ℝ) ^ (1 / (2 : ℝ))) * (N : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) := by
      rw [Nat.cast_ofNat]
      ring
    rw [h1]
    exact mul_lt_mul_of_pos_right hconst hrpow_pos
  exact hup.trans_lt hmul



private lemma primeCount_univ_rat_eq_primeCounting (x : ℝ) :
    TauCeti.primeCount ℚ (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers ℚ))) x = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  classical
  rw [TauCeti.primeCount_eq_primeCount_natFloor, TauCeti.primeCount_eq_card,
    ← Nat.primesLE_card_eq_primeCounting]
  norm_cast
  have habs_gen : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      Ideal.absNorm v.asIdeal = Rat.HeightOneSpectrum.natGenerator v := fun v ↦ by
    rw [← Ideal.absNorm_map_of_ringEquiv
      (Rat.IsIntegralClosure.intEquiv (NumberField.RingOfIntegers ℚ)),
      ← Rat.HeightOneSpectrum.span_natGenerator, Ideal.absNorm_span_singleton]
    simp
  refine Finset.card_bij (fun v _ ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
    (fun v hv ↦ ?_)
    (fun v₁ _ v₂ _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))
    (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, TauCeti.mem_normLE, Set.mem_univ, and_true,
      Nat.mem_primesLE] at hv ⊢
    exact ⟨by exact_mod_cast (habs_gen v).symm ▸ hv,
      (Rat.HeightOneSpectrum.primesEquiv v).2⟩
  · rw [Nat.mem_primesLE] at hp
    let v := (Rat.HeightOneSpectrum.primesEquiv
      (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp.2⟩
    have hv_eq : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val
      ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).apply_symm_apply
        ⟨p, hp.2⟩)
    have hv_norm : Ideal.absNorm v.asIdeal = p := by
      rw [habs_gen]
      exact hv_eq
    refine ⟨v, ?_, hv_eq⟩
    simp only [Finset.mem_filter, TauCeti.mem_normLE, Set.mem_univ, and_true]
    exact_mod_cast hv_norm ▸ hp.1

private lemma log_le_rpow_two_twentyfifth :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 3 ≤ N ∧ Real.log (N : ℝ) ≤ (N : ℝ) ^ (2 / 25 : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((25 : ℝ) ^ (25 : ℕ))
  refine ⟨max K 3, fun N hN ↦ ?_⟩
  have hN3 : 3 ≤ N := (le_max_right K 3).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_le : Real.log (N : ℝ) ≤ 25 * (N : ℝ) ^ (1 / 25 : ℝ) := by
    have h := Real.log_le_rpow_div hN_pos.le (by norm_num : (0 : ℝ) < 1 / 25)
    linarith
  have hKN : (25 : ℝ) ^ (25 : ℕ) ≤ (N : ℝ) :=
    hK.le.trans (by exact_mod_cast (le_max_left K 3).trans hN)
  have h25_le : 25 ≤ (N : ℝ) ^ (1 / 25 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hKN (by norm_num : (0 : ℝ) ≤ 1 / 25)
    have hlhs : ((25 : ℝ) ^ (25 : ℕ)) ^ (1 / 25 : ℝ) = 25 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hprod : (N : ℝ) ^ (1 / 25 : ℝ) * (N : ℝ) ^ (1 / 25 : ℝ) = (N : ℝ) ^ (2 / 25 : ℝ) := by
    rw [← Real.rpow_add hN_pos]
    norm_num
  refine ⟨hN3, hlog_le.trans ?_⟩
  calc
    25 * (N : ℝ) ^ (1 / 25 : ℝ) ≤ (N : ℝ) ^ (1 / 25 : ℝ) * (N : ℝ) ^ (1 / 25 : ℝ) :=
      mul_le_mul_of_nonneg_right h25_le (Real.rpow_nonneg hN_pos.le _)
    _ = (N : ℝ) ^ (2 / 25 : ℝ) := hprod

/-- Primorial counterexample at the minimum block length $s = \lceil \log^2 N \rceil$: for all
sufficiently large $N$, taking $D = \prod_{p \le \frac{3}{5}\log N} p$ satisfies $1 \le D$,
$\log^2 N \le s$, $1 + (s - 1) D \le N$ (witnessed by an explicit $s$-term progression
$Z \subseteq [1, N]$ satisfying `IsBoundedStepPairQuasiProg D (Real.log N ^ A) Z` for all
$A \ge 0$), and $\frac{1}{2} \pi(\lfloor\sqrt{s}\rfloor) < \omega(D)$. -/
theorem counterexample_proof_line273_primorial :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ D s : ℕ, 1 ≤ D ∧ (Real.log N) ^ 2 ≤ (s : ℝ) ∧ 1 + (s - 1) * D ≤ N ∧
        (∃ Z : Finset ℕ, Z.card = s ∧ Z ⊆ Finset.Icc 1 N ∧
          ∀ A : ℝ, 0 ≤ A → IsBoundedStepPairQuasiProg D (Real.log N ^ A) Z) ∧
        (1 / 2 : ℝ) * (Nat.primeCounting ⌊Real.sqrt (s : ℝ)⌋₊ : ℝ) <
          (D.primeFactors.card : ℝ) := by
  have hiso := (TauCeti.primeCount_univ_isEquivalent_div_log ℚ).isLittleO
  have hev := Filter.eventually_atTop.mp (hiso.bound (show (0 : ℝ) < 1 / 20 by norm_num))
  obtain ⟨X₀, hX₀⟩ := hev
  let X₁ : ℝ := max X₀ 20
  obtain ⟨N₁, hN₁⟩ := log_le_rpow_two_twentyfifth
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (Real.exp ((5 / 3 : ℝ) * X₁))
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  obtain ⟨hN3, hlog_pow⟩ := hN₁ N ((le_max_left N₁ N₂).trans hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_gt1 : 1 < Real.log (N : ℝ) := by
    have hexp : Real.exp 1 < (N : ℝ) := Real.exp_one_lt_three.trans_le (by exact_mod_cast hN3)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp
  have hL_ge : (5 / 3 : ℝ) * X₁ ≤ Real.log (N : ℝ) := by
    have hexp_le : Real.exp ((5 / 3 : ℝ) * X₁) ≤ (N : ℝ) :=
      hN₂.trans (by exact_mod_cast (le_max_right N₁ N₂).trans hN)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
  let L : ℝ := Real.log (N : ℝ)
  let s : ℕ := ⌈L ^ 2⌉₊
  let D : ℕ := ∏ p ∈ Nat.primesLE ⌊(3 / 5 : ℝ) * L⌋₊, p
  have hD_eq : D = primorial ⌊(3 / 5 : ℝ) * L⌋₊ := (primorial_eq_prod_primesLE _).symm
  have hD_pos : 0 < D := by rw [hD_eq]; exact primorial_pos _
  have hs_ge : L ^ 2 ≤ (s : ℝ) := Nat.le_ceil _
  have hs1 : 1 ≤ s := Nat.ceil_pos.mpr (sq_pos_of_pos (zero_lt_one.trans hlog_gt1))
  have hs_sub_lt : ((s - 1 : ℕ) : ℝ) < L ^ 2 := by
    rw [Nat.cast_sub hs1, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (sq_nonneg L)]
  have hD_le_rpow : (D : ℝ) ≤ (N : ℝ) ^ (21 / 25 : ℝ) := by
    have hlogD_le : Real.log (D : ℝ) ≤ Real.log 4 * ((3 / 5 : ℝ) * L) := by
      have hth := Chebyshev.theta_le_log4_mul_x (x := (3 / 5 : ℝ) * L) (by positivity)
      rw [Chebyshev.theta_eq_log_primorial] at hth
      simpa [hD_eq] using hth
    have hlog4_lt : Real.log 4 * (3 / 5 : ℝ) < 21 / 25 := by
      rw [Real.log_four_eq]
      linarith [Real.log_two_lt_d9]
    have hlogD_rpow : Real.log (D : ℝ) ≤ Real.log ((N : ℝ) ^ (21 / 25 : ℝ)) := by
      rw [Real.log_rpow hN_pos]
      calc
        Real.log (D : ℝ) ≤ Real.log 4 * ((3 / 5 : ℝ) * L) := hlogD_le
        _ = (Real.log 4 * (3 / 5 : ℝ)) * L := by ring
        _ ≤ (21 / 25 : ℝ) * L := mul_le_mul_of_nonneg_right hlog4_lt.le (by positivity)
    exact (Real.log_le_log_iff (by exact_mod_cast hD_pos) (by positivity)).mp hlogD_rpow
  have hsD_le : 1 + (s - 1) * D ≤ N := by
    have hsq_rpow : L ^ 2 ≤ (N : ℝ) ^ (4 / 25 : ℝ) := by
      have h := pow_le_pow_left₀ (by positivity) hlog_pow 2
      have hpow : ((N : ℝ) ^ (2 / 25 : ℝ)) ^ (2 : ℕ) = (N : ℝ) ^ (4 / 25 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        norm_num
      linarith [h, hpow]
    have hrhs_eq : (N : ℝ) ^ (4 / 25 : ℝ) * (N : ℝ) ^ (21 / 25 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos]
      norm_num
    have hreal : (((s - 1) * D : ℕ) : ℝ) < (N : ℝ) := by
      push_cast
      calc
        ((s - 1 : ℕ) : ℝ) * (D : ℝ) < L ^ 2 * (D : ℝ) :=
          mul_lt_mul_of_pos_right hs_sub_lt (by exact_mod_cast hD_pos)
        _ ≤ L ^ 2 * (N : ℝ) ^ (21 / 25 : ℝ) :=
          mul_le_mul_of_nonneg_left hD_le_rpow (by positivity)
        _ ≤ (N : ℝ) ^ (4 / 25 : ℝ) * (N : ℝ) ^ (21 / 25 : ℝ) :=
          mul_le_mul_of_nonneg_right hsq_rpow (by positivity)
        _ = (N : ℝ) := hrhs_eq
    have hlt_nat : (s - 1) * D < N := by exact_mod_cast hreal
    omega
  let l : List ℕ := (List.range s).map (fun j ↦ 1 + j * D)
  have hl_sorted : l.SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [l, List.length_map, List.length_range] at hi hj
    simp only [l, List.getElem_map, List.getElem_range]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hD_pos) 1
  let Z : Finset ℕ := l.toFinset
  have hZ_card : Z.card = s := by
    rw [card_toFinset_of_sorted hl_sorted]
    simp [l]
  have hZ_sub : Z ⊆ Finset.Icc 1 N := by
    intro x hx
    simp only [Z, l, List.mem_toFinset, List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [Finset.mem_Icc]
    have hj_le : j ≤ s - 1 := by omega
    have hmul : j * D ≤ (s - 1) * D := Nat.mul_le_mul_right D hj_le
    omega
  have hZ_ne : Z.Nonempty := by
    refine ⟨1, ?_⟩
    simp only [Z, l, List.mem_toFinset, List.mem_map, List.mem_range]
    exact ⟨0, hs1, by simp⟩
  have hZ_gaps : ∀ g ∈ consecutiveGaps Z, g = D := by
    intro g hg
    rw [consecutiveGaps_toFinset_of_sorted hl_sorted, List.mem_iff_getElem] at hg
    obtain ⟨i, hi, rfl⟩ := hg
    rw [List.getElem_zipWith, List.getElem_tail]
    have hi_len : i + 1 < l.length := by
      have hlen := hi
      simp only [List.length_zipWith, List.length_tail] at hlen
      omega
    have hi_s : i < s := by simpa [l] using Nat.lt_of_succ_lt hi_len
    have hi1_s : i + 1 < s := by simpa [l] using hi_len
    simp only [l, List.getElem_map, List.getElem_range]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hZ_qp : IsStepPairQuasiProg D Z := ⟨hZ_ne, fun g hg ↦ Or.inl (hZ_gaps g hg)⟩
  have hZ_cnt : (consecutiveGaps Z).count (D + 1) = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    have := hZ_gaps (D + 1) hmem
    omega
  have hZ_bqp : ∀ A : ℝ, 0 ≤ A → IsBoundedStepPairQuasiProg D (Real.log N ^ A) Z := by
    intro A _
    refine ⟨hZ_qp, ?_⟩
    rw [hZ_cnt, Nat.cast_zero]
    exact Real.rpow_nonneg (by linarith [hlog_gt1]) A
  have hpi_bounds : ∀ x : ℝ, X₁ ≤ x →
      (19 / 20 : ℝ) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
        (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (21 / 20 : ℝ) * (x / Real.log x) := by
    intro x hx
    have hx20 : 20 ≤ x := (le_max_right X₀ 20).trans hx
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hq_nonneg : 0 ≤ x / Real.log x := div_nonneg (by linarith) hlogx_pos.le
    have hb := hX₀ x ((le_max_left X₀ 20).trans hx)
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hq_nonneg] at hb
    rw [← primeCount_univ_rat_eq_primeCounting x]
    rcases abs_le.mp hb with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩
  have hx_lo : X₁ ≤ (3 / 5 : ℝ) * L := by linarith
  have hx_hi : X₁ ≤ L + 1 := by
    have hX1_pos : 0 ≤ X₁ := le_trans (by norm_num) (le_max_right X₀ 20)
    linarith
  have h35_ge20 : 20 ≤ (3 / 5 : ℝ) * L := (le_max_right X₀ 20).trans hx_lo
  have hsqrt_le : Real.sqrt (s : ℝ) ≤ L + 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : (s : ℝ) < L ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg L)
    nlinarith [hlog_gt1]
  have hcnt_le : (Nat.primeCounting ⌊Real.sqrt (s : ℝ)⌋₊ : ℝ) ≤
      (21 / 20 : ℝ) * ((L + 1) / Real.log (L + 1)) := by
    have hfl : ⌊Real.sqrt (s : ℝ)⌋₊ ≤ ⌊L + 1⌋₊ := Nat.floor_mono hsqrt_le
    have hmono : (Nat.primeCounting ⌊Real.sqrt (s : ℝ)⌋₊ : ℝ) ≤ (Nat.primeCounting ⌊L + 1⌋₊ : ℝ) :=
      Nat.cast_le.mpr (Nat.monotone_primeCounting hfl)
    exact hmono.trans (hpi_bounds (L + 1) hx_hi).2
  have hD_card : (D.primeFactors.card : ℝ) = (Nat.primeCounting ⌊(3 / 5 : ℝ) * L⌋₊ : ℝ) := by
    rw [hD_eq, primeFactors_primorial, Nat.primesLE_card_eq_primeCounting]
  have hcard_ge : (57 / 100 : ℝ) * (L / Real.log ((3 / 5 : ℝ) * L)) ≤
      (D.primeFactors.card : ℝ) := by
    rw [hD_card]
    have hlo := (hpi_bounds ((3 / 5 : ℝ) * L) hx_lo).1
    have hring : (19 / 20 : ℝ) * ((3 / 5 : ℝ) * L / Real.log ((3 / 5 : ℝ) * L)) =
        (57 / 100 : ℝ) * (L / Real.log ((3 / 5 : ℝ) * L)) := by ring
    linarith
  have hlog_35_pos : 0 < Real.log ((3 / 5 : ℝ) * L) := Real.log_pos (by linarith)
  have hlog_cmp : Real.log ((3 / 5 : ℝ) * L) ≤ Real.log (L + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hnum_lt : (21 / 40 : ℝ) * (L + 1) < (57 / 100 : ℝ) * L := by linarith
  have hsep : (1 / 2 : ℝ) * ((21 / 20 : ℝ) * ((L + 1) / Real.log (L + 1))) <
      (57 / 100 : ℝ) * (L / Real.log ((3 / 5 : ℝ) * L)) := by
    have hdiv1 : ((21 / 40 : ℝ) * (L + 1)) / Real.log (L + 1) <
        ((57 / 100 : ℝ) * L) / Real.log (L + 1) :=
      div_lt_div_of_pos_right hnum_lt (hlog_35_pos.trans_le hlog_cmp)
    have hdiv2 : ((57 / 100 : ℝ) * L) / Real.log (L + 1) ≤
        ((57 / 100 : ℝ) * L) / Real.log ((3 / 5 : ℝ) * L) :=
      div_le_div_of_nonneg_left (by positivity) hlog_35_pos hlog_cmp
    have hring1 : (1 / 2 : ℝ) * ((21 / 20 : ℝ) * ((L + 1) / Real.log (L + 1))) =
        ((21 / 40 : ℝ) * (L + 1)) / Real.log (L + 1) := by ring
    have hring2 : (57 / 100 : ℝ) * (L / Real.log ((3 / 5 : ℝ) * L)) =
        ((57 / 100 : ℝ) * L) / Real.log ((3 / 5 : ℝ) * L) := by ring
    linarith [hdiv1.trans_le hdiv2]
  exact ⟨D, s, hD_pos, hs_ge, hsD_le, ⟨Z, hZ_card, hZ_sub, hZ_bqp⟩,
    (mul_le_mul_of_nonneg_left hcnt_le (by norm_num)).trans_lt (hsep.trans_le hcard_ge)⟩

end Papers.arxiv_2302_00408
