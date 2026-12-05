module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae san Kim, Hye Kyung Kim, Taekyun Kim,
   "New approach to $\lambda$-stirling numbers", arXiv:2308.09486,
   https://arxiv.org/abs/2308.09486. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09486.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Partial Fractions and Second-Kind $\lambda$-Stirling Generating Functions

Formalization of Equations (13)–(17), Theorem 3 (`eq18`), and Remark 5 of Kim, Kim, and Kim,
*New approach to $\lambda$-Stirling numbers* (`arXiv:2308.09486v1`, Section 2): partial fraction
expansion of $(x(x + \lambda)\cdots(x + k\lambda))^{-1}$, punctured residue limits, Laurent
expansion in powers of $x^{-1}$, and ordinary and exponential generating functions of
$\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$.

## Main declarations

- `partialFractionCoeff`, `partialFractionCoeff_def`,
  `inv_lambdaAscFactorial_succ_eq_sum_partialFraction`: partial fraction decomposition (13)–(17)
  of $(x(x + \lambda)\cdots(x + k\lambda))^{-1}$.
- `tendsto_partialFraction_residue`: punctured residue limit (14)–(15) at $x = -m\lambda$.
- `inv_lambdaAscFactorial_succ_hasSum`, `inv_lambdaAscFactorial_succ_hasSum_shift`,
  `inv_lambdaAscFactorial_succ_eq_tsum`: Theorem 3 (`eq18`), inverse rising-factorial Laurent
  expansion in powers of $x^{-1}$.
- `ogf_lambdaStirlingSecond_hasSum`, `egf_lambdaStirlingSecond_hasSum`,
  `real_egf_lambdaStirlingSecond_hasSum`: Remark 5, ordinary and exponential generating functions
  of $\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.09486v1`, Section 2):

- `\label{eq13}`–`\label{eq17}`: `partialFractionCoeff`, `partialFractionCoeff_def`,
  `inv_lambdaAscFactorial_succ_eq_sum_partialFraction`, `tendsto_partialFraction_residue`.
- Theorem 3: `inv_lambdaAscFactorial_succ_hasSum`,
  `inv_lambdaAscFactorial_succ_hasSum_shift`, `inv_lambdaAscFactorial_succ_eq_tsum`.
- Remark 5: `ogf_lambdaStirlingSecond_hasSum`, `egf_lambdaStirlingSecond_hasSum`,
  `real_egf_lambdaStirlingSecond_hasSum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_09486

open Finset Filter Topology

/-! ### Partial fraction decomposition of $(x(x + \lambda)\cdots(x + k\lambda))^{-1}$ -/

section PartialFractions

variable {K : Type*} [Field K] [CharZero K]

/-- The partial fraction coefficient
$A_{m, \lambda} = \frac{(-1)^m}{\lambda^k k!} \binom{k}{m}$ in Equations (13)–(16). -/
noncomputable def partialFractionCoeff (lam : K) (k m : ℕ) : K :=
  (1 / lam ^ k) * ((-1 : K) ^ m / (k.factorial : K)) * (k.choose m : K)

omit [CharZero K] in
/-- Unfolding identity for `partialFractionCoeff`. -/
theorem partialFractionCoeff_def (lam : K) (k m : ℕ) :
    partialFractionCoeff lam k m =
      (1 / lam ^ k) * ((-1 : K) ^ m / (k.factorial : K)) * (k.choose m : K) := rfl

/-- **Equations (13)–(17)**: Partial fraction decomposition
$\frac{1}{x(x + \lambda)\cdots(x + k\lambda)} =
\sum_{l=0}^{k} \frac{(-1)^l}{\lambda^k k!} \binom{k}{l} \frac{1}{x + l\lambda}$
for $\lambda \ne 0$ and $x + l\lambda \ne 0$ ($0 \le l \le k$). -/
theorem inv_lambdaAscFactorial_succ_eq_sum_partialFraction
    {lam x : K} (hlam : lam ≠ 0) (k : ℕ)
    (hx : ∀ l ∈ Finset.range (k + 1), x + (l : K) * lam ≠ 0) :
    1 / lambdaAscFactorial lam x (k + 1) =
      ∑ l ∈ Finset.range (k + 1),
        partialFractionCoeff lam k l * (1 / (x + (l : K) * lam)) := by
  induction k with
  | zero =>
    simp [partialFractionCoeff_def]
  | succ k ih =>
    have hx_prev : ∀ l ∈ Finset.range (k + 1), x + (l : K) * lam ≠ 0 := fun l hl ↦
      hx l (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hl)))
    have hxk1 : x + ((k + 1 : ℕ) : K) * lam ≠ 0 :=
      hx (k + 1) (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))
    rw [lambdaAscFactorial_succ, ← one_div_mul_one_div, ih hx_prev, Finset.sum_mul]
    have hsplit : ∀ l ∈ Finset.range (k + 1),
        partialFractionCoeff lam k l * (1 / (x + (l : K) * lam)) *
          (1 / (x + ((k + 1 : ℕ) : K) * lam)) =
          partialFractionCoeff lam (k + 1) l * (1 / (x + (l : K) * lam)) -
            partialFractionCoeff lam (k + 1) l * (1 / (x + ((k + 1 : ℕ) : K) * lam)) := by
      intro l hl
      have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hxl : x + (l : K) * lam ≠ 0 := hx_prev l hl
      have hdiff_nat : (k + 1 - l : ℕ) ≠ 0 := by omega
      have hdiff_ne : ((k + 1 - l : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hdiff_nat
      have hfac_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfac1_ne : ((k + 1).factorial : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      have hpow_ne : lam ^ k ≠ 0 := pow_ne_zero k hlam
      have hchoose_rel : ((k + 1).choose l : K) * ((k + 1 - l : ℕ) : K) =
          ((k + 1 : ℕ) : K) * (k.choose l : K) := by
        have hnat2 : (k + 1).choose l * (k + 1 - l) = (k + 1) * k.choose l := by
          have hfac_eq := Nat.choose_mul_factorial_mul_factorial (by omega : l ≤ k + 1)
          have hfac_eq0 := Nat.choose_mul_factorial_mul_factorial hlk
          have hsub : k + 1 - l = (k - l) + 1 := by omega
          rw [hsub, Nat.factorial_succ] at hfac_eq
          have hmul : ((k + 1).choose l * (k + 1 - l)) * (l.factorial * (k - l).factorial) =
              ((k + 1) * k.choose l) * (l.factorial * (k - l).factorial) := by
            calc ((k + 1).choose l * (k + 1 - l)) * (l.factorial * (k - l).factorial)
              _ = (k + 1).choose l * l.factorial * ((k - l + 1) * (k - l).factorial) := by
                  rw [hsub]; ring
              _ = (k + 1).factorial := hfac_eq
              _ = (k + 1) * k.factorial := Nat.factorial_succ k
              _ = (k + 1) * (k.choose l * l.factorial * (k - l).factorial) := by rw [← hfac_eq0]
              _ = ((k + 1) * k.choose l) * (l.factorial * (k - l).factorial) := by ring
          exact Nat.eq_of_mul_eq_mul_right
            (Nat.mul_pos (Nat.factorial_pos l) (Nat.factorial_pos (k - l))) hmul
        exact_mod_cast hnat2
      have hcoeff_rel :
          partialFractionCoeff lam k l =
            partialFractionCoeff lam (k + 1) l * (((k + 1 - l : ℕ) : K) * lam) := by
        simp only [partialFractionCoeff_def, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        field_simp [hlam, hfac_ne, hfac1_ne, hpow_ne, hdiff_ne]
        linear_combination -hchoose_rel
      have hpf :
          (1 / (x + (l : K) * lam)) * (1 / (x + ((k + 1 : ℕ) : K) * lam)) *
            (((k + 1 - l : ℕ) : K) * lam) =
          1 / (x + (l : K) * lam) - 1 / (x + ((k + 1 : ℕ) : K) * lam) := by
        have hsub_cast : (((k + 1 - l : ℕ) : K) * lam) =
            (x + ((k + 1 : ℕ) : K) * lam) - (x + (l : K) * lam) := by
          have hcast : ((k + 1 - l : ℕ) : K) = ((k + 1 : ℕ) : K) - (l : K) := by
            rw [Nat.cast_sub (by omega : l ≤ k + 1)]
          rw [hcast]
          ring
        rw [hsub_cast, div_sub_div (1 : K) (1 : K) hxl hxk1, one_mul, mul_one,
          one_div_mul_one_div, mul_comm (1 / _), mul_one_div]
      calc partialFractionCoeff lam k l * (1 / (x + (l : K) * lam)) *
            (1 / (x + ((k + 1 : ℕ) : K) * lam))
        _ = partialFractionCoeff lam (k + 1) l *
              ((1 / (x + (l : K) * lam)) * (1 / (x + ((k + 1 : ℕ) : K) * lam)) *
                (((k + 1 - l : ℕ) : K) * lam)) := by
            rw [hcoeff_rel]; ring
        _ = partialFractionCoeff lam (k + 1) l *
              (1 / (x + (l : K) * lam) - 1 / (x + ((k + 1 : ℕ) : K) * lam)) := by
            rw [hpf]
        _ = partialFractionCoeff lam (k + 1) l * (1 / (x + (l : K) * lam)) -
              partialFractionCoeff lam (k + 1) l * (1 / (x + ((k + 1 : ℕ) : K) * lam)) := by
            ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_range_succ (fun l ↦ partialFractionCoeff lam (k + 1) l *
        (1 / (x + (l : K) * lam))) (k + 1)]
    have halt :
        ∑ l ∈ Finset.range (k + 1), partialFractionCoeff lam (k + 1) l =
          -partialFractionCoeff lam (k + 1) (k + 1) := by
      have hbinom : ∑ l ∈ Finset.range (k + 2),
          (-1 : K) ^ l * (1 : K) ^ (k + 1 - l) * ((k + 1).choose l : K) = 0 := by
        rw [← add_pow (-1 : K) (1 : K) (k + 1)]
        norm_num
      simp only [one_pow, mul_one, Finset.sum_range_succ _ (k + 1), Nat.choose_self,
        Nat.cast_one] at hbinom
      have hsum_neg : ∑ l ∈ Finset.range (k + 1), (-1 : K) ^ l * ((k + 1).choose l : K) =
          -((-1 : K) ^ (k + 1)) := eq_neg_of_add_eq_zero_left hbinom
      calc ∑ l ∈ Finset.range (k + 1), partialFractionCoeff lam (k + 1) l
        _ = (1 / lam ^ (k + 1) / ((k + 1).factorial : K)) *
              ∑ l ∈ Finset.range (k + 1), (-1 : K) ^ l * ((k + 1).choose l : K) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by
              simp only [partialFractionCoeff_def]; ring
        _ = -partialFractionCoeff lam (k + 1) (k + 1) := by
            rw [hsum_neg, partialFractionCoeff_def, Nat.choose_self, Nat.cast_one]; ring
    rw [halt]
    ring

end PartialFractions

/-! ### Residue limit characterization (Equations 14–15) -/

section ResidueLimit

variable {𝕜 : Type*} [NormedField 𝕜] [CharZero 𝕜]

/-- **Equations (14)–(15)**: Punctured residue limit
$\lim_{x \to -m\lambda} \frac{x + m\lambda}{x(x + \lambda)\cdots(x + k\lambda)} =
A_{m, \lambda}$ for $0 \le m \le k$ and $\lambda \ne 0$. -/
theorem tendsto_partialFraction_residue {lam : 𝕜} (hlam : lam ≠ 0) {k m : ℕ} (hmk : m ≤ k) :
    Tendsto (fun x : 𝕜 ↦ (x + (m : 𝕜) * lam) / lambdaAscFactorial lam x (k + 1))
      (𝓝[≠] (-(m : 𝕜) * lam)) (𝓝 (partialFractionCoeff lam k m)) := by
  have hprod1_all : ∀ n : ℕ,
      ∏ j ∈ Finset.range n, (-(n : 𝕜) * lam + (j : 𝕜) * lam) =
        (-1 : 𝕜) ^ n * lam ^ n * (n.factorial : 𝕜) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ']
      have hshift :
          ∏ j ∈ Finset.range n, (-((n + 1 : ℕ) : 𝕜) * lam + ((j + 1 : ℕ) : 𝕜) * lam) =
            ∏ j ∈ Finset.range n, (-(n : 𝕜) * lam + (j : 𝕜) * lam) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        push_cast; ring
      rw [hshift, ih, Nat.factorial_succ]
      push_cast
      rw [pow_succ', pow_succ']
      ring
  let P : 𝕜 → 𝕜 := fun x ↦
    (∏ j ∈ Finset.range m, (x + (j : 𝕜) * lam)) *
      ∏ j ∈ Finset.Icc (m + 1) k, (x + (j : 𝕜) * lam)
  have hfac : ∀ x : 𝕜, lambdaAscFactorial lam x (k + 1) = (x + (m : 𝕜) * lam) * P x := fun x ↦ by
    rw [lambdaAscFactorial_def]
    have hsplit1 : Finset.range (k + 1) = Finset.range (m + 1) ∪ Finset.Icc (m + 1) k := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Icc (m + 1) k) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range] at hj1
      simp only [Finset.mem_Icc] at hj2
      omega
    rw [hsplit1, Finset.prod_union hdisj, Finset.prod_range_succ]
    dsimp only [P]
    ring
  have hP0 : P (-(m : 𝕜) * lam) ≠ 0 := by
    dsimp only [P]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    · have hjm : j < m := Finset.mem_range.mp hj
      have hne : ((j : 𝕜) - (m : 𝕜)) ≠ 0 := by
        exact_mod_cast (by omega : (j : ℤ) - (m : ℤ) ≠ 0)
      have heq : -(m : 𝕜) * lam + (j : 𝕜) * lam = ((j : 𝕜) - (m : 𝕜)) * lam := by ring
      rw [heq]; exact mul_ne_zero hne hlam
    · have hmj : m + 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hne : ((j : 𝕜) - (m : 𝕜)) ≠ 0 := by
        exact_mod_cast (by omega : (j : ℤ) - (m : ℤ) ≠ 0)
      have heq : -(m : 𝕜) * lam + (j : 𝕜) * lam = ((j : 𝕜) - (m : 𝕜)) * lam := by ring
      rw [heq]; exact mul_ne_zero hne hlam
  have hcont : ContinuousAt (fun x : 𝕜 ↦ (P x)⁻¹) (-(m : 𝕜) * lam) := by
    refine ContinuousAt.inv₀ (Continuous.continuousAt ?_) hP0
    dsimp only [P]
    fun_prop
  have heval : (P (-(m : 𝕜) * lam))⁻¹ = partialFractionCoeff lam k m := by
    have hprod2 :
        ∏ j ∈ Finset.Icc (m + 1) k, (-(m : 𝕜) * lam + (j : 𝕜) * lam) =
          lam ^ (k - m) * ((k - m).factorial : 𝕜) := by
      have hbij :
          ∏ j ∈ Finset.Icc (m + 1) k, (-(m : 𝕜) * lam + (j : 𝕜) * lam) =
            ∏ i ∈ Finset.range (k - m), (((i + 1 : ℕ) : 𝕜) * lam) := by
        refine Finset.prod_bij (fun j _ ↦ j - (m + 1))
          (fun j hj ↦ Finset.mem_range.mpr (by
            have := Finset.mem_Icc.mp hj; omega))
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            have := Finset.mem_Icc.mp hj₁
            have := Finset.mem_Icc.mp hj₂
            omega)
          (fun i hi ↦ ⟨i + m + 1, Finset.mem_Icc.mpr ⟨by omega, by
            have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
          (fun j hj ↦ by
            have hmj : m + 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hcast : ((j - (m + 1) + 1 : ℕ) : 𝕜) = (j : 𝕜) - (m : 𝕜) := by
              have : j - (m + 1) + 1 = j - m := by omega
              rw [this, Nat.cast_sub (by omega : m ≤ j)]
            rw [hcast]; ring)
      rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial, mul_comm]
    have hPval : P (-(m : 𝕜) * lam) =
        (-1 : 𝕜) ^ m * lam ^ k * (m.factorial : 𝕜) * ((k - m).factorial : 𝕜) := by
      dsimp only [P]
      rw [hprod1_all m, hprod2]
      have hpow : lam ^ m * lam ^ (k - m) = lam ^ k := by
        rw [← pow_add, Nat.add_sub_of_le hmk]
      calc (-1 : 𝕜) ^ m * lam ^ m * (m.factorial : 𝕜) *
              (lam ^ (k - m) * ((k - m).factorial : 𝕜))
        _ = (-1 : 𝕜) ^ m * (lam ^ m * lam ^ (k - m)) *
              (m.factorial : 𝕜) * ((k - m).factorial : 𝕜) := by ring
        _ = (-1 : 𝕜) ^ m * lam ^ k * (m.factorial : 𝕜) * ((k - m).factorial : 𝕜) := by
            rw [hpow]
    rw [hPval, partialFractionCoeff_def]
    have hchoose : (k.choose m : 𝕜) * (m.factorial : 𝕜) * ((k - m).factorial : 𝕜) =
        (k.factorial : 𝕜) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
    have hfac_ne : (k.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hm_ne : (m.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hkm_ne : ((k - m).factorial : 𝕜) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - m))
    have hpow_ne : lam ^ k ≠ 0 := pow_ne_zero k hlam
    have hsign_ne : (-1 : 𝕜) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [hfac_ne, hm_ne, hkm_ne, hpow_ne, hsign_ne]
    calc (k.factorial : 𝕜) = (k.choose m : 𝕜) * (m.factorial : 𝕜) * ((k - m).factorial : 𝕜) :=
          hchoose.symm
      _ = (k.choose m : 𝕜) * ((-1 : 𝕜) ^ m * (-1 : 𝕜) ^ m) *
            (m.factorial : 𝕜) * ((k - m).factorial : 𝕜) := by
          have : (-1 : 𝕜) ^ m * (-1 : 𝕜) ^ m = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          rw [this, mul_one]
      _ = ((-1 : 𝕜) ^ m) ^ 2 * (m.factorial : 𝕜) * ((k - m).factorial : 𝕜) * (k.choose m : 𝕜) := by
          ring
  have ht : Tendsto (fun x : 𝕜 ↦ (P x)⁻¹) (𝓝 (-(m : 𝕜) * lam))
      (𝓝 (partialFractionCoeff lam k m)) := heval ▸ hcont.tendsto
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ -(m : 𝕜) * lam)
  have hlin : x + (m : 𝕜) * lam ≠ 0 := fun h0 ↦ hx (by linear_combination h0)
  rw [hfac x, div_mul_eq_div_div, div_self hlin, one_div]

end ResidueLimit

/-! ### Theorem 3 and Remark 5: Inverse-factorial series and generating functions -/

section TheoremThreeAndRemarkFive

variable {𝕜 : Type*} [NormedField 𝕜] [CharZero 𝕜]

/-- **Theorem 3** (`eq18`): For $k \ge 0$ and $\|x\| > k \|\lambda\|$,
$\frac{1}{x(x + \lambda)\cdots(x + k\lambda)} =
\sum_{n=k}^{\infty} (-1)^{n - k} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda
\left(\frac{1}{x}\right)^{n + 1}$. -/
theorem inv_lambdaAscFactorial_succ_hasSum
    {lam x : 𝕜} (k : ℕ) (hx : (k : ℝ) * ‖lam‖ < ‖x‖) :
    HasSum
      (fun n : ℕ ↦ (-1 : 𝕜) ^ (n - k) * lambdaStirlingSecond lam n k * (1 / x) ^ (n + 1))
      (1 / lambdaAscFactorial lam x (k + 1)) := by
  have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) (norm_nonneg lam)) hx
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
  by_cases hlam : lam = 0
  · subst hlam
    have hsingle : HasSum (fun n : ℕ ↦
        (-1 : 𝕜) ^ (n - k) * lambdaStirlingSecond (0 : 𝕜) n k * (1 / x) ^ (n + 1))
        ((-1 : 𝕜) ^ (k - k) * lambdaStirlingSecond (0 : 𝕜) k k * (1 / x) ^ (k + 1)) := by
      refine hasSum_single k fun n hnk ↦ ?_
      simp [lambdaStirlingSecond_zero_left, hnk]
    simpa [lambdaAscFactorial_zero_left, pow_succ, mul_comm] using hsingle
  · have hnat_le : ∀ m : ℕ, ‖(m : 𝕜)‖ ≤ (m : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ, Nat.cast_succ]
        exact (norm_add_le (m : 𝕜) 1).trans (by rw [norm_one]; linarith)
    have hxl_ne : ∀ l ∈ Finset.range (k + 1), x + (l : 𝕜) * lam ≠ 0 := by
      intro l hl
      have hlk : (l : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
      have hnorm : ‖(l : 𝕜) * lam‖ < ‖x‖ := by
        rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ((hnat_le l).trans hlk) (norm_nonneg lam))
          hx
      intro h0
      have heq : x = -((l : 𝕜) * lam) := eq_neg_of_add_eq_zero_left h0
      rw [heq, norm_neg] at hnorm
      exact lt_irrefl _ hnorm
    have hgeom : ∀ l ∈ Finset.range (k + 1),
        HasSum (fun n : ℕ ↦
          partialFractionCoeff lam k l * ((-1 : 𝕜) ^ n * ((l : 𝕜) * lam) ^ n * (1 / x) ^ (n + 1)))
          (partialFractionCoeff lam k l * (1 / (x + (l : 𝕜) * lam))) := by
      intro l hl
      have hlk : (l : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
      have hr : ‖-((l : 𝕜) * lam / x)‖ < 1 := by
        rw [norm_neg, norm_div, norm_mul, div_lt_one hx_pos]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ((hnat_le l).trans hlk) (norm_nonneg lam))
          hx
      have hg := (hasSum_geometric_of_norm_lt_one hr).mul_left
        (partialFractionCoeff lam k l * (1 / x))
      have hval : partialFractionCoeff lam k l * (1 / x) * (1 - -((l : 𝕜) * lam / x))⁻¹ =
          partialFractionCoeff lam k l * (1 / (x + (l : 𝕜) * lam)) := by
        have hxl := hxl_ne l hl
        field_simp [hx_ne, hxl]
        ring
      rw [hval] at hg
      refine hg.congr_fun fun n ↦ ?_
      rw [← neg_div, neg_eq_neg_one_mul ((l : 𝕜) * lam), mul_pow, div_pow, one_pow, pow_succ']
      ring
    have hsum := hasSum_sum hgeom
    rw [← inv_lambdaAscFactorial_succ_eq_sum_partialFraction hlam k hxl_ne] at hsum
    refine hsum.congr_fun fun n ↦ ?_
    rcases lt_or_ge n k with hnk | hkn
    · have hst0 : lambdaStirlingSecond lam n k = 0 := lambdaStirlingSecond_eq_zero_of_lt lam hnk
      rw [hst0, mul_zero, zero_mul]
      have hchoose0 : (∑ l ∈ Finset.range (k + 1),
          (-1 : 𝕜) ^ (k - l) * (k.choose l : 𝕜) * (l : 𝕜) ^ n) = 0 := by
        have hnat := factorial_mul_lambdaStirlingSecond_eq_alternating_sum (1 : 𝕜) n k
        rw [lambdaStirlingSecond_eq_zero_of_lt (1 : 𝕜) hnk, mul_zero] at hnat
        simpa [mul_comm] using hnat.symm
      have hrearr :
          (∑ l ∈ Finset.range (k + 1),
            partialFractionCoeff lam k l *
              ((-1 : 𝕜) ^ n * ((l : 𝕜) * lam) ^ n * (1 / x) ^ (n + 1))) =
          ((-1 : 𝕜) ^ (n + k) * lam ^ n / (lam ^ k * (k.factorial : 𝕜)) * (1 / x) ^ (n + 1)) *
            (∑ l ∈ Finset.range (k + 1),
              (-1 : 𝕜) ^ (k - l) * (k.choose l : 𝕜) * (l : 𝕜) ^ n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hev : (-1 : 𝕜) ^ (2 * (k - l)) = 1 := by rw [pow_mul]; norm_num
        have hsign : (-1 : 𝕜) ^ l * (-1 : 𝕜) ^ n = (-1 : 𝕜) ^ (n + k) * (-1 : 𝕜) ^ (k - l) := by
          calc (-1 : 𝕜) ^ l * (-1 : 𝕜) ^ n = (-1 : 𝕜) ^ (l + n) := (pow_add _ _ _).symm
            _ = (-1 : 𝕜) ^ (l + n) * (-1 : 𝕜) ^ (2 * (k - l)) := by rw [hev, mul_one]
            _ = (-1 : 𝕜) ^ ((l + n) + 2 * (k - l)) := (pow_add _ _ _).symm
            _ = (-1 : 𝕜) ^ (n + k + (k - l)) := by congr 1; omega
            _ = (-1 : 𝕜) ^ (n + k) * (-1 : 𝕜) ^ (k - l) := pow_add _ _ _
        simp only [partialFractionCoeff_def, mul_pow]
        calc 1 / lam ^ k * ((-1 : 𝕜) ^ l / (k.factorial : 𝕜)) * (k.choose l : 𝕜) *
              ((-1 : 𝕜) ^ n * ((l : 𝕜) ^ n * lam ^ n) * (1 / x) ^ (n + 1))
          _ = (((-1 : 𝕜) ^ l * (-1 : 𝕜) ^ n) * lam ^ n / (lam ^ k * (k.factorial : 𝕜)) *
                (1 / x) ^ (n + 1)) * ((k.choose l : 𝕜) * (l : 𝕜) ^ n) := by ring
          _ = ((-1 : 𝕜) ^ (n + k) * lam ^ n / (lam ^ k * (k.factorial : 𝕜)) * (1 / x) ^ (n + 1)) *
                ((-1 : 𝕜) ^ (k - l) * (k.choose l : 𝕜) * (l : 𝕜) ^ n) := by
              rw [hsign]; ring
      rw [hrearr, hchoose0, mul_zero]
    · have hfac_ne : (k.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hpow_ne : lam ^ k ≠ 0 := pow_ne_zero k hlam
      have halt :
          (∑ l ∈ Finset.range (k + 1),
            (-1 : 𝕜) ^ (k - l) * (k.choose l : 𝕜) * (l : 𝕜) ^ n * lam ^ (n - k)) =
          (k.factorial : 𝕜) * lambdaStirlingSecond lam n k := by
        rw [factorial_mul_lambdaStirlingSecond_eq_alternating_sum lam n k]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      have hrearr :
          (∑ l ∈ Finset.range (k + 1),
            partialFractionCoeff lam k l *
              ((-1 : 𝕜) ^ n * ((l : 𝕜) * lam) ^ n * (1 / x) ^ (n + 1))) =
          ((-1 : 𝕜) ^ (n - k) / (k.factorial : 𝕜) * (1 / x) ^ (n + 1)) *
            (∑ l ∈ Finset.range (k + 1),
              (-1 : 𝕜) ^ (k - l) * (k.choose l : 𝕜) * (l : 𝕜) ^ n * lam ^ (n - k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hev : (-1 : 𝕜) ^ (2 * l) = 1 := by rw [pow_mul]; norm_num
        have hsign : (-1 : 𝕜) ^ l * (-1 : 𝕜) ^ n = (-1 : 𝕜) ^ (n - k) * (-1 : 𝕜) ^ (k - l) := by
          calc (-1 : 𝕜) ^ l * (-1 : 𝕜) ^ n = (-1 : 𝕜) ^ (l + n) := (pow_add _ _ _).symm
            _ = (-1 : 𝕜) ^ ((n - l) + 2 * l) := by congr 1; omega
            _ = (-1 : 𝕜) ^ (n - l) := by rw [pow_add, hev, mul_one]
            _ = (-1 : 𝕜) ^ ((n - k) + (k - l)) := by congr 1; omega
            _ = (-1 : 𝕜) ^ (n - k) * (-1 : 𝕜) ^ (k - l) := pow_add _ _ _
        have hlam_pow : lam ^ n / lam ^ k = lam ^ (n - k) := by
          nth_rw 1 [show n = (n - k) + k by omega]
          rw [pow_add, mul_div_cancel_right₀ _ hpow_ne]
        simp only [partialFractionCoeff_def, mul_pow]
        calc 1 / lam ^ k * ((-1 : 𝕜) ^ l / (k.factorial : 𝕜)) * (k.choose l : 𝕜) *
              ((-1 : 𝕜) ^ n * ((l : 𝕜) ^ n * lam ^ n) * (1 / x) ^ (n + 1))
          _ = (((-1 : 𝕜) ^ l * (-1 : 𝕜) ^ n) / (k.factorial : 𝕜) * (1 / x) ^ (n + 1)) *
                ((k.choose l : 𝕜) * (l : 𝕜) ^ n * (lam ^ n / lam ^ k)) := by
              field_simp [hfac_ne, hpow_ne]
          _ = ((-1 : 𝕜) ^ (n - k) / (k.factorial : 𝕜) * (1 / x) ^ (n + 1)) *
                ((-1 : 𝕜) ^ (k - l) * (k.choose l : 𝕜) * (l : 𝕜) ^ n * lam ^ (n - k)) := by
              rw [hsign, hlam_pow]; ring
      rw [hrearr, halt]
      field_simp [hfac_ne]

/-- **Theorem 3** (`eq18`, shifted form $\sum_{m=0}^\infty$ starting at $n = k$). -/
theorem inv_lambdaAscFactorial_succ_hasSum_shift
    {lam x : 𝕜} (k : ℕ) (hx : (k : ℝ) * ‖lam‖ < ‖x‖) :
    HasSum
      (fun m : ℕ ↦ (-1 : 𝕜) ^ m * lambdaStirlingSecond lam (m + k) k * (1 / x) ^ (m + k + 1))
      (1 / lambdaAscFactorial lam x (k + 1)) := by
  have h := (Function.Injective.hasSum_iff (g := fun m : ℕ ↦ m + k)
    (fun _ _ h ↦ Nat.add_right_cancel h) fun n hn ↦ ?_).mpr
    (inv_lambdaAscFactorial_succ_hasSum k hx)
  · refine h.congr_fun fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Nat.add_sub_cancel]
  · have hnk : n < k := by
      by_contra hge
      push Not at hge
      exact hn ⟨n - k, Nat.sub_add_cancel hge⟩
    simp [lambdaStirlingSecond_eq_zero_of_lt lam hnk]

/-- **Theorem 3** (`eq18`, `tsum` form). -/
theorem inv_lambdaAscFactorial_succ_eq_tsum
    {lam x : 𝕜} (k : ℕ) (hx : (k : ℝ) * ‖lam‖ < ‖x‖) :
    1 / lambdaAscFactorial lam x (k + 1) =
      ∑' n : ℕ, (-1 : 𝕜) ^ (n - k) * lambdaStirlingSecond lam n k * (1 / x) ^ (n + 1) :=
  (inv_lambdaAscFactorial_succ_hasSum k hx).tsum_eq.symm

/-- **Remark 5** (ordinary generating function): For $k \ge 0$ and $k \|\lambda\| \|x\| < 1$,
$\frac{x^k}{(1 - \lambda x)(1 - 2\lambda x)\cdots(1 - k\lambda x)} =
\sum_{n=k}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda x^n$. -/
theorem ogf_lambdaStirlingSecond_hasSum
    {lam x : 𝕜} (k : ℕ) (hx : (k : ℝ) * ‖lam‖ * ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ lambdaStirlingSecond lam n k * x ^ n)
      (x ^ k / ∏ j ∈ Finset.Icc 1 k, (1 - (j : 𝕜) * lam * x)) := by
  by_cases hx0 : x = 0
  · subst hx0
    cases k with
    | zero =>
      refine (hasSum_single (0 : ℕ) fun n (hn : n ≠ 0) ↦ by simp [hn]).trans_eq ?_
      simp
    | succ k =>
      have hzero : (fun n : ℕ ↦ lambdaStirlingSecond lam n (k + 1) * (0 : 𝕜) ^ n) = fun _ ↦ 0 := by
        ext n
        cases n with
        | zero => simp [lambdaStirlingSecond_zero_succ]
        | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
      rw [hzero, zero_pow (Nat.succ_ne_zero k), zero_div]
      exact hasSum_zero
  · have hnat_le : ∀ m : ℕ, ‖(m : 𝕜)‖ ≤ (m : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ, Nat.cast_succ]
        exact (norm_add_le (m : 𝕜) 1).trans (by rw [norm_one]; linarith)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hinv_gt : (k : ℝ) * ‖-lam‖ < ‖x⁻¹‖ := by
      rw [norm_neg, norm_inv, ← one_div, lt_div_iff₀ hx_pos]
      exact hx
    have hthm3 := (inv_lambdaAscFactorial_succ_hasSum (lam := -lam) (x := x⁻¹) k hinv_gt).mul_left
      x⁻¹
    have hprod_eq :
        x⁻¹ * (1 / lambdaAscFactorial (-lam) x⁻¹ (k + 1)) =
          x ^ k / ∏ j ∈ Finset.Icc 1 k, (1 - (j : 𝕜) * lam * x) := by
      rw [lambdaAscFactorial_def, Finset.prod_range_succ']
      have hbij :
          ∏ j ∈ Finset.range k, (x⁻¹ + ((j + 1 : ℕ) : 𝕜) * -lam) =
            (x⁻¹) ^ k * ∏ j ∈ Finset.Icc 1 k, (1 - (j : 𝕜) * lam * x) := by
        have hrange :
            ∏ j ∈ Finset.range k, (x⁻¹ + ((j + 1 : ℕ) : 𝕜) * -lam) =
              ∏ j ∈ Finset.Icc 1 k, (x⁻¹ * (1 - (j : 𝕜) * lam * x)) := by
          refine Finset.prod_bij (fun j _ ↦ j + 1)
            (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by
              have := Finset.mem_range.mp hj; omega⟩)
            (fun _ _ _ _ h ↦ by omega)
            (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by
              have := Finset.mem_Icc.mp hj; omega), by
              have := Finset.mem_Icc.mp hj; omega⟩)
            (fun j _ ↦ by
              field_simp [hx0]
              ring)
        rw [hrange, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
          show k + 1 - 1 = k by omega]
      rw [Nat.cast_zero, zero_mul, add_zero, hbij]
      have hprod_ne : (∏ j ∈ Finset.Icc 1 k, (1 - (j : 𝕜) * lam * x)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
        have hjk : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2
        have hnorm : ‖(j : 𝕜) * lam * x‖ < 1 := by
          rw [norm_mul, norm_mul]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((hnat_le j).trans hjk) (norm_nonneg lam))
            (norm_nonneg x)) hx
        intro h0
        have heq : (1 : 𝕜) = (j : 𝕜) * lam * x := eq_of_sub_eq_zero h0
        rw [← heq, norm_one] at hnorm
        exact lt_irrefl _ hnorm
      have hpowx : (x⁻¹) ^ k * x ^ k = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
      rw [one_div, mul_inv, mul_inv, mul_comm (x⁻¹) _, mul_assoc _ (x⁻¹)⁻¹,
        inv_inv, mul_inv_cancel₀ hx0, mul_one]
      calc (x⁻¹ ^ k)⁻¹ * (∏ j ∈ Finset.Icc 1 k, (1 - (j : 𝕜) * lam * x))⁻¹
        _ = (x⁻¹ ^ k)⁻¹ * (x⁻¹ ^ k * x ^ k) *
              (∏ j ∈ Finset.Icc 1 k, (1 - (j : 𝕜) * lam * x))⁻¹ := by rw [hpowx, mul_one]
        _ = ((x⁻¹ ^ k)⁻¹ * x⁻¹ ^ k) * x ^ k *
              (∏ j ∈ Finset.Icc 1 k, (1 - (j : 𝕜) * lam * x))⁻¹ := by ring
        _ = x ^ k / ∏ j ∈ Finset.Icc 1 k, (1 - (j : 𝕜) * lam * x) := by
            rw [inv_mul_cancel₀ (pow_ne_zero k (inv_ne_zero hx0)), one_mul, div_eq_mul_inv]
    rw [hprod_eq] at hthm3
    refine hthm3.congr_fun fun n ↦ ?_
    rcases lt_or_ge n k with hnk | hkn
    · simp [lambdaStirlingSecond_eq_zero_of_lt (-lam) hnk,
        lambdaStirlingSecond_eq_zero_of_lt lam hnk]
    · simp only [lambdaStirlingSecond_def, neg_eq_neg_one_mul lam, mul_pow, one_div, inv_inv,
        pow_succ']
      have hsign : (-1 : 𝕜) ^ (n - k) * (-1 : 𝕜) ^ (n - k) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      symm
      calc x⁻¹ * ((-1 : 𝕜) ^ (n - k) *
              ((Nat.stirlingSecond n k : 𝕜) * ((-1 : 𝕜) ^ (n - k) * lam ^ (n - k))) *
              (x * x ^ n))
        _ = (x⁻¹ * x) * ((-1 : 𝕜) ^ (n - k) * (-1 : 𝕜) ^ (n - k)) *
              ((Nat.stirlingSecond n k : 𝕜) * lam ^ (n - k) * x ^ n) := by ring
        _ = (Nat.stirlingSecond n k : 𝕜) * lam ^ (n - k) * x ^ n := by
            rw [inv_mul_cancel₀ hx0, hsign, one_mul, one_mul]

/-- **Remark 5** (complex exponential generating function): For $k \ge 0$ and $\lambda \ne 0$,
$\frac{1}{\lambda^k k!} (e^{\lambda t} - 1)^k =
\sum_{n=k}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda \frac{t^n}{n!}$. -/
theorem egf_lambdaStirlingSecond_hasSum
    {lam : ℂ} (hlam : lam ≠ 0) (k : ℕ) (t : ℂ) :
    HasSum (fun n : ℕ ↦ lambdaStirlingSecond lam n k * t ^ n / (n.factorial : ℂ))
      ((Complex.exp (lam * t) - 1) ^ k / (lam ^ k * (k.factorial : ℂ))) := by
  have hbase := (Complex.hasSum_stirlingSecond_div_factorial k (lam * t)).mul_left (lam ^ k)⁻¹
  have hval : (lam ^ k)⁻¹ * ((Complex.exp (lam * t) - 1) ^ k / (k.factorial : ℂ)) =
      (Complex.exp (lam * t) - 1) ^ k / (lam ^ k * (k.factorial : ℂ)) := by
    field_simp [pow_ne_zero k hlam]
  rw [hval] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  rcases lt_or_ge n k with hnk | hkn
  · simp [Nat.stirlingSecond_eq_zero_of_lt hnk, lambdaStirlingSecond_eq_zero_of_lt lam hnk]
  · simp only [lambdaStirlingSecond_def, mul_pow]
    have hpow : lam ^ (n - k) = (lam ^ k)⁻¹ * lam ^ n := by
      have hk_ne : lam ^ k ≠ 0 := pow_ne_zero k hlam
      nth_rw 2 [show n = (n - k) + k by omega]
      rw [pow_add]
      field_simp [hk_ne]
    rw [hpow]
    ring

/-- **Remark 5** (real exponential generating function): For $k \ge 0$ and $\lambda \ne 0$,
$\frac{1}{\lambda^k k!} (e^{\lambda t} - 1)^k =
\sum_{n=k}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda \frac{t^n}{n!}$. -/
theorem real_egf_lambdaStirlingSecond_hasSum
    {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ lambdaStirlingSecond lam n k * t ^ n / (n.factorial : ℝ))
      ((Real.exp (lam * t) - 1) ^ k / (lam ^ k * (k.factorial : ℝ))) := by
  have hC := Complex.hasSum_re
    (egf_lambdaStirlingSecond_hasSum (Complex.ofReal_ne_zero.mpr hlam) k (t : ℂ))
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : lambdaStirlingSecond (lam : ℂ) n k * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((lambdaStirlingSecond lam n k * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ)) := by
      simp only [lambdaStirlingSecond_def]
      push_cast
      rfl
    rw [hterm, Complex.ofReal_re]
  · have hlim : (Complex.exp ((lam : ℂ) * (t : ℂ)) - 1) ^ k /
        ((lam : ℂ) ^ k * (k.factorial : ℂ)) =
        ((((Real.exp (lam * t) - 1) ^ k / (lam ^ k * (k.factorial : ℝ)) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
      push_cast
      rfl
    rw [hlim, Complex.ofReal_re]

end TheoremThreeAndRemarkFive

end Papers.arxiv_2308_09486
