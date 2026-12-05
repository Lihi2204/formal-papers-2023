module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, Shota Ogawa, "Improvement
   of selection formulas of mesh size and truncation numbers for the DE-Sinc approximation and
   its theoretical error bound", arXiv:2303.08334v3, https://arxiv.org/abs/2303.08334v3, DOI:
   https://doi.org/10.1007/s13160-023-00634-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08334.ErrorBounds
public import Papers.arxiv_2303_08334.ExampleFunctions

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerical Benchmark Setup and Instantiated Error Bounds (`arXiv:2303.08334v3`)

This module formalizes the mathematical setup and theoretical error bounds for the two benchmark
test functions $f_1(t) = (1 - t^2)^{1/2}$ and $f_2(t) = (1 + t^2)^{1/2}(1 + t)^{1/2}(1 - t)^{3/4}$
from Section 3 of Okayama and Ogawa (`arXiv:2303.08334v3`,
`improve-h-n-DE.tex`).

Specifically, we formalize:
* Real-valued finite DE-Sinc sums `deSincTruncReal` and cardinal interpolation at nodes $k h$.
* The $20001$-point uniform sample grid `samplePoint i = 4 * i / 10000` for
  $i \in \{-10000, \ldots, 10000\}$ and finite-grid maximum error `sampleMaxError` /
  `sampleMaxErrorReal`, bounded by the uniform supremum over $\mathbb{R}$.
* Concrete uniform ($\sup_{x \in \mathbb{R}}$) and $20001$-point grid error bounds instantiating
  Theorems 2.1, 2.2, 2.3, and Corollary 4.7 for both
  $F_1 = f_1 \circ \phi$ (`L = R = 2`, `α = β = 1/2`, `d = 3/2`) and
  $F_2 = f_2 \circ \phi$ (`L = R = 4`, `α = 1/2`, `β = 3/4`, `d = π/6`), plus joint non-vacuity
  witnesses showing all theorem hypotheses are simultaneously inhabited on concrete examples.

Note: Section 3's C double-precision floating-point empirical runs and EPS plots (`Fig1.eps`,
`Fig2.eps`, Figures 1 and 2) are outside the Lean formalization; all
underlying analytical claims and upper bounds on both $\mathbb{R}$ and the $20001$-point grid are
proved rigorously here.

## Main declarations

* `Papers.arxiv_2303_08334.deSincTruncReal`, `Papers.arxiv_2303_08334.deSincTrunc_ofReal`,
  `Papers.arxiv_2303_08334.norm_sub_deSincTrunc_ofReal`,
  `Papers.arxiv_2303_08334.deSincTruncReal_mul_intCast`:
  real-valued finite DE-Sinc approximation and cardinal interpolation.
* `Papers.arxiv_2303_08334.sampleIndices`, `Papers.arxiv_2303_08334.card_sampleIndices`,
  `Papers.arxiv_2303_08334.samplePoint`, `Papers.arxiv_2303_08334.sampleMaxError`,
  `Papers.arxiv_2303_08334.sampleMaxErrorReal`,
  `Papers.arxiv_2303_08334.sampleMaxError_le_sSup`: Section 3 $20001$-point sample grid and
  maximum observed error bounded by the continuous supremum.
* `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_exampleF1_std_le`,
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_exampleF1_improved1_le`,
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_exampleF1_improved2_le`,
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_exampleF1_cor_le`: uniform bounds for $F_1$.
* `Papers.arxiv_2303_08334.sampleMaxErrorReal_exampleF1_std_le`,
  `Papers.arxiv_2303_08334.sampleMaxErrorReal_exampleF1_improved1_le`,
  `Papers.arxiv_2303_08334.sampleMaxErrorReal_exampleF1_improved2_le`,
  `Papers.arxiv_2303_08334.sampleMaxErrorReal_exampleF1_cor_le`:
  $20001$-point grid bounds for $f_1 \circ \phi$.
* `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_exampleF2_std_le`,
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_exampleF2_improved1_le`,
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_exampleF2_improved2_le`,
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_exampleF2_cor_le`: uniform bounds for $F_2$.
* `Papers.arxiv_2303_08334.sampleMaxErrorReal_exampleF2_std_le`,
  `Papers.arxiv_2303_08334.sampleMaxErrorReal_exampleF2_improved1_le`,
  `Papers.arxiv_2303_08334.sampleMaxErrorReal_exampleF2_improved2_le`,
  `Papers.arxiv_2303_08334.sampleMaxErrorReal_exampleF2_cor_le`:
  $20001$-point grid bounds for $f_2 \circ \phi$.
* `Papers.arxiv_2303_08334.exampleF1_trunc_eq_of_pos`,
  `Papers.arxiv_2303_08334.eventually_exampleF2_trunc2_lt`,
  `Papers.arxiv_2303_08334.exampleF1_corTrunc_eq`,
  `Papers.arxiv_2303_08334.eventually_exampleF1_corTrunc_gt`,
  `Papers.arxiv_2303_08334.eventually_exampleF2_corTrunc_gt`,
  `Papers.arxiv_2303_08334.exampleF2_corLeftTrunc_isBigO`,
  `Papers.arxiv_2303_08334.exampleF2_corRightTrunc_isBigO`,
  `Papers.arxiv_2303_08334.tendsto_exampleF1_exp_rate_equiv`,
  `Papers.arxiv_2303_08334.tendsto_exampleF2_exp_rate_equiv`: truncation identities, rate
  equivalences, and asymptotic truncation bounds for $F_1$ and $F_2$.
* `Papers.arxiv_2303_08334.nonvacuity_exampleF1`,
  `Papers.arxiv_2303_08334.nonvacuity_exampleF2`: joint-hypothesis non-vacuity witnesses on
  $F_1$ and $F_2$.

## Source correspondence

`improve-h-n-DE.tex` (Section 3):
* Grid $x = 4 i / 10000$, $i \in \{-10000, \ldots, 10000\}$:
  `Papers.arxiv_2303_08334.sampleIndices`, `Papers.arxiv_2303_08334.card_sampleIndices`,
  `Papers.arxiv_2303_08334.samplePoint`, `Papers.arxiv_2303_08334.sampleMaxError`,
  `Papers.arxiv_2303_08334.sampleMaxErrorReal`,
  `Papers.arxiv_2303_08334.sampleMaxError_le_sSup`.
* Benchmark function $f_1$ (Eq. (3.1)) bounds:
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_exampleF1_*`,
  `Papers.arxiv_2303_08334.sampleMaxErrorReal_exampleF1_*`.
* Benchmark function $f_2$ (Eq. (3.2)) bounds:
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_exampleF2_*`,
  `Papers.arxiv_2303_08334.sampleMaxErrorReal_exampleF2_*`,
  `Papers.arxiv_2303_08334.eventually_exampleF2_trunc2_lt`,
  `Papers.arxiv_2303_08334.eventually_exampleF2_corTrunc_gt`,
  `Papers.arxiv_2303_08334.exampleF2_corLeftTrunc_isBigO`,
  `Papers.arxiv_2303_08334.exampleF2_corRightTrunc_isBigO`.
-/

@[expose] public section

namespace Papers.arxiv_2303_08334

open Filter Set Asymptotics
open scoped Topology

/-! ### 1. Real-Valued Finite DE-Sinc Approximation -/

/-- Real-valued finite truncated DE-Sinc approximation
$\sum_{k=-M}^{N} f(k h)\,\mathrm{sinc}((x - k h)/h)$. -/
noncomputable def deSincTruncReal (f : ℝ → ℝ) (h : ℝ) (M N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
    f (k * h) * Approximation.normSinc ((x - k * h) / h)

/-- Defining formula for `Papers.arxiv_2303_08334.deSincTruncReal`. -/
theorem deSincTruncReal_def (f : ℝ → ℝ) (h : ℝ) (M N : ℕ) (x : ℝ) :
    deSincTruncReal f h M N x =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
        f (k * h) * Approximation.normSinc ((x - k * h) / h) :=
  rfl

/-- Agreement between complex `deSincTrunc F` and real `deSincTruncReal f` whenever `F` restricts
to `f` on `ℝ`. -/
theorem deSincTrunc_ofReal {F : ℂ → ℂ} {f : ℝ → ℝ} (hF : ∀ x : ℝ, F (x : ℂ) = (f x : ℂ))
    (h : ℝ) (M N : ℕ) (x : ℝ) :
    deSincTrunc F h M N x = (deSincTruncReal f h M N x : ℂ) := by
  rw [deSincTrunc_def, deSincTruncReal_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hF (k * h), Complex.ofReal_mul]

/-- Pointwise norm equality `‖F x - deSincTrunc F h M N x‖ = |f x - deSincTruncReal f h M N x|`
when `F` restricts to `f` on `ℝ`. -/
theorem norm_sub_deSincTrunc_ofReal {F : ℂ → ℂ} {f : ℝ → ℝ} (hF : ∀ x : ℝ, F (x : ℂ) = (f x : ℂ))
    (h : ℝ) (M N : ℕ) (x : ℝ) :
    ‖F (x : ℂ) - deSincTrunc F h M N x‖ = |f x - deSincTruncReal f h M N x| := by
  rw [hF x, deSincTrunc_ofReal hF h M N x, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

/-- Cardinal interpolation property of `deSincTruncReal` at grid nodes $k h$ with $-M \le k \le N$
and $h \ne 0$. -/
theorem deSincTruncReal_mul_intCast {f : ℝ → ℝ} {h : ℝ} {M N : ℕ} (k : ℤ)
    (hkM : -(M : ℤ) ≤ k) (hkN : k ≤ (N : ℤ)) (hh : h ≠ 0) :
    deSincTruncReal f h M N (k * h) = f (k * h) := by
  have hC := deSincTrunc_mul_intCast (F := fun z : ℂ ↦ (f z.re : ℂ)) k hkM hkN hh
  rw [deSincTrunc_ofReal (f := f) (fun x ↦ by simp) h M N (k * h)] at hC
  simpa using Complex.ofReal_injective hC

/-- Agreement of `deSincTrunc exampleF1` with the real truncated sum for
`fun t ↦ exampleF1Real (deTransformReal t)`. -/
theorem deSincTrunc_exampleF1_eq_real (h : ℝ) (M N : ℕ) (x : ℝ) :
    deSincTrunc exampleF1 h M N x =
      (deSincTruncReal (fun t ↦ exampleF1Real (deTransformReal t)) h M N x : ℂ) :=
  deSincTrunc_ofReal exampleF1_ofReal h M N x

/-- Agreement of `deSincTrunc exampleF2` with the real truncated sum for
`fun t ↦ exampleF2Real (deTransformReal t)`. -/
theorem deSincTrunc_exampleF2_eq_real (h : ℝ) (M N : ℕ) (x : ℝ) :
    deSincTrunc exampleF2 h M N x =
      (deSincTruncReal (fun t ↦ exampleF2Real (deTransformReal t)) h M N x : ℂ) :=
  deSincTrunc_ofReal exampleF2_ofReal h M N x

/-! ### 2. Section 3 Sample Grid (`20001` Points on `[-4, 4]`) -/

/-- Index set $\{-10000, -9999, \ldots, 10000\}$ from Section 3. -/
def sampleIndices : Finset ℤ := Finset.Icc (-10000 : ℤ) 10000

/-- Defining formula for `Papers.arxiv_2303_08334.sampleIndices`. -/
theorem sampleIndices_def : sampleIndices = Finset.Icc (-10000 : ℤ) 10000 := rfl

/-- Nonemptiness of `Papers.arxiv_2303_08334.sampleIndices`. -/
theorem nonempty_sampleIndices : sampleIndices.Nonempty :=
  ⟨0, Finset.mem_Icc.mpr (by omega)⟩

/-- Exact cardinality $20001$ of the Section 3 sample grid `sampleIndices`. -/
theorem card_sampleIndices : sampleIndices.card = 20001 := by
  rw [sampleIndices_def, Int.card_Icc]
  omega

/-- Sample point $x_i = 4 i / 10000$ on $[-4, 4]$. -/
noncomputable def samplePoint (i : ℤ) : ℝ := 4 * (i : ℝ) / 10000

/-- Defining formula for `Papers.arxiv_2303_08334.samplePoint`. -/
theorem samplePoint_def (i : ℤ) : samplePoint i = 4 * (i : ℝ) / 10000 := rfl

/-- Bounds $-4 \le \mathrm{samplePoint}\,i \le 4$ for every index `i ∈ sampleIndices`. -/
theorem abs_samplePoint_le_four {i : ℤ} (hi : i ∈ sampleIndices) : |samplePoint i| ≤ 4 := by
  rw [sampleIndices_def, Finset.mem_Icc] at hi
  rw [samplePoint_def, abs_le]
  have hi_real : (-10000 : ℝ) ≤ i ∧ (i : ℝ) ≤ 10000 := ⟨by exact_mod_cast hi.1,
    by exact_mod_cast hi.2⟩
  constructor <;> linarith

/-- Maximum error of `deSincTrunc F h M N` over the $20001$ sample points in Section 3. -/
noncomputable def sampleMaxError (F : ℂ → ℂ) (h : ℝ) (M N : ℕ) : ℝ :=
  sampleIndices.sup' nonempty_sampleIndices fun i ↦
    ‖F (samplePoint i : ℂ) - deSincTrunc F h M N (samplePoint i)‖

/-- Defining formula for `Papers.arxiv_2303_08334.sampleMaxError`. -/
theorem sampleMaxError_def (F : ℂ → ℂ) (h : ℝ) (M N : ℕ) :
    sampleMaxError F h M N =
      sampleIndices.sup' nonempty_sampleIndices fun i ↦
        ‖F (samplePoint i : ℂ) - deSincTrunc F h M N (samplePoint i)‖ :=
  rfl

/-- Real-valued maximum error of `deSincTruncReal f h M N` over the $20001$ sample points in
Section 3. -/
noncomputable def sampleMaxErrorReal (f : ℝ → ℝ) (h : ℝ) (M N : ℕ) : ℝ :=
  sampleIndices.sup' nonempty_sampleIndices fun i ↦
    |f (samplePoint i) - deSincTruncReal f h M N (samplePoint i)|

/-- Defining formula for `Papers.arxiv_2303_08334.sampleMaxErrorReal`. -/
theorem sampleMaxErrorReal_def (f : ℝ → ℝ) (h : ℝ) (M N : ℕ) :
    sampleMaxErrorReal f h M N =
      sampleIndices.sup' nonempty_sampleIndices fun i ↦
        |f (samplePoint i) - deSincTruncReal f h M N (samplePoint i)| :=
  rfl

/-- Equality `sampleMaxError F h M N = sampleMaxErrorReal f h M N` when `F` restricts to `f` on
`ℝ`. -/
theorem sampleMaxError_eq_real {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hF : ∀ x : ℝ, F (x : ℂ) = (f x : ℂ)) (h : ℝ) (M N : ℕ) :
    sampleMaxError F h M N = sampleMaxErrorReal f h M N := by
  rw [sampleMaxError_def, sampleMaxErrorReal_def]
  congr 1
  funext i
  exact norm_sub_deSincTrunc_ofReal hF h M N (samplePoint i)

/-- The finite $20001$-point maximum error is bounded above by the uniform supremum over `ℝ`. -/
theorem sampleMaxError_le_sSup {F : ℂ → ℂ} {L R α β d h : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hF : Approximation.HasDEStripDecay F L R α β d) (hh : 0 < h) (M N : ℕ) :
    sampleMaxError F h M N ≤
      sSup (Set.range fun x : ℝ ↦ ‖F (x : ℂ) - deSincTrunc F h M N x‖) := by
  rw [sampleMaxError_def]
  refine Finset.sup'_le nonempty_sampleIndices _ fun i _ ↦ ?_
  exact le_csSup (bddAbove_range_norm_sub_deSincTrunc hL hR hα hβ hd0 hd hF hh M N)
    ⟨samplePoint i, rfl⟩

/-- Real-valued variant of `sampleMaxError_le_sSup`. -/
theorem sampleMaxErrorReal_le_sSup {F : ℂ → ℂ} {f : ℝ → ℝ} {L R α β d h : ℝ}
    (hF_real : ∀ x : ℝ, F (x : ℂ) = (f x : ℂ))
    (hL : 0 < L) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hF : Approximation.HasDEStripDecay F L R α β d) (hh : 0 < h) (M N : ℕ) :
    sampleMaxErrorReal f h M N ≤
      sSup (Set.range fun x : ℝ ↦ ‖F (x : ℂ) - deSincTrunc F h M N x‖) := by
  rw [← sampleMaxError_eq_real hF_real h M N]
  exact sampleMaxError_le_sSup hL hR hα hβ hd0 hd hF hh M N

/-! ### 3. Parameter Helpers and Truncation Behavior for $f_1$ and $f_2$ -/

private lemma three_div_two_lt_pi_div_two : (3 / 2 : ℝ) < Real.pi / 2 := by
  linarith [Real.pi_gt_three]

private lemma pi_div_six_lt_pi_div_two : Real.pi / 6 < Real.pi / 2 := by
  linarith [Real.pi_pos]

private lemma min_half_three_quarters : min (1 / 2 : ℝ) (3 / 4) = 1 / 2 :=
  min_eq_left (by norm_num)

private lemma max_half_three_quarters : max (1 / 2 : ℝ) (3 / 4) = 3 / 4 :=
  max_eq_right (by norm_num)

/-- Symmetric truncation numbers and mesh-size identities for benchmark function $f_1$
($\alpha = \beta = 1 / 2$, $d = 3 / 2$) for all $n > 0$. -/
theorem exampleF1_trunc_eq_of_pos {n : ℕ} (hn : 0 < n) :
    stdLeftTrunc (1 / 2) (1 / 2) (3 / 2) n = n ∧
      stdRightTrunc (1 / 2) (1 / 2) (3 / 2) n = n ∧
      improvedLeftTrunc1 (1 / 2) (1 / 2) (3 / 2) n = n ∧
      improvedRightTrunc1 (1 / 2) (1 / 2) (3 / 2) n = n ∧
      improvedLeftTrunc2 (1 / 2) (1 / 2) (3 / 2) n =
        Nat.ceil ((n : ℝ) * (Real.arsinh (Real.arsinhRatio (3 * n)) / Real.arsinh (3 * n))) ∧
      improvedRightTrunc2 (1 / 2) (1 / 2) (3 / 2) n =
        Nat.ceil ((n : ℝ) * (Real.arsinh (Real.arsinhRatio (3 * n)) / Real.arsinh (3 * n))) := by
  have h12 : (0 : ℝ) < 1 / 2 := one_half_pos
  have h32 : (0 : ℝ) < 3 / 2 := by norm_num
  have harg : (3 / 2 : ℝ) * n / (1 / 2) = 3 * n := by ring
  refine ⟨stdLeftTrunc_eq_of_eq rfl, stdRightTrunc_eq_of_eq rfl,
    improvedLeftTrunc1_eq_of_eq rfl, improvedRightTrunc1_eq_of_eq h12 hn rfl, ?_, ?_⟩
  · rw [improvedLeftTrunc2_eq_of_eq h12 h32 hn rfl, harg]
  · rw [improvedRightTrunc2_eq_of_eq h12 h32 hn rfl, harg]

/-- Eventual strict inequality $M, N < n$ for the second improved formula applied to the asymmetric
benchmark function $f_2$ ($\alpha = 1 / 2$, $\beta = 3 / 4$, $d = \pi / 6$). -/
theorem eventually_exampleF2_trunc2_lt :
    ∀ᶠ n : ℕ in atTop,
      improvedLeftTrunc2 (1 / 2) (3 / 4) (Real.pi / 6) n < n ∧
        improvedRightTrunc2 (1 / 2) (3 / 4) (Real.pi / 6) n < n :=
  eventually_improvedTrunc2_lt one_half_pos (by norm_num) (by positivity)

/-- Symmetric linear-$q$ equality $M = N$ for benchmark function $f_1$
($\alpha = \beta = 1 / 2$, $d = 3 / 2$). -/
theorem exampleF1_corTrunc_eq (n : ℕ) :
    corLeftTrunc (1 / 2) (3 / 2) n = corRightTrunc (1 / 2) (3 / 2) n :=
  corLeftTrunc_eq_corRightTrunc_of_eq n rfl

/-- Eventual strict growth $n < M, N$ under the linear-$q$ formula for benchmark function $f_1$. -/
theorem eventually_exampleF1_corTrunc_gt :
    ∀ᶠ n : ℕ in atTop,
      n < corLeftTrunc (1 / 2) (3 / 2) n ∧ n < corRightTrunc (1 / 2) (3 / 2) n :=
  eventually_corTrunc_gt one_half_pos one_half_pos (by norm_num)

/-- Eventual strict growth $n < M, N$ under the linear-$q$ formula for benchmark function $f_2$. -/
theorem eventually_exampleF2_corTrunc_gt :
    ∀ᶠ n : ℕ in atTop,
      n < corLeftTrunc (1 / 2) (Real.pi / 6) n ∧
        n < corRightTrunc (3 / 4) (Real.pi / 6) n :=
  eventually_corTrunc_gt one_half_pos (by norm_num) (by positivity)

/-- Asymptotic $M = \mathrm{O}(n \log n)$ growth for $f_2$ under the linear-$q$ corollary. -/
theorem exampleF2_corLeftTrunc_isBigO :
    (fun n : ℕ ↦ (corLeftTrunc (1 / 2) (Real.pi / 6) n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  corLeftTrunc_isBigO one_half_pos (by positivity)

/-- Asymptotic $N = \mathrm{O}(n \log n)$ growth for $f_2$ under the linear-$q$ corollary. -/
theorem exampleF2_corRightTrunc_isBigO :
    (fun n : ℕ ↦ (corRightTrunc (3 / 4) (Real.pi / 6) n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  corRightTrunc_isBigO (by norm_num) (by positivity)

/-- Exponential rate equivalence between Theorem 2.2 and Theorem 2.1 for $F_1$. -/
theorem tendsto_exampleF1_exp_rate_equiv :
    Tendsto (fun n : ℕ ↦
        Real.exp (-Real.pi * (3 / 2) * n / Real.arsinh (3 * n)) /
          Real.exp (-Real.pi * (3 / 2) * n / Real.log (6 * n)))
      atTop (𝓝 1) := by
  have hbase := tendsto_exp_arsinh_div_exp_log (μ := (1 / 2 : ℝ)) (d := 3 / 2)
    one_half_pos (by norm_num)
  refine hbase.congr fun n ↦ ?_
  rw [show (3 / 2 : ℝ) * n / (1 / 2) = 3 * n by ring,
    show 2 * (3 / 2 : ℝ) * n / (1 / 2) = 6 * n by ring]

/-- Exponential rate equivalence between Theorem 2.2 and Theorem 2.1 for $F_2$. -/
theorem tendsto_exampleF2_exp_rate_equiv :
    Tendsto (fun n : ℕ ↦
        Real.exp (-Real.pi * (Real.pi / 6) * n / Real.arsinh (Real.pi / 3 * n)) /
          Real.exp (-Real.pi * (Real.pi / 6) * n / Real.log (2 * (Real.pi / 3) * n)))
      atTop (𝓝 1) := by
  have hbase := tendsto_exp_arsinh_div_exp_log (μ := (1 / 2 : ℝ)) (d := Real.pi / 6)
    one_half_pos (by positivity)
  refine hbase.congr fun n ↦ ?_
  rw [show (Real.pi / 6) * n / (1 / 2) = Real.pi / 3 * n by ring,
    show 2 * (Real.pi / 6) * n / (1 / 2) = 2 * (Real.pi / 3) * n by ring]

/-! ### 4. Instantiated Error Bounds for Benchmark Function $f_1$ -/

/-- Threshold $n \ge 1$ suffices for Theorem 2.1 on $F_1$ (`α = β = 1/2`, `d = 3/2`), since
$\max(\alpha, \beta) e / (2 d) = e / 6 < 1$. -/
theorem exampleF1_std_threshold_of_pos {n : ℕ} (hn : 0 < n) :
    max (1 / 2 : ℝ) (1 / 2) * Real.exp 1 / (2 * (3 / 2 : ℝ)) ≤ n := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc max (1 / 2 : ℝ) (1 / 2) * Real.exp 1 / (2 * (3 / 2 : ℝ))
      = Real.exp 1 / 6 := by rw [max_self]; ring
    _ ≤ 1 := by linarith
    _ ≤ n := hn1

/-- Uniform supremum error bound (Theorem 2.1) for $F_1 = f_1 \circ \phi$ with any
$n \ge 1$. -/
theorem sSup_norm_sub_deSincTrunc_exampleF1_std_le {n : ℕ} (hn : 0 < n) :
    sSup (Set.range fun x : ℝ ↦
        ‖exampleF1 (x : ℂ) -
          deSincTrunc exampleF1 (stdMeshSize (1 / 2) (3 / 2) n) n n x‖) ≤
      existConst 2 2 (1 / 2) (1 / 2) (3 / 2) *
        Real.exp (-Real.pi * (3 / 2) * n / Real.log (6 * n)) := by
  have hbase := sSup_norm_sub_deSincTrunc_std_le (by norm_num) (by norm_num) one_half_pos
    one_half_pos (by norm_num) three_div_two_lt_pi_div_two hasDEStripDecay_exampleF1
    (exampleF1_std_threshold_of_pos hn)
  rw [min_self, stdLeftTrunc_eq_of_eq rfl, stdRightTrunc_eq_of_eq rfl,
    show 2 * (3 / 2 : ℝ) * n / (1 / 2) = 6 * n by ring] at hbase
  exact hbase

/-- Section 3 $20001$-point grid error bound (Theorem 2.1) for $f_1 \circ \phi$. -/
theorem sampleMaxErrorReal_exampleF1_std_le {n : ℕ} (hn : 0 < n) :
    sampleMaxErrorReal (fun x ↦ exampleF1Real (deTransformReal x))
        (stdMeshSize (1 / 2) (3 / 2) n) n n ≤
      existConst 2 2 (1 / 2) (1 / 2) (3 / 2) *
        Real.exp (-Real.pi * (3 / 2) * n / Real.log (6 * n)) :=
  (sampleMaxErrorReal_le_sSup exampleF1_ofReal (by norm_num) (by norm_num) one_half_pos
    one_half_pos (by norm_num) three_div_two_lt_pi_div_two hasDEStripDecay_exampleF1
    (stdMeshSize_pos one_half_pos (by norm_num) (by
      simpa [min_self] using exampleF1_std_threshold_of_pos hn))
    n n).trans (sSup_norm_sub_deSincTrunc_exampleF1_std_le hn)

/-- Uniform supremum error bound (Theorem 2.2) for $F_1 = f_1 \circ \phi$. -/
theorem sSup_norm_sub_deSincTrunc_exampleF1_improved1_le {n : ℕ} (hn : 0 < n) :
    sSup (Set.range fun x : ℝ ↦
        ‖exampleF1 (x : ℂ) -
          deSincTrunc exampleF1 (improvedMeshSize1 (1 / 2) (3 / 2) n) n n x‖) ≤
      improvedConst1 2 2 (1 / 2) (1 / 2) (3 / 2) *
        Real.exp (-Real.pi * (3 / 2) * n / Real.arsinh (3 * n)) := by
  have hbase := sSup_norm_sub_deSincTrunc_improved1_le (by norm_num) (by norm_num) one_half_pos
    one_half_pos (by norm_num) three_div_two_lt_pi_div_two hasDEStripDecay_exampleF1 hn
  rw [min_self, improvedLeftTrunc1_eq_of_eq rfl, improvedRightTrunc1_eq_of_eq one_half_pos hn rfl,
    show (3 / 2 : ℝ) * n / (1 / 2) = 3 * n by ring] at hbase
  exact hbase

/-- Section 3 $20001$-point grid error bound (Theorem 2.2) for $f_1 \circ \phi$. -/
theorem sampleMaxErrorReal_exampleF1_improved1_le {n : ℕ} (hn : 0 < n) :
    sampleMaxErrorReal (fun x ↦ exampleF1Real (deTransformReal x))
        (improvedMeshSize1 (1 / 2) (3 / 2) n) n n ≤
      improvedConst1 2 2 (1 / 2) (1 / 2) (3 / 2) *
        Real.exp (-Real.pi * (3 / 2) * n / Real.arsinh (3 * n)) :=
  (sampleMaxErrorReal_le_sSup exampleF1_ofReal (by norm_num) (by norm_num) one_half_pos
    one_half_pos (by norm_num) three_div_two_lt_pi_div_two hasDEStripDecay_exampleF1
    (improvedMeshSize1_pos one_half_pos (by norm_num) hn) n n).trans
    (sSup_norm_sub_deSincTrunc_exampleF1_improved1_le hn)

/-- Uniform supremum error bound (Theorem 2.3) for $F_1 = f_1 \circ \phi$. -/
theorem sSup_norm_sub_deSincTrunc_exampleF1_improved2_le {n : ℕ} (hn : 0 < n) :
    sSup (Set.range fun x : ℝ ↦
        ‖exampleF1 (x : ℂ) -
          deSincTrunc exampleF1 (improvedMeshSize2 (1 / 2) (3 / 2) n)
            (improvedLeftTrunc2 (1 / 2) (1 / 2) (3 / 2) n)
            (improvedRightTrunc2 (1 / 2) (1 / 2) (3 / 2) n) x‖) ≤
      improvedConst2 2 2 (1 / 2) (1 / 2) (3 / 2) (Real.arsinhRatio 3) *
        Real.exp (-Real.pi * (3 / 2) * n / Real.arsinh (3 * n)) := by
  have hbase := sSup_norm_sub_deSincTrunc_improved2_le (by norm_num) (by norm_num) one_half_pos
    one_half_pos (by norm_num) three_div_two_lt_pi_div_two hasDEStripDecay_exampleF1 hn
  rw [min_self, show (3 / 2 : ℝ) / (1 / 2) = 3 by norm_num,
    show (3 / 2 : ℝ) * n / (1 / 2) = 3 * n by ring] at hbase
  exact hbase

/-- Section 3 $20001$-point grid error bound (Theorem 2.3) for $f_1 \circ \phi$. -/
theorem sampleMaxErrorReal_exampleF1_improved2_le {n : ℕ} (hn : 0 < n) :
    sampleMaxErrorReal (fun x ↦ exampleF1Real (deTransformReal x))
        (improvedMeshSize2 (1 / 2) (3 / 2) n)
        (improvedLeftTrunc2 (1 / 2) (1 / 2) (3 / 2) n)
        (improvedRightTrunc2 (1 / 2) (1 / 2) (3 / 2) n) ≤
      improvedConst2 2 2 (1 / 2) (1 / 2) (3 / 2) (Real.arsinhRatio 3) *
        Real.exp (-Real.pi * (3 / 2) * n / Real.arsinh (3 * n)) :=
  (sampleMaxErrorReal_le_sSup exampleF1_ofReal (by norm_num) (by norm_num) one_half_pos
    one_half_pos (by norm_num) three_div_two_lt_pi_div_two hasDEStripDecay_exampleF1
    (improvedMeshSize2_pos one_half_pos (by norm_num) hn)
    (improvedLeftTrunc2 (1 / 2) (1 / 2) (3 / 2) n)
    (improvedRightTrunc2 (1 / 2) (1 / 2) (3 / 2) n)).trans
    (sSup_norm_sub_deSincTrunc_exampleF1_improved2_le hn)

/-- Uniform supremum linear-$q$ error bound (Corollary 4.7) for $F_1 = f_1 \circ \phi$. -/
theorem sSup_norm_sub_deSincTrunc_exampleF1_cor_le {n : ℕ} (hn : 0 < n) :
    sSup (Set.range fun x : ℝ ↦
        ‖exampleF1 (x : ℂ) -
          deSincTrunc exampleF1 (corMeshSize n)
            (corLeftTrunc (1 / 2) (3 / 2) n) (corRightTrunc (1 / 2) (3 / 2) n) x‖) ≤
      corConst 2 2 (1 / 2) (1 / 2) (3 / 2) * Real.exp (-Real.pi * (3 / 2) * n) :=
  sSup_norm_sub_deSincTrunc_cor_le (by norm_num) (by norm_num) one_half_pos one_half_pos
    (by norm_num) three_div_two_lt_pi_div_two hasDEStripDecay_exampleF1 hn

/-- Section 3 $20001$-point grid linear-$q$ error bound (Corollary 4.7) for
$f_1 \circ \phi$. -/
theorem sampleMaxErrorReal_exampleF1_cor_le {n : ℕ} (hn : 0 < n) :
    sampleMaxErrorReal (fun x ↦ exampleF1Real (deTransformReal x))
        (corMeshSize n) (corLeftTrunc (1 / 2) (3 / 2) n) (corRightTrunc (1 / 2) (3 / 2) n) ≤
      corConst 2 2 (1 / 2) (1 / 2) (3 / 2) * Real.exp (-Real.pi * (3 / 2) * n) :=
  (sampleMaxErrorReal_le_sSup exampleF1_ofReal (by norm_num) (by norm_num) one_half_pos
    one_half_pos (by norm_num) three_div_two_lt_pi_div_two hasDEStripDecay_exampleF1
    (corMeshSize_pos hn) _ _).trans
    (sSup_norm_sub_deSincTrunc_exampleF1_cor_le hn)

/-! ### 5. Instantiated Error Bounds for Benchmark Function $f_2$ -/

/-- Threshold $n \ge 3$ suffices for Theorem 2.1 on $F_2$ (`α = 1/2`, `β = 3/4`, `d = π/6`),
since $\max(\alpha, \beta) e / (2 d) = (9 e) / (4 \pi) < 3$. -/
theorem exampleF2_std_threshold_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    max (1 / 2 : ℝ) (3 / 4) * Real.exp 1 / (2 * (Real.pi / 6)) ≤ n := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [max_half_three_quarters,
    show (3 / 4 : ℝ) * Real.exp 1 / (2 * (Real.pi / 6)) = (9 * Real.exp 1) / (4 * Real.pi) by ring]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Uniform supremum error bound (Theorem 2.1) for $F_2 = f_2 \circ \phi$. -/
theorem sSup_norm_sub_deSincTrunc_exampleF2_std_le {n : ℕ}
    (hn : max (1 / 2 : ℝ) (3 / 4) * Real.exp 1 / (2 * (Real.pi / 6)) ≤ n) :
    sSup (Set.range fun x : ℝ ↦
        ‖exampleF2 (x : ℂ) -
          deSincTrunc exampleF2 (stdMeshSize (1 / 2) (Real.pi / 6) n)
            (stdLeftTrunc (1 / 2) (3 / 4) (Real.pi / 6) n)
            (stdRightTrunc (1 / 2) (3 / 4) (Real.pi / 6) n) x‖) ≤
      existConst 4 4 (1 / 2) (3 / 4) (Real.pi / 6) *
        Real.exp (-Real.pi * (Real.pi / 6) * n / Real.log (2 * (Real.pi / 3) * n)) := by
  have hbase := sSup_norm_sub_deSincTrunc_std_le (by norm_num) (by norm_num) one_half_pos
    (by norm_num) (by positivity) pi_div_six_lt_pi_div_two hasDEStripDecay_exampleF2 hn
  rw [min_half_three_quarters,
    show 2 * (Real.pi / 6) * n / (1 / 2) = 2 * (Real.pi / 3) * n by ring] at hbase
  exact hbase

/-- Section 3 $20001$-point grid error bound (Theorem 2.1) for $f_2 \circ \phi$. -/
theorem sampleMaxErrorReal_exampleF2_std_le {n : ℕ}
    (hn : max (1 / 2 : ℝ) (3 / 4) * Real.exp 1 / (2 * (Real.pi / 6)) ≤ n) :
    sampleMaxErrorReal (fun x ↦ exampleF2Real (deTransformReal x))
        (stdMeshSize (1 / 2) (Real.pi / 6) n)
        (stdLeftTrunc (1 / 2) (3 / 4) (Real.pi / 6) n)
        (stdRightTrunc (1 / 2) (3 / 4) (Real.pi / 6) n) ≤
      existConst 4 4 (1 / 2) (3 / 4) (Real.pi / 6) *
        Real.exp (-Real.pi * (Real.pi / 6) * n / Real.log (2 * (Real.pi / 3) * n)) := by
  have hμn : (1 / 2 : ℝ) * Real.exp 1 / (2 * (Real.pi / 6)) ≤ n :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num [max_half_three_quarters]) (Real.exp_pos 1).le)
      (by positivity)).trans hn
  exact (sampleMaxErrorReal_le_sSup exampleF2_ofReal (by norm_num) (by norm_num) one_half_pos
    (by norm_num) (by positivity) pi_div_six_lt_pi_div_two hasDEStripDecay_exampleF2
    (stdMeshSize_pos one_half_pos (by positivity) hμn) _ _).trans
    (sSup_norm_sub_deSincTrunc_exampleF2_std_le hn)

/-- Uniform supremum error bound (Theorem 2.2) for $F_2 = f_2 \circ \phi$. -/
theorem sSup_norm_sub_deSincTrunc_exampleF2_improved1_le {n : ℕ} (hn : 0 < n) :
    sSup (Set.range fun x : ℝ ↦
        ‖exampleF2 (x : ℂ) -
          deSincTrunc exampleF2 (improvedMeshSize1 (1 / 2) (Real.pi / 6) n)
            (improvedLeftTrunc1 (1 / 2) (3 / 4) (Real.pi / 6) n)
            (improvedRightTrunc1 (1 / 2) (3 / 4) (Real.pi / 6) n) x‖) ≤
      improvedConst1 4 4 (1 / 2) (3 / 4) (Real.pi / 6) *
        Real.exp (-Real.pi * (Real.pi / 6) * n / Real.arsinh ((Real.pi / 3) * n)) := by
  have hbase := sSup_norm_sub_deSincTrunc_improved1_le (by norm_num) (by norm_num) one_half_pos
    (by norm_num) (by positivity) pi_div_six_lt_pi_div_two hasDEStripDecay_exampleF2 hn
  rw [min_half_three_quarters,
    show (Real.pi / 6) * n / (1 / 2) = (Real.pi / 3) * n by ring] at hbase
  exact hbase

/-- Section 3 $20001$-point grid error bound (Theorem 2.2) for $f_2 \circ \phi$. -/
theorem sampleMaxErrorReal_exampleF2_improved1_le {n : ℕ} (hn : 0 < n) :
    sampleMaxErrorReal (fun x ↦ exampleF2Real (deTransformReal x))
        (improvedMeshSize1 (1 / 2) (Real.pi / 6) n)
        (improvedLeftTrunc1 (1 / 2) (3 / 4) (Real.pi / 6) n)
        (improvedRightTrunc1 (1 / 2) (3 / 4) (Real.pi / 6) n) ≤
      improvedConst1 4 4 (1 / 2) (3 / 4) (Real.pi / 6) *
        Real.exp (-Real.pi * (Real.pi / 6) * n / Real.arsinh ((Real.pi / 3) * n)) :=
  (sampleMaxErrorReal_le_sSup exampleF2_ofReal (by norm_num) (by norm_num) one_half_pos
    (by norm_num) (by positivity) pi_div_six_lt_pi_div_two hasDEStripDecay_exampleF2
    (improvedMeshSize1_pos one_half_pos (by positivity) hn) _ _).trans
    (sSup_norm_sub_deSincTrunc_exampleF2_improved1_le hn)

/-- Uniform supremum error bound (Theorem 2.3) for $F_2 = f_2 \circ \phi$. -/
theorem sSup_norm_sub_deSincTrunc_exampleF2_improved2_le {n : ℕ} (hn : 0 < n) :
    sSup (Set.range fun x : ℝ ↦
        ‖exampleF2 (x : ℂ) -
          deSincTrunc exampleF2 (improvedMeshSize2 (1 / 2) (Real.pi / 6) n)
            (improvedLeftTrunc2 (1 / 2) (3 / 4) (Real.pi / 6) n)
            (improvedRightTrunc2 (1 / 2) (3 / 4) (Real.pi / 6) n) x‖) ≤
      improvedConst2 4 4 (1 / 2) (3 / 4) (Real.pi / 6) (Real.arsinhRatio (Real.pi / 3)) *
        Real.exp (-Real.pi * (Real.pi / 6) * n / Real.arsinh ((Real.pi / 3) * n)) := by
  have hbase := sSup_norm_sub_deSincTrunc_improved2_le (by norm_num) (by norm_num) one_half_pos
    (by norm_num) (by positivity) pi_div_six_lt_pi_div_two hasDEStripDecay_exampleF2 hn
  rw [min_half_three_quarters,
    show (Real.pi / 6) / (1 / 2) = Real.pi / 3 by ring,
    show (Real.pi / 6) * n / (1 / 2) = (Real.pi / 3) * n by ring] at hbase
  exact hbase

/-- Section 3 $20001$-point grid error bound (Theorem 2.3) for $f_2 \circ \phi$. -/
theorem sampleMaxErrorReal_exampleF2_improved2_le {n : ℕ} (hn : 0 < n) :
    sampleMaxErrorReal (fun x ↦ exampleF2Real (deTransformReal x))
        (improvedMeshSize2 (1 / 2) (Real.pi / 6) n)
        (improvedLeftTrunc2 (1 / 2) (3 / 4) (Real.pi / 6) n)
        (improvedRightTrunc2 (1 / 2) (3 / 4) (Real.pi / 6) n) ≤
      improvedConst2 4 4 (1 / 2) (3 / 4) (Real.pi / 6) (Real.arsinhRatio (Real.pi / 3)) *
        Real.exp (-Real.pi * (Real.pi / 6) * n / Real.arsinh ((Real.pi / 3) * n)) :=
  (sampleMaxErrorReal_le_sSup exampleF2_ofReal (by norm_num) (by norm_num) one_half_pos
    (by norm_num) (by positivity) pi_div_six_lt_pi_div_two hasDEStripDecay_exampleF2
    (improvedMeshSize2_pos one_half_pos (by positivity) hn) _ _).trans
    (sSup_norm_sub_deSincTrunc_exampleF2_improved2_le hn)

/-- Uniform supremum linear-$q$ error bound (Corollary 4.7) for $F_2 = f_2 \circ \phi$. -/
theorem sSup_norm_sub_deSincTrunc_exampleF2_cor_le {n : ℕ} (hn : 0 < n) :
    sSup (Set.range fun x : ℝ ↦
        ‖exampleF2 (x : ℂ) -
          deSincTrunc exampleF2 (corMeshSize n)
            (corLeftTrunc (1 / 2) (Real.pi / 6) n)
            (corRightTrunc (3 / 4) (Real.pi / 6) n) x‖) ≤
      corConst 4 4 (1 / 2) (3 / 4) (Real.pi / 6) *
        Real.exp (-Real.pi * (Real.pi / 6) * n) :=
  sSup_norm_sub_deSincTrunc_cor_le (by norm_num) (by norm_num) one_half_pos (by norm_num)
    (by positivity) pi_div_six_lt_pi_div_two hasDEStripDecay_exampleF2 hn

/-- Section 3 $20001$-point grid linear-$q$ error bound (Corollary 4.7) for
$f_2 \circ \phi$. -/
theorem sampleMaxErrorReal_exampleF2_cor_le {n : ℕ} (hn : 0 < n) :
    sampleMaxErrorReal (fun x ↦ exampleF2Real (deTransformReal x))
        (corMeshSize n) (corLeftTrunc (1 / 2) (Real.pi / 6) n)
        (corRightTrunc (3 / 4) (Real.pi / 6) n) ≤
      corConst 4 4 (1 / 2) (3 / 4) (Real.pi / 6) *
        Real.exp (-Real.pi * (Real.pi / 6) * n) :=
  (sampleMaxErrorReal_le_sSup exampleF2_ofReal (by norm_num) (by norm_num) one_half_pos
    (by norm_num) (by positivity) pi_div_six_lt_pi_div_two hasDEStripDecay_exampleF2
    (corMeshSize_pos hn) _ _).trans
    (sSup_norm_sub_deSincTrunc_exampleF2_cor_le hn)

/-! ### 6. Concrete Joint-Satisfiability Witnesses ($n = 1$ and $n = 3$) -/

/-- Concrete $n = 1$ grid error bound for $f_1 \circ \phi$ via Theorem 2.1. -/
theorem sampleMaxErrorReal_exampleF1_std_one_le :
    sampleMaxErrorReal (fun x ↦ exampleF1Real (deTransformReal x))
        (stdMeshSize (1 / 2) (3 / 2) 1) 1 1 ≤
      existConst 2 2 (1 / 2) (1 / 2) (3 / 2) *
        Real.exp (-Real.pi * (3 / 2) / Real.log 6) := by
  simpa using sampleMaxErrorReal_exampleF1_std_le (n := 1) one_pos

/-- Concrete $n = 1$ grid error bound for $f_2 \circ \phi$ via Theorem 2.3. -/
theorem sampleMaxErrorReal_exampleF2_improved2_one_le :
    sampleMaxErrorReal (fun x ↦ exampleF2Real (deTransformReal x))
        (improvedMeshSize2 (1 / 2) (Real.pi / 6) 1)
        (improvedLeftTrunc2 (1 / 2) (3 / 4) (Real.pi / 6) 1)
        (improvedRightTrunc2 (1 / 2) (3 / 4) (Real.pi / 6) 1) ≤
      improvedConst2 4 4 (1 / 2) (3 / 4) (Real.pi / 6) (Real.arsinhRatio (Real.pi / 3)) *
        Real.exp (-Real.pi * (Real.pi / 6) / Real.arsinh (Real.pi / 3)) := by
  simpa using sampleMaxErrorReal_exampleF2_improved2_le (n := 1) one_pos

/-- Concrete $n = 3$ grid error bound for $f_2 \circ \phi$ via Theorem 2.1. -/
theorem sampleMaxErrorReal_exampleF2_std_three_le :
    sampleMaxErrorReal (fun x ↦ exampleF2Real (deTransformReal x))
        (stdMeshSize (1 / 2) (Real.pi / 6) 3)
        (stdLeftTrunc (1 / 2) (3 / 4) (Real.pi / 6) 3)
        (stdRightTrunc (1 / 2) (3 / 4) (Real.pi / 6) 3) ≤
      existConst 4 4 (1 / 2) (3 / 4) (Real.pi / 6) *
        Real.exp (-Real.pi * (Real.pi / 2) / Real.log (2 * Real.pi)) := by
  have h := sampleMaxErrorReal_exampleF2_std_le (n := 3)
    (exampleF2_std_threshold_of_three_le le_rfl)
  refine h.trans_eq ?_
  congr 2
  have heq : 2 * (Real.pi / 3) * (3 : ℕ) = 2 * Real.pi := by norm_num; ring
  have hnum : -Real.pi * (Real.pi / 6) * (3 : ℕ) = -Real.pi * (Real.pi / 2) := by norm_num; ring
  rw [heq, hnum]

/-- Joint-hypothesis non-vacuity witness for Theorems 2.1, 2.2, 2.3, and Corollary 4.7 on the
non-zero symmetric benchmark function `exampleF1`. -/
theorem nonvacuity_exampleF1 :
    ∃ (F : ℂ → ℂ) (L R α β d : ℝ) (n : ℕ),
      0 < L ∧ 0 < R ∧ 0 < α ∧ 0 < β ∧ 0 < d ∧ d < Real.pi / 2 ∧
        Approximation.HasDEStripDecay F L R α β d ∧ 0 < n ∧
        max α β * Real.exp 1 / (2 * d) ≤ n ∧ F 0 = 1 :=
  ⟨exampleF1, 2, 2, 1 / 2, 1 / 2, 3 / 2, 1,
    by norm_num, by norm_num, one_half_pos, one_half_pos, by norm_num,
    three_div_two_lt_pi_div_two, hasDEStripDecay_exampleF1, one_pos,
    exampleF1_std_threshold_of_pos one_pos, exampleF1_zero⟩

/-- Joint-hypothesis non-vacuity witness for Theorems 2.1, 2.2, 2.3, 4.6 (with nonlinear
$q(x) = x^2$), and Corollary 4.7 on the non-zero asymmetric benchmark function `exampleF2`. -/
theorem nonvacuity_exampleF2 :
    ∃ (F : ℂ → ℂ) (L R α β d : ℝ) (n : ℕ) (q : ℝ → ℝ),
      0 < L ∧ 0 < R ∧ 0 < α ∧ 0 < β ∧ 0 < d ∧ d < Real.pi / 2 ∧
        Approximation.HasDEStripDecay F L R α β d ∧ 0 < n ∧
        max α β * Real.exp 1 / (2 * d) ≤ n ∧
        0 < q (d / min α β) ∧ MonotoneOn q (Set.Ici 0) ∧ F 0 = 1 := by
  refine ⟨exampleF2, 4, 4, 1 / 2, 3 / 4, Real.pi / 6, 3, fun x ↦ x ^ 2,
    by norm_num, by norm_num, one_half_pos, by norm_num, by positivity,
    pi_div_six_lt_pi_div_two, hasDEStripDecay_exampleF2, by decide,
    exampleF2_std_threshold_of_three_le le_rfl, ?_, ?_, exampleF2_zero⟩
  · have hdμ : 0 < (Real.pi / 6) / min (1 / 2 : ℝ) (3 / 4) := by
      rw [min_half_three_quarters]
      positivity
    exact sq_pos_of_pos hdμ
  · intro x hx y hy hxy
    exact pow_le_pow_left₀ hx hxy 2

end Papers.arxiv_2303_08334

end
