/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryn Davies, Lorenzo Morini, "Super band
   gaps and periodic approximants of generalised Fibonacci tilings", arXiv:2302.10063 (v1),
   https://arxiv.org/abs/2302.10063. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10063.ChebyshevLemmas
public import Papers.arxiv_2302_10063.TilingsAndTraces

/-!
# Super Band Gap Growth Conditions

Formalization of the super band gap growth theorems in Sections 3.1, 3.2, 3.4, and 3.5 of Bryn
Davies and Lorenzo Morini, *Super band gaps and periodic approximants of generalised Fibonacci
tilings* (`arXiv:2302.10063v1`, `main.tex`),
under standard Lean axioms: golden mean (`m = 1, l = 1`), silver mean (`m = 2, l = 1`),
generalised precious mean (`2 ≤ m, l = 1`), generalised metal mean (`m = 1, 1 ≤ l`), Errata 2–3,
and the joint non-commuting `SL(2, ℝ)` witness `sl2_growth_conditions_witness`.

## Main declarations

* **Section 3.1 (Golden mean)**: `Papers.arxiv_2302_10063.golden_growth_of_seq`,
  `Papers.arxiv_2302_10063.golden_superBandGap_of_transfer`.
* **Section 3.2 (Silver mean)**: `Papers.arxiv_2302_10063.silver_step`,
  `Papers.arxiv_2302_10063.silver_growth_of_seq_from_one`,
  `Papers.arxiv_2302_10063.silver_growth_of_seq`,
  `Papers.arxiv_2302_10063.silver_superBandGap_of_transfer`,
  `Papers.arxiv_2302_10063.erratum_silver_eq_tn1_nonSymm`,
  `Papers.arxiv_2302_10063.erratum_silver_abstract_N0`.
* **Section 3.4 (Precious mean)**: `Papers.arxiv_2302_10063.precious_step`,
  `Papers.arxiv_2302_10063.precious_growth_of_seq_from_one`,
  `Papers.arxiv_2302_10063.precious_growth_of_seq`,
  `Papers.arxiv_2302_10063.precious_superBandGap_of_transfer`,
  `Papers.arxiv_2302_10063.erratum_precious_eq_tn1_nonSymm`.
* **Section 3.5 (Metal mean)**: `Papers.arxiv_2302_10063.metal_growth_of_seq`,
  `Papers.arxiv_2302_10063.metal_superBandGap_of_transfer`,
  `Papers.arxiv_2302_10063.erratum_metal_proof_step`.
* **Joint witness**: `Papers.arxiv_2302_10063.sl2_growth_conditions_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.10063v1`), Section
`\label{gapstheory}`:
* **Section 3.1 (`\label{thm:gold}`, `\eqref{rec:golden}`, `L171–197`)**:
  `Papers.arxiv_2302_10063.golden_growth_of_seq`,
  `Papers.arxiv_2302_10063.golden_superBandGap_of_transfer`.
* **Section 3.2 (`\label{thm:silver}`, `\eqref{rec:silver}`, `L199–244`)**:
  `Papers.arxiv_2302_10063.silver_step`,
  `Papers.arxiv_2302_10063.silver_growth_of_seq_from_one`,
  `Papers.arxiv_2302_10063.silver_growth_of_seq`,
  `Papers.arxiv_2302_10063.silver_superBandGap_of_transfer`,
  `Papers.arxiv_2302_10063.erratum_silver_eq_tn1_nonSymm`,
  `Papers.arxiv_2302_10063.erratum_silver_abstract_N0`.
* **Section 3.4 (`\label{thm:precious}`, `\eqref{rec:precious}`, `\eqref{eq:rearrange1}`,
  `\eqref{eq:rearranget}`, `L394–490`)**:
  `Papers.arxiv_2302_10063.precious_step`,
  `Papers.arxiv_2302_10063.precious_growth_of_seq_from_one`,
  `Papers.arxiv_2302_10063.precious_growth_of_seq`,
  `Papers.arxiv_2302_10063.precious_superBandGap_of_transfer`,
  `Papers.arxiv_2302_10063.erratum_precious_eq_tn1_nonSymm`.
* **Section 3.5 (`\label{thm:metal}`, `\eqref{rec:metal}`, `L493–536`)**:
  `Papers.arxiv_2302_10063.metal_growth_of_seq`,
  `Papers.arxiv_2302_10063.metal_superBandGap_of_transfer`,
  `Papers.arxiv_2302_10063.erratum_metal_proof_step`.

## Formalization Notes

* **Erratum 2 (`\label{thm:silver}` and `\label{thm:precious}`, `L222–231`, `L426`, and
  `L207`/`L211`/`L402`/`L406` of `main.tex`, `arXiv:2302.10063v1`)**:
  1. The proofs of `\label{thm:silver}` (`\eqref{eq:tn1}`, `L222–231`) and `\label{thm:precious}`
     (`L426`) invoke `t_n = \mathrm{tr}(T_{n-2} T_{n-1}) \le (x_{n-2}^2 + x_{n-1}^2) / 2 - 2`
     and `|t_{N+2}| \le x_{N+1}^2 - 2` for general unimodular transfer matrices
     `T_n \in \mathrm{SL}(2, \mathbb{R})`. While valid for symmetric real matrices, both bounds
     can fail for non-symmetric `SL(2, ℝ)` transfer matrices satisfying every growth hypothesis at
     `N = 0` (`erratum_silver_eq_tn1_nonSymm`, `erratum_precious_eq_tn1_nonSymm`). Both theorems
     remain true as stated when proved directly without `\eqref{eq:tn1}` (`silver_step`,
     `silver_superBandGap_of_transfer`, `precious_step`, `precious_superBandGap_of_transfer`).
  2. When read for abstract sequences `(x_n, t_n)` satisfying `\eqref{rec:silver}` (`L202–207`) or
     `\eqref{rec:precious}` (`L397–402`) only for `n ≥ 2`, the case `N = 0` leaves `x_2`
     unconstrained by the `n ≥ 2` recurrence (`n = 1` falls outside `n ≥ 2`), admitting sequences
     with `2 < |x_0| ≤ |x_1| ≤ |x_2|` and `|x_3| = 2 < |x_2|` (`erratum_silver_abstract_N0`). The
     abstract theorem holds for all `1 ≤ N` (`silver_growth_of_seq`, `precious_growth_of_seq`) and
     for all `N : ℕ` when the `x_{n+1}` recurrence holds from `1 ≤ n`
     (`silver_growth_of_seq_from_one`, `precious_growth_of_seq_from_one`), which holds
     automatically for `SL(2, ℝ)` transfer-matrix sequences.
* **Erratum 3 (`\label{thm:metal}`, `L528` of `main.tex`,
  `arXiv:2302.10063v1`)**:
  In the proof for `l ≥ 2`, `L528` deduces `|x_{N+3}| ≥ |d_{l+1}(x_{N+1})|` from
  `\eqref{eq:metalineq2}` (`|x_{N+3}| ≥ (|x_{N+1}| - 2) * |x_{N+2} * d_l(x_{N+1})|`) and
  `|x_{N+2} * d_l(x_{N+1})| ≥ |d_{l+1}(x_{N+1})|` using `|x_{N+1}| - 2 > 0`. Whenever
  `5 / 2 ≤ |x_{N+1}| < 3`, the factor `|x_{N+1}| - 2` lies in `[1 / 2, 1)`, so
  `(|x_{N+1}| - 2) * |x_{N+2} * d_l(x_{N+1})| < |d_{l+1}(x_{N+1})|` can occur even under all
  hypotheses of the theorem (`erratum_metal_proof_step`). Using the sharper bound
  `2 * |d_{l-1}(x_{N+1})| ≤ |d_l(x_{N+1})|` for `5 / 2 ≤ |x_{N+1}|`
  (`two_mul_abs_chebD_eval_le_succ`) replaces `|x_{N+1}| - 2` by `|x_{N+1}| - 3 / 2 ≥ 1`,
  completing the proof for all `l ≥ 2`; at `l = 1`, proving `|x_{N+3}| ≥ |x_{N+2}|` directly and
  invoking the golden-mean theorem at `N + 1` avoids requiring `|x_{N+1}| ≥ |x_N|`
  (`metal_growth_of_seq`, `metal_superBandGap_of_transfer`).
-/

@[expose] public section

namespace Papers.arxiv_2302_10063

open PaperLib
open scoped Matrix MatrixGroups

/-! ### 1. Section 3.1: Golden Mean Fibonacci (`m = 1, l = 1`) -/

section GoldenMean

private lemma golden_step {x₀ x₁ x₂ x₃ : ℝ}
    (h0 : 2 < |x₀|) (h1 : |x₀| ≤ |x₁|) (h2 : |x₁| ≤ |x₂|) (hx3 : x₃ = x₂ * x₁ - x₀) :
    |x₂| ≤ |x₃| := by
  have hsub : |x₂ * x₁| - |x₀| ≤ |x₂ * x₁ - x₀| := abs_sub_abs_le_abs_sub _ _
  rw [← hx3, abs_mul] at hsub
  have hmul : |x₂| * |x₀| ≤ |x₂| * |x₁| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hmul1 : |x₂| ≤ |x₂| * (|x₀| - 1) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  linarith

/-- **Golden-mean trace growth theorem**: if a real sequence `x` satisfies the golden-mean
recurrence `x (n + 1) = x n * x (n - 1) - x (n - 2)` for `2 ≤ n`, and at index `N : ℕ` satisfies
`2 < |x N|`, `|x N| ≤ |x (N + 1)|`, and `|x (N + 1)| ≤ |x (N + 2)|`, then `|x n| ≤ |x (n + 1)|`
and `2 < |x n|` hold for every `n ≥ N`. -/
theorem golden_growth_of_seq {x : ℕ → ℝ}
    (hrec : ∀ n, 2 ≤ n → x (n + 1) = x n * x (n - 1) - x (n - 2)) {N : ℕ}
    (h0 : 2 < |x N|) (h1 : |x N| ≤ |x (N + 1)|) (h2 : |x (N + 1)| ≤ |x (N + 2)|) :
    (∀ n, N ≤ n → |x n| ≤ |x (n + 1)|) ∧ (∀ n, N ≤ n → 2 < |x n|) := by
  have hind : ∀ k : ℕ,
      2 < |x (N + k)| ∧ |x (N + k)| ≤ |x (N + k + 1)| ∧ |x (N + k + 1)| ≤ |x (N + k + 2)| := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1, h2⟩
    | succ k ih =>
      refine ⟨ih.1.trans_le ih.2.1, ih.2.2, ?_⟩
      have hstep := hrec (N + k + 2) (by omega)
      simp only [show N + k + 2 + 1 = N + (k + 1) + 2 by omega,
        show N + k + 2 - 1 = N + k + 1 by omega, show N + k + 2 - 2 = N + k by omega] at hstep
      exact golden_step ih.1 ih.2.1 ih.2.2 hstep
  exact ⟨fun n hn ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact (hind k).2.1,
    fun n hn ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact (hind k).1⟩

/-- **Golden-mean super band gap criterion** for `SL(2, ℝ)` transfer matrices: if
`2 < |traceSeq 1 1 T_A T_B N ω|`, `|x_N(ω)| ≤ |x_{N+1}(ω)|`, and `|x_{N+1}(ω)| ≤ |x_{N+2}(ω)|`,
then `|x_n(ω)| ≤ |x_{n+1}(ω)|` for all `n > N` and `ω ∈ superBandGap (traceSeq 1 1 T_A T_B) N`. -/
theorem golden_superBandGap_of_transfer
    (T_A T_B : ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ) (N : ℕ) {ω : ℝ}
    (h0 : 2 < |traceSeq 1 1 T_A T_B N ω|)
    (h1 : |traceSeq 1 1 T_A T_B N ω| ≤ |traceSeq 1 1 T_A T_B (N + 1) ω|)
    (h2 : |traceSeq 1 1 T_A T_B (N + 1) ω| ≤ |traceSeq 1 1 T_A T_B (N + 2) ω|) :
    (∀ n, N < n → |traceSeq 1 1 T_A T_B n ω| ≤ |traceSeq 1 1 T_A T_B (n + 1) ω|) ∧
      ω ∈ superBandGap (traceSeq 1 1 T_A T_B) N := by
  have hrec : ∀ n, 2 ≤ n →
      traceSeq 1 1 T_A T_B (n + 1) ω =
        traceSeq 1 1 T_A T_B n ω * traceSeq 1 1 T_A T_B (n - 1) ω -
          traceSeq 1 1 T_A T_B (n - 2) ω := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa [Nat.add_sub_cancel] using traceSeq_golden_add_three T_A T_B k ω
  obtain ⟨hmono, hgt⟩ := golden_growth_of_seq hrec h0 h1 h2
  exact ⟨fun n hn ↦ hmono n hn.le, (mem_superBandGap_iff _ _ _).mpr hgt⟩

end GoldenMean

/-! ### 2. Section 3.2: Silver Mean Fibonacci (`m = 2, l = 1`) and Erratum 2 -/

section SilverMean

/-- **Unconditional silver-mean single-step lemma**: if
`2 < |x₀| ≤ |x₁| ≤ |x₂|`, `x₂ = x₁ * t₂ - x₀`, `t₃ = x₂ * x₁ - t₂`, and `x₃ = x₂ * t₃ - x₁`,
then `|x₂| ≤ |x₃|`. -/
theorem silver_step {x₀ x₁ x₂ x₃ t₂ t₃ : ℝ}
    (h0 : 2 < |x₀|) (h1 : |x₀| ≤ |x₁|) (h2 : |x₁| ≤ |x₂|)
    (hx2 : x₂ = x₁ * t₂ - x₀) (ht3 : t₃ = x₂ * x₁ - t₂) (hx3 : x₃ = x₂ * t₃ - x₁) :
    |x₂| ≤ |x₃| := by
  have hb2 : 2 < |x₁| := h0.trans_le h1
  have hb_pos : 0 < |x₁| := by linarith
  have hxt : |x₁| * |t₂| ≤ |x₂| + |x₀| := by
    rw [← abs_mul, show x₁ * t₂ = x₂ + x₀ by linarith]
    exact abs_add_le x₂ x₀
  have h_u : |x₂| * |x₁| - |t₂| ≤ |t₃| := by
    have hsub := abs_sub_abs_le_abs_sub (x₂ * x₁) t₂
    rwa [← ht3, abs_mul] at hsub
  have h_bu : |x₂| * |x₁| ^ 2 - |x₁| * |t₂| ≤ |x₁| * |t₃| := by
    have hmul := mul_le_mul_of_nonneg_left h_u hb_pos.le
    linarith
  have hsq : 2 < |x₁| ^ 2 - 2 := by nlinarith
  have hcx : |x₁| * (|x₁| ^ 2 - 1) ≤ |x₂| * (|x₁| ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  have h_b2 : |x₁| * 2 < |x₁| * (|x₁| ^ 2 - 2) := mul_lt_mul_of_pos_left hsq hb_pos
  have h_t3 : 2 < |t₃| := by
    have h_bt3 : |x₁| * 2 < |x₁| * |t₃| := by linarith
    exact lt_of_mul_lt_mul_left h_bt3 hb_pos.le
  have h_d : |x₂| * |t₃| - |x₁| ≤ |x₃| := by
    have hsub := abs_sub_abs_le_abs_sub (x₂ * t₃) x₁
    rwa [← hx3, abs_mul] at hsub
  have h2c : |x₂| * 2 ≤ |x₂| * |t₃| := mul_le_mul_of_nonneg_left h_t3.le (abs_nonneg _)
  linarith

/-- **Silver-mean trace growth theorem** for all `N : ℕ` when the `x_{n+1}` recurrence holds from
`1 ≤ n` and the `t_{n+1}` recurrence holds from `2 ≤ n`. -/
theorem silver_growth_of_seq_from_one {x t : ℕ → ℝ}
    (hx : ∀ n, 1 ≤ n → x (n + 1) = x n * t (n + 1) - x (n - 1))
    (ht : ∀ n, 2 ≤ n → t (n + 1) = x n * x (n - 1) - t n) {N : ℕ}
    (h0 : 2 < |x N|) (h1 : |x N| ≤ |x (N + 1)|) (h2 : |x (N + 1)| ≤ |x (N + 2)|) :
    (∀ n, N ≤ n → |x n| ≤ |x (n + 1)|) ∧ (∀ n, N ≤ n → 2 < |x n|) := by
  have hind : ∀ k : ℕ,
      2 < |x (N + k)| ∧ |x (N + k)| ≤ |x (N + k + 1)| ∧ |x (N + k + 1)| ≤ |x (N + k + 2)| := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1, h2⟩
    | succ k ih =>
      refine ⟨ih.1.trans_le ih.2.1, ih.2.2, ?_⟩
      have hx2 := hx (N + k + 1) (by omega)
      have ht3 := ht (N + k + 2) (by omega)
      have hx3 := hx (N + k + 2) (by omega)
      simp only [show N + k + 1 + 1 = N + k + 2 by omega,
        show N + k + 1 - 1 = N + k by omega,
        show N + k + 2 + 1 = N + (k + 1) + 2 by omega,
        show N + k + 2 - 1 = N + k + 1 by omega] at hx2 ht3 hx3
      exact silver_step ih.1 ih.2.1 ih.2.2 hx2 ht3 hx3
  exact ⟨fun n hn ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact (hind k).2.1,
    fun n hn ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact (hind k).1⟩

/-- **Silver-mean trace growth theorem** for `1 ≤ N` when both coupled recurrences are
assumed only for `2 ≤ n` (see `erratum_silver_abstract_N0` for the sharpness of `1 ≤ N`). -/
theorem silver_growth_of_seq {x t : ℕ → ℝ}
    (hx : ∀ n, 2 ≤ n → x (n + 1) = x n * t (n + 1) - x (n - 1))
    (ht : ∀ n, 2 ≤ n → t (n + 1) = x n * x (n - 1) - t n) {N : ℕ} (hN : 1 ≤ N)
    (h0 : 2 < |x N|) (h1 : |x N| ≤ |x (N + 1)|) (h2 : |x (N + 1)| ≤ |x (N + 2)|) :
    (∀ n, N ≤ n → |x n| ≤ |x (n + 1)|) ∧ (∀ n, N ≤ n → 2 < |x n|) := by
  have hx' : ∀ n, 1 ≤ n → x (n + 1 + 1) = x (n + 1) * t (n + 1 + 1) - x (n - 1 + 1) :=
    fun n hn ↦ by simpa [Nat.sub_add_cancel hn] using hx (n + 1) (by omega)
  have ht' : ∀ n, 2 ≤ n → t (n + 1 + 1) = x (n + 1) * x (n - 1 + 1) - t (n + 1) :=
    fun n hn ↦ by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using ht (n + 1) (by omega)
  have h0' : 2 < |x (N - 1 + 1)| := by rwa [Nat.sub_add_cancel hN]
  have h1' : |x (N - 1 + 1)| ≤ |x (N - 1 + 1 + 1)| := by rwa [Nat.sub_add_cancel hN]
  have h2' : |x (N - 1 + 1 + 1)| ≤ |x (N - 1 + 2 + 1)| := by
    rw [show N - 1 + 2 + 1 = N - 1 + 1 + 2 by omega, Nat.sub_add_cancel hN]; exact h2
  obtain ⟨hmono, hgt⟩ := silver_growth_of_seq_from_one
    (x := fun n ↦ x (n + 1)) (t := fun n ↦ t (n + 1)) hx' ht' h0' h1' h2'
  exact ⟨fun n hn ↦ by
      simpa [Nat.sub_add_cancel (hN.trans hn)] using hmono (n - 1) (Nat.sub_le_sub_right hn 1),
    fun n hn ↦ by
      simpa [Nat.sub_add_cancel (hN.trans hn)] using hgt (n - 1) (Nat.sub_le_sub_right hn 1)⟩

/-- **Silver-mean super band gap criterion** for `SL(2, ℝ)` transfer matrices (valid for all
`N : ℕ`): if `2 < |x_N(ω)| ≤ |x_{N+1}(ω)| ≤ |x_{N+2}(ω)|`, then `|x_n(ω)| ≤ |x_{n+1}(ω)|` for
all `n ≥ N` and `ω ∈ superBandGap (traceSeq 2 1 T_A T_B) N`. -/
theorem silver_superBandGap_of_transfer (T_A T_B : ℝ → SL(2, ℝ)) (N : ℕ) {ω : ℝ}
    (h0 : 2 < |traceSeq 2 1 T_A T_B N ω|)
    (h1 : |traceSeq 2 1 T_A T_B N ω| ≤ |traceSeq 2 1 T_A T_B (N + 1) ω|)
    (h2 : |traceSeq 2 1 T_A T_B (N + 1) ω| ≤ |traceSeq 2 1 T_A T_B (N + 2) ω|) :
    (∀ n, N ≤ n → |traceSeq 2 1 T_A T_B n ω| ≤ |traceSeq 2 1 T_A T_B (n + 1) ω|) ∧
      ω ∈ superBandGap (traceSeq 2 1 T_A T_B) N := by
  have hx : ∀ n, 1 ≤ n →
      traceSeq 2 1 T_A T_B (n + 1) ω =
        traceSeq 2 1 T_A T_B n ω * auxTraceSeq 2 1 T_A T_B (n + 1) ω -
          traceSeq 2 1 T_A T_B (n - 1) ω := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa [Nat.add_sub_cancel] using traceSeq_silver_add_two T_A T_B k ω
  have ht : ∀ n, 2 ≤ n →
      auxTraceSeq 2 1 T_A T_B (n + 1) ω =
        traceSeq 2 1 T_A T_B n ω * traceSeq 2 1 T_A T_B (n - 1) ω -
          auxTraceSeq 2 1 T_A T_B n ω := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa [Nat.add_sub_cancel] using auxTraceSeq_silver_add_three T_A T_B k ω
  obtain ⟨hmono, hgt⟩ := silver_growth_of_seq_from_one hx ht h0 h1 h2
  exact ⟨hmono, (mem_superBandGap_iff _ _ _).mpr hgt⟩

private def mkSL2 (a b c d : ℝ) (h : a * d - b * c = 1) : SL(2, ℝ) :=
  ⟨Matrix.of ![![a, b], ![c, d]], by rw [Matrix.det_fin_two]; simpa using h⟩

private lemma mkSL2_trace (a b c d : ℝ) (h : a * d - b * c = 1) :
    ((mkSL2 a b c d h : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = a + d := by
  rw [Matrix.trace_fin_two]
  rfl

private lemma mkSL2_mul_trace (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ)
    (h₁ : a₁ * d₁ - b₁ * c₁ = 1) (h₂ : a₂ * d₂ - b₂ * c₂ = 1) :
    ((mkSL2 a₁ b₁ c₁ d₁ h₁ : Matrix (Fin 2) (Fin 2) ℝ) *
        (mkSL2 a₂ b₂ c₂ d₂ h₂ : Matrix (Fin 2) (Fin 2) ℝ)).trace =
      a₁ * a₂ + b₁ * c₂ + c₁ * b₂ + d₁ * d₂ := by
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  dsimp [mkSL2]
  ring

private lemma mkSL2_not_isSymm (a b c d : ℝ) (h : a * d - b * c = 1) (hne : b ≠ c) :
    ¬ ((mkSL2 a b c d h : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := by
  intro hsymm
  have h01 := congr_fun₂ hsymm 1 0
  exact hne h01

/-- Counterexample showing that non-symmetric `T_A, T_B : ℝ → SL(2, ℝ)` can satisfy
`2 < |x_0| ≤ |x_1| ≤ |x_2|` at `N = 0` for `(m, l) = (2, 1)` while
`(x_0 ^ 2 + x_1 ^ 2) / 2 - 2 < t_2` and `x_1 ^ 2 - 2 < |t_2|`. -/
theorem erratum_silver_eq_tn1_nonSymm :
    ∃ T_A T_B : ℝ → SL(2, ℝ),
      (∀ ω : ℝ, ¬ (T_A ω : Matrix (Fin 2) (Fin 2) ℝ).IsSymm ∧
        ¬ (T_B ω : Matrix (Fin 2) (Fin 2) ℝ).IsSymm) ∧
      let x := fun n ↦ traceSeq 2 1 T_A T_B n 0
      let t := fun n ↦ auxTraceSeq 2 1 T_A T_B n 0
      2 < |x 0| ∧ |x 0| ≤ |x 1| ∧ |x 1| ≤ |x 2| ∧
        (x 0 ^ 2 + x 1 ^ 2) / 2 - 2 < t 2 ∧ x 1 ^ 2 - 2 < |t 2| := by
  let B := mkSL2 (-2) (1 / 2) 6 (-2) (by norm_num)
  let A := mkSL2 (-2) (1 / 8) 24 (-2) (by norm_num)
  let T_A : ℝ → SL(2, ℝ) := fun _ ↦ A
  let T_B : ℝ → SL(2, ℝ) := fun _ ↦ B
  have hx0 : traceSeq 2 1 T_A T_B 0 0 = -4 := by
    rw [traceSeq_zero]; dsimp [T_B, B]; rw [mkSL2_trace]; norm_num
  have hx1 : traceSeq 2 1 T_A T_B 1 0 = -4 := by
    rw [traceSeq_one]; dsimp [T_A, A]; rw [mkSL2_trace]; norm_num
  have ht2 : auxTraceSeq 2 1 T_A T_B 2 0 = 83 / 4 := by
    rw [auxTraceSeq_two, Matrix.SpecialLinearGroup.coe_mul]
    dsimp [T_A, T_B, A, B]; rw [mkSL2_mul_trace]; norm_num
  have hx2 : traceSeq 2 1 T_A T_B 2 0 = -79 := by
    rw [traceSeq_silver_add_two T_A T_B 0 0, hx1, ht2, hx0]; norm_num
  refine ⟨T_A, T_B, fun _ ↦ ⟨mkSL2_not_isSymm _ _ _ _ _ (by norm_num),
    mkSL2_not_isSymm _ _ _ _ _ (by norm_num)⟩, ?_⟩
  dsimp only
  rw [hx0, hx1, hx2, ht2]
  norm_num

private noncomputable def silverErratumPair : ℕ → ℝ × ℝ
  | 0 => (3, 0)
  | 1 => (3, 0)
  | 2 => (3, 26 / 3)
  | n + 3 =>
    let p2 := silverErratumPair (n + 2)
    let p1 := silverErratumPair (n + 1)
    let tn3 := p2.1 * p1.1 - p2.2
    (p2.1 * tn3 - p1.1, tn3)

/-- Abstract boundary counterexample at `N = 0`: explicit sequences `x t : ℕ → ℝ` satisfying
both silver-mean recurrences for all `2 ≤ n` and `2 < |x 0| ≤ |x 1| ≤ |x 2|`
(`x 0 = 3`, `x 1 = 3`, `x 2 = 3`, `t 2 = 26 / 3`), yet `|x 3| = 2 < |x 2|` and `¬ (2 < |x 3|)`. -/
theorem erratum_silver_abstract_N0 :
    ∃ x t : ℕ → ℝ,
      (∀ n, 2 ≤ n → x (n + 1) = x n * t (n + 1) - x (n - 1)) ∧
      (∀ n, 2 ≤ n → t (n + 1) = x n * x (n - 1) - t n) ∧
      2 < |x 0| ∧ |x 0| ≤ |x 1| ∧ |x 1| ≤ |x 2| ∧
      x 0 = 3 ∧ x 1 = 3 ∧ x 2 = 3 ∧ t 2 = 26 / 3 ∧
      |x 3| = 2 ∧ |x 3| < |x 2| ∧ ¬ (2 < |x 3|) := by
  let x : ℕ → ℝ := fun n ↦ (silverErratumPair n).1
  let t : ℕ → ℝ := fun n ↦ (silverErratumPair n).2
  have hx_rec : ∀ n, 2 ≤ n → x (n + 1) = x n * t (n + 1) - x (n - 1) := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [x, t, show k + 2 + 1 = k + 3 by omega,
      show k + 2 - 1 = k + 1 by omega, silverErratumPair]
  have ht_rec : ∀ n, 2 ≤ n → t (n + 1) = x n * x (n - 1) - t n := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [x, t, show k + 2 + 1 = k + 3 by omega,
      show k + 2 - 1 = k + 1 by omega, silverErratumPair]
  have hx0 : x 0 = 3 := rfl
  have hx1 : x 1 = 3 := rfl
  have hx2 : x 2 = 3 := rfl
  have ht2 : t 2 = 26 / 3 := rfl
  have hx3 : x 3 = -2 := by
    have h1 := hx_rec 2 (by omega)
    have h2 := ht_rec 2 (by omega)
    rw [hx2, hx1, ht2] at h2
    rw [hx2, h2, hx1] at h1
    linarith
  refine ⟨x, t, hx_rec, ht_rec, ?_⟩
  rw [hx0, hx1, hx2, ht2, hx3]
  norm_num

end SilverMean

/-! ### 3. Section 3.4: Generalised Precious Mean Fibonacci (`2 ≤ m, l = 1`) and Erratum 2 -/

section PreciousMean

private lemma precious_step_ge_three {m : ℕ} (hm : 3 ≤ m) {x₀ x₁ x₂ x₃ t₂ t₃ : ℝ}
    (h0 : 2 < |x₀|)
    (h1 : |(chebD ℝ (m - 1)).eval x₀ * x₀| ≤ |x₁|)
    (h2 : |(chebD ℝ (m - 1)).eval x₁ * x₁| ≤ |x₂|)
    (hx2 : x₂ = (chebD ℝ m).eval x₁ * t₂ - (chebD ℝ (m - 1)).eval x₁ * x₀)
    (ht3 : t₃ = (chebD ℝ (m + 1)).eval x₁ * t₂ - (chebD ℝ m).eval x₁ * x₀)
    (hx3 : x₃ = (chebD ℝ m).eval x₂ * t₃ - (chebD ℝ (m - 1)).eval x₂ * x₁) :
    |(chebD ℝ (m - 1)).eval x₂ * x₂| ≤ |x₃| := by
  have hd0 : 2 ≤ |(chebD ℝ (m - 1)).eval x₀| := two_le_abs_chebD_eval (by omega) h0.le
  have hx0_le : 2 * |x₀| ≤ |x₁| := by
    have hmul := mul_le_mul_of_nonneg_right hd0 (abs_nonneg x₀)
    rw [← abs_mul] at hmul; exact hmul.trans h1
  have hx1_gt4 : 4 < |x₁| := by linarith
  have hx1_ge2 : 2 ≤ |x₁| := by linarith
  have hx1_ge52 : 5 / 2 ≤ |x₁| := by linarith
  have hd1 : 2 ≤ |(chebD ℝ (m - 1)).eval x₁| := two_le_abs_chebD_eval (by omega) hx1_ge2
  have hx1_le_x2 : 2 * |x₁| ≤ |x₂| := by
    have hmul := mul_le_mul_of_nonneg_right hd1 (abs_nonneg x₁)
    rw [← abs_mul] at hmul; exact hmul.trans h2
  have hx2_gt8 : 8 < |x₂| := by linarith
  have hx2_ge2 : 2 ≤ |x₂| := by linarith
  have hS_m1 : (chebD ℝ (m + 1)).eval x₁ =
      x₁ * (chebD ℝ m).eval x₁ - (chebD ℝ (m - 1)).eval x₁ := by
    have h := congrArg (Polynomial.eval x₁) (chebD_add_two (R := ℝ) (m - 1))
    rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at h
    simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] using h
  have hS_m : (chebD ℝ m).eval x₁ =
      x₁ * (chebD ℝ (m - 1)).eval x₁ - (chebD ℝ (m - 2)).eval x₁ := by
    have h := congrArg (Polynomial.eval x₁) (chebD_add_two (R := ℝ) (m - 2))
    rw [show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] at h
    simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] using h
  have ht3_eq : t₃ =
      x₁ * x₂ + (chebD ℝ (m - 2)).eval x₁ * x₀ - (chebD ℝ (m - 1)).eval x₁ * t₂ := by
    linear_combination ht3 - x₁ * hx2 + t₂ * hS_m1 - x₀ * hS_m
  have hdouble1 : 2 * |(chebD ℝ (m - 1)).eval x₁| ≤ |(chebD ℝ m).eval x₁| := by
    have h := two_mul_abs_chebD_eval_le_succ hx1_ge52 (m - 1)
    rwa [show m - 1 + 1 = m by omega] at h
  have hdm1_x0 : 2 * (|(chebD ℝ (m - 1)).eval x₁| * |x₀|) ≤ |x₂| := by
    have hmul := mul_le_mul_of_nonneg_left hx0_le (abs_nonneg ((chebD ℝ (m - 1)).eval x₁))
    rw [← abs_mul] at hmul; linarith
  have hdm1_t2 : 4 * |(chebD ℝ (m - 1)).eval x₁ * t₂| ≤ 3 * |x₂| := by
    have hmul := mul_le_mul_of_nonneg_right hdouble1 (abs_nonneg t₂)
    rw [← abs_mul, show (chebD ℝ m).eval x₁ * t₂ = x₂ + (chebD ℝ (m - 1)).eval x₁ * x₀ by
      linarith [hx2]] at hmul
    have htri := (abs_add_le x₂ ((chebD ℝ (m - 1)).eval x₁ * x₀)).trans (by rw [abs_mul])
    rw [abs_mul]; linarith
  have hdm2_x0 : 4 * |(chebD ℝ (m - 2)).eval x₁ * x₀| ≤ 2 * |x₂| := by
    have hmono := abs_chebD_eval_mono hx1_ge2 (m - 2)
    rw [show m - 2 + 1 = m - 1 by omega] at hmono
    have hmul := mul_le_mul_of_nonneg_right hmono (abs_nonneg x₀)
    rw [← abs_mul] at hmul; linarith
  have ht3_lower : |x₁| * |x₂| - |(chebD ℝ (m - 1)).eval x₁ * t₂| -
      |(chebD ℝ (m - 2)).eval x₁ * x₀| ≤ |t₃| := by
    have ht3_re : t₃ = x₁ * x₂ -
        ((chebD ℝ (m - 1)).eval x₁ * t₂ - (chebD ℝ (m - 2)).eval x₁ * x₀) := by linarith [ht3_eq]
    have h1_sub := abs_sub_abs_le_abs_sub (x₁ * x₂)
      ((chebD ℝ (m - 1)).eval x₁ * t₂ - (chebD ℝ (m - 2)).eval x₁ * x₀)
    have h2_sub := abs_sub_le ((chebD ℝ (m - 1)).eval x₁ * t₂) 0 ((chebD ℝ (m - 2)).eval x₁ * x₀)
    rw [sub_zero, zero_sub, abs_neg] at h2_sub
    rw [← ht3_re, abs_mul] at h1_sub; linarith
  have ht3_ge4 : 4 ≤ |t₃| := by
    have hmul : 4 * |x₂| ≤ |x₁| * |x₂| := mul_le_mul_of_nonneg_right hx1_gt4.le (abs_nonneg _)
    linarith
  have hsand : |x₂ * (chebD ℝ (m - 1)).eval x₂| ≤ 2 * |(chebD ℝ m).eval x₂| := by
    have h := (chebD_eval_sandwich_ge hx2_ge2 (by omega : 1 ≤ m - 1)).2
    rwa [show m - 1 + 1 = m by omega] at h
  have hx3_sub : |(chebD ℝ m).eval x₂| * |t₃| - |(chebD ℝ (m - 1)).eval x₂| * |x₁| ≤ |x₃| := by
    have hsub := abs_sub_abs_le_abs_sub ((chebD ℝ m).eval x₂ * t₃)
      ((chebD ℝ (m - 1)).eval x₂ * x₁)
    rwa [← hx3, abs_mul, abs_mul] at hsub
  have h4dm : |(chebD ℝ m).eval x₂| * 4 ≤ |(chebD ℝ m).eval x₂| * |t₃| :=
    mul_le_mul_of_nonneg_left ht3_ge4 (abs_nonneg _)
  have hx1_le_x2' : |x₁| ≤ |x₂| := by linarith [abs_nonneg x₁]
  have hdm1_x1 : |(chebD ℝ (m - 1)).eval x₂| * |x₁| ≤ |(chebD ℝ (m - 1)).eval x₂ * x₂| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx1_le_x2' (abs_nonneg _)
  rw [mul_comm x₂ _] at hsand
  linarith

/-- **Unconditional precious-mean single-step lemma** (`2 ≤ m`):
if `2 < |x₀|`, `|(chebD ℝ (m - 1)).eval x₀ * x₀| ≤ |x₁|`,
`|(chebD ℝ (m - 1)).eval x₁ * x₁| ≤ |x₂|`, and `(x₀, x₁, x₂, x₃, t₂, t₃)` satisfy the precious-mean
step identities, then `|(chebD ℝ (m - 1)).eval x₂ * x₂| ≤ |x₃|`. -/
theorem precious_step {m : ℕ} (hm : 2 ≤ m) {x₀ x₁ x₂ x₃ t₂ t₃ : ℝ}
    (h0 : 2 < |x₀|)
    (h1 : |(chebD ℝ (m - 1)).eval x₀ * x₀| ≤ |x₁|)
    (h2 : |(chebD ℝ (m - 1)).eval x₁ * x₁| ≤ |x₂|)
    (hx2 : x₂ = (chebD ℝ m).eval x₁ * t₂ - (chebD ℝ (m - 1)).eval x₁ * x₀)
    (ht3 : t₃ = (chebD ℝ (m + 1)).eval x₁ * t₂ - (chebD ℝ m).eval x₁ * x₀)
    (hx3 : x₃ = (chebD ℝ m).eval x₂ * t₃ - (chebD ℝ (m - 1)).eval x₂ * x₁) :
    |(chebD ℝ (m - 1)).eval x₂ * x₂| ≤ |x₃| := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · simp only [Nat.reduceSub, Nat.reduceAdd, chebD_one, chebD_two, chebD_three,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_pow,
      one_mul] at h1 h2 hx2 ht3 hx3 ⊢
    have ht3' : t₃ = x₂ * x₁ - t₂ := by
      calc
        t₃ = (x₁ ^ 2 - 1) * t₂ - x₁ * x₀ := ht3
        _ = (x₁ * t₂ - x₀) * x₁ - t₂ := by ring
        _ = x₂ * x₁ - t₂ := by rw [hx2]
    exact silver_step h0 h1 h2 hx2 ht3' hx3
  · exact precious_step_ge_three hm3 h0 h1 h2 hx2 ht3 hx3

private lemma one_le_abs_chebD_eval {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 2 ≤ |x|) :
    1 ≤ |(chebD ℝ k).eval x| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    exact ih.trans (abs_chebD_eval_mono hx (m + 1))

/-- **Precious-mean trace growth theorem** (`2 ≤ m`) for all `N : ℕ` when the `x_{n+1}` recurrence
holds from `1 ≤ n` and the `t_{n+1}` recurrence holds from `2 ≤ n`. -/
theorem precious_growth_of_seq_from_one {m : ℕ} (hm : 2 ≤ m) {x t : ℕ → ℝ}
    (hx : ∀ n, 1 ≤ n →
      x (n + 1) = (chebD ℝ m).eval (x n) * t (n + 1) - (chebD ℝ (m - 1)).eval (x n) * x (n - 1))
    (ht : ∀ n, 2 ≤ n →
      t (n + 1) =
        (chebD ℝ (m + 1)).eval (x (n - 1)) * t n - (chebD ℝ m).eval (x (n - 1)) * x (n - 2))
    {N : ℕ} (h0 : 2 < |x N|)
    (h1 : |(chebD ℝ (m - 1)).eval (x N) * x N| ≤ |x (N + 1)|)
    (h2 : |(chebD ℝ (m - 1)).eval (x (N + 1)) * x (N + 1)| ≤ |x (N + 2)|) :
    (∀ n, N ≤ n → |(chebD ℝ (m - 1)).eval (x n) * x n| ≤ |x (n + 1)|) ∧
      (∀ n, N ≤ n → 2 < |x n|) := by
  have hind : ∀ k : ℕ,
      2 < |x (N + k)| ∧
        |(chebD ℝ (m - 1)).eval (x (N + k)) * x (N + k)| ≤ |x (N + k + 1)| ∧
        |(chebD ℝ (m - 1)).eval (x (N + k + 1)) * x (N + k + 1)| ≤ |x (N + k + 2)| := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1, h2⟩
    | succ k ih =>
      have hd1 : 1 ≤ |(chebD ℝ (m - 1)).eval (x (N + k))| :=
        one_le_abs_chebD_eval (by omega) ih.1.le
      have hle : |x (N + k)| ≤ |x (N + k + 1)| := by
        have hmul := mul_le_mul_of_nonneg_right hd1 (abs_nonneg (x (N + k)))
        rw [← abs_mul] at hmul; linarith [ih.2.1]
      refine ⟨ih.1.trans_le hle, ih.2.2, ?_⟩
      have hx2 := hx (N + k + 1) (by omega)
      have ht3 := ht (N + k + 2) (by omega)
      have hx3 := hx (N + k + 2) (by omega)
      simp only [show N + k + 1 + 1 = N + k + 2 by omega,
        show N + k + 1 - 1 = N + k by omega,
        show N + k + 2 + 1 = N + (k + 1) + 2 by omega,
        show N + k + 2 - 1 = N + k + 1 by omega] at hx2 ht3 hx3
      exact precious_step hm ih.1 ih.2.1 ih.2.2 hx2 ht3 hx3
  exact ⟨fun n hn ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact (hind k).2.1,
    fun n hn ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact (hind k).1⟩

/-- **Precious-mean trace growth theorem** (`2 ≤ m`) for `1 ≤ N` when both coupled recurrences
are assumed only for `2 ≤ n`. -/
theorem precious_growth_of_seq {m : ℕ} (hm : 2 ≤ m) {x t : ℕ → ℝ}
    (hx : ∀ n, 2 ≤ n →
      x (n + 1) = (chebD ℝ m).eval (x n) * t (n + 1) - (chebD ℝ (m - 1)).eval (x n) * x (n - 1))
    (ht : ∀ n, 2 ≤ n →
      t (n + 1) =
        (chebD ℝ (m + 1)).eval (x (n - 1)) * t n - (chebD ℝ m).eval (x (n - 1)) * x (n - 2))
    {N : ℕ} (hN : 1 ≤ N) (h0 : 2 < |x N|)
    (h1 : |(chebD ℝ (m - 1)).eval (x N) * x N| ≤ |x (N + 1)|)
    (h2 : |(chebD ℝ (m - 1)).eval (x (N + 1)) * x (N + 1)| ≤ |x (N + 2)|) :
    (∀ n, N ≤ n → |(chebD ℝ (m - 1)).eval (x n) * x n| ≤ |x (n + 1)|) ∧
      (∀ n, N ≤ n → 2 < |x n|) := by
  have hx' : ∀ n, 1 ≤ n → x (n + 1 + 1) = (chebD ℝ m).eval (x (n + 1)) * t (n + 1 + 1) -
      (chebD ℝ (m - 1)).eval (x (n + 1)) * x (n - 1 + 1) :=
    fun n hn ↦ by simpa [Nat.sub_add_cancel hn] using hx (n + 1) (by omega)
  have ht' : ∀ n, 2 ≤ n → t (n + 1 + 1) = (chebD ℝ (m + 1)).eval (x (n - 1 + 1)) * t (n + 1) -
      (chebD ℝ m).eval (x (n - 1 + 1)) * x (n - 2 + 1) := fun n hn ↦ by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n),
      show n + 1 - 2 = n - 2 + 1 by omega] using ht (n + 1) (by omega)
  have h0' : 2 < |x (N - 1 + 1)| := by rwa [Nat.sub_add_cancel hN]
  have h1' : |(chebD ℝ (m - 1)).eval (x (N - 1 + 1)) * x (N - 1 + 1)| ≤ |x (N - 1 + 1 + 1)| := by
    rwa [Nat.sub_add_cancel hN]
  have h2' :
      |(chebD ℝ (m - 1)).eval (x (N - 1 + 1 + 1)) * x (N - 1 + 1 + 1)| ≤
        |x (N - 1 + 2 + 1)| := by
    rw [show N - 1 + 2 + 1 = N - 1 + 1 + 2 by omega, Nat.sub_add_cancel hN]; exact h2
  obtain ⟨hmono, hgt⟩ := precious_growth_of_seq_from_one hm
    (x := fun n ↦ x (n + 1)) (t := fun n ↦ t (n + 1)) hx' ht' h0' h1' h2'
  exact ⟨fun n hn ↦ by
      simpa [Nat.sub_add_cancel (hN.trans hn)] using hmono (n - 1) (Nat.sub_le_sub_right hn 1),
    fun n hn ↦ by
      simpa [Nat.sub_add_cancel (hN.trans hn)] using hgt (n - 1) (Nat.sub_le_sub_right hn 1)⟩

/-- **Precious-mean super band gap criterion** (`2 ≤ m, l = 1`) for `SL(2, ℝ)` transfer matrices
(valid for all `N : ℕ`): if `2 < |x_N(ω)|`, `|d_{m-1}(x_N) x_N| ≤ |x_{N+1}|`, and
`|d_{m-1}(x_{N+1}) x_{N+1}| ≤ |x_{N+2}|`, then `|d_{m-1}(x_n) x_n| ≤ |x_{n+1}|` for all `n ≥ N`
and `ω ∈ superBandGap (traceSeq m 1 T_A T_B) N`. -/
theorem precious_superBandGap_of_transfer {m : ℕ} (hm : 2 ≤ m)
    (T_A T_B : ℝ → SL(2, ℝ)) (N : ℕ) {ω : ℝ}
    (h0 : 2 < |traceSeq m 1 T_A T_B N ω|)
    (h1 : |(chebD ℝ (m - 1)).eval (traceSeq m 1 T_A T_B N ω) *
        traceSeq m 1 T_A T_B N ω| ≤ |traceSeq m 1 T_A T_B (N + 1) ω|)
    (h2 : |(chebD ℝ (m - 1)).eval (traceSeq m 1 T_A T_B (N + 1) ω) *
        traceSeq m 1 T_A T_B (N + 1) ω| ≤ |traceSeq m 1 T_A T_B (N + 2) ω|) :
    (∀ n, N ≤ n →
        |(chebD ℝ (m - 1)).eval (traceSeq m 1 T_A T_B n ω) *
          traceSeq m 1 T_A T_B n ω| ≤ |traceSeq m 1 T_A T_B (n + 1) ω|) ∧
      ω ∈ superBandGap (traceSeq m 1 T_A T_B) N := by
  have hx : ∀ n, 1 ≤ n →
      traceSeq m 1 T_A T_B (n + 1) ω =
        (chebD ℝ m).eval (traceSeq m 1 T_A T_B n ω) * auxTraceSeq m 1 T_A T_B (n + 1) ω -
          (chebD ℝ (m - 1)).eval (traceSeq m 1 T_A T_B n ω) *
            traceSeq m 1 T_A T_B (n - 1) ω := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := traceSeq_precious_add_two m T_A T_B k ω
    rw [← chebD_def m, ← chebD_sub_one_eq_S (by omega : 1 ≤ m)] at h
    simpa [Nat.add_sub_cancel] using h
  have ht : ∀ n, 2 ≤ n →
      auxTraceSeq m 1 T_A T_B (n + 1) ω =
        (chebD ℝ (m + 1)).eval (traceSeq m 1 T_A T_B (n - 1) ω) *
            auxTraceSeq m 1 T_A T_B n ω -
          (chebD ℝ m).eval (traceSeq m 1 T_A T_B (n - 1) ω) *
            traceSeq m 1 T_A T_B (n - 2) ω := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := auxTraceSeq_precious_add_three m T_A T_B k ω
    rw [← chebD_succ_eq_S m, ← chebD_def m] at h
    simpa [Nat.add_sub_cancel] using h
  obtain ⟨hmono, hgt⟩ := precious_growth_of_seq_from_one hm hx ht h0 h1 h2
  exact ⟨hmono, (mem_superBandGap_iff _ _ _).mpr hgt⟩

/-- Counterexample for precious means (`m = 3, l = 1, N = 0`): explicit non-symmetric
`T_A, T_B : ℝ → SL(2, ℝ)` satisfying every growth hypothesis at `N = 0`, yet
`(x_0 ^ 2 + x_1 ^ 2) / 2 - 2 < t_2` and `x_1 ^ 2 - 2 < |t_2|`. -/
theorem erratum_precious_eq_tn1_nonSymm :
    ∃ T_A T_B : ℝ → SL(2, ℝ),
      (∀ ω : ℝ, ¬ (T_A ω : Matrix (Fin 2) (Fin 2) ℝ).IsSymm ∧
        ¬ (T_B ω : Matrix (Fin 2) (Fin 2) ℝ).IsSymm) ∧
      let x := fun n ↦ traceSeq 3 1 T_A T_B n 0
      let t := fun n ↦ auxTraceSeq 3 1 T_A T_B n 0
      2 < |x 0| ∧
        |(chebD ℝ (3 - 1)).eval (x 0) * x 0| ≤ |x 1| ∧
        |(chebD ℝ (3 - 1)).eval (x 1) * x 1| ≤ |x 2| ∧
        (x 0 ^ 2 + x 1 ^ 2) / 2 - 2 < t 2 ∧ x 1 ^ 2 - 2 < |t 2| := by
  let B := mkSL2 (-2) (1 / 2) 6 (-2) (by norm_num)
  let A := mkSL2 (-10) (1 / 8) 792 (-10) (by norm_num)
  let T_A : ℝ → SL(2, ℝ) := fun _ ↦ A
  let T_B : ℝ → SL(2, ℝ) := fun _ ↦ B
  have hx0 : traceSeq 3 1 T_A T_B 0 0 = -4 := by
    rw [traceSeq_zero]; dsimp [T_B, B]; rw [mkSL2_trace]; norm_num
  have hx1 : traceSeq 3 1 T_A T_B 1 0 = -20 := by
    rw [traceSeq_one]; dsimp [T_A, A]; rw [mkSL2_trace]; norm_num
  have ht2 : auxTraceSeq 3 1 T_A T_B 2 0 = 1747 / 4 := by
    rw [auxTraceSeq_two, Matrix.SpecialLinearGroup.coe_mul]
    dsimp [T_A, T_B, A, B]; rw [mkSL2_mul_trace]; norm_num
  have hx2 : traceSeq 3 1 T_A T_B 2 0 = 696733 / 4 := by
    have h := traceSeq_precious_add_two 3 T_A T_B 0 0
    rw [← chebD_def 3, ← chebD_sub_one_eq_S (by omega : 1 ≤ 3)] at h
    rw [hx1, ht2, hx0, chebD_three, chebD_two] at h
    norm_num at h
    exact h
  refine ⟨T_A, T_B, fun _ ↦ ⟨mkSL2_not_isSymm _ _ _ _ _ (by norm_num),
    mkSL2_not_isSymm _ _ _ _ _ (by norm_num)⟩, ?_⟩
  dsimp only
  rw [show 3 - 1 = 2 by rfl, chebD_two, Polynomial.eval_X, hx0, hx1, hx2, ht2]
  norm_num

end PreciousMean

/-! ### 4. Section 3.5: Generalised Metal Mean Fibonacci (`m = 1, 1 ≤ l`) and Erratum 3 -/

section MetalMean

private lemma abs_chebD_sub_le {l : ℕ} (hl : 2 ≤ l) {x : ℝ} (hx : 2 ≤ |x|) :
    |(chebD ℝ (l + 1)).eval x - (chebD ℝ (l - 1)).eval x| ≤ |(chebD ℝ (l + 1)).eval x| := by
  have nonneg_case : ∀ {y : ℝ}, 2 ≤ y →
      |(chebD ℝ (l + 1)).eval y - (chebD ℝ (l - 1)).eval y| ≤ |(chebD ℝ (l + 1)).eval y| := by
    intro y hy
    have hnn1 : 0 ≤ (chebD ℝ (l - 1)).eval y := chebD_eval_nonneg_of_two_le hy (l - 1)
    have hnn2 : 0 ≤ (chebD ℝ (l + 1)).eval y := chebD_eval_nonneg_of_two_le hy (l + 1)
    have hmono1 : (chebD ℝ (l - 1)).eval y ≤ (chebD ℝ l).eval y := by
      have h := chebD_eval_mono_nat hy (l - 1)
      rwa [show l - 1 + 1 = l by omega] at h
    have hmono2 : (chebD ℝ l).eval y ≤ (chebD ℝ (l + 1)).eval y := chebD_eval_mono_nat hy l
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hnn2]
    linarith
  rcases le_total 0 x with hx0 | hx0
  · exact nonneg_case (by rwa [abs_of_nonneg hx0] at hx)
  · have hy : 2 ≤ -x := by rwa [abs_of_nonpos hx0] at hx
    have hneg1 := chebD_eval_neg (R := ℝ) (by omega : 1 ≤ l - 1) (-x)
    have hneg2 := chebD_eval_neg (R := ℝ) (by omega : 1 ≤ l + 1) (-x)
    rw [neg_neg] at hneg1 hneg2
    have hpow : (-1 : ℝ) ^ (l - 1 - 1) = (-1 : ℝ) ^ (l + 1 - 1) := by
      rw [show l + 1 - 1 = (l - 1 - 1) + 2 by omega, pow_add]
      norm_num
    rw [hneg1, hneg2, ← hpow, ← mul_sub, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, one_mul]
    exact nonneg_case hy

private lemma metal_step_ge_two {l : ℕ} (hl : 2 ≤ l) {x₀ x₁ x₂ x₃ : ℝ}
    (h0 : 2 < |x₀|) (h1 : 5 / 2 ≤ |x₁|)
    (h2 : max |x₁| |(chebD ℝ (l + 1)).eval x₀| ≤ |x₂|)
    (hx3 : x₃ =
      (chebD ℝ l).eval x₁ *
          (x₂ * x₁ - (chebD ℝ (l + 1)).eval x₀ + (chebD ℝ (l - 1)).eval x₀) -
        x₂ * (chebD ℝ (l - 1)).eval x₁) :
    max |x₂| |(chebD ℝ (l + 1)).eval x₁| ≤ |x₃| := by
  have hx1_le_x2 : |x₁| ≤ |x₂| := (le_max_left _ _).trans h2
  have hd0_le_x2 : |(chebD ℝ (l + 1)).eval x₀| ≤ |x₂| := (le_max_right _ _).trans h2
  have hx1_ge2 : 2 ≤ |x₁| := by linarith
  have hsub_le : |(chebD ℝ (l + 1)).eval x₀ - (chebD ℝ (l - 1)).eval x₀| ≤ |x₂| :=
    (abs_chebD_sub_le hl h0.le).trans hd0_le_x2
  have hdouble : 2 * |(chebD ℝ (l - 1)).eval x₁| ≤ |(chebD ℝ l).eval x₁| := by
    have h := two_mul_abs_chebD_eval_le_succ h1 (l - 1)
    rwa [show l - 1 + 1 = l by omega] at h
  have hx3_re : x₃ = (chebD ℝ l).eval x₁ * x₂ * x₁ -
      ((chebD ℝ l).eval x₁ * ((chebD ℝ (l + 1)).eval x₀ - (chebD ℝ (l - 1)).eval x₀) +
        x₂ * (chebD ℝ (l - 1)).eval x₁) := by
    linarith [hx3]
  have h_abs_sub :
      |(chebD ℝ l).eval x₁| * |x₂| * |x₁| -
          (|(chebD ℝ l).eval x₁| * |(chebD ℝ (l + 1)).eval x₀ - (chebD ℝ (l - 1)).eval x₀| +
            |x₂| * |(chebD ℝ (l - 1)).eval x₁|) ≤
        |x₃| := by
    have h1_sub := abs_sub_abs_le_abs_sub ((chebD ℝ l).eval x₁ * x₂ * x₁)
      ((chebD ℝ l).eval x₁ * ((chebD ℝ (l + 1)).eval x₀ - (chebD ℝ (l - 1)).eval x₀) +
        x₂ * (chebD ℝ (l - 1)).eval x₁)
    have h2_add := abs_add_le
      ((chebD ℝ l).eval x₁ * ((chebD ℝ (l + 1)).eval x₀ - (chebD ℝ (l - 1)).eval x₀))
      (x₂ * (chebD ℝ (l - 1)).eval x₁)
    rw [← hx3_re, abs_mul, abs_mul] at h1_sub
    rw [abs_mul, abs_mul] at h2_add
    linarith
  have hterm1 : |(chebD ℝ l).eval x₁| * |(chebD ℝ (l + 1)).eval x₀ - (chebD ℝ (l - 1)).eval x₀| ≤
      |x₂| * |(chebD ℝ l).eval x₁| := by
    rw [mul_comm |x₂| _]
    exact mul_le_mul_of_nonneg_left hsub_le (abs_nonneg _)
  have hterm2 : 2 * (|x₂| * |(chebD ℝ (l - 1)).eval x₁|) ≤ |x₂| * |(chebD ℝ l).eval x₁| := by
    calc
      2 * (|x₂| * |(chebD ℝ (l - 1)).eval x₁|) =
          |x₂| * (2 * |(chebD ℝ (l - 1)).eval x₁|) := by ring
      _ ≤ |x₂| * |(chebD ℝ l).eval x₁| := mul_le_mul_of_nonneg_left hdouble (abs_nonneg _)
  have hlead : 5 * (|x₂| * |(chebD ℝ l).eval x₁|) ≤ 2 * (|(chebD ℝ l).eval x₁| * |x₂| * |x₁|) := by
    have hmul : 5 / 2 * (|x₂| * |(chebD ℝ l).eval x₁|) ≤
        |x₁| * (|x₂| * |(chebD ℝ l).eval x₁|) :=
      mul_le_mul_of_nonneg_right h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith
  have hprod : |x₂| * |(chebD ℝ l).eval x₁| ≤ |x₃| := by linarith
  refine max_le ?_ ?_
  · have hdl : 2 ≤ |(chebD ℝ l).eval x₁| := two_le_abs_chebD_eval hl hx1_ge2
    have h2x2 : |x₂| * 2 ≤ |x₂| * |(chebD ℝ l).eval x₁| :=
      mul_le_mul_of_nonneg_left hdl (abs_nonneg _)
    linarith [abs_nonneg x₂]
  · have hsand : |(chebD ℝ (l + 1)).eval x₁| ≤ |x₁ * (chebD ℝ l).eval x₁| :=
      (chebD_eval_sandwich_ge hx1_ge2 (by omega : 1 ≤ l)).1
    have hmul : |x₁| * |(chebD ℝ l).eval x₁| ≤ |x₂| * |(chebD ℝ l).eval x₁| :=
      mul_le_mul_of_nonneg_right hx1_le_x2 (abs_nonneg _)
    rw [abs_mul] at hsand
    exact hsand.trans (hmul.trans hprod)

/-- **Metal-mean trace growth theorem** (`1 ≤ l`) for all `N : ℕ`: if `x` satisfies the
decoupled metal-mean recurrence for `2 ≤ n`, `2 < |x N|`, `5 / 2 ≤ |x (N + 1)|`, and
`max |x (N + 1)| |d_{l+1}(x N)| ≤ |x (N + 2)|`, then
`max |x (n + 1)| |d_{l+1}(x n)| ≤ |x (n + 2)|` and `2 < |x n|` hold for every `n ≥ N`. -/
theorem metal_growth_of_seq {l : ℕ} (hl : 1 ≤ l) {x : ℕ → ℝ}
    (hrec : ∀ n, 2 ≤ n →
      x (n + 1) =
        (chebD ℝ l).eval (x (n - 1)) *
            (x n * x (n - 1) - (chebD ℝ (l + 1)).eval (x (n - 2)) +
              (chebD ℝ (l - 1)).eval (x (n - 2))) -
          x n * (chebD ℝ (l - 1)).eval (x (n - 1)))
    {N : ℕ} (h0 : 2 < |x N|) (h1 : 5 / 2 ≤ |x (N + 1)|)
    (h2 : max |x (N + 1)| |(chebD ℝ (l + 1)).eval (x N)| ≤ |x (N + 2)|) :
    (∀ n, N ≤ n → max |x (n + 1)| |(chebD ℝ (l + 1)).eval (x n)| ≤ |x (n + 2)|) ∧
      (∀ n, N ≤ n → 2 < |x n|) := by
  rcases eq_or_lt_of_le hl with rfl | hl2
  · have hgold_rec : ∀ n, 2 ≤ n → x (n + 1) = x n * x (n - 1) - x (n - 2) := by
      intro n hn
      have h := hrec n hn
      simp only [Nat.reduceAdd, Nat.sub_self, chebD_one, chebD_zero, chebD_two,
        Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_X, one_mul, mul_zero,
        add_zero, sub_zero] at h
      linarith
    have hxN_le : |x N| ≤ |x (N + 2)| := by
      have h2' := (le_max_right _ _).trans h2
      simpa [Nat.reduceAdd, chebD_two] using h2'
    have hxN1_le : |x (N + 1)| ≤ |x (N + 2)| := (le_max_left _ _).trans h2
    have hxN2_le : |x (N + 2)| ≤ |x (N + 3)| := by
      have h3 := hgold_rec (N + 2) (by omega)
      simp only [show N + 2 + 1 = N + 3 by omega,
        show N + 2 - 1 = N + 1 by omega, show N + 2 - 2 = N by omega] at h3
      have hsub := abs_sub_abs_le_abs_sub (x (N + 2) * x (N + 1)) (x N)
      rw [← h3, abs_mul] at hsub
      have hmul : |x (N + 2)| * (5 / 2) ≤ |x (N + 2)| * |x (N + 1)| :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      linarith [abs_nonneg (x (N + 2))]
    obtain ⟨hmono, hgt⟩ :=
      golden_growth_of_seq hgold_rec (by linarith : 2 < |x (N + 1)|) hxN1_le hxN2_le
    refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · rcases eq_or_lt_of_le hn with rfl | hlt
      · exact h2
      · have hn1 : N + 1 ≤ n := hlt
        simp only [Nat.reduceAdd, chebD_two, Polynomial.eval_X]
        exact max_le (hmono (n + 1) (by omega)) ((hmono n hn1).trans (hmono (n + 1) (by omega)))
    · rcases eq_or_lt_of_le hn with rfl | hlt
      · exact h0
      · exact hgt n hlt
  · have hind : ∀ k : ℕ,
        2 < |x (N + k)| ∧ 5 / 2 ≤ |x (N + k + 1)| ∧
          max |x (N + k + 1)| |(chebD ℝ (l + 1)).eval (x (N + k))| ≤ |x (N + k + 2)| := by
      intro k
      induction k with
      | zero => exact ⟨h0, h1, h2⟩
      | succ k ih =>
        have hx1_le : |x (N + k + 1)| ≤ |x (N + k + 2)| := (le_max_left _ _).trans ih.2.2
        have hstep := hrec (N + k + 2) (by omega)
        simp only [show N + k + 2 + 1 = N + (k + 1) + 2 by omega,
          show N + k + 2 - 1 = N + k + 1 by omega,
          show N + k + 2 - 2 = N + k by omega] at hstep
        refine ⟨?_, ih.2.1.trans hx1_le,
          metal_step_ge_two hl2 ih.1 ih.2.1 ih.2.2 hstep⟩
        rw [show N + (k + 1) = N + k + 1 by omega]
        linarith [ih.2.1]
    exact ⟨fun n hn ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact (hind k).2.2,
      fun n hn ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact (hind k).1⟩

/-- **Metal-mean super band gap criterion** (`m = 1, 1 ≤ l`) for `SL(2, ℝ)` transfer matrices: if
`2 < |x_N(ω)|`, `5 / 2 ≤ |x_{N+1}(ω)|`, and `max |x_{N+1}(ω)| |d_{l+1}(x_N(ω))| ≤ |x_{N+2}(ω)|`,
then `max |x_{n+1}(ω)| |d_{l+1}(x_n(ω))| ≤ |x_{n+2}(ω)|` for all `n ≥ N` and
`ω ∈ superBandGap (traceSeq 1 l T_A T_B) N`. -/
theorem metal_superBandGap_of_transfer {l : ℕ} (hl : 1 ≤ l)
    (T_A T_B : ℝ → SL(2, ℝ)) (N : ℕ) {ω : ℝ}
    (h0 : 2 < |traceSeq 1 l T_A T_B N ω|)
    (h1 : 5 / 2 ≤ |traceSeq 1 l T_A T_B (N + 1) ω|)
    (h2 : max |traceSeq 1 l T_A T_B (N + 1) ω|
        |(chebD ℝ (l + 1)).eval (traceSeq 1 l T_A T_B N ω)| ≤
      |traceSeq 1 l T_A T_B (N + 2) ω|) :
    (∀ n, N ≤ n →
        max |traceSeq 1 l T_A T_B (n + 1) ω|
          |(chebD ℝ (l + 1)).eval (traceSeq 1 l T_A T_B n ω)| ≤
        |traceSeq 1 l T_A T_B (n + 2) ω|) ∧
      ω ∈ superBandGap (traceSeq 1 l T_A T_B) N := by
  have hrec : ∀ n, 2 ≤ n →
      traceSeq 1 l T_A T_B (n + 1) ω =
        (chebD ℝ l).eval (traceSeq 1 l T_A T_B (n - 1) ω) *
            (traceSeq 1 l T_A T_B n ω * traceSeq 1 l T_A T_B (n - 1) ω -
              (chebD ℝ (l + 1)).eval (traceSeq 1 l T_A T_B (n - 2) ω) +
              (chebD ℝ (l - 1)).eval (traceSeq 1 l T_A T_B (n - 2) ω)) -
          traceSeq 1 l T_A T_B n ω *
            (chebD ℝ (l - 1)).eval (traceSeq 1 l T_A T_B (n - 1) ω) := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := traceSeq_metal_add_three l T_A T_B k ω
    rw [← chebD_def l, ← chebD_succ_eq_S l, ← chebD_sub_one_eq_S hl] at h
    simpa [Nat.add_sub_cancel] using h
  obtain ⟨hmono, hgt⟩ := metal_growth_of_seq hl hrec h0 h1 h2
  exact ⟨hmono, (mem_superBandGap_iff _ _ _).mpr hgt⟩

/-- Counterexample for `l = 2` on `SL(2, ℝ)` transfer matrices with `x_0 = 21 / 10`,
`x_1 = 5 / 2`, and `x_2 = d_3(21 / 10)`: every hypothesis of the metal-mean theorem at `N = 0`
holds and `0 ∈ superBandGap (traceSeq 1 2 T_A T_B) 0` with `|d_3(x_1)| ≤ |x_3|`, while
`(|x_1| - 2) * |x_2 * d_2(x_1)| < |d_3(x_1)|`. -/
theorem erratum_metal_proof_step :
    ∃ T_A T_B : ℝ → SL(2, ℝ),
      let x := fun n ↦ traceSeq 1 2 T_A T_B n 0
      x 0 = 21 / 10 ∧ x 1 = 5 / 2 ∧ x 2 = (chebD ℝ 3).eval (21 / 10) ∧
      2 < |x 0| ∧ 5 / 2 ≤ |x 1| ∧
      max |x 1| |(chebD ℝ 3).eval (x 0)| ≤ |x 2| ∧
      (|x 1| - 2) * |x 2 * (chebD ℝ 2).eval (x 1)| < |(chebD ℝ 3).eval (x 1)| ∧
      |(chebD ℝ 3).eval (x 1)| ≤ |x 3| ∧
      (0 : ℝ) ∈ superBandGap (traceSeq 1 2 T_A T_B) 0 := by
  let B := mkSL2 (21 / 10) (-1) 1 0 (by norm_num)
  let A := mkSL2 2 (-97 / 70) 0 (1 / 2) (by norm_num)
  let T_A : ℝ → SL(2, ℝ) := fun _ ↦ A
  let T_B : ℝ → SL(2, ℝ) := fun _ ↦ B
  have hx0 : traceSeq 1 2 T_A T_B 0 0 = 21 / 10 := by
    rw [traceSeq_zero]; dsimp [T_B, B]; rw [mkSL2_trace]; norm_num
  have hx1 : traceSeq 1 2 T_A T_B 1 0 = 5 / 2 := by
    rw [traceSeq_one]; dsimp [T_A, A]; rw [mkSL2_trace]; norm_num
  have ht2 : auxTraceSeq 1 2 T_A T_B 2 0 = 197 / 70 := by
    rw [auxTraceSeq_two, Matrix.SpecialLinearGroup.coe_mul]
    dsimp [T_A, T_B, A, B]; rw [mkSL2_mul_trace]; norm_num
  have hx2 : traceSeq 1 2 T_A T_B 2 0 = 341 / 100 := by
    have h := traceSeq_add_two 1 2 T_A T_B 0 0
    rw [← chebD_def 1, ← chebD_sub_one_eq_S (by omega : 1 ≤ 2), ← chebD_def 2,
      ← chebD_succ_eq_S 2, ← chebD_sub_one_eq_S (by omega : 1 ≤ 1)] at h
    rw [show (1 : ℕ) - 1 = 0 by rfl, chebD_one, chebD_zero, chebD_two, chebD_three] at h
    rw [hx1, hx0, ht2] at h
    norm_num at h
    exact h
  have hx3 : traceSeq 1 2 T_A T_B 3 0 = 4751 / 400 := by
    have h := traceSeq_metal_add_three 2 T_A T_B 0 0
    rw [← chebD_def 2, ← chebD_succ_eq_S 2, ← chebD_sub_one_eq_S (by omega : 1 ≤ 2),
      chebD_two, chebD_three, chebD_one] at h
    rw [hx0, hx1, hx2] at h
    norm_num at h
    exact h
  have hd3_val : (chebD ℝ 3).eval (21 / 10) = 341 / 100 := by
    rw [chebD_three]; norm_num
  have h0' : 2 < |traceSeq 1 2 T_A T_B 0 0| := by rw [hx0]; norm_num
  have h1' : 5 / 2 ≤ |traceSeq 1 2 T_A T_B 1 0| := by rw [hx1]; norm_num
  have h2' : max |traceSeq 1 2 T_A T_B 1 0|
      |(chebD ℝ 3).eval (traceSeq 1 2 T_A T_B 0 0)| ≤ |traceSeq 1 2 T_A T_B 2 0| := by
    rw [hx0, hx1, hx2, hd3_val]; norm_num
  have hsbg := (metal_superBandGap_of_transfer (by omega : 1 ≤ 2) T_A T_B 0 h0' h1' h2').2
  refine ⟨T_A, T_B, ?_⟩
  dsimp only
  refine ⟨hx0, hx1, by rw [hx2, hd3_val], h0', h1', h2', ?_, ?_, hsbg⟩
  · rw [hx1, hx2, chebD_two, chebD_three]; norm_num
  · rw [hx1, hx3, chebD_three]; norm_num

end MetalMean

/-! ### 5. Concrete `SL(2, ℝ)` Joint Intended-Domain Witness -/

section ConcreteWitnesses

/-- **Concrete `SL(2, ℝ)` joint intended-domain witness**: a non-commuting frequency-dependent
generator pair `(T_A, T_B)` instantiating `golden_superBandGap_of_transfer` (`N = 0`),
`silver_superBandGap_of_transfer` (`N = 0`), `precious_superBandGap_of_transfer` (`m = 3, N = 1`),
and `metal_superBandGap_of_transfer` (`l = 2, N = 0`) at `ω = 1`. -/
theorem sl2_growth_conditions_witness :
    ∃ T_A T_B : ℝ → SL(2, ℝ),
      T_A 1 * T_B 1 ≠ T_B 1 * T_A 1 ∧
      ((∀ n, 0 < n → |traceSeq 1 1 T_A T_B n 1| ≤ |traceSeq 1 1 T_A T_B (n + 1) 1|) ∧
        (1 : ℝ) ∈ superBandGap (traceSeq 1 1 T_A T_B) 0) ∧
      ((∀ n, 0 ≤ n → |traceSeq 2 1 T_A T_B n 1| ≤ |traceSeq 2 1 T_A T_B (n + 1) 1|) ∧
        (1 : ℝ) ∈ superBandGap (traceSeq 2 1 T_A T_B) 0) ∧
      ((∀ n, 1 ≤ n →
          |(chebD ℝ 2).eval (traceSeq 3 1 T_A T_B n 1) * traceSeq 3 1 T_A T_B n 1| ≤
            |traceSeq 3 1 T_A T_B (n + 1) 1|) ∧
        (1 : ℝ) ∈ superBandGap (traceSeq 3 1 T_A T_B) 1) ∧
      ((∀ n, 0 ≤ n →
          max |traceSeq 1 2 T_A T_B (n + 1) 1|
            |(chebD ℝ 3).eval (traceSeq 1 2 T_A T_B n 1)| ≤
          |traceSeq 1 2 T_A T_B (n + 2) 1|) ∧
        (1 : ℝ) ∈ superBandGap (traceSeq 1 2 T_A T_B) 0) := by
  let T_A : ℝ → SL(2, ℝ) := fun ω ↦ mkSL2 (2 + ω) (1 + ω) 1 1 (by ring)
  let T_B : ℝ → SL(2, ℝ) := fun ω ↦ mkSL2 (1 + ω) ω 1 1 (by ring)
  have hnc : T_A 1 * T_B 1 ≠ T_B 1 * T_A 1 := by
    intro h
    have h00 := congrArg (fun g : SL(2, ℝ) ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
    norm_num [T_A, T_B, mkSL2] at h00
  have hx0 : ∀ m l, traceSeq m l T_A T_B 0 1 = 3 := fun m l ↦ by
    rw [traceSeq_zero]; dsimp [T_B]; rw [mkSL2_trace]; norm_num
  have hx1 : ∀ m l, traceSeq m l T_A T_B 1 1 = 4 := fun m l ↦ by
    rw [traceSeq_one]; dsimp [T_A]; rw [mkSL2_trace]; norm_num
  have ht2 : ∀ m l, auxTraceSeq m l T_A T_B 2 1 = 10 := fun m l ↦ by
    rw [auxTraceSeq_two, Matrix.SpecialLinearGroup.coe_mul]
    dsimp [T_A, T_B]; rw [mkSL2_mul_trace]; norm_num
  have hgold : (∀ n, 0 < n → |traceSeq 1 1 T_A T_B n 1| ≤ |traceSeq 1 1 T_A T_B (n + 1) 1|) ∧
      (1 : ℝ) ∈ superBandGap (traceSeq 1 1 T_A T_B) 0 := by
    have hx2 : traceSeq 1 1 T_A T_B 2 1 = 10 := by
      rw [← auxTraceSeq_golden_eq_trace T_A T_B 0 1, ht2]
    refine golden_superBandGap_of_transfer T_A T_B 0 ?_ ?_ ?_
    · rw [hx0]; norm_num
    · rw [hx0, hx1]; norm_num
    · rw [hx1, hx2]; norm_num
  have hsilv : (∀ n, 0 ≤ n → |traceSeq 2 1 T_A T_B n 1| ≤ |traceSeq 2 1 T_A T_B (n + 1) 1|) ∧
      (1 : ℝ) ∈ superBandGap (traceSeq 2 1 T_A T_B) 0 := by
    have hx2 : traceSeq 2 1 T_A T_B 2 1 = 37 := by
      rw [traceSeq_silver_add_two T_A T_B 0 1, hx1, ht2, hx0]; norm_num
    refine silver_superBandGap_of_transfer T_A T_B 0 ?_ ?_ ?_
    · rw [hx0]; norm_num
    · rw [hx0, hx1]; norm_num
    · rw [hx1, hx2]; norm_num
  have hprec : (∀ n, 1 ≤ n →
        |(chebD ℝ 2).eval (traceSeq 3 1 T_A T_B n 1) * traceSeq 3 1 T_A T_B n 1| ≤
          |traceSeq 3 1 T_A T_B (n + 1) 1|) ∧
      (1 : ℝ) ∈ superBandGap (traceSeq 3 1 T_A T_B) 1 := by
    have hx2 : traceSeq 3 1 T_A T_B 2 1 = 138 := by
      have h := traceSeq_precious_add_two 3 T_A T_B 0 1
      rw [← chebD_def 3, ← chebD_sub_one_eq_S (by omega : 1 ≤ 3), chebD_three, chebD_two] at h
      rw [hx1, ht2, hx0] at h
      norm_num at h
      exact h
    have ht3 : auxTraceSeq 3 1 T_A T_B 3 1 = 515 := by
      have h := auxTraceSeq_precious_add_three 3 T_A T_B 0 1
      rw [← chebD_succ_eq_S 3, ← chebD_def 3, chebD_four, chebD_three] at h
      rw [hx1, ht2, hx0] at h
      norm_num at h
      exact h
    have hx3 : traceSeq 3 1 T_A T_B 3 1 = 9806593 := by
      have h := traceSeq_precious_add_two 3 T_A T_B 1 1
      rw [← chebD_def 3, ← chebD_sub_one_eq_S (by omega : 1 ≤ 3), chebD_three, chebD_two] at h
      rw [hx2, ht3, hx1] at h
      norm_num at h
      exact h
    refine precious_superBandGap_of_transfer (by omega : 2 ≤ 3) T_A T_B 1 ?_ ?_ ?_
    · rw [hx1]; norm_num
    · rw [chebD_two, Polynomial.eval_X, hx1, hx2]; norm_num
    · rw [chebD_two, Polynomial.eval_X, hx2, hx3]; norm_num
  have hmet : (∀ n, 0 ≤ n →
        max |traceSeq 1 2 T_A T_B (n + 1) 1|
          |(chebD ℝ 3).eval (traceSeq 1 2 T_A T_B n 1)| ≤
        |traceSeq 1 2 T_A T_B (n + 2) 1|) ∧
      (1 : ℝ) ∈ superBandGap (traceSeq 1 2 T_A T_B) 0 := by
    have hx2 : traceSeq 1 2 T_A T_B 2 1 = 26 := by
      have h := traceSeq_add_two 1 2 T_A T_B 0 1
      rw [← chebD_def 1, ← chebD_sub_one_eq_S (by omega : 1 ≤ 2), ← chebD_def 2,
        ← chebD_succ_eq_S 2, ← chebD_sub_one_eq_S (by omega : 1 ≤ 1),
        show (1 : ℕ) - 1 = 0 by rfl, chebD_one, chebD_zero, chebD_two, chebD_three] at h
      rw [hx1, hx0, ht2] at h
      norm_num at h
      exact h
    refine metal_superBandGap_of_transfer (by omega : 1 ≤ 2) T_A T_B 0 ?_ ?_ ?_
    · rw [hx0]; norm_num
    · rw [hx1]; norm_num
    · rw [hx0, hx1, hx2, chebD_three]; norm_num
  exact ⟨T_A, T_B, hnc, hgold, hsilv, hprec, hmet⟩

end ConcreteWitnesses

end Papers.arxiv_2302_10063
