module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaa Ibrahim, Bruno Salvy, "Positivity
   certificates for linear recurrences", arXiv:2306.05930, https://arxiv.org/abs/2306.05930.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05930.Algorithm
public import Papers.arxiv_2306_05930.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Worked Examples and Main-Theorem Non-Vacuity Witness

Formalizes all examples from Ibrahim and Salvy (2023):
1. **Section 1, Examples 1–2 (`main.tex:80-93`)**:
   - `skolem_scaling_integer_of_cfinite`, `skolem_reduction_to_positivity`, and the `n = 0`
     counterexample `skolem_scaling_n0_counterexample` explaining why `v_n = m^{n+1} u_n` (rather
     than literal `m^n u_n`) is always integer-valued when `u_0 ∉ ℤ`.
   - `comparison_reduction_to_positivity`, `increasing_reduction_to_positivity`,
     `convex_reduction_to_positivity`, `logConvex_reduction_to_positivity`.
2. **Section 4 Example (`main.tex:63-66, 514-544`) — Straub's sequence `(s_n)`**:
   - Exact matrix recurrence `straubMat`, limit `straubLim`, both corrected (`straubT`) and
     literal (`straubTLit`) rational certificates (`r = ∞, N = 1, m = 1`), full verification
     (`straubCert_isValid`, `straubCertLit_isValid`), positivity (`straubSeq_pos`), and
     `s_{n+1} > 14 s_n` for `n ≥ 1` (`straubSeq_ratio_gt_fourteen`).
   - **Joint non-vacuity witness** (`main_theorem_nonvacuity_witness`) showing `straubMat`
     satisfies every hypothesis of `main_theorem_generic_decidability`.
3. **Section 3.2, Example 1 (`main.tex:316-363`) — Pillwein's order-4 sequence**:
   - Exact order-4 recurrence `pillweinMat`, certificate `pillweinCert` (`r = ∞, N = 3, m = 1`),
     IVT existence of dominant eigenvalue `λ ∈ (128, 130)`, full verification
     (`pillweinCert_isValid`), nonnegativity (`pillweinSeq_nonneg`), `u_1 = 0`
     (`pillweinSeq_one_eq_zero`), strict positivity for `n ≥ 2` (`pillweinSeq_pos_of_ge_two`),
     and the four simultaneous inequalities for `n ≥ 3` (`pillweinSeq_four_inequalities`).
4. **Section 3.2, Example 2 (`main.tex:364-408`) — Finite-radius order-3 sequence (`r = 5/3`)**:
   - Exact order-3 recurrence `ex2Mat`, limit `ex2Lim` with dominant eigenvalue `λ = 1`
     (`ex2_poincare_and_dominant`), full sanity check (`ex2_sanity_check`), full induction step
     for all `n ≥ 3040` (`ex2_induction_step`), the six explicit linear inequalities
     (`ex2_six_linear_inequalities`), and tail positivity (`ex2_tail_positivity`).

## Main definitions

- `Papers.arxiv_2306_05930.straubMat`, `straubLim`, `straubT`, `straubCert`
- `Papers.arxiv_2306_05930.pillweinMat`, `pillweinLim`, `pillweinT`, `pillweinCert`
- `Papers.arxiv_2306_05930.ex2Mat`, `ex2Lim`, `ex2T`, `ex2Cert`

## Main results

- `Papers.arxiv_2306_05930.skolem_scaling_integer_of_cfinite`
- `Papers.arxiv_2306_05930.skolem_scaling_n0_counterexample`
- `Papers.arxiv_2306_05930.skolem_reduction_to_positivity`
- `Papers.arxiv_2306_05930.straubCert_isValid`
- `Papers.arxiv_2306_05930.straubSeq_pos`
- `Papers.arxiv_2306_05930.main_theorem_nonvacuity_witness`
- `Papers.arxiv_2306_05930.pillweinCert_isValid`
- `Papers.arxiv_2306_05930.pillweinSeq_nonneg`
- `Papers.arxiv_2306_05930.ex2_poincare_and_dominant`
- `Papers.arxiv_2306_05930.ex2_sanity_check`
- `Papers.arxiv_2306_05930.ex2_induction_step`
- `Papers.arxiv_2306_05930.ex2_six_linear_inequalities`
- `Papers.arxiv_2306_05930.ex2_tail_positivity`
-/

public section

namespace Papers.arxiv_2306_05930

open scoped BigOperators
open Filter Matrix Polynomial Topology

/-! ### 1. Section 1 Examples: Reductions to Positivity (`main.tex:80-93`) -/

/-- **Section 1, Example 1 (`main.tex:80-86`), integer scaling**:
If `(u_n)` is a rational C-finite sequence of order `d` and `m : ℕ` clears the denominators of
`u_0, ..., u_{d-1}` and `p_0, ..., p_{d-1}`, then `v_n = m^{n+1} u_n` is an integer-valued
C-finite sequence with integer recurrence coefficients `m^{d - 1 - i} (m p_i)`. -/
theorem skolem_scaling_integer_of_cfinite {d : ℕ} {u : ℕ → ℚ} {p : Fin d → ℚ} (m : ℕ)
    (hrec : ∀ n : ℕ, u (n + d) = ∑ i : Fin d, p i * u (n + i.1))
    (hinit : ∀ i : Fin d, ∃ z : ℤ, (m : ℚ) * u i.1 = z)
    (hcoeff : ∀ i : Fin d, ∃ c : ℤ, (m : ℚ) * p i = c) :
    (∀ n : ℕ, ∃ z : ℤ, (m : ℚ) ^ (n + 1) * u n = z) ∧
    (∀ n : ℕ, (m : ℚ) ^ (n + d + 1) * u (n + d) =
      ∑ i : Fin d, ((m : ℚ) ^ (d - 1 - i.1) * ((m : ℚ) * p i)) *
        ((m : ℚ) ^ (n + i.1 + 1) * u (n + i.1))) := by
  have hrec_v : ∀ n : ℕ, (m : ℚ) ^ (n + d + 1) * u (n + d) =
      ∑ i : Fin d, ((m : ℚ) ^ (d - 1 - i.1) * ((m : ℚ) * p i)) *
        ((m : ℚ) ^ (n + i.1 + 1) * u (n + i.1)) := by
    intro n
    rw [hrec n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : (d - 1 - i.1) + 1 + (n + i.1 + 1) = n + d + 1 := by omega
    calc (m : ℚ) ^ (n + d + 1) * (p i * u (n + i.1))
        = (m : ℚ) ^ ((d - 1 - i.1) + 1 + (n + i.1 + 1)) * (p i * u (n + i.1)) := by rw [hexp]
      _ = ((m : ℚ) ^ (d - 1 - i.1) * ((m : ℚ) * p i)) *
            ((m : ℚ) ^ (n + i.1 + 1) * u (n + i.1)) := by
          rw [pow_add, pow_add, pow_one]; ring
  refine ⟨?_, hrec_v⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < d
    · obtain ⟨z, hz⟩ := hinit ⟨n, hlt⟩
      refine ⟨(m : ℤ) ^ n * z, ?_⟩
      push_cast
      rw [← hz, pow_succ]
      ring
    · have hd_le : d ≤ n := not_lt.mp hlt
      let k := n - d
      have hk : n = k + d := by omega
      rw [hk, hrec_v k]
      have hterm : ∀ i : Fin d, ∃ t : ℤ,
          ((m : ℚ) ^ (d - 1 - i.1) * ((m : ℚ) * p i)) *
            ((m : ℚ) ^ (k + i.1 + 1) * u (k + i.1)) = t := by
        intro i
        obtain ⟨c, hc⟩ := hcoeff i
        obtain ⟨z, hz⟩ := ih (k + i.1) (by omega)
        refine ⟨(m : ℤ) ^ (d - 1 - i.1) * c * z, ?_⟩
        push_cast
        rw [← hc, ← hz]
      choose t ht using hterm
      refine ⟨∑ i : Fin d, t i, ?_⟩
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ ht i

/-- Counterexample at `n = 0` to literal `v_n = m^n u_n ∈ ℤ` in `main.tex:84`: for the constant
C-finite sequence `u_n = 1/2` (`d = 1`, `p_0 = 1`, `m = 2`), `m^0 u_0 = 1/2 ∉ ℤ`. Using
`v_n = m^{n+1} u_n` (`skolem_scaling_integer_of_cfinite`) clears `u_0` as well. -/
theorem skolem_scaling_n0_counterexample :
    ∃ (u : ℕ → ℚ) (p : Fin 1 → ℚ) (m : ℕ),
      0 < m ∧
      (∀ n, u (n + 1) = ∑ i : Fin 1, p i * u (n + i.1)) ∧
      (∀ i : Fin 1, ∃ z : ℤ, (m : ℚ) * u i.1 = z) ∧
      (∀ i : Fin 1, ∃ c : ℤ, (m : ℚ) * p i = c) ∧
      ¬ ∃ z : ℤ, (m : ℚ) ^ 0 * u 0 = z := by
  refine ⟨fun _ ↦ 1 / 2, fun _ ↦ 1, 2, by norm_num, fun n ↦ by simp,
    fun _ ↦ ⟨1, by norm_num⟩, fun _ ↦ ⟨2, by norm_num⟩, ?_⟩
  rintro ⟨z, hz⟩
  norm_num at hz
  have h2 : (1 : ℚ) = 2 * (z : ℚ) := by linarith
  have h2z : (1 : ℤ) = 2 * z := by exact_mod_cast h2
  omega

/-- **Section 1, Example 1 (`main.tex:84-85`), Skolem reduction**:
Given an integer scaling `(v n : ℚ) = c n * u n` with `c n ≠ 0`, `w_n = v_n^2 - 1 ≥ 0` for all
`n` if and only if `u_n ≠ 0` for all `n`. -/
theorem skolem_reduction_to_positivity {u c : ℕ → ℚ} {v : ℕ → ℤ}
    (hc : ∀ n, c n ≠ 0) (hv : ∀ n, (v n : ℚ) = c n * u n) :
    (∀ n : ℕ, 0 ≤ (v n : ℚ) ^ 2 - 1) ↔ (∀ n : ℕ, u n ≠ 0) := by
  constructor
  · intro hpos n hu0
    have hvn : v n = 0 := by
      have hq : (v n : ℚ) = 0 := by rw [hv n, hu0, mul_zero]
      exact_mod_cast hq
    have h := hpos n
    rw [hvn] at h
    norm_num at h
  · intro hne n
    have hvn_ne : v n ≠ 0 := by
      intro h0
      have hq : c n * u n = 0 := by rw [← hv n, h0]; norm_num
      exact hne n ((mul_eq_zero.mp hq).resolve_left (hc n))
    have habs : (1 : ℤ) ≤ |v n| := Int.one_le_abs hvn_ne
    have hsq : (1 : ℤ) ≤ (v n) ^ 2 := by
      have h1 : (1 : ℤ) ≤ |v n| * |v n| := by nlinarith
      rwa [← sq, sq_abs] at h1
    have hsqQ : (1 : ℚ) ≤ (v n : ℚ) ^ 2 := by exact_mod_cast hsq
    linarith

/-- **Section 1, Example 2 (`main.tex:88`)**: comparison reduces to positivity of `u_n - v_n`. -/
theorem comparison_reduction_to_positivity (u v : ℕ → ℝ) :
    (∀ n, v n ≤ u n) ↔ (∀ n, 0 ≤ u n - v n) :=
  forall_congr' fun _ ↦ sub_nonneg.symm

/-- **Section 1, Example 2 (`main.tex:89-90`)**: monotonicity reduces to positivity of
`u_{n+1} - u_n`. -/
theorem increasing_reduction_to_positivity (u : ℕ → ℝ) :
    (∀ n, u n ≤ u (n + 1)) ↔ (∀ n, 0 ≤ u (n + 1) - u n) :=
  forall_congr' fun _ ↦ sub_nonneg.symm

/-- **Section 1, Example 2 (`main.tex:91`)**: convexity reduces to positivity of
`u_{n+2} + u_n - 2 u_{n+1}`. -/
theorem convex_reduction_to_positivity (u : ℕ → ℝ) :
    (∀ n ≥ 1, 2 * u n ≤ u (n + 1) + u (n - 1)) ↔
      (∀ n, 0 ≤ u (n + 2) + u n - 2 * u (n + 1)) := by
  constructor
  · intro h n
    have h1 := h (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h1
    linarith
  · intro h n hn
    have h1 := h (n - 1)
    have ha : n - 1 + 2 = n + 1 := by omega
    have hb : n - 1 + 1 = n := by omega
    rw [ha, hb] at h1
    linarith

/-- **Section 1, Example 2 (`main.tex:91-92`)**: log-convexity reduces to positivity of
`u_{n+2} u_n - u_{n+1}^2`. -/
theorem logConvex_reduction_to_positivity (u : ℕ → ℝ) :
    (∀ n ≥ 1, (u n) ^ 2 ≤ u (n + 1) * u (n - 1)) ↔
      (∀ n, 0 ≤ u (n + 2) * u n - (u (n + 1)) ^ 2) := by
  constructor
  · intro h n
    have h1 := h (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h1
    linarith
  · intro h n hn
    have h1 := h (n - 1)
    have ha : n - 1 + 2 = n + 1 := by omega
    have hb : n - 1 + 1 = n := by omega
    rw [ha, hb] at h1
    linarith

/-! ### 2. Section 4 Example: Straub's Sequence (`main.tex:63-66, 514-544`) -/

/-- Companion matrix `A(n)` of Straub's sequence `s_n` (`main.tex:516-519`). -/
noncomputable def straubMat (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1;
    -(81 * (3 * (n : ℝ) + 2) * (3 * (n : ℝ) + 4)) / (2 * ((n : ℝ) + 2) ^ 2),
    (81 * (n : ℝ) ^ 2 + 243 * (n : ℝ) + 186) / (2 * ((n : ℝ) + 2) ^ 2)]

/-- Limit companion matrix `A = lim_{n → ∞} A(n)` for Straub's sequence (`main.tex:523`). -/
noncomputable def straubLim : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -(729 / 2), 81 / 2]

/-- Initial vector `S_0 = (1, 12)^T` for Straub's sequence (`main.tex:519-522`). -/
def straubU₀ : Fin 2 → ℝ := ![1, 12]

/-- Straub's sequence `s_n` defined by the order-2 recurrence `main.tex:66, 515-522`. -/
noncomputable def straubSeq (n : ℕ) : ℝ := matRecSeq straubMat straubU₀ n 0

/-- Corrected rational change-of-basis matrix `T = (1/13) [[-14, 1], [13, 0]] ∈ GL_2(ℚ)`
matching `v = T e = (1, 1)^T` and the conjugated matrix row `(13, 14)` in `main.tex:530, 537`. -/
def straubT : GL (Fin 2) ℚ :=
  ⟨!![-(14 / 13), 1 / 13; 1, 0], !![0, 1; 13, 14],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Literal printed matrix `T_lit = (1/13) [[-14, 1], [1, 0]] ∈ GL_2(ℚ)` from `main.tex:526-529`,
which also yields a valid positivity certificate (`v = (1, 1/13)^T > 0`). -/
def straubTLit : GL (Fin 2) ℚ :=
  ⟨!![-(14 / 13), 1 / 13; 1 / 13, 0], !![0, 13; 13, 182],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Positivity certificate `(straubT, ∞, 1, 1)` for Straub's sequence (`main.tex:525-540`). -/
def straubCert : PositivityCertificate 2 :=
  ⟨straubT, ⊤, WithTop.coe_lt_top 1, 1, 1, Nat.zero_lt_one⟩

/-- Positivity certificate `(straubTLit, ∞, 1, 1)` using the literal matrix of `main.tex:526`. -/
def straubCertLit : PositivityCertificate 2 :=
  ⟨straubTLit, ⊤, WithTop.coe_lt_top 1, 1, 1, Nat.zero_lt_one⟩

private theorem straubT_inv_val : (straubT⁻¹ : GL (Fin 2) ℚ).val = !![0, 1; 13, 14] := rfl

private theorem straubTLit_inv_val :
    (straubTLit⁻¹ : GL (Fin 2) ℚ).val = !![0, 13; 13, 182] := rfl

private theorem straub_conj_pos (n : ℕ) :
    MatPos (castMat straubT.val * straubMat n * castMat (straubT⁻¹ : GL (Fin 2) ℚ).val) := by
  have hd : (0 : ℝ) < 2 * ((n : ℝ) + 2) ^ 2 := by positivity
  have hden26 : (0 : ℝ) < 26 * ((n : ℝ) + 2) ^ 2 := by positivity
  rw [straubT_inv_val, matPos_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · change 0 < (castMat straubT.val * straubMat n * castMat !![(0 : ℚ), 1; 13, 14]) 0 0
    have h : (castMat straubT.val * straubMat n * castMat !![(0 : ℚ), 1; 13, 14]) 0 0 =
        (53 * (n : ℝ) ^ 2 + 131 * (n : ℝ) + 74) / (2 * ((n : ℝ) + 2) ^ 2) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, castMat_apply, straubT, straubMat]
      norm_num
      field_simp [ne_of_gt hd]
      ring
    rw [h]; positivity
  · change 0 < (castMat straubT.val * straubMat n * castMat !![(0 : ℚ), 1; 13, 14]) 0 1
    have h : (castMat straubT.val * straubMat n * castMat !![(0 : ℚ), 1; 13, 14]) 0 1 =
        (13 * (n : ℝ) ^ 2 + 376 * (n : ℝ) + 388) / (26 * ((n : ℝ) + 2) ^ 2) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, castMat_apply, straubT, straubMat]
      norm_num
      field_simp [ne_of_gt hd, ne_of_gt hden26]
      ring
    rw [h]; positivity
  · change 0 < (castMat straubT.val * straubMat n * castMat !![(0 : ℚ), 1; 13, 14]) 1 0
    have h : (castMat straubT.val * straubMat n * castMat !![(0 : ℚ), 1; 13, 14]) 1 0 = 13 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, castMat_apply, straubT, straubMat]
      norm_num
    rw [h]; norm_num
  · change 0 < (castMat straubT.val * straubMat n * castMat !![(0 : ℚ), 1; 13, 14]) 1 1
    have h : (castMat straubT.val * straubMat n * castMat !![(0 : ℚ), 1; 13, 14]) 1 1 = 14 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, castMat_apply, straubT, straubMat]
      norm_num
    rw [h]; norm_num

private theorem straub_conj_lit_pos (n : ℕ) :
    MatPos (castMat straubTLit.val * straubMat n * castMat (straubTLit⁻¹ : GL (Fin 2) ℚ).val) := by
  have hd : (0 : ℝ) < 2 * ((n : ℝ) + 2) ^ 2 := by positivity
  rw [straubTLit_inv_val, matPos_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · change 0 < (castMat straubTLit.val * straubMat n * castMat !![(0 : ℚ), 13; 13, 182]) 0 0
    have h : (castMat straubTLit.val * straubMat n * castMat !![(0 : ℚ), 13; 13, 182]) 0 0 =
        (53 * (n : ℝ) ^ 2 + 131 * (n : ℝ) + 74) / (2 * ((n : ℝ) + 2) ^ 2) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, castMat_apply, straubTLit, straubMat]
      norm_num
      field_simp [ne_of_gt hd]
      ring
    rw [h]; positivity
  · change 0 < (castMat straubTLit.val * straubMat n * castMat !![(0 : ℚ), 13; 13, 182]) 0 1
    have h : (castMat straubTLit.val * straubMat n * castMat !![(0 : ℚ), 13; 13, 182]) 0 1 =
        (13 * (n : ℝ) ^ 2 + 376 * (n : ℝ) + 388) / (2 * ((n : ℝ) + 2) ^ 2) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, castMat_apply, straubTLit, straubMat]
      norm_num
      field_simp [ne_of_gt hd]
      ring
    rw [h]; positivity
  · change 0 < (castMat straubTLit.val * straubMat n * castMat !![(0 : ℚ), 13; 13, 182]) 1 0
    have h : (castMat straubTLit.val * straubMat n * castMat !![(0 : ℚ), 13; 13, 182]) 1 0 = 1 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, castMat_apply, straubTLit, straubMat]
      norm_num
    rw [h]; norm_num
  · change 0 < (castMat straubTLit.val * straubMat n * castMat !![(0 : ℚ), 13; 13, 182]) 1 1
    have h : (castMat straubTLit.val * straubMat n * castMat !![(0 : ℚ), 13; 13, 182]) 1 1 =
        14 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, castMat_apply, straubTLit, straubMat]
      norm_num
    rw [h]; norm_num

private theorem straub_U1_eq : matRecSeq straubMat straubU₀ 1 = ![12, 198] := by
  rw [matRecSeq_succ, matRecSeq_zero]
  ext i
  fin_cases i <;>
    norm_num [straubMat, straubU₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Full verification of the Straub positivity certificate `straubCert` (`main.tex:525-540`). -/
theorem straubCert_isValid :
    IsValidCertificate straubMat straubLim straubU₀ 27 ![1, 27] straubCert := by
  have hLT : straubCert.invMatReal * straubCert.matReal = 1 := straubCert.invMatReal_mul_matReal
  have hRT : straubCert.matReal * straubCert.invMatReal = 1 := straubCert.matReal_mul_invMatReal
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num [straubLim, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [vecPos_iff]; intro i; fin_cases i <;> norm_num
  · rw [PositivityCertificate.matReal_eq_castMat, vecPos_iff]
    intro i; fin_cases i <;>
      norm_num [straubCert, straubT, castMat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro x hx
    rw [PositivityCertificate.invMatReal_eq_castMat, PositivityCertificate.radiusReal_eq_castRadius,
      show straubCert.r = ⊤ from rfl, castRadius_top, mem_coneC_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hypos : VecPos y := mem_coneB_top.mp hy
    change VecPos (castMat (straubCert.T⁻¹ : GL (Fin 2) ℚ).val *ᵥ y)
    rw [show (straubCert.T⁻¹ : GL (Fin 2) ℚ).val = !![0, 1; 13, 14] from rfl, vecPos_iff]
    intro i
    have h0 := hypos.apply 0
    have h1 := hypos.apply 1
    fin_cases i <;>
      (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, castMat_apply]
       norm_num; linarith)
  · intro n hn
    have hle : n = 0 ∨ n = 1 := by change n ≤ 1 at hn; omega
    rcases hle with rfl | rfl
    · rw [matRecSeq_zero, vecNonneg_iff]; intro i; fin_cases i <;> norm_num [straubU₀]
    · rw [straub_U1_eq, vecNonneg_iff]; intro i; fin_cases i <;> norm_num
  · intro j hj
    have hj0 : j = 0 := by change j < 1 at hj; omega
    subst hj0
    rw [mem_coneC_iff_mulVec_mem_coneB hLT hRT, PositivityCertificate.radiusReal_eq_castRadius,
      show straubCert.r = ⊤ from rfl, castRadius_top, mem_coneB_top,
      PositivityCertificate.matReal_eq_castMat, show straubCert.N + 0 = 1 from rfl,
      straub_U1_eq, vecPos_iff]
    intro i; fin_cases i <;>
      norm_num [straubCert, straubT, castMat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro n _ x hx
    rw [mem_coneC_iff_mulVec_mem_coneB hLT hRT, PositivityCertificate.radiusReal_eq_castRadius,
      show straubCert.r = ⊤ from rfl, castRadius_top, mem_coneB_top] at hx ⊢
    rw [show straubCert.m = 1 from rfl, matStepProd_one]
    have hmul : straubCert.matReal *ᵥ (straubMat n *ᵥ x) =
        (straubCert.matReal * straubMat n * straubCert.invMatReal) *ᵥ
          (straubCert.matReal *ᵥ x) := by
      calc straubCert.matReal *ᵥ (straubMat n *ᵥ x)
          = (straubCert.matReal * straubMat n *
              (straubCert.invMatReal * straubCert.matReal)) *ᵥ x := by
              rw [hLT, mul_one, Matrix.mulVec_mulVec]
        _ = (straubCert.matReal * straubMat n * straubCert.invMatReal) *ᵥ
              (straubCert.matReal *ᵥ x) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, PositivityCertificate.matReal_eq_castMat, PositivityCertificate.invMatReal_eq_castMat]
    exact (straub_conj_pos n).mulVec_vecPos (by rwa [← PositivityCertificate.matReal_eq_castMat])

/-- Verification that the literal printed matrix `straubTLit = (1/13)[[-14, 1], [1, 0]]` from
`main.tex:526-529` also yields a valid positivity certificate for Straub's sequence. -/
theorem straubCertLit_isValid :
    IsValidCertificate straubMat straubLim straubU₀ 27 ![1, 27] straubCertLit := by
  have hLT := straubCertLit.invMatReal_mul_matReal
  have hRT := straubCertLit.matReal_mul_invMatReal
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num [straubLim, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [vecPos_iff]; intro i; fin_cases i <;> norm_num
  · rw [PositivityCertificate.matReal_eq_castMat, vecPos_iff]
    intro i; fin_cases i <;>
      norm_num [straubCertLit, straubTLit, castMat_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  · intro x hx
    rw [PositivityCertificate.invMatReal_eq_castMat, PositivityCertificate.radiusReal_eq_castRadius,
      show straubCertLit.r = ⊤ from rfl, castRadius_top, mem_coneC_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hypos : VecPos y := mem_coneB_top.mp hy
    change VecPos (castMat (straubCertLit.T⁻¹ : GL (Fin 2) ℚ).val *ᵥ y)
    rw [show (straubCertLit.T⁻¹ : GL (Fin 2) ℚ).val = !![0, 13; 13, 182] from rfl, vecPos_iff]
    intro i
    have h0 := hypos.apply 0
    have h1 := hypos.apply 1
    fin_cases i <;>
      (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, castMat_apply]
       norm_num; linarith)
  · intro n hn
    have hle : n = 0 ∨ n = 1 := by change n ≤ 1 at hn; omega
    rcases hle with rfl | rfl
    · rw [matRecSeq_zero, vecNonneg_iff]; intro i; fin_cases i <;> norm_num [straubU₀]
    · rw [straub_U1_eq, vecNonneg_iff]; intro i; fin_cases i <;> norm_num
  · intro j hj
    have hj0 : j = 0 := by change j < 1 at hj; omega
    subst hj0
    rw [mem_coneC_iff_mulVec_mem_coneB hLT hRT, PositivityCertificate.radiusReal_eq_castRadius,
      show straubCertLit.r = ⊤ from rfl, castRadius_top, mem_coneB_top,
      PositivityCertificate.matReal_eq_castMat, show straubCertLit.N + 0 = 1 from rfl,
      straub_U1_eq, vecPos_iff]
    intro i; fin_cases i <;>
      norm_num [straubCertLit, straubTLit, castMat_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  · intro n _ x hx
    rw [mem_coneC_iff_mulVec_mem_coneB hLT hRT, PositivityCertificate.radiusReal_eq_castRadius,
      show straubCertLit.r = ⊤ from rfl, castRadius_top, mem_coneB_top] at hx ⊢
    rw [show straubCertLit.m = 1 from rfl, matStepProd_one]
    have hmul : straubCertLit.matReal *ᵥ (straubMat n *ᵥ x) =
        (straubCertLit.matReal * straubMat n * straubCertLit.invMatReal) *ᵥ
          (straubCertLit.matReal *ᵥ x) := by
      calc straubCertLit.matReal *ᵥ (straubMat n *ᵥ x)
          = (straubCertLit.matReal * straubMat n *
              (straubCertLit.invMatReal * straubCertLit.matReal)) *ᵥ x := by
              rw [hLT, mul_one, Matrix.mulVec_mulVec]
        _ = (straubCertLit.matReal * straubMat n * straubCertLit.invMatReal) *ᵥ
              (straubCertLit.matReal *ᵥ x) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, PositivityCertificate.matReal_eq_castMat, PositivityCertificate.invMatReal_eq_castMat]
    exact (straub_conj_lit_pos n).mulVec_vecPos
      (by rwa [← PositivityCertificate.matReal_eq_castMat])

/-- Strict positivity of Straub's sequence `s_n > 0` for all `n ∈ ℕ` (`main.tex:63-66, 540`). -/
theorem straubSeq_pos (n : ℕ) : 0 < straubSeq n := by
  cases n with
  | zero =>
    change 0 < matRecSeq straubMat straubU₀ 0 0
    rw [matRecSeq_zero]
    norm_num [straubU₀]
  | succ n =>
    exact (straubCert_isValid.vecPos_of_ge (Nat.succ_le_succ (Nat.zero_le n))).apply 0

/-- The ratio inequality `s_{n+1} > 14 s_n` for all `n ≥ 1` (`main.tex:543`). -/
theorem straubSeq_ratio_gt_fourteen {n : ℕ} (hn : 1 ≤ n) :
    14 * straubSeq n < straubSeq (n + 1) := by
  have hmem := straubCert_isValid.mem_coneC_of_ge hn
  have hLT := straubCert.invMatReal_mul_matReal
  have hRT := straubCert.matReal_mul_invMatReal
  rw [mem_coneC_iff_mulVec_mem_coneB hLT hRT, PositivityCertificate.radiusReal_eq_castRadius,
    show straubCert.r = ⊤ from rfl, castRadius_top, mem_coneB_top,
    PositivityCertificate.matReal_eq_castMat] at hmem
  have h0 : 0 < (castMat straubT.val *ᵥ matRecSeq straubMat straubU₀ n) 0 := hmem.apply 0
  have hsucc : straubSeq (n + 1) = matRecSeq straubMat straubU₀ n 1 := by
    change matRecSeq straubMat straubU₀ (n + 1) 0 = matRecSeq straubMat straubU₀ n 1
    rw [matRecSeq_succ]
    simp [straubMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hsucc]
  simp only [straubT, Matrix.mulVec, dotProduct, Fin.sum_univ_two, castMat_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  change 14 * matRecSeq straubMat straubU₀ n 0 < matRecSeq straubMat straubU₀ n 1
  norm_num at h0
  linarith

/-- **Non-degenerate joint-hypothesis witness for `main_theorem_generic_decidability`**:
Straub's non-constant Poincaré-type recurrence `straubMat` (`main.tex:516-523`) satisfies every
hypothesis of `main_theorem_generic_decidability` with limit `straubLim`, unique simple dominant
eigenvalue `λ = 27`, and positive eigenvector `e = (1, 27)^T`. -/
theorem main_theorem_nonvacuity_witness :
    (∀ n : ℕ, IsUnit (straubMat n)) ∧
    IsPoincareType straubMat straubLim ∧
    HasUniqueSimpleDominantEigenvalue straubLim 27 ∧
    VecPos (![1, 27] : Fin 2 → ℝ) ∧
    straubLim *ᵥ (![1, 27] : Fin 2 → ℝ) = (27 : ℝ) • (![1, 27] : Fin 2 → ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    have hpos : (0 : ℝ) < 81 * (3 * (n : ℝ) + 2) * (3 * (n : ℝ) + 4) / (2 * ((n : ℝ) + 2) ^ 2) :=
      by positivity
    have hdet : straubMat n 0 0 * straubMat n 1 1 - straubMat n 0 1 * straubMat n 1 0 =
        81 * (3 * (n : ℝ) + 2) * (3 * (n : ℝ) + 4) / (2 * ((n : ℝ) + 2) ^ 2) := by
      simp [straubMat]; ring
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (ne_of_gt hpos)
  · rw [isPoincareType_iff]
    have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp only
    · simp [straubMat, straubLim]
    · simp [straubMat, straubLim]
    · change Tendsto (fun n : ℕ ↦ straubMat n 1 0) atTop (𝓝 (straubLim 1 0))
      have hlim10 : Tendsto
          (fun n : ℕ ↦ -(81 / 2 : ℝ) * (3 - 4 * ((n : ℝ) + 2)⁻¹) * (3 - 2 * ((n : ℝ) + 2)⁻¹))
          atTop (𝓝 (-(729 / 2 : ℝ))) := by
        have h1 : Tendsto (fun n : ℕ ↦ 3 - 4 * ((n : ℝ) + 2)⁻¹) atTop (𝓝 3) := by
          simpa using tendsto_const_nhds.sub (ht0.const_mul 4)
        have h2 : Tendsto (fun n : ℕ ↦ 3 - 2 * ((n : ℝ) + 2)⁻¹) atTop (𝓝 3) := by
          simpa using tendsto_const_nhds.sub (ht0.const_mul 2)
        have h3 := (h1.const_mul (-(81 / 2 : ℝ))).mul h2
        rw [show -(81 / 2 : ℝ) * 3 * 3 = -(729 / 2) by norm_num] at h3
        exact h3
      have hval10 : straubLim 1 0 = -(729 / 2 : ℝ) := by simp [straubLim]
      rw [hval10]
      refine hlim10.congr fun n ↦ ?_
      have hd : (n : ℝ) + 2 ≠ 0 := by positivity
      simp only [straubMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hd]
      ring
    · change Tendsto (fun n : ℕ ↦ straubMat n 1 1) atTop (𝓝 (straubLim 1 1))
      have hlim11 : Tendsto
          (fun n : ℕ ↦ (1 / 2 : ℝ) *
            (81 - 81 * ((n : ℝ) + 2)⁻¹ + 24 * ((n : ℝ) + 2)⁻¹ ^ 2))
          atTop (𝓝 (81 / 2 : ℝ)) := by
        have h1 : Tendsto
            (fun n : ℕ ↦ 81 - 81 * ((n : ℝ) + 2)⁻¹ + 24 * ((n : ℝ) + 2)⁻¹ ^ 2)
            atTop (𝓝 81) := by
          simpa using (tendsto_const_nhds.sub (ht0.const_mul 81)).add ((ht0.pow 2).const_mul 24)
        have h2 := h1.const_mul (1 / 2 : ℝ)
        rw [show (1 / 2 : ℝ) * 81 = 81 / 2 by norm_num] at h2
        exact h2
      have hval11 : straubLim 1 1 = 81 / 2 := by simp [straubLim]
      rw [hval11]
      refine hlim11.congr fun n ↦ ?_
      have hd : (n : ℝ) + 2 ≠ 0 := by positivity
      simp only [straubMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hd]
      ring
  · have hchar : (straubLim.map Complex.ofReal).charpoly =
        (X - C (27 : ℂ)) * (X - C (27 / 2 : ℂ)) := by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      have h00 : (straubLim.map Complex.ofReal).charmatrix 0 0 = X := by
        rw [Matrix.charmatrix_apply_eq]; simp [straubLim]
      have h11 : (straubLim.map Complex.ofReal).charmatrix 1 1 = X - C (81 / 2 : ℂ) := by
        rw [Matrix.charmatrix_apply_eq]; norm_num [straubLim]
      have h01 : (straubLim.map Complex.ofReal).charmatrix 0 1 = -C (1 : ℂ) := by
        rw [Matrix.charmatrix_apply_ne (straubLim.map Complex.ofReal) (0 : Fin 2) 1 (by decide)]
        norm_num [straubLim]
      have h10 : (straubLim.map Complex.ofReal).charmatrix 1 0 = -C (-(729 / 2) : ℂ) := by
        rw [Matrix.charmatrix_apply_ne (straubLim.map Complex.ofReal) (1 : Fin 2) 0 (by decide)]
        norm_num [straubLim]
      rw [h00, h11, h01, h10]
      have hC1 : C (27 : ℂ) + C (27 / 2 : ℂ) = C (81 / 2 : ℂ) := by rw [← map_add]; norm_num
      have hC2 : C (27 : ℂ) * C (27 / 2 : ℂ) = C (729 / 2 : ℂ) := by rw [← map_mul]; norm_num
      have hC3 : C (1 : ℂ) * C (-(729 / 2) : ℂ) = -C (729 / 2 : ℂ) := by
        rw [← map_mul, ← map_neg]; norm_num
      linear_combination -hC3 - hC2 + X * hC1
    rw [hasUniqueSimpleDominantEigenvalue_iff, isUniqueSimpleDominantEigenvalue_iff]
    refine ⟨?_, by norm_num, ?_⟩
    · have hcoe : ((27 : ℝ) : ℂ) = (27 : ℂ) := by norm_num
      have h0 : Polynomial.rootMultiplicity (27 : ℂ) (X - C (27 / 2 : ℂ)) = 0 :=
        Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot]; norm_num)
      rw [hchar, hcoe, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C_self, h0, add_zero]
    · intro ν hν hne
      rw [hchar, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sub_eq_zero, sub_eq_zero] at hν
      have hν2 : ν = (27 / 2 : ℂ) := hν.resolve_left (by simpa using hne)
      rw [hν2]
      norm_num
  · rw [vecPos_iff]; intro i; fin_cases i <;> norm_num
  · ext i; fin_cases i <;> norm_num [straubLim, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### 3. Section 3.2, Example 1: Pillwein's Order-4 Sequence (`main.tex:316-363`) -/

/-- Denominator polynomial `p_4(n)` of Pillwein's order-4 recurrence (`main.tex:323`). -/
def pillweinP4 (x : ℝ) : ℝ :=
  (2 * x + 5) * (4 * x + 11) * (4 * x + 7) * (x + 4) ^ 3

/-- Coefficient `p_3(n)` of `u_{n+3}` on the RHS of Pillwein's recurrence (`main.tex:324`). -/
def pillweinP3 (x : ℝ) : ℝ :=
  8 * (4 * x + 7) * (4 * x + 13) * (x + 3) * (40 * x ^ 3 + 380 * x ^ 2 + 1193 * x + 1240)

/-- Coefficient `p_2(n)` of `u_{n+2}` on the RHS of Pillwein's recurrence (`main.tex:325`). -/
def pillweinP2 (x : ℝ) : ℝ :=
  -(576 * (192 * x ^ 6 + 3072 * x ^ 5 + 20108 * x ^ 4 + 68918 * x ^ 3 +
    130513 * x ^ 2 + 129613 * x + 52815))

/-- Coefficient `p_1(n)` of `u_{n+1}` on the RHS of Pillwein's recurrence (`main.tex:327`). -/
def pillweinP1 (x : ℝ) : ℝ :=
  -(13824 * (4 * x + 15) * (32 * x ^ 5 + 344 * x ^ 4 + 1424 * x ^ 3 +
    2855 * x ^ 2 + 2801 * x + 1085))

/-- Coefficient `p_0(n)` of `u_n` on the RHS of Pillwein's recurrence (`main.tex:328`). -/
def pillweinP0 (x : ℝ) : ℝ :=
  -(331776 * (4 * x + 15) * (4 * x + 11) * (2 * x + 7) * (x + 1) ^ 3)

/-- Companion matrix `A(n)` for Pillwein's order-4 recurrence (`main.tex:322-329`). -/
noncomputable def pillweinMat (n : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  constCompanionMatrix ![pillweinP0 n / pillweinP4 n, pillweinP1 n / pillweinP4 n,
    pillweinP2 n / pillweinP4 n, pillweinP3 n / pillweinP4 n]

/-- Limit companion matrix `A = lim_{n → ∞} A(n)` for Pillwein's recurrence. -/
def pillweinLim : Matrix (Fin 4) (Fin 4) ℝ :=
  constCompanionMatrix ![-331776, -55296, -3456, 160]

/-- Initial vector `U_0 = (1, 0, 216, 18816)^T` for Pillwein's sequence (`main.tex:320, 349`). -/
def pillweinU₀ : Fin 4 → ℝ := ![1, 0, 216, 18816]

/-- Pillwein's order-4 sequence `u_n` (`main.tex:320-329`). -/
noncomputable def pillweinSeq (n : ℕ) : ℝ := matRecSeq pillweinMat pillweinU₀ n 0

/-- Change-of-basis matrix `T ∈ GL_4(ℚ)` for Pillwein's certificate (`main.tex:332-336`). -/
def pillweinT : GL (Fin 4) ℚ :=
  ⟨!![1, 0, 0, 0; -1, 1, 0, 0; 0, -2, 1, 0; -3000, -1000, -40, 1],
    !![1, 0, 0, 0; 1, 1, 0, 0; 2, 2, 1, 0; 4080, 1080, 40, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]⟩

/-- Positivity certificate `(pillweinT, ∞, 3, 1)` (`main.tex:331-336`). -/
def pillweinCert : PositivityCertificate 4 :=
  ⟨pillweinT, ⊤, WithTop.coe_lt_top 1, 3, 1, Nat.zero_lt_one⟩

private theorem pillweinT_inv_val :
    (pillweinT⁻¹ : GL (Fin 4) ℚ).val =
      !![1, 0, 0, 0; 1, 1, 0, 0; 2, 2, 1, 0; 4080, 1080, 40, 1] := rfl

private theorem pillwein_U1_eq :
    matRecSeq pillweinMat pillweinU₀ 1 = ![0, 216, 18816, 1785816] := by
  rw [matRecSeq_succ, matRecSeq_zero]
  ext i
  fin_cases i <;>
    norm_num [pillweinMat, pillweinU₀, constCompanionMatrix_apply, pillweinP0, pillweinP1,
      pillweinP2, pillweinP3, pillweinP4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem pillwein_U2_eq :
    matRecSeq pillweinMat pillweinU₀ 2 = ![216, 18816, 1785816, 177396480] := by
  rw [matRecSeq_succ, pillwein_U1_eq]
  ext i
  fin_cases i <;>
    norm_num [pillweinMat, constCompanionMatrix_apply, pillweinP0, pillweinP1,
      pillweinP2, pillweinP3, pillweinP4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem pillwein_U3_eq :
    matRecSeq pillweinMat pillweinU₀ 3 = ![18816, 1785816, 177396480, 18271143360] := by
  rw [matRecSeq_succ, pillwein_U2_eq]
  ext i
  fin_cases i <;>
    norm_num [pillweinMat, constCompanionMatrix_apply, pillweinP0, pillweinP1,
      pillweinP2, pillweinP3, pillweinP4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem pillwein_conj_mulVec_pos (n : ℕ) {y : Fin 4 → ℝ} (hy : VecPos y) :
    VecPos ((castMat pillweinT.val * pillweinMat n *
      castMat (pillweinT⁻¹ : GL (Fin 4) ℚ).val) *ᵥ y) := by
  have hd : (0 : ℝ) < pillweinP4 n := by unfold pillweinP4; positivity
  have hd_ne : pillweinP4 n ≠ 0 := ne_of_gt hd
  have hy0 := hy.apply 0; have hy1 := hy.apply 1; have hy2 := hy.apply 2; have hy3 := hy.apply 3
  rw [pillweinT_inv_val]
  set M := castMat pillweinT.val * pillweinMat n *
    castMat !![(1 : ℚ), 0, 0, 0; 1, 1, 0, 0; 2, 2, 1, 0; 4080, 1080, 40, 1]
  have hrow0 : M 0 0 = 1 ∧ M 0 1 = 1 ∧ M 0 2 = 0 ∧ M 0 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      norm_num [M, Matrix.mul_apply, Fin.sum_univ_four, castMat_apply, pillweinT, pillweinMat,
        constCompanionMatrix_apply]
  have hrow1 : M 1 0 = 1 ∧ M 1 1 = 1 ∧ M 1 2 = 1 ∧ M 1 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      norm_num [M, Matrix.mul_apply, Fin.sum_univ_four, castMat_apply, pillweinT, pillweinMat,
        constCompanionMatrix_apply]
  have hrow2 : M 2 0 = 4076 ∧ M 2 1 = 1076 ∧ M 2 2 = 38 ∧ M 2 3 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      norm_num [M, Matrix.mul_apply, Fin.sum_univ_four, castMat_apply, pillweinT, pillweinMat,
        constCompanionMatrix_apply]
  have h30 : 0 < M 3 0 := by
    have heq : M 3 0 = (2899712 * (n : ℝ) ^ 6 + 96087296 * (n : ℝ) ^ 5 +
        971251696 * (n : ℝ) ^ 4 + 4540625208 * (n : ℝ) ^ 3 + 10911368864 * (n : ℝ) ^ 2 +
        13095058816 * (n : ℝ) + 6235815040) / pillweinP4 n := by
      simp only [M, Matrix.mul_apply, Fin.sum_univ_four, castMat_apply, pillweinT, pillweinMat,
        constCompanionMatrix_apply]
      norm_num
      field_simp [hd_ne]
      unfold pillweinP0 pillweinP1 pillweinP2 pillweinP3 pillweinP4
      ring
    rw [heq]; positivity
  have h31 : 0 < M 3 1 := by
    have heq : M 3 1 = (1996544 * (n : ℝ) ^ 6 + 38266112 * (n : ℝ) ^ 5 +
        297954160 * (n : ℝ) ^ 4 + 1206509304 * (n : ℝ) ^ 3 + 2679326048 * (n : ℝ) ^ 2 +
        3093705664 * (n : ℝ) + 1451336320) / pillweinP4 n := by
      simp only [M, Matrix.mul_apply, Fin.sum_univ_four, castMat_apply, pillweinT, pillweinMat,
        constCompanionMatrix_apply]
      norm_num
      field_simp [hd_ne]
      unfold pillweinP1 pillweinP2 pillweinP3 pillweinP4
      ring
    rw [heq]; positivity
  have h32 : 0 < M 3 2 := by
    have heq : M 3 2 = (11008 * (n : ℝ) ^ 6 + 233728 * (n : ℝ) ^ 5 +
        2008752 * (n : ℝ) ^ 4 + 8943512 * (n : ℝ) ^ 3 + 21741472 * (n : ℝ) ^ 2 +
        27326592 * (n : ℝ) + 13840960) / pillweinP4 n := by
      simp only [M, Matrix.mul_apply, Fin.sum_univ_four, castMat_apply, pillweinT, pillweinMat,
        constCompanionMatrix_apply]
      norm_num
      field_simp [hd_ne]
      unfold pillweinP2 pillweinP3 pillweinP4
      ring
    rw [heq]; positivity
  have h33 : 0 < M 3 3 := by
    have heq : M 3 3 = (3840 * (n : ℝ) ^ 6 + 65280 * (n : ℝ) ^ 5 +
        458224 * (n : ℝ) ^ 4 + 1699832 * (n : ℝ) ^ 3 + 3513624 * (n : ℝ) ^ 2 +
        3833992 * (n : ℝ) + 1722560) / pillweinP4 n := by
      simp only [M, Matrix.mul_apply, Fin.sum_univ_four, castMat_apply, pillweinT, pillweinMat,
        constCompanionMatrix_apply]
      norm_num
      field_simp [hd_ne]
      unfold pillweinP3 pillweinP4
      ring
    rw [heq]; positivity
  rw [vecPos_iff]
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i
  · change 0 < M 0 0 * y 0 + M 0 1 * y 1 + M 0 2 * y 2 + M 0 3 * y 3
    rw [hrow0.1, hrow0.2.1, hrow0.2.2.1, hrow0.2.2.2]; linarith
  · change 0 < M 1 0 * y 0 + M 1 1 * y 1 + M 1 2 * y 2 + M 1 3 * y 3
    rw [hrow1.1, hrow1.2.1, hrow1.2.2.1, hrow1.2.2.2]; linarith
  · change 0 < M 2 0 * y 0 + M 2 1 * y 1 + M 2 2 * y 2 + M 2 3 * y 3
    rw [hrow2.1, hrow2.2.1, hrow2.2.2.1, hrow2.2.2.2]; linarith
  · change 0 < M 3 0 * y 0 + M 3 1 * y 1 + M 3 2 * y 2 + M 3 3 * y 3
    positivity

/-- Full verification of Pillwein's order-4 positivity certificate `pillweinCert`
(`main.tex:331-363`), establishing the dominant real eigenvalue `λ ∈ (128, 130)` via the
intermediate value theorem and verifying every certificate condition unconditionally. -/
theorem pillweinCert_isValid :
    ∃ lam : ℝ, 128 < lam ∧ lam < 130 ∧
      IsValidCertificate pillweinMat pillweinLim pillweinU₀ lam
        (fun i : Fin 4 ↦ lam ^ i.1) pillweinCert := by
  let f : ℝ → ℝ := fun x ↦ x ^ 4 - 160 * x ^ 3 + 3456 * x ^ 2 + 55296 * x + 331776
  have hf_cont : ContinuousOn f (Set.Icc (128 : ℝ) 130) := by
    dsimp only [f]; fun_prop
  have hf128 : f 128 = -3076096 := by dsimp only [f]; norm_num
  have hf130 : f 130 = 16656 := by dsimp only [f]; norm_num
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f 128) (f 130) := by rw [hf128, hf130]; constructor <;> norm_num
  obtain ⟨lam, ⟨h128_le, hle_130⟩, hflam⟩ :=
    intermediate_value_Icc (by norm_num : (128 : ℝ) ≤ 130) hf_cont h0_mem
  have h128_lt : (128 : ℝ) < lam := lt_of_le_of_ne h128_le fun h ↦ by
    rw [← h, hf128] at hflam; norm_num at hflam
  have hlt_130 : lam < 130 := lt_of_le_of_ne hle_130 fun h ↦ by
    rw [h, hf130] at hflam; norm_num at hflam
  have hlam_pos : 0 < lam := by linarith
  have hLT := pillweinCert.invMatReal_mul_matReal
  have hRT := pillweinCert.matReal_mul_invMatReal
  refine ⟨lam, h128_lt, hlt_130, hlam_pos, ?_, vecPos_geom hlam_pos, ?_, ?_, ?_, ?_, ?_⟩
  · refine constCompanionMatrix_mulVec_geom _ lam ?_
    simp only [Fin.sum_univ_four]
    dsimp only [f] at hflam
    norm_num
    linarith
  · rw [PositivityCertificate.matReal_eq_castMat, vecPos_iff]
    intro i
    simp only [pillweinCert, pillweinT, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      castMat_apply]
    fin_cases i
    · norm_num
    · norm_num; linarith
    · norm_num; nlinarith
    · norm_num
      have hsq : 128 ^ 2 < lam ^ 2 := by nlinarith
      nlinarith
  · intro x hx
    rw [PositivityCertificate.invMatReal_eq_castMat, PositivityCertificate.radiusReal_eq_castRadius,
      show pillweinCert.r = ⊤ from rfl, castRadius_top, mem_coneC_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hypos : VecPos y := mem_coneB_top.mp hy
    have hy0 := hypos.apply 0; have hy1 := hypos.apply 1
    have hy2 := hypos.apply 2; have hy3 := hypos.apply 3
    change VecPos (castMat (pillweinCert.T⁻¹ : GL (Fin 4) ℚ).val *ᵥ y)
    rw [show (pillweinCert.T⁻¹ : GL (Fin 4) ℚ).val =
      !![1, 0, 0, 0; 1, 1, 0, 0; 2, 2, 1, 0; 4080, 1080, 40, 1] from rfl, vecPos_iff]
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, castMat_apply]
    fin_cases i <;> norm_num <;> linarith
  · intro n hn
    have hle : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by change n ≤ 3 at hn; omega
    rcases hle with rfl | rfl | rfl | rfl
    · rw [matRecSeq_zero, vecNonneg_iff]; intro i; fin_cases i <;> norm_num [pillweinU₀]
    · rw [pillwein_U1_eq, vecNonneg_iff]; intro i; fin_cases i <;> norm_num
    · rw [pillwein_U2_eq, vecNonneg_iff]; intro i; fin_cases i <;> norm_num
    · rw [pillwein_U3_eq, vecNonneg_iff]; intro i; fin_cases i <;> norm_num
  · intro j hj
    have hj0 : j = 0 := by change j < 1 at hj; omega
    subst hj0
    rw [mem_coneC_iff_mulVec_mem_coneB hLT hRT, PositivityCertificate.radiusReal_eq_castRadius,
      show pillweinCert.r = ⊤ from rfl, castRadius_top, mem_coneB_top,
      PositivityCertificate.matReal_eq_castMat, show pillweinCert.N + 0 = 3 from rfl,
      pillwein_U3_eq, vecPos_iff]
    intro i; fin_cases i <;>
      norm_num [pillweinCert, pillweinT, castMat_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]
  · intro n _ x hx
    rw [mem_coneC_iff_mulVec_mem_coneB hLT hRT, PositivityCertificate.radiusReal_eq_castRadius,
      show pillweinCert.r = ⊤ from rfl, castRadius_top, mem_coneB_top] at hx ⊢
    rw [show pillweinCert.m = 1 from rfl, matStepProd_one]
    have hmul : pillweinCert.matReal *ᵥ (pillweinMat n *ᵥ x) =
        (pillweinCert.matReal * pillweinMat n * pillweinCert.invMatReal) *ᵥ
          (pillweinCert.matReal *ᵥ x) := by
      calc pillweinCert.matReal *ᵥ (pillweinMat n *ᵥ x)
          = (pillweinCert.matReal * pillweinMat n *
              (pillweinCert.invMatReal * pillweinCert.matReal)) *ᵥ x := by
              rw [hLT, mul_one, Matrix.mulVec_mulVec]
        _ = (pillweinCert.matReal * pillweinMat n * pillweinCert.invMatReal) *ᵥ
              (pillweinCert.matReal *ᵥ x) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, PositivityCertificate.matReal_eq_castMat, PositivityCertificate.invMatReal_eq_castMat]
    exact pillwein_conj_mulVec_pos n (by rwa [← PositivityCertificate.matReal_eq_castMat])

/-- Nonnegativity of Pillwein's sequence `u_n ≥ 0` for all `n ∈ ℕ` (`main.tex:321-363`). -/
theorem pillweinSeq_nonneg (n : ℕ) : 0 ≤ pillweinSeq n := by
  obtain ⟨_, _, _, hcert⟩ := pillweinCert_isValid
  exact (hcert.vecNonneg_matRecSeq n).apply 0

/-- Exact value `u_1 = 0` for Pillwein's sequence (clarifying the loose `u_i > 0` prose for
`i = 0, ..., 6` at `main.tex:349`). -/
theorem pillweinSeq_one_eq_zero : pillweinSeq 1 = 0 := by
  change matRecSeq pillweinMat pillweinU₀ 1 0 = 0
  rw [pillwein_U1_eq]
  rfl

/-- Strict positivity `u_n > 0` for all `n ≥ 2` in Pillwein's sequence. -/
theorem pillweinSeq_pos_of_ge_two {n : ℕ} (hn : 2 ≤ n) : 0 < pillweinSeq n := by
  by_cases h2 : n = 2
  · subst h2
    change 0 < matRecSeq pillweinMat pillweinU₀ 2 0
    rw [pillwein_U2_eq]
    norm_num
  · obtain ⟨_, _, _, hcert⟩ := pillweinCert_isValid
    exact (hcert.vecPos_of_ge (by change 3 ≤ n; omega)).apply 0

/-- The four simultaneous inequalities proved by Pillwein's certificate for all `n ≥ 3`
(`main.tex:339-342`, with the corrected indices `u_{n+3} > 40 u_{n+2} + 1000 u_{n+1} + 3000 u_n`
for row 4 of `T`). -/
theorem pillweinSeq_four_inequalities {n : ℕ} (hn : 3 ≤ n) :
    0 < pillweinSeq n ∧
    pillweinSeq n < pillweinSeq (n + 1) ∧
    2 * pillweinSeq (n + 1) < pillweinSeq (n + 2) ∧
    40 * pillweinSeq (n + 2) + 1000 * pillweinSeq (n + 1) + 3000 * pillweinSeq n <
      pillweinSeq (n + 3) := by
  obtain ⟨_, _, _, hcert⟩ := pillweinCert_isValid
  have hmem := hcert.mem_coneC_of_ge hn
  have hLT := pillweinCert.invMatReal_mul_matReal
  have hRT := pillweinCert.matReal_mul_invMatReal
  rw [mem_coneC_iff_mulVec_mem_coneB hLT hRT, PositivityCertificate.radiusReal_eq_castRadius,
    show pillweinCert.r = ⊤ from rfl, castRadius_top, mem_coneB_top,
    PositivityCertificate.matReal_eq_castMat] at hmem
  have hshift1 : ∀ k, matRecSeq pillweinMat pillweinU₀ (k + 1) 0 =
      matRecSeq pillweinMat pillweinU₀ k 1 := fun k ↦ by
    rw [matRecSeq_succ]
    simp [pillweinMat, constCompanionMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hshift2 : ∀ k, matRecSeq pillweinMat pillweinU₀ (k + 1) 1 =
      matRecSeq pillweinMat pillweinU₀ k 2 := fun k ↦ by
    rw [matRecSeq_succ]
    simp [pillweinMat, constCompanionMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hshift3 : ∀ k, matRecSeq pillweinMat pillweinU₀ (k + 1) 2 =
      matRecSeq pillweinMat pillweinU₀ k 3 := fun k ↦ by
    rw [matRecSeq_succ]
    simp [pillweinMat, constCompanionMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hu1 : pillweinSeq (n + 1) = matRecSeq pillweinMat pillweinU₀ n 1 := hshift1 n
  have hu2 : pillweinSeq (n + 2) = matRecSeq pillweinMat pillweinU₀ n 2 := by
    change matRecSeq pillweinMat pillweinU₀ (n + 1 + 1) 0 = _
    rw [hshift1, hshift2]
  have hu3 : pillweinSeq (n + 3) = matRecSeq pillweinMat pillweinU₀ n 3 := by
    change matRecSeq pillweinMat pillweinU₀ (n + 2 + 1) 0 = _
    rw [hshift1, hshift2, hshift3]
  have h0 := hmem.apply 0
  have h1 := hmem.apply 1
  have h2 := hmem.apply 2
  have h3 := hmem.apply 3
  simp only [pillweinCert, pillweinT, Matrix.mulVec, dotProduct, Fin.sum_univ_four, castMat_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  have hu0 : pillweinSeq n = matRecSeq pillweinMat pillweinU₀ n 0 := rfl
  rw [hu0, hu1, hu2, hu3]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### 4. Section 3.2, Example 2: Finite-Radius Order-3 Sequence (`main.tex:364-408`) -/

/-- Companion matrix `A(n)` of the order-3 recurrence in Section 3.2, Example 2
(`main.tex:366`). -/
noncomputable def ex2Mat (n : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  constCompanionMatrix
    ![((3 / 5 : ℝ) * n + 2) / (n + 1), -((13 / 6 : ℝ) * n - 3) / (n + 1),
      ((77 / 30 : ℝ) * n + 2) / (n + 1)]

/-- Limit companion matrix `A = lim_{n → ∞} A(n)` for Example 2 (`main.tex:366, 373`). -/
noncomputable def ex2Lim : Matrix (Fin 3) (Fin 3) ℝ :=
  constCompanionMatrix ![3 / 5, -(13 / 6), 77 / 30]

/-- Initial vector `U_0 = (1, 15/14, 8/7)^T` for Example 2 (`main.tex:367`). -/
noncomputable def ex2U₀ : Fin 3 → ℝ := ![1, 15 / 14, 8 / 7]

/-- Rational change-of-basis matrix `T ∈ GL_3(ℚ)` for Example 2 (`main.tex:369-372`). -/
def ex2T : GL (Fin 3) ℚ :=
  ⟨!![-(36 / 7), 76 / 7, -(33 / 7);
      162 / 7, -(405 / 7), 250 / 7;
      303 / 14, -(4783 / 84), 3049 / 84],
    !![1117 / 1296, 2111 / 1296, -(161 / 108);
      313 / 360, 79 / 72, -(29 / 30);
      17 / 20, 3 / 4, -(3 / 5)],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- Certificate data `(ex2T, 5/3, 3040, 1)` for Example 2 (`main.tex:369-372`). -/
def ex2Cert : PositivityCertificate 3 :=
  ⟨ex2T, ((5 / 3 : ℚ) : WithTop ℚ), WithTop.coe_lt_coe.mpr (by norm_num), 3040, 1, Nat.zero_lt_one⟩

private theorem ex2T_inv_val :
    (ex2T⁻¹ : GL (Fin 3) ℚ).val =
      !![1117 / 1296, 2111 / 1296, -(161 / 108);
        313 / 360, 79 / 72, -(29 / 30);
        17 / 20, 3 / 4, -(3 / 5)] := rfl

/-- Example 2 satisfies Poincaré type with limit `ex2Lim`, unique simple dominant eigenvalue
`λ = 1` (remaining roots `9/10` and `2/3`), positive eigenvector `e = (1, 1, 1)^T`, and
`v = T e = (1, 1, 1)^T` (`main.tex:373`). -/
theorem ex2_poincare_and_dominant :
    IsPoincareType ex2Mat ex2Lim ∧
    HasUniqueSimpleDominantEigenvalue ex2Lim 1 ∧
    ex2Lim *ᵥ (![1, 1, 1] : Fin 3 → ℝ) = (1 : ℝ) • (![1, 1, 1] : Fin 3 → ℝ) ∧
    castMat ex2T.val *ᵥ (![1, 1, 1] : Fin 3 → ℝ) = (![1, 1, 1] : Fin 3 → ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isPoincareType_iff]
    have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp only
    · simp [ex2Mat, ex2Lim, constCompanionMatrix_apply]
    · simp [ex2Mat, ex2Lim, constCompanionMatrix_apply]
    · simp [ex2Mat, ex2Lim, constCompanionMatrix_apply]
    · simp [ex2Mat, ex2Lim, constCompanionMatrix_apply]
    · simp [ex2Mat, ex2Lim, constCompanionMatrix_apply]
    · simp [ex2Mat, ex2Lim, constCompanionMatrix_apply]
    · change Tendsto (fun n : ℕ ↦ ex2Mat n 2 0) atTop (𝓝 (ex2Lim 2 0))
      have h : Tendsto (fun n : ℕ ↦ (3 / 5 : ℝ) + (7 / 5 : ℝ) * ((n : ℝ) + 1)⁻¹)
          atTop (𝓝 (3 / 5 : ℝ)) := by
        simpa using tendsto_const_nhds.add (ht0.const_mul (7 / 5 : ℝ))
      have hlim20 : ex2Lim 2 0 = 3 / 5 := by simp [ex2Lim, constCompanionMatrix_apply]
      rw [hlim20]
      refine h.congr fun n ↦ ?_
      have hd : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [ex2Mat, constCompanionMatrix_apply, Fin.val_two, Fin.val_zero]
      norm_num; field_simp [hd]; ring
    · change Tendsto (fun n : ℕ ↦ ex2Mat n 2 1) atTop (𝓝 (ex2Lim 2 1))
      have h : Tendsto (fun n : ℕ ↦ -(13 / 6 : ℝ) + (31 / 6 : ℝ) * ((n : ℝ) + 1)⁻¹)
          atTop (𝓝 (-(13 / 6 : ℝ))) := by
        simpa using tendsto_const_nhds.add (ht0.const_mul (31 / 6 : ℝ))
      have hlim21 : ex2Lim 2 1 = -(13 / 6) := by simp [ex2Lim, constCompanionMatrix_apply]
      rw [hlim21]
      refine h.congr fun n ↦ ?_
      have hd : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [ex2Mat, constCompanionMatrix_apply, Fin.val_two, Fin.val_one]
      norm_num; field_simp [hd]; ring
    · change Tendsto (fun n : ℕ ↦ ex2Mat n 2 2) atTop (𝓝 (ex2Lim 2 2))
      have h : Tendsto (fun n : ℕ ↦ (77 / 30 : ℝ) - (17 / 30 : ℝ) * ((n : ℝ) + 1)⁻¹)
          atTop (𝓝 (77 / 30 : ℝ)) := by
        simpa using tendsto_const_nhds.sub (ht0.const_mul (17 / 30 : ℝ))
      have hlim22 : ex2Lim 2 2 = 77 / 30 := by simp [ex2Lim, constCompanionMatrix_apply]
      rw [hlim22]
      refine h.congr fun n ↦ ?_
      have hd : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [ex2Mat, constCompanionMatrix_apply, Fin.val_two]
      norm_num; field_simp [hd]; ring
  · have hchar : (ex2Lim.map Complex.ofReal).charpoly =
        (X - C (1 : ℂ)) * ((X - C (9 / 10 : ℂ)) * (X - C (2 / 3 : ℂ))) := by
      rw [Matrix.charpoly, Matrix.det_fin_three]
      set MC := ex2Lim.map Complex.ofReal
      have h00 : MC.charmatrix 0 0 = X := by
        rw [Matrix.charmatrix_apply_eq]; simp [MC, ex2Lim, constCompanionMatrix_apply]
      have h11 : MC.charmatrix 1 1 = X := by
        rw [Matrix.charmatrix_apply_eq]; simp [MC, ex2Lim, constCompanionMatrix_apply]
      have h22 : MC.charmatrix 2 2 = X - C (77 / 30 : ℂ) := by
        rw [Matrix.charmatrix_apply_eq]
        simp [MC, ex2Lim, constCompanionMatrix_apply]
      have h01 : MC.charmatrix 0 1 = -C (1 : ℂ) := by
        rw [Matrix.charmatrix_apply_ne MC (0 : Fin 3) 1 (by decide)]
        simp [MC, ex2Lim, constCompanionMatrix_apply]
      have h02 : MC.charmatrix 0 2 = 0 := by
        rw [Matrix.charmatrix_apply_ne MC (0 : Fin 3) 2 (by decide)]
        simp [MC, ex2Lim, constCompanionMatrix_apply]
      have h10 : MC.charmatrix 1 0 = 0 := by
        rw [Matrix.charmatrix_apply_ne MC (1 : Fin 3) 0 (by decide)]
        simp [MC, ex2Lim, constCompanionMatrix_apply]
      have h12 : MC.charmatrix 1 2 = -C (1 : ℂ) := by
        rw [Matrix.charmatrix_apply_ne MC (1 : Fin 3) 2 (by decide)]
        simp [MC, ex2Lim, constCompanionMatrix_apply]
      have h20 : MC.charmatrix 2 0 = -C (3 / 5 : ℂ) := by
        rw [Matrix.charmatrix_apply_ne MC (2 : Fin 3) 0 (by decide)]
        simp [MC, ex2Lim, constCompanionMatrix_apply]
      have h21 : MC.charmatrix 2 1 = -C (-(13 / 6) : ℂ) := by
        rw [Matrix.charmatrix_apply_ne MC (2 : Fin 3) 1 (by decide)]
        simp [MC, ex2Lim, constCompanionMatrix_apply]
      rw [h00, h11, h22, h01, h02, h10, h12, h20, h21, map_one]
      have h1 : (X - 1) * ((X - C (9 / 10 : ℂ)) * (X - C (2 / 3 : ℂ))) =
          X ^ 3 - (1 + C (9 / 10 : ℂ) + C (2 / 3 : ℂ)) * X ^ 2 +
            (C (9 / 10 : ℂ) + C (2 / 3 : ℂ) + C (9 / 10 : ℂ) * C (2 / 3 : ℂ)) * X -
            C (9 / 10 : ℂ) * C (2 / 3 : ℂ) := by ring
      have h2 : (1 : ℂ[X]) + C (9 / 10 : ℂ) + C (2 / 3 : ℂ) = C (77 / 30 : ℂ) := by
        rw [← map_one C, ← map_add, ← map_add]; norm_num
      have h3 : C (9 / 10 : ℂ) + C (2 / 3 : ℂ) + C (9 / 10 : ℂ) * C (2 / 3 : ℂ) =
          C (13 / 6 : ℂ) := by
        rw [← map_mul, ← map_add, ← map_add]; norm_num
      have h4 : C (9 / 10 : ℂ) * C (2 / 3 : ℂ) = C (3 / 5 : ℂ) := by rw [← map_mul]; norm_num
      have h5 : C (-(13 / 6) : ℂ) = -C (13 / 6 : ℂ) := map_neg C _
      rw [h1, h2, h3, h4, h5]
      ring
    rw [hasUniqueSimpleDominantEigenvalue_iff, isUniqueSimpleDominantEigenvalue_iff]
    refine ⟨?_, by norm_num, ?_⟩
    · have hcoe : ((1 : ℝ) : ℂ) = (1 : ℂ) := by norm_num
      have hne1 : (X - C (9 / 10 : ℂ)) * (X - C (2 / 3 : ℂ)) ≠ 0 :=
        mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
      have h0 : Polynomial.rootMultiplicity (1 : ℂ)
          ((X - C (9 / 10 : ℂ)) * (X - C (2 / 3 : ℂ))) = 0 :=
        Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot]; norm_num)
      rw [hchar, hcoe, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        hne1), Polynomial.rootMultiplicity_X_sub_C_self, h0, add_zero]
    · intro ν hν hne
      rw [hchar, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero] at hν
      rcases hν.resolve_left (by simpa using hne) with rfl | rfl <;> norm_num
  · ext i
    fin_cases i <;>
      norm_num [ex2Lim, constCompanionMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i
    fin_cases i <;>
      norm_num [ex2T, castMat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **Sanity check for Example 2 (`main.tex:388`)**: `C_{5/3}(1) = T⁻¹ B_{5/3}(1) ⊆ ℝ_{>0}^3`,
verified on all `2^3 - 2 = 6` generators of `B_{5/3}(1)`. -/
theorem ex2_sanity_check :
    coneC (castMat (ex2T⁻¹ : GL (Fin 3) ℚ).val) (castRadius ((5 / 3 : ℚ) : WithTop ℚ))
      (![1, 1, 1] : Fin 3 → ℝ) ⊆ {x | VecPos x} := by
  have hv : VecPos (![1, 1, 1] : Fin 3 → ℝ) := by
    rw [vecPos_iff]; intro i; fin_cases i <;> norm_num
  rw [ex2T_inv_val, castRadius_coe, show ((5 / 3 : ℚ) : ℝ) = (5 / 3 : ℝ) by norm_num]
  refine (coneC_subset_vecPos_iff_generators (by norm_num) (by norm_num) hv _).mpr fun S ↦ ?_
  rw [vecPos_iff]
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, coneBGen_apply, castMat_apply]
  by_cases h0 : (0 : Fin 3) ∈ S.1 <;> by_cases h1 : (1 : Fin 3) ∈ S.1 <;>
    by_cases h2 : (2 : Fin 3) ∈ S.1
  · exfalso; apply S.2.2; ext j; fin_cases j <;> simp [h0, h1, h2]
  · fin_cases i <;> norm_num [h0, h1, h2]
  · fin_cases i <;> norm_num [h0, h1, h2]
  · fin_cases i <;> norm_num [h0, h1, h2]
  · fin_cases i <;> norm_num [h0, h1, h2]
  · fin_cases i <;> norm_num [h0, h1, h2]
  · fin_cases i <;> norm_num [h0, h1, h2]
  · exfalso
    obtain ⟨j, hj⟩ := S.2.1
    fin_cases j <;> simp_all

private noncomputable def ex2B1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![183 / 200, 1 / 40, 3 / 50;
     1 / 20, 3 / 4, 1 / 5;
     1 / 2400, 47 / 480, 541 / 600]

private noncomputable def ex2B0 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(8951 / 378), -(13399 / 378), 2006 / 63;
     528373 / 2835, 152794 / 567, -(227336 / 945);
     2576929 / 13608, 3717911 / 13608, -(276467 / 1134)]

private theorem ex2_conj_affine (n : ℕ) :
    castMat ex2T.val * ex2Mat n * castMat (ex2T⁻¹ : GL (Fin 3) ℚ).val =
      ((n : ℝ) + 1)⁻¹ • ((n : ℝ) • ex2B1 + ex2B0) := by
  have hd : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [ex2T_inv_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Fin.sum_univ_three, castMat_apply, ex2T, ex2Mat, ex2B1, ex2B0, constCompanionMatrix_apply]
     norm_num
     field_simp [hd]
     ring)

private theorem ex2_affine_mulVec (n : ℕ) (a b c : ℝ) :
    ((n : ℝ) • ex2B1 + ex2B0) *ᵥ ![a, b, c] =
      ![(183 / 200 * a + 1 / 40 * b + 3 / 50 * c) * n +
          (-(8951 / 378) * a - 13399 / 378 * b + 2006 / 63 * c),
        (1 / 20 * a + 3 / 4 * b + 1 / 5 * c) * n +
          (528373 / 2835 * a + 152794 / 567 * b - 227336 / 945 * c),
        (1 / 2400 * a + 47 / 480 * b + 541 / 600 * c) * n +
          (2576929 / 13608 * a + 3717911 / 13608 * b - 276467 / 1134 * c)] := by
  ext i
  fin_cases i <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, ex2B1, ex2B0]
     norm_num; ring)

private theorem ex2_mem_coneB_of_coords {y₀ y₁ y₂ : ℝ}
    (h0 : 0 < y₀) (h1 : 0 < y₁) (h2 : 0 < y₂)
    (h01 : y₀ ≤ (5 / 3 : ℝ) * y₁) (h10 : y₁ ≤ (5 / 3 : ℝ) * y₀)
    (h02 : y₀ ≤ (5 / 3 : ℝ) * y₂) (h20 : y₂ ≤ (5 / 3 : ℝ) * y₀)
    (h12 : y₁ ≤ (5 / 3 : ℝ) * y₂) (h21 : y₂ ≤ (5 / 3 : ℝ) * y₁) :
    (![y₀, y₁, y₂] : Fin 3 → ℝ) ∈ coneB ((5 / 3 : ℝ) : WithTop ℝ) ![1, 1, 1] := by
  rw [mem_coneB_coe]
  refine ⟨vecPos_iff.mpr fun i ↦ by fin_cases i <;> simpa, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith

/-- **Induction step for Example 2 (`main.tex:392-400`)**: for all `n ≥ 3040`, `A(n)` maps
`C_{5/3}(1)` into itself, verified on all 6 generators of `B_{5/3}(1)`. -/
theorem ex2_induction_step {n : ℕ} (hn : 3040 ≤ n) :
    ∀ x ∈ coneC (castMat (ex2T⁻¹ : GL (Fin 3) ℚ).val) (castRadius ((5 / 3 : ℚ) : WithTop ℚ))
      (![1, 1, 1] : Fin 3 → ℝ),
      ex2Mat n *ᵥ x ∈
        coneC (castMat (ex2T⁻¹ : GL (Fin 3) ℚ).val) (castRadius ((5 / 3 : ℚ) : WithTop ℚ))
          (![1, 1, 1] : Fin 3 → ℝ) := by
  have hLT : castMat (ex2T⁻¹ : GL (Fin 3) ℚ).val * castMat ex2T.val = 1 := by
    rw [← castMat_mul, Units.inv_mul ex2T, castMat_one]
  have hRT : castMat ex2T.val * castMat (ex2T⁻¹ : GL (Fin 3) ℚ).val = 1 := by
    rw [← castMat_mul, Units.mul_inv ex2T, castMat_one]
  have hv : VecPos (![1, 1, 1] : Fin 3 → ℝ) := by
    rw [vecPos_iff]; intro i; fin_cases i <;> norm_num
  have hnℝ : (3040 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  intro x hx
  rw [mem_coneC_iff_mulVec_mem_coneB hLT hRT, castRadius_coe,
    show ((5 / 3 : ℚ) : ℝ) = (5 / 3 : ℝ) by norm_num] at hx ⊢
  have hmul : castMat ex2T.val *ᵥ (ex2Mat n *ᵥ x) =
      (castMat ex2T.val * ex2Mat n * castMat (ex2T⁻¹ : GL (Fin 3) ℚ).val) *ᵥ
        (castMat ex2T.val *ᵥ x) := by
    calc castMat ex2T.val *ᵥ (ex2Mat n *ᵥ x)
        = (castMat ex2T.val * ex2Mat n *
            (castMat (ex2T⁻¹ : GL (Fin 3) ℚ).val * castMat ex2T.val)) *ᵥ x := by
            rw [hLT, mul_one, Matrix.mulVec_mulVec]
      _ = (castMat ex2T.val * ex2Mat n * castMat (ex2T⁻¹ : GL (Fin 3) ℚ).val) *ᵥ
            (castMat ex2T.val *ᵥ x) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hmul, ex2_conj_affine n, Matrix.smul_mulVec]
  refine smul_mem_coneB hinv_pos ?_
  refine ((mapsTo_coneB_iff_generators (by norm_num) (by norm_num) hv
    ((n : ℝ) • ex2B1 + ex2B0)).mpr fun S ↦ ?_) _ hx
  have hgen : ∀ (a b c : ℝ), coneBGen (5 / 3 : ℝ) ![1, 1, 1] S = ![a, b, c] →
      ((n : ℝ) • ex2B1 + ex2B0) *ᵥ ![a, b, c] ∈ coneB ((5 / 3 : ℝ) : WithTop ℝ) ![1, 1, 1] →
      ((n : ℝ) • ex2B1 + ex2B0) *ᵥ coneBGen (5 / 3 : ℝ) ![1, 1, 1] S ∈
        coneB ((5 / 3 : ℝ) : WithTop ℝ) ![1, 1, 1] := fun _ _ _ heq hm ↦ by rwa [heq]
  by_cases h0 : (0 : Fin 3) ∈ S.1 <;> by_cases h1 : (1 : Fin 3) ∈ S.1 <;>
    by_cases h2 : (2 : Fin 3) ∈ S.1
  · exfalso; apply S.2.2; ext j; fin_cases j <;> simp [h0, h1, h2]
  · refine hgen (5 / 3) (5 / 3) 1 (by ext j; fin_cases j <;> simp [coneBGen_apply, h0, h1, h2]) ?_
    rw [ex2_affine_mulVec]; exact ex2_mem_coneB_of_coords
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · refine hgen (5 / 3) 1 (5 / 3) (by ext j; fin_cases j <;> simp [coneBGen_apply, h0, h1, h2]) ?_
    rw [ex2_affine_mulVec]; exact ex2_mem_coneB_of_coords
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · refine hgen (5 / 3) 1 1 (by ext j; fin_cases j <;> simp [coneBGen_apply, h0, h1, h2]) ?_
    rw [ex2_affine_mulVec]; exact ex2_mem_coneB_of_coords
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · refine hgen 1 (5 / 3) (5 / 3) (by ext j; fin_cases j <;> simp [coneBGen_apply, h0, h1, h2]) ?_
    rw [ex2_affine_mulVec]; exact ex2_mem_coneB_of_coords
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · refine hgen 1 (5 / 3) 1 (by ext j; fin_cases j <;> simp [coneBGen_apply, h0, h1, h2]) ?_
    rw [ex2_affine_mulVec]; exact ex2_mem_coneB_of_coords
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · refine hgen 1 1 (5 / 3) (by ext j; fin_cases j <;> simp [coneBGen_apply, h0, h1, h2]) ?_
    rw [ex2_affine_mulVec]; exact ex2_mem_coneB_of_coords
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · exfalso
    obtain ⟨j, hj⟩ := S.2.1
    fin_cases j <;> simp_all

/-- **Six explicit linear inequalities of Example 2 (`main.tex:404-406`)**:
Every vector `x ∈ C_{5/3}(1)` satisfies all six cleared-denominator linear inequalities defining
`T x ∈ B_{5/3}(1)`. -/
theorem ex2_six_linear_inequalities {x : Fin 3 → ℝ}
    (hx : x ∈ coneC (castMat (ex2T⁻¹ : GL (Fin 3) ℚ).val) (castRadius ((5 / 3 : ℚ) : WithTop ℚ))
      (![1, 1, 1] : Fin 3 → ℝ)) :
    0 ≤ -666 * x 0 + 1595 * x 1 - 915 * x 2 ∧
    0 ≤ 918 * x 0 - 2253 * x 1 + 1349 * x 2 ∧
    0 ≤ -2538 * x 0 + 6303 * x 1 - 3709 * x 2 ∧
    0 ≤ 3258 * x 0 - 9335 * x 1 + 6245 * x 2 ∧
    0 ≤ 1422 * x 0 - 3317 * x 1 + 1951 * x 2 ∧
    0 ≤ 10386 * x 0 - 26651 * x 1 + 16433 * x 2 := by
  have hLT : castMat (ex2T⁻¹ : GL (Fin 3) ℚ).val * castMat ex2T.val = 1 := by
    rw [← castMat_mul, Units.inv_mul ex2T, castMat_one]
  have hRT : castMat ex2T.val * castMat (ex2T⁻¹ : GL (Fin 3) ℚ).val = 1 := by
    rw [← castMat_mul, Units.mul_inv ex2T, castMat_one]
  rw [mem_coneC_iff_mulVec_mem_coneB hLT hRT, castRadius_coe,
    show ((5 / 3 : ℚ) : ℝ) = (5 / 3 : ℝ) by norm_num, mem_coneB_coe] at hx
  have hle := hx.2
  have h10 := hle 1 0
  have h01 := hle 0 1
  have h20 := hle 2 0
  have h12 := hle 1 2
  have h21 := hle 2 1
  have h02 := hle 0 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, castMat_apply, ex2T]
    at h10 h01 h20 h12 h21 h02
  norm_num at h10 h01 h20 h12 h21 h02
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Tail positivity for Example 2 (`main.tex:364-408`)**: once `U_{3040} ∈ C_{5/3}(1)` (the
finite initialization step), the verified sanity check (`ex2_sanity_check`) and induction step
(`ex2_induction_step`) guarantee `U_n ∈ C_{5/3}(1) ⊆ ℝ_{>0}^3` for all `n ≥ 3040`. -/
theorem ex2_tail_positivity
    (hinit : matRecSeq ex2Mat ex2U₀ 3040 ∈
      coneC (castMat (ex2T⁻¹ : GL (Fin 3) ℚ).val) (castRadius ((5 / 3 : ℚ) : WithTop ℚ))
        (![1, 1, 1] : Fin 3 → ℝ))
    {n : ℕ} (hn : 3040 ≤ n) :
    VecPos (matRecSeq ex2Mat ex2U₀ n) := by
  have hmem : ∀ k : ℕ, matRecSeq ex2Mat ex2U₀ (3040 + k) ∈
      coneC (castMat (ex2T⁻¹ : GL (Fin 3) ℚ).val) (castRadius ((5 / 3 : ℚ) : WithTop ℚ))
        (![1, 1, 1] : Fin 3 → ℝ) := by
    intro k
    induction k with
    | zero => exact hinit
    | succ k ih =>
      rw [show 3040 + (k + 1) = (3040 + k) + 1 by omega, matRecSeq_succ]
      exact ex2_induction_step (by omega) _ ih
  rw [show n = 3040 + (n - 3040) by omega]
  exact ex2_sanity_check (hmem (n - 3040))

end Papers.arxiv_2306_05930
