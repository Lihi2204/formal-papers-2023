module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, Rishu Garg, "Some
   factorization results on polynomials having integer coefficients", arXiv:2311.15611,
   https://arxiv.org/abs/2311.15611, DOI: https://doi.org/10.1080/00927872.2023.2301530.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15611.PelletFactorization

/-!
# Dominant-Coefficient Corollaries and Alternating Geometric-Series Family

Scaling-parameter, leading-coefficient, and prime-power dominant-coefficient factorization
corollaries derived from `irredFactorCount_le_of_dominant_coeff_div`, concrete non-vacuity
witnesses, and the alternating geometric-series polynomial family `example4Poly` of
`arXiv:2311.15611v1` (`JSRG-2023v1.tex`, Section 2), isolated inside
`Papers.arxiv_2311_15611`.

## Main declarations

- `irredFactorCount_le_of_dominant_coeff_gamma`, `cor0_witness_irreducible`: scaling-parameter
  factorization bound ($\gamma \ge |f_m| / b$) and concrete irreducible cubic witness
  $1 + X + 47 X^2 + 2 X^3$ (with $\gamma = 3 > |a_m| = 2$).
- `irredFactorCount_le_of_dominant_coeff_leading`, `cor1_witness_irreducible`:
  leading-coefficient specialization ($b = |f_m| = 1 / \delta$) and concrete irreducible cubic
  witness $1 + X + 11 X^2 + 2 X^3$.
- `irredFactorCount_le_of_dominant_coeff_prime_pow`, `cor2_witness_irreducible`: prime-power
  dominant-coefficient criterion ($f_{j - 1} = p^s c_0$, $f_j = p^N c_1$) and concrete irreducible
  cubic witness $1 + 2 X + 48 X^2 + 2 X^3$.
- `example4Poly`, `example4Poly_def`, `example4_irredFactorCount_le`,
  `example4_witness_irreducible`: alternating geometric-series family, factorization bound, and
  irreducible cubic witness $1 + 3 X + 9 X^2 + X^3$.

## Source correspondence

Read against `arXiv:2311.15611v1` (`JSRG-2023v1.tex`):
- Section 2, `\label{cor:0}` (lines 153–159):
  `irredFactorCount_le_of_dominant_coeff_gamma` and `cor0_witness_irreducible`.
- Section 2, `\label{cor:1}` (lines 169–175):
  `irredFactorCount_le_of_dominant_coeff_leading` and `cor1_witness_irreducible`.
- Section 2, `\label{cor:2}` (lines 177–183):
  `irredFactorCount_le_of_dominant_coeff_prime_pow` and `cor2_witness_irreducible`.
- Section 2, `Example 4` (lines 221–230):
  `example4Poly`, `example4Poly_def`, `example4_irredFactorCount_le`, and
  `example4_witness_irreducible`.
-/

@[expose] public section

namespace Papers.arxiv_2311_15611

open Polynomial

section DominantCorollaries

/-- **Dominant-coefficient factorization criterion (scaling parameter $\gamma$)**: if
$f \in \mathbb{Z}[X]$ is primitive with $\deg f \le m$, $f(0) \neq 0$, $f_m \neq 0$, $b \ge 1$
divides $f_m$, $\gamma \ge |f_m| / b$, and
$$|f_j| > \sum_{0 \le i < j} |f_i| (b \gamma)^{j - i}
  + \sum_{j < i \le m} \frac{|f_i|}{|f_m|^{i - j}} \gamma^{i - j}$$
for some $j < m$, then $f$ has at most $m - j$ irreducible factors in $\mathbb{Z}[X]$; in
particular, if $j = m - 1$, then $f$ is irreducible. -/
theorem irredFactorCount_le_of_dominant_coeff_gamma {f : ℤ[X]} {m j : ℕ} {b : ℤ} {γ : ℝ}
    (hf_prim : f.IsPrimitive) (hjm : j < m) (hdeg : f.natDegree ≤ m)
    (hf0 : f.coeff 0 ≠ 0) (hfm : f.coeff m ≠ 0) (hb_pos : 1 ≤ b) (hb_dvd : b ∣ f.coeff m)
    (hγ : |(f.coeff m : ℝ)| / (b : ℝ) ≤ γ)
    (hdom :
      (∑ i ∈ Finset.range j, |(f.coeff i : ℝ)| * ((b : ℝ) * γ) ^ (j - i)) +
          ∑ i ∈ Finset.Ioc j m,
            |(f.coeff i : ℝ)| / |(f.coeff m : ℝ)| ^ (i - j) * γ ^ (i - j) <
        |(f.coeff j : ℝ)|) :
    f.irredFactorCount ≤ m - j ∧ (j = m - 1 → Irreducible f) := by
  have hb_real_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < b)
  have ham_pos : (0 : ℝ) < |(f.coeff m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hfm)
  have ham_le : |(f.coeff m : ℝ)| ≤ (b : ℝ) * γ := by
    rw [mul_comm]
    exact (div_le_iff₀ hb_real_pos).mp hγ
  have hδ : (1 : ℝ) / (b : ℝ) ≤ γ / |(f.coeff m : ℝ)| := by
    rw [div_le_div_iff₀ hb_real_pos ham_pos, one_mul]
    exact (div_le_iff₀ hb_real_pos).mp hγ
  have hdom' :
      (∑ i ∈ Finset.range j, |(f.coeff i : ℝ)| * |(f.coeff m : ℝ)| ^ (j - i)) +
          ∑ i ∈ Finset.Ioc j m, |(f.coeff i : ℝ)| * (γ / |(f.coeff m : ℝ)|) ^ (i - j) <
        |(f.coeff j : ℝ)| := by
    have hlow :
        ∑ i ∈ Finset.range j, |(f.coeff i : ℝ)| * |(f.coeff m : ℝ)| ^ (j - i) ≤
          ∑ i ∈ Finset.range j, |(f.coeff i : ℝ)| * ((b : ℝ) * γ) ^ (j - i) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ham_pos.le ham_le _) (abs_nonneg _)
    have hhigh :
        ∑ i ∈ Finset.Ioc j m, |(f.coeff i : ℝ)| * (γ / |(f.coeff m : ℝ)|) ^ (i - j) =
          ∑ i ∈ Finset.Ioc j m,
            |(f.coeff i : ℝ)| / |(f.coeff m : ℝ)| ^ (i - j) * γ ^ (i - j) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [div_pow]; ring
    linarith
  exact irredFactorCount_le_of_dominant_coeff_div hf_prim hjm hdeg hf0 hfm hb_pos hb_dvd hδ hdom'

private lemma cubic_one_spec (c₁ c₂ c₃ : ℤ) :
    let f : ℤ[X] := 1 + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3
    f.coeff 0 = 1 ∧ f.coeff 1 = c₁ ∧ f.coeff 2 = c₂ ∧ f.coeff 3 = c₃ ∧
      f.natDegree ≤ 3 ∧ f.IsPrimitive := by
  intro f
  have hf_eq : f = C 1 * X ^ 0 + C c₁ * X ^ 1 + C c₂ * X ^ 2 + C c₃ * X ^ 3 := by
    simp [f]
  have hc0 : f.coeff 0 = 1 := by
    rw [hf_eq]
    simp only [coeff_add, coeff_C_mul_X_pow]
    norm_num
  have hc1 : f.coeff 1 = c₁ := by
    rw [hf_eq]
    simp only [coeff_add, coeff_C_mul_X_pow]
    norm_num
  have hc2 : f.coeff 2 = c₂ := by
    rw [hf_eq]
    simp only [coeff_add, coeff_C_mul_X_pow]
    norm_num
  have hc3 : f.coeff 3 = c₃ := by
    rw [hf_eq]
    simp only [coeff_add, coeff_C_mul_X_pow]
    norm_num
  have hdeg : f.natDegree ≤ 3 := natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [hf_eq]
    simp only [coeff_add, coeff_C_mul_X_pow, ite_eq_right (show k ≠ 0 by omega),
      ite_eq_right (show k ≠ 1 by omega), ite_eq_right (show k ≠ 2 by omega),
      ite_eq_right (show k ≠ 3 by omega), add_zero]
  have hprim : f.IsPrimitive :=
    isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr ↦
      isUnit_of_dvd_one (by simpa [hc0] using (C_dvd_iff_dvd_coeff r f).mp hr 0)
  exact ⟨hc0, hc1, hc2, hc3, hdeg, hprim⟩

/-- Concrete joint non-vacuity witness for `irredFactorCount_le_of_dominant_coeff_gamma` (and
for `irredFactorCount_le_of_dominant_coeff_div` with $\delta = 3/2 > 1$):
$1 + X + 47 X^2 + 2 X^3 \in \mathbb{Z}[X]$ ($m = 3, j = 2, b = 2, \gamma = 3$) is irreducible. -/
theorem cor0_witness_irreducible :
    Irreducible (1 + X + 47 * X ^ 2 + 2 * X ^ 3 : ℤ[X]) := by
  let f : ℤ[X] := 1 + C 1 * X + C 47 * X ^ 2 + C 2 * X ^ 3
  have hf_def : f = 1 + X + 47 * X ^ 2 + 2 * X ^ 3 := by simp [f]
  rw [← hf_def]
  obtain ⟨hf_c0, hf_c1, hf_c2, hf_c3, hdeg, hf_prim⟩ := cubic_one_spec 1 47 2
  have hγ : |(f.coeff 3 : ℝ)| / ((2 : ℤ) : ℝ) ≤ (3 : ℝ) := by
    rw [hf_c3]
    norm_num
  have hdom :
      (∑ i ∈ Finset.range 2, |(f.coeff i : ℝ)| * (((2 : ℤ) : ℝ) * (3 : ℝ)) ^ (2 - i)) +
          ∑ i ∈ Finset.Ioc 2 3,
            |(f.coeff i : ℝ)| / |(f.coeff 3 : ℝ)| ^ (i - 2) * (3 : ℝ) ^ (i - 2) <
        |(f.coeff 2 : ℝ)| := by
    have hrange2 : Finset.range 2 = {0, 1} := by decide
    have hioc : Finset.Ioc 2 3 = {3} := by decide
    rw [hrange2, hioc, Finset.sum_pair (by decide), Finset.sum_singleton]
    rw [hf_c0, hf_c1, hf_c2, hf_c3]
    norm_num
  exact (irredFactorCount_le_of_dominant_coeff_gamma (m := 3) (j := 2) (b := 2) (γ := 3)
    hf_prim (by decide) hdeg (by rw [hf_c0]; decide) (by rw [hf_c3]; decide) (by decide)
    (by rw [hf_c3]) hγ hdom).2 (by decide)

/-- **Dominant-coefficient factorization criterion (leading-coefficient scaling)**: if
$f \in \mathbb{Z}[X]$ is primitive with $\deg f \le m$, $f(0) \neq 0$, $f_m \neq 0$, and
$$|f_j| > |f_{j + 1} / f_m| + \sum_{0 \le i < j} |f_i| |f_m|^{j - i}
  + \sum_{j + 1 < i \le m} \frac{|f_i|}{|f_m|^{i - j}}$$
for some $j < m$, then $f$ has at most $m - j$ irreducible factors in $\mathbb{Z}[X]$; in
particular, if $j = m - 1$, then $f$ is irreducible. -/
theorem irredFactorCount_le_of_dominant_coeff_leading {f : ℤ[X]} {m j : ℕ}
    (hf_prim : f.IsPrimitive) (hjm : j < m) (hdeg : f.natDegree ≤ m)
    (hf0 : f.coeff 0 ≠ 0) (hfm : f.coeff m ≠ 0)
    (hdom :
      |(f.coeff (j + 1) : ℝ) / (f.coeff m : ℝ)| +
          (∑ i ∈ Finset.range j, |(f.coeff i : ℝ)| * |(f.coeff m : ℝ)| ^ (j - i)) +
          ∑ i ∈ Finset.Ioc (j + 1) m, |(f.coeff i : ℝ)| / |(f.coeff m : ℝ)| ^ (i - j) <
        |(f.coeff j : ℝ)|) :
    f.irredFactorCount ≤ m - j ∧ (j = m - 1 → Irreducible f) := by
  set b : ℤ := |f.coeff m|
  have hb_pos : 1 ≤ b := Int.one_le_abs hfm
  have hb_dvd : b ∣ f.coeff m := by
    dsimp only [b]
    rcases le_or_gt 0 (f.coeff m) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_dvd]
  have hcast_b : (b : ℝ) = |(f.coeff m : ℝ)| := by simp [b, Int.cast_abs]
  have hδ : (1 : ℝ) / (b : ℝ) ≤ 1 / |(f.coeff m : ℝ)| := by rw [hcast_b]
  have hIoc_split : Finset.Ioc j m = insert (j + 1) (Finset.Ioc (j + 1) m) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hnot_mem : j + 1 ∉ Finset.Ioc (j + 1) m := by simp
  have hdom' :
      (∑ i ∈ Finset.range j, |(f.coeff i : ℝ)| * |(f.coeff m : ℝ)| ^ (j - i)) +
          ∑ i ∈ Finset.Ioc j m, |(f.coeff i : ℝ)| * (1 / |(f.coeff m : ℝ)|) ^ (i - j) <
        |(f.coeff j : ℝ)| := by
    rw [hIoc_split, Finset.sum_insert hnot_mem]
    simp only [Nat.add_sub_cancel_left, pow_one, one_div]
    have hsum_eq :
        ∑ i ∈ Finset.Ioc (j + 1) m, |(f.coeff i : ℝ)| * (|(f.coeff m : ℝ)|⁻¹) ^ (i - j) =
          ∑ i ∈ Finset.Ioc (j + 1) m, |(f.coeff i : ℝ)| / |(f.coeff m : ℝ)| ^ (i - j) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [inv_pow, div_eq_mul_inv]
    have hfirst : |(f.coeff (j + 1) : ℝ)| * |(f.coeff m : ℝ)|⁻¹ =
        |(f.coeff (j + 1) : ℝ) / (f.coeff m : ℝ)| := by
      rw [abs_div, div_eq_mul_inv]
    rw [hsum_eq, hfirst]
    linarith
  exact irredFactorCount_le_of_dominant_coeff_div hf_prim hjm hdeg hf0 hfm hb_pos hb_dvd hδ hdom'

/-- Concrete joint non-vacuity witness for `irredFactorCount_le_of_dominant_coeff_leading`:
$1 + X + 11 X^2 + 2 X^3 \in \mathbb{Z}[X]$ ($m = 3, j = 2$) is irreducible. -/
theorem cor1_witness_irreducible :
    Irreducible (1 + X + 11 * X ^ 2 + 2 * X ^ 3 : ℤ[X]) := by
  let f : ℤ[X] := 1 + C 1 * X + C 11 * X ^ 2 + C 2 * X ^ 3
  have hf_def : f = 1 + X + 11 * X ^ 2 + 2 * X ^ 3 := by simp [f]
  rw [← hf_def]
  obtain ⟨hf_c0, hf_c1, hf_c2, hf_c3, hdeg, hf_prim⟩ := cubic_one_spec 1 11 2
  have hdom :
      |(f.coeff (2 + 1) : ℝ) / (f.coeff 3 : ℝ)| +
          (∑ i ∈ Finset.range 2, |(f.coeff i : ℝ)| * |(f.coeff 3 : ℝ)| ^ (2 - i)) +
          ∑ i ∈ Finset.Ioc (2 + 1) 3, |(f.coeff i : ℝ)| / |(f.coeff 3 : ℝ)| ^ (i - 2) <
        |(f.coeff 2 : ℝ)| := by
    have hrange2 : Finset.range 2 = {0, 1} := by decide
    have hioc : Finset.Ioc 3 3 = ∅ := by decide
    rw [hrange2, hioc, Finset.sum_pair (by decide), Finset.sum_empty]
    rw [hf_c0, hf_c1, hf_c2, hf_c3]
    norm_num
  exact (irredFactorCount_le_of_dominant_coeff_leading (m := 3) (j := 2)
    hf_prim (by decide) hdeg (by rw [hf_c0]; decide) (by rw [hf_c3]; decide) hdom).2 (by decide)

/-- **Dominant-coefficient factorization criterion (prime-power form)**: if $f \in \mathbb{Z}[X]$ is
primitive with $\deg f \le m$, $f(0) \neq 0$, $f_m \neq 0$, $1 \le j \le m - 1$, $p$ is prime,
$f_{j - 1} = p^s c_0$, $f_j = p^N c_1$, and
$$p^N |c_1| > |f_m c_0| p^{2s}
  + \sum_{i = 2}^{j} |f_m^i f_{j - i}| p^{is}
  + \sum_{i = j + 1}^{m} \frac{|f_i|}{|f_m|^{i - j}},$$
then $f$ has at most $m - j$ irreducible factors in $\mathbb{Z}[X]$; in particular, if $j = m - 1$,
then $f$ is irreducible. -/
theorem irredFactorCount_le_of_dominant_coeff_prime_pow {f : ℤ[X]} {m j p N s : ℕ} {c₀ c₁ : ℤ}
    (hf_prim : f.IsPrimitive) (hp : p.Prime) (hj : 1 ≤ j) (hjm : j ≤ m - 1)
    (hdeg : f.natDegree ≤ m) (hf0 : f.coeff 0 ≠ 0) (hfm : f.coeff m ≠ 0)
    (hf_jm1 : f.coeff (j - 1) = (p : ℤ) ^ s * c₀) (hf_j : f.coeff j = (p : ℤ) ^ N * c₁)
    (hdom :
      |(f.coeff m : ℝ) * (c₀ : ℝ)| * (p : ℝ) ^ (2 * s) +
          (∑ i ∈ Finset.Icc 2 j,
            |(f.coeff m : ℝ) ^ i * (f.coeff (j - i) : ℝ)| * (p : ℝ) ^ (i * s)) +
          (∑ i ∈ Finset.Icc (j + 1) m, |(f.coeff i : ℝ)| / |(f.coeff m : ℝ)| ^ (i - j)) <
        (p : ℝ) ^ N * |(c₁ : ℝ)|) :
    f.irredFactorCount ≤ m - j ∧ (j = m - 1 → Irreducible f) := by
  have hjm_lt : j < m := by omega
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hj_split : Finset.range j = insert (j - 1) (Finset.range (j - 1)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  have hj_not : j - 1 ∉ Finset.range (j - 1) := by simp
  have hioc_split : Finset.Icc (j + 1) m = insert (j + 1) (Finset.Ioc (j + 1) m) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  have hi_not : j + 1 ∉ Finset.Ioc (j + 1) m := by simp
  have hterm_jm1 :
      |(f.coeff (j - 1) : ℝ)| * |(f.coeff m : ℝ)| ^ (j - (j - 1)) ≤
        |(f.coeff m : ℝ) * (c₀ : ℝ)| * (p : ℝ) ^ (2 * s) := by
    rw [show j - (j - 1) = 1 by omega, pow_one, hf_jm1]
    push_cast
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity)]
    have hpow : (p : ℝ) ^ s ≤ (p : ℝ) ^ (2 * s) :=
      pow_le_pow_right₀ hp1 (by omega)
    calc (p : ℝ) ^ s * |(c₀ : ℝ)| * |(f.coeff m : ℝ)|
        = |(f.coeff m : ℝ) * (c₀ : ℝ)| * (p : ℝ) ^ s := by rw [abs_mul]; ring
      _ ≤ |(f.coeff m : ℝ) * (c₀ : ℝ)| * (p : ℝ) ^ (2 * s) :=
          mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
  have hsum_low :
      ∑ k ∈ Finset.range (j - 1), |(f.coeff k : ℝ)| * |(f.coeff m : ℝ)| ^ (j - k) ≤
        ∑ i ∈ Finset.Icc 2 j,
          |(f.coeff m : ℝ) ^ i * (f.coeff (j - i) : ℝ)| * (p : ℝ) ^ (i * s) := by
    have hbij :
        ∑ k ∈ Finset.range (j - 1), |(f.coeff k : ℝ)| * |(f.coeff m : ℝ)| ^ (j - k) =
          ∑ i ∈ Finset.Icc 2 j, |(f.coeff m : ℝ) ^ i * (f.coeff (j - i) : ℝ)| := by
      refine Finset.sum_bij (fun k _ ↦ j - k) ?_ ?_ ?_ ?_
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := Finset.mem_range.mp hk₁
        have h2 := Finset.mem_range.mp hk₂
        omega
      · intro i hi
        have hi' := Finset.mem_Icc.mp hi
        refine ⟨j - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [show j - (j - k) = k by omega, abs_mul, abs_pow, mul_comm]
    rw [hbij]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hp1)
  have hfj_eq : |(f.coeff j : ℝ)| = (p : ℝ) ^ N * |(c₁ : ℝ)| := by
    rw [hf_j]
    push_cast
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity)]
  have hdom_cor1 :
      |(f.coeff (j + 1) : ℝ) / (f.coeff m : ℝ)| +
          (∑ i ∈ Finset.range j, |(f.coeff i : ℝ)| * |(f.coeff m : ℝ)| ^ (j - i)) +
          ∑ i ∈ Finset.Ioc (j + 1) m, |(f.coeff i : ℝ)| / |(f.coeff m : ℝ)| ^ (i - j) <
        |(f.coeff j : ℝ)| := by
    rw [hj_split, Finset.sum_insert hj_not]
    rw [hioc_split, Finset.sum_insert hi_not, Nat.add_sub_cancel_left, pow_one] at hdom
    have hfirst : |(f.coeff (j + 1) : ℝ) / (f.coeff m : ℝ)| =
        |(f.coeff (j + 1) : ℝ)| / |(f.coeff m : ℝ)| := abs_div _ _
    linarith [hterm_jm1, hsum_low, hfj_eq, hfirst]
  exact irredFactorCount_le_of_dominant_coeff_leading hf_prim hjm_lt hdeg hf0 hfm hdom_cor1

/-- Concrete joint non-vacuity witness for `irredFactorCount_le_of_dominant_coeff_prime_pow`:
$1 + 2 X + 48 X^2 + 2 X^3 \in \mathbb{Z}[X]$ ($m = 3, j = 2, p = 2, s = 1, N = 4, c_0 = 1,
c_1 = 3$) is irreducible. -/
theorem cor2_witness_irreducible :
    Irreducible (1 + 2 * X + 48 * X ^ 2 + 2 * X ^ 3 : ℤ[X]) := by
  let f : ℤ[X] := 1 + C 2 * X + C 48 * X ^ 2 + C 2 * X ^ 3
  have hf_def : f = 1 + 2 * X + 48 * X ^ 2 + 2 * X ^ 3 := by simp [f]
  rw [← hf_def]
  obtain ⟨hf_c0, hf_c1, hf_c2, hf_c3, hdeg, hf_prim⟩ := cubic_one_spec 2 48 2
  have hdom :
      |(f.coeff 3 : ℝ) * ((1 : ℤ) : ℝ)| * (2 : ℝ) ^ (2 * 1) +
          (∑ i ∈ Finset.Icc 2 2,
            |(f.coeff 3 : ℝ) ^ i * (f.coeff (2 - i) : ℝ)| * (2 : ℝ) ^ (i * 1)) +
          (∑ i ∈ Finset.Icc (2 + 1) 3, |(f.coeff i : ℝ)| / |(f.coeff 3 : ℝ)| ^ (i - 2)) <
        (2 : ℝ) ^ 4 * |((3 : ℤ) : ℝ)| := by
    have hicc1 : Finset.Icc 2 2 = {2} := by decide
    have hicc2 : Finset.Icc 3 3 = {3} := by decide
    rw [hicc1, hicc2, Finset.sum_singleton, Finset.sum_singleton]
    rw [hf_c0, hf_c3]
    norm_num
  exact (irredFactorCount_le_of_dominant_coeff_prime_pow (m := 3) (j := 2) (p := 2) (N := 4)
    (s := 1) (c₀ := 1) (c₁ := 3) hf_prim Nat.prime_two (by decide) (by decide) hdeg
    (by rw [hf_c0]; decide) (by rw [hf_c3]; decide) (by rw [hf_c1]; decide)
    (by rw [hf_c2]; decide) hdom).2 (by decide)

end DominantCorollaries

section Example4

/-- The polynomial
$P_4(X) = 1 + \sum_{i = 1}^{j - 1} \sigma(i) a^i X^i + \sigma(j) (a^j - b^j + 1) X^j
  + \sigma(m) b X^m$
in $\mathbb{Z}[X]$ with sign choices $\sigma : \mathbb{N} \to \mathbb{Z}$. -/
noncomputable def example4Poly (m j : ℕ) (a b : ℤ) (σ : ℕ → ℤ) : ℤ[X] :=
  1 + (∑ i ∈ Finset.Ico 1 j, C (σ i * a ^ i) * X ^ i) +
    C (σ j * (a ^ j - b ^ j + 1)) * X ^ j + C (σ m * b) * X ^ m

/-- Definitional unfolding of `example4Poly`. -/
theorem example4Poly_def (m j : ℕ) (a b : ℤ) (σ : ℕ → ℤ) :
    example4Poly m j a b σ =
      1 + (∑ i ∈ Finset.Ico 1 j, C (σ i * a ^ i) * X ^ i) +
        C (σ j * (a ^ j - b ^ j + 1)) * X ^ j + C (σ m * b) * X ^ m := rfl

private lemma coeff_example4Poly_zero {m j : ℕ} (hj : 1 ≤ j) (hjm : j < m) (a b : ℤ)
    (σ : ℕ → ℤ) : (example4Poly m j a b σ).coeff 0 = 1 := by
  rw [example4Poly_def, coeff_add, coeff_add, coeff_add, coeff_one, ite_eq_left rfl,
    finsetSum_coeff, coeff_C_mul_X_pow, coeff_C_mul_X_pow, ite_eq_right (by omega),
    ite_eq_right (by omega), add_zero, add_zero]
  have hsum0 : (∑ i ∈ Finset.Ico 1 j, (C (σ i * a ^ i) * X ^ i : ℤ[X]).coeff 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' := Finset.mem_Ico.mp hi
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  rw [hsum0, add_zero]

private lemma coeff_example4Poly_of_Ico {m j : ℕ} (hjm : j < m) (a b : ℤ) (σ : ℕ → ℤ)
    {k : ℕ} (hk : k ∈ Finset.Ico 1 j) :
    (example4Poly m j a b σ).coeff k = σ k * a ^ k := by
  have hk' := Finset.mem_Ico.mp hk
  rw [example4Poly_def, coeff_add, coeff_add, coeff_add, coeff_one, ite_eq_right (by omega),
    zero_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
    ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
  rw [Finset.sum_eq_single k]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro i _ hik
    rw [coeff_C_mul_X_pow, ite_eq_right hik.symm]
  · intro hk_not
    exact False.elim (hk_not hk)

private lemma coeff_example4Poly_j {m j : ℕ} (hj : 1 ≤ j) (hjm : j < m) (a b : ℤ)
    (σ : ℕ → ℤ) : (example4Poly m j a b σ).coeff j = σ j * (a ^ j - b ^ j + 1) := by
  rw [example4Poly_def, coeff_add, coeff_add, coeff_add, coeff_one, ite_eq_right (by omega),
    zero_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
    ite_eq_left rfl, ite_eq_right (by omega), add_zero]
  have hsum0 : (∑ i ∈ Finset.Ico 1 j, (C (σ i * a ^ i) * X ^ i : ℤ[X]).coeff j) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' := Finset.mem_Ico.mp hi
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  rw [hsum0, zero_add]

private lemma coeff_example4Poly_m {m j : ℕ} (hj : 1 ≤ j) (hjm : j < m) (a b : ℤ)
    (σ : ℕ → ℤ) : (example4Poly m j a b σ).coeff m = σ m * b := by
  rw [example4Poly_def, coeff_add, coeff_add, coeff_add, coeff_one, ite_eq_right (by omega),
    zero_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
    ite_eq_right (by omega), ite_eq_left rfl]
  have hsum0 : (∑ i ∈ Finset.Ico 1 j, (C (σ i * a ^ i) * X ^ i : ℤ[X]).coeff m) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' := Finset.mem_Ico.mp hi
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  rw [hsum0, zero_add, zero_add]

private lemma coeff_example4Poly_Ioo {m j : ℕ} (a b : ℤ) (σ : ℕ → ℤ) {k : ℕ}
    (hk1 : j < k) (hk2 : k < m) : (example4Poly m j a b σ).coeff k = 0 := by
  rw [example4Poly_def, coeff_add, coeff_add, coeff_add, coeff_one, ite_eq_right (by omega),
    zero_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
    ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' := Finset.mem_Ico.mp hi
  rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

private lemma natDegree_example4Poly_le {m j : ℕ} (hjm : j < m) (a b : ℤ)
    (σ : ℕ → ℤ) : (example4Poly m j a b σ).natDegree ≤ m := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [example4Poly_def, coeff_add, coeff_add, coeff_add, coeff_one, ite_eq_right (by omega),
    zero_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
    ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' := Finset.mem_Ico.mp hi
  rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

private lemma sub_mul_geom_pow_sum (a b : ℝ) (j : ℕ) :
    (a - b) * (∑ i ∈ Finset.range j, a ^ i * b ^ (j - 1 - i)) = a ^ j - b ^ j := by
  induction j with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hfactor : ∑ i ∈ Finset.range k, a ^ i * b ^ (k - i) =
          b * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik := Finset.mem_range.mp hi
        rw [show k - i = (k - 1 - i) + 1 by omega, pow_succ']
        ring
      rw [hfactor, mul_add, ← mul_assoc, mul_comm (a - b) b, mul_assoc, ih]
      ring

/-- For positive integers $b < a - b$, $1 \le j \le m - 1$, and sign function
$\sigma : \mathbb{N} \to \{1, -1\}$, `example4Poly m j a b σ` has at most $m - j$ irreducible
factors in $\mathbb{Z}[X]$; in particular, if $j = m - 1$, then it is irreducible. -/
theorem example4_irredFactorCount_le {m j : ℕ} {a b : ℤ} {σ : ℕ → ℤ}
    (hj : 1 ≤ j) (hjm : j ≤ m - 1) (hb : 1 ≤ b) (hab : b < a - b)
    (hσ : ∀ i : ℕ, σ i = 1 ∨ σ i = -1) :
    (example4Poly m j a b σ).irredFactorCount ≤ m - j ∧
      (j = m - 1 → Irreducible (example4Poly m j a b σ)) := by
  have hjm_lt : j < m := by omega
  have ha_pos : (0 : ℤ) < a := by omega
  have hσ_abs : ∀ i : ℕ, |(σ i : ℝ)| = 1 := fun i ↦ by
    rcases hσ i with h | h <;> simp [h]
  set f := example4Poly m j a b σ
  have hf_prim : f.IsPrimitive :=
    isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr ↦ by
      have hrd : r ∣ f.coeff 0 := (C_dvd_iff_dvd_coeff r f).mp hr 0
      rw [show f = example4Poly m j a b σ from rfl, coeff_example4Poly_zero hj hjm_lt] at hrd
      exact isUnit_of_dvd_one hrd
  have hdeg : f.natDegree ≤ m := natDegree_example4Poly_le hjm_lt a b σ
  have hf0 : f.coeff 0 ≠ 0 := by
    rw [coeff_example4Poly_zero hj hjm_lt]
    exact one_ne_zero
  have hfm : f.coeff m ≠ 0 := by
    rw [coeff_example4Poly_m hj hjm_lt]
    have hσm : σ m ≠ 0 := by rcases hσ m with h | h <;> simp [h]
    exact mul_ne_zero hσm (by omega)
  have hb_dvd : b ∣ f.coeff m := by
    rw [coeff_example4Poly_m hj hjm_lt]
    exact dvd_mul_left b _
  have hb_real_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < b)
  have ha_real_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hab_real : (b : ℝ) < (a : ℝ) - (b : ℝ) := by exact_mod_cast hab
  have hfm_abs : |(f.coeff m : ℝ)| = (b : ℝ) := by
    rw [coeff_example4Poly_m hj hjm_lt]
    push_cast
    rw [abs_mul, hσ_abs m, one_mul, abs_of_pos hb_real_pos]
  have hS_pos : 0 < ∑ i ∈ Finset.range j, (a : ℝ) ^ i * (b : ℝ) ^ (j - 1 - i) := by
    have hsplit : Finset.range j = insert 0 (Finset.Ico 1 j) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0not : (0 : ℕ) ∉ Finset.Ico 1 j := by simp
    rw [hsplit, Finset.sum_insert h0not, pow_zero, one_mul, Nat.sub_zero]
    have hnonneg : 0 ≤ ∑ i ∈ Finset.Ico 1 j, (a : ℝ) ^ i * (b : ℝ) ^ (j - 1 - i) :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    have hpow : 0 < (b : ℝ) ^ (j - 1) := pow_pos hb_real_pos _
    linarith
  have hlow : ∑ i ∈ Finset.range j, |(f.coeff i : ℝ)| * |(f.coeff m : ℝ)| ^ (j - i) <
      (a : ℝ) ^ j - (b : ℝ) ^ j := by
    have hsum_eq : ∑ i ∈ Finset.range j, |(f.coeff i : ℝ)| * |(f.coeff m : ℝ)| ^ (j - i) =
        (b : ℝ) * ∑ i ∈ Finset.range j, (a : ℝ) ^ i * (b : ℝ) ^ (j - 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij := Finset.mem_range.mp hi
      rw [hfm_abs]
      have hpow_b : (b : ℝ) ^ (j - i) = (b : ℝ) * (b : ℝ) ^ (j - 1 - i) := by
        conv_lhs => rw [show j - i = (j - 1 - i) + 1 by omega, pow_succ']
      rw [hpow_b]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [coeff_example4Poly_zero hj hjm_lt]
        simp
      · rw [coeff_example4Poly_of_Ico hjm_lt a b σ (Finset.mem_Ico.mpr ⟨hi0, hij⟩)]
        push_cast
        rw [abs_mul, abs_pow, hσ_abs i, one_mul, abs_of_pos ha_real_pos]
        ring
    rw [hsum_eq, ← sub_mul_geom_pow_sum (a : ℝ) (b : ℝ) j]
    exact mul_lt_mul_of_pos_right hab_real hS_pos
  have hhigh : ∑ i ∈ Finset.Ioc j m, |(f.coeff i : ℝ)| * (1 / (b : ℝ)) ^ (i - j) ≤ 1 := by
    have hioc_split : Finset.Ioc j m = insert m (Finset.Ioo j m) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]
      omega
    have hm_not : m ∉ Finset.Ioo j m := by simp
    have hzero : ∑ i ∈ Finset.Ioo j m, |(f.coeff i : ℝ)| * (1 / (b : ℝ)) ^ (i - j) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' := Finset.mem_Ioo.mp hi
      rw [coeff_example4Poly_Ioo a b σ hi'.1 hi'.2, Int.cast_zero, abs_zero, zero_mul]
    rw [hioc_split, Finset.sum_insert hm_not, hzero, add_zero, hfm_abs]
    have hpow_b : (b : ℝ) * (1 / (b : ℝ)) ^ (m - j) = (1 / (b : ℝ)) ^ (m - 1 - j) := by
      conv_lhs => rhs; rw [show m - j = (m - 1 - j) + 1 by omega, pow_succ']
      rw [← mul_assoc, mul_one_div_cancel hb_real_pos.ne', one_mul]
    rw [hpow_b]
    exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hb) hb_real_pos.le)
  have hfj : |(f.coeff j : ℝ)| = (a : ℝ) ^ j - (b : ℝ) ^ j + 1 := by
    have hba : b ≤ a := by omega
    have hnonneg : 0 ≤ (a : ℤ) ^ j - (b : ℤ) ^ j + 1 := by
      have hp : (b : ℤ) ^ j ≤ (a : ℤ) ^ j := pow_le_pow_left₀ (by omega) hba j
      omega
    rw [coeff_example4Poly_j hj hjm_lt]
    push_cast
    rw [abs_mul, hσ_abs j, one_mul, abs_of_nonneg (by exact_mod_cast hnonneg)]
  have hdom :
      (∑ i ∈ Finset.range j, |(f.coeff i : ℝ)| * |(f.coeff m : ℝ)| ^ (j - i)) +
          ∑ i ∈ Finset.Ioc j m, |(f.coeff i : ℝ)| * (1 / (b : ℝ)) ^ (i - j) <
        |(f.coeff j : ℝ)| := by
    linarith
  exact irredFactorCount_le_of_dominant_coeff_div hf_prim hjm_lt hdeg hf0 hfm hb hb_dvd le_rfl hdom

/-- Concrete joint non-vacuity witness for `example4_irredFactorCount_le`:
$1 + 3 X + 9 X^2 + X^3 \in \mathbb{Z}[X]$ ($m = 3, j = 2, a = 3, b = 1$) is irreducible. -/
theorem example4_witness_irreducible : Irreducible (1 + 3 * X + 9 * X ^ 2 + X ^ 3 : ℤ[X]) := by
  have heq : example4Poly 3 2 3 1 (fun _ ↦ 1) = 1 + 3 * X + 9 * X ^ 2 + X ^ 3 := by
    rw [example4Poly_def]
    have hico : Finset.Ico 1 2 = {1} := by decide
    rw [hico, Finset.sum_singleton]
    norm_num
  rw [← heq]
  exact (example4_irredFactorCount_le (m := 3) (j := 2) (a := 3) (b := 1) (σ := fun _ ↦ 1)
    (by decide) (by decide) le_rfl (by decide) (fun _ ↦ Or.inl rfl)).2 (by decide)

end Example4

end Papers.arxiv_2311_15611
