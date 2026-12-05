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

public import Papers.arxiv_2311_15611.DiskFactorization

/-!
# Coefficient-Dominated Disk Factorization Examples

Root-exclusion criteria, errata counterexamples and sharp repairs, and automatic primitivity
deduction for the constant-term and leading-coefficient dominated polynomial families of
`arXiv:2311.15611v1` (`JSRG-2023v1.tex`, Section 2), isolated
inside `Papers.arxiv_2311_15611`.

## Main declarations

- `example2_norm_gt_of_aeval_eq_zero`, `example2_counterexample_not_irreducible_k_one`,
  `example2_counterexample_not_irreducible_k_ge_two`,
  `example2_counterexample_irredFactorCount_gt_two`, `example2_irreducible_of_k_eq_one`,
  `example2_irredFactorCount_le`, `example2_witness_irreducible`:
  root exclusion, three source discrepancy disproofs, sharp repairs, and irreducible witness
  $4 + X + X^2$ for the constant-term polynomial family.
- `example3_norm_gt_of_aeval_eq_zero`, `example3_irredFactorCount_le`,
  `example3_witness_irreducible`:
  root exclusion, factorization bound with automatic primitivity, and composite-$a_0$ witness
  $9 + X + 4 X^2$ for the leading-coefficient polynomial family.

## Source correspondence

Read against `arXiv:2311.15611v1` (`JSRG-2023v1.tex`):
- Section 2, `Example 2` (lines 192–209):
  `example2_norm_gt_of_aeval_eq_zero`, `example2_counterexample_not_irreducible_k_one`,
  `example2_counterexample_not_irreducible_k_ge_two`,
  `example2_counterexample_irredFactorCount_gt_two`, `example2_irreducible_of_k_eq_one`,
  `example2_irredFactorCount_le`, `example2_witness_irreducible`.
- Section 2, `Example 3` (lines 210–220):
  `example3_norm_gt_of_aeval_eq_zero`, `example3_irredFactorCount_le`,
  `example3_witness_irreducible`.
-/

@[expose] public section

namespace Papers.arxiv_2311_15611

open Polynomial

section Examples2And3

private lemma norm_gt_of_coeff_zero_gt_sum {f : ℤ[X]} {m : ℕ} {d : ℝ} (hm : 1 ≤ m)
    (hdeg : f.natDegree ≤ m)
    (hbound : ∀ i ∈ Finset.Icc 1 m, (m : ℝ) * (|(f.coeff i : ℝ)| * d ^ i) < |(f.coeff 0 : ℝ)|)
    {z : ℂ} (hz : aeval z f = 0) : d < ‖z‖ := by
  by_contra! hle
  have hsum : aeval z f = ∑ i ∈ Finset.range (m + 1), (f.coeff i : ℂ) * z ^ i := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hsplit : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot0 : (0 : ℕ) ∉ Finset.Icc 1 m := by simp
  rw [hsplit, Finset.sum_insert hnot0, pow_zero, mul_one, hz] at hsum
  have hneg : -(f.coeff 0 : ℂ) = ∑ i ∈ Finset.Icc 1 m, (f.coeff i : ℂ) * z ^ i :=
    eq_neg_of_add_eq_zero_right hsum.symm |>.symm
  have hle_sum : |(f.coeff 0 : ℝ)| ≤ ∑ i ∈ Finset.Icc 1 m, |(f.coeff i : ℝ)| * d ^ i := by
    have hnorm : |(f.coeff 0 : ℝ)| = ‖-(f.coeff 0 : ℂ)‖ := by
      rw [norm_neg, Complex.norm_intCast]
    rw [hnorm, hneg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, Complex.norm_intCast, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hle i) (abs_nonneg _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hne_icc : (Finset.Icc 1 m).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  have hlt_sum :
      ∑ i ∈ Finset.Icc 1 m, (m : ℝ) * (|(f.coeff i : ℝ)| * d ^ i) <
        ∑ _i ∈ Finset.Icc 1 m, |(f.coeff 0 : ℝ)| :=
    Finset.sum_lt_sum_of_nonempty hne_icc hbound
  rw [← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    show m + 1 - 1 = m by omega, nsmul_eq_mul] at hlt_sum
  have hstrict := lt_of_mul_lt_mul_left hlt_sum hm_pos.le
  linarith

/-- **Root exclusion for constant-term dominated polynomials**: if $\deg f \le m$, $m, d \ge 1$,
$f_0 = \pm p^k d$, and $m |f_i| d^{i - 1} < p^k$ for all $1 \le i \le m$, then every complex
root $z$ of $f$ satisfies $\|z\| > d$. -/
theorem example2_norm_gt_of_aeval_eq_zero {f : ℤ[X]} {p k d m : ℕ} {s : ℤ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hs : s = 1 ∨ s = -1)
    (hf0 : f.coeff 0 = s * ((p : ℤ) ^ k * d)) (hdeg : f.natDegree ≤ m)
    (hbound : ∀ i ∈ Finset.Icc 1 m, (m : ℤ) * (|f.coeff i| * (d : ℤ) ^ (i - 1)) < (p : ℤ) ^ k)
    {z : ℂ} (hz : aeval z f = 0) : (d : ℝ) < ‖z‖ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hfa0 : |(f.coeff 0 : ℝ)| = (p : ℝ) ^ k * (d : ℝ) := by
    have h1 : |(f.coeff 0 : ℤ)| = (p : ℤ) ^ k * d := by
      rw [hf0, abs_mul]
      have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> decide
      have hrhs : (0 : ℤ) ≤ (p : ℤ) ^ k * d := by positivity
      rw [hs1, one_mul, abs_of_nonneg hrhs]
    have hcast : |(f.coeff 0 : ℝ)| = ((|f.coeff 0| : ℤ) : ℝ) := by
      rw [Int.cast_abs]
    rw [hcast, h1]
    push_cast
    rfl
  refine norm_gt_of_coeff_zero_gt_sum hm hdeg (fun i hi ↦ ?_) hz
  have hi_pos : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hi_eq : (d : ℝ) ^ i = (d : ℝ) ^ (i - 1) * (d : ℝ) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
  have hbi : (m : ℝ) * (|(f.coeff i : ℝ)| * (d : ℝ) ^ (i - 1)) < (p : ℝ) ^ k := by
    exact_mod_cast hbound i hi
  calc (m : ℝ) * (|(f.coeff i : ℝ)| * (d : ℝ) ^ i)
      = ((m : ℝ) * (|(f.coeff i : ℝ)| * (d : ℝ) ^ (i - 1))) * (d : ℝ) := by rw [hi_eq]; ring
    _ < (p : ℝ) ^ k * (d : ℝ) := mul_lt_mul_of_pos_right hbi hd_pos
    _ = |(f.coeff 0 : ℝ)| := hfa0.symm

/-- **Erratum counterexample (missing primitivity when $k = 1$)**: the polynomial
$57 + 3 X + 3 X^2 \in \mathbb{Z}[X]$ satisfies $f_0 = 19^1 \cdot 3$ ($p = 19$ prime, $19 \nmid 3$),
$2 \max\{|3|, |3| \cdot 3\} = 18 < 19$, and all roots lie strictly outside $|z| \le 3$, yet
$57 + 3 X + 3 X^2 = 3 (19 + X + X^2)$ is reducible in $\mathbb{Z}[X]$. -/
theorem example2_counterexample_not_irreducible_k_one :
    ∃ (f : ℤ[X]) (p k d m : ℕ) (s : ℤ),
      p.Prime ∧ k = 1 ∧ 1 ≤ d ∧ ¬ p ∣ d ∧ 2 ≤ m ∧ (s = 1 ∨ s = -1) ∧
      f.coeff 0 = s * ((p : ℤ) ^ k * d) ∧ f.natDegree ≤ m ∧ f.coeff m ≠ 0 ∧
      (∃ j ∈ Finset.Icc 1 m, ¬ (p : ℤ) ∣ f.coeff j) ∧
      (∀ i ∈ Finset.Icc 1 m, (m : ℤ) * (|f.coeff i| * (d : ℤ) ^ (i - 1)) < (p : ℤ) ^ k) ∧
      (∀ z : ℂ, aeval z f = 0 → (d : ℝ) < ‖z‖) ∧
      ¬ Irreducible f := by
  let f : ℤ[X] := C 57 * X ^ 0 + C 3 * X ^ 1 + C 3 * X ^ 2
  have hf_c0 : f.coeff 0 = 57 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c1 : f.coeff 1 = 3 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c2 : f.coeff 2 = 3 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_above : ∀ i > 2, f.coeff i = 0 := fun i hi ↦ by
    simp only [f, coeff_add, coeff_C_mul_X_pow, ite_eq_right (show i ≠ 0 by omega),
      ite_eq_right (show i ≠ 1 by omega), ite_eq_right (show i ≠ 2 by omega), add_zero]
  have hdeg : f.natDegree ≤ 2 := natDegree_le_iff_coeff_eq_zero.mpr hf_above
  have hbound : ∀ i ∈ Finset.Icc 1 2, (2 : ℤ) * (|f.coeff i| * (3 : ℤ) ^ (i - 1)) < (19 : ℕ) ^ 1 :=
    fun i hi ↦ by
      rcases Finset.mem_Icc.mp hi with ⟨_, _⟩
      interval_cases i <;> simp [hf_c1, hf_c2]
  have hnot_irr : ¬ Irreducible f := by
    intro hirr
    let q : ℤ[X] := C 19 * X ^ 0 + C 1 * X ^ 1 + C 1 * X ^ 2
    have hmul : f = C 3 * q := by
      dsimp only [f, q]
      simp only [pow_zero, mul_one, pow_one, map_one, map_ofNat]
      ring
    rcases hirr.isUnit_or_isUnit hmul with hu3 | huq
    · rcases isUnit_int_poly_iff.mp hu3 with h | h <;>
        have hc := congrArg (fun u : ℤ[X] ↦ u.coeff 0) h <;> simp at hc
    · have hqc2 : q.coeff 2 = 1 := by simp only [q, coeff_add, coeff_C_mul_X_pow]; decide
      have hqdeg : q.natDegree = 0 := natDegree_eq_zero_of_isUnit huq
      have h2le : 2 ≤ q.natDegree := le_natDegree_of_ne_zero (by omega)
      omega
  refine ⟨f, 19, 1, 3, 2, 1, by decide, rfl, by decide, by decide, le_rfl, Or.inl rfl, ?_, hdeg,
    by simp [hf_c2], ⟨2, by decide, by simp [hf_c2]⟩, hbound,
    fun z hz ↦ example2_norm_gt_of_aeval_eq_zero (by decide) (by decide) (Or.inl rfl)
      (by simp [hf_c0]) hdeg hbound hz, hnot_irr⟩
  simp [hf_c0]

/-- **Erratum counterexample (missing primitivity when $k \ge 2$ and $p \nmid a_1$)**: the
polynomial $96 + 3 X + 3 X^2 \in \mathbb{Z}[X]$ satisfies $f_0 = 2^5 \cdot 3$ ($p = 2$ prime,
$2 \nmid 3$), $2 \max\{|3|, |3| \cdot 3\} = 18 < 32$, $2 \nmid f_1$, and all roots lie strictly
outside $|z| \le 3$, yet $96 + 3 X + 3 X^2 = 3 (32 + X + X^2)$ is reducible in $\mathbb{Z}[X]$. -/
theorem example2_counterexample_not_irreducible_k_ge_two :
    ∃ (f : ℤ[X]) (p k d m : ℕ) (s : ℤ),
      p.Prime ∧ 2 ≤ k ∧ 1 ≤ d ∧ ¬ p ∣ d ∧ 2 ≤ m ∧ (s = 1 ∨ s = -1) ∧
      f.coeff 0 = s * ((p : ℤ) ^ k * d) ∧ f.natDegree ≤ m ∧ f.coeff m ≠ 0 ∧
      (∀ i ∈ Finset.Icc 1 m, (m : ℤ) * (|f.coeff i| * (d : ℤ) ^ (i - 1)) < (p : ℤ) ^ k) ∧
      (∀ z : ℂ, aeval z f = 0 → (d : ℝ) < ‖z‖) ∧
      ¬ (p : ℤ) ∣ f.coeff 1 ∧ ¬ Irreducible f := by
  let f : ℤ[X] := C 96 * X ^ 0 + C 3 * X ^ 1 + C 3 * X ^ 2
  have hf_c0 : f.coeff 0 = 96 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c1 : f.coeff 1 = 3 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c2 : f.coeff 2 = 3 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_above : ∀ i > 2, f.coeff i = 0 := fun i hi ↦ by
    simp only [f, coeff_add, coeff_C_mul_X_pow, ite_eq_right (show i ≠ 0 by omega),
      ite_eq_right (show i ≠ 1 by omega), ite_eq_right (show i ≠ 2 by omega), add_zero]
  have hdeg : f.natDegree ≤ 2 := natDegree_le_iff_coeff_eq_zero.mpr hf_above
  have hbound : ∀ i ∈ Finset.Icc 1 2, (2 : ℤ) * (|f.coeff i| * (3 : ℤ) ^ (i - 1)) < (2 : ℕ) ^ 5 :=
    fun i hi ↦ by
      rcases Finset.mem_Icc.mp hi with ⟨_, _⟩
      interval_cases i <;> simp [hf_c1, hf_c2]
  have hnot_irr : ¬ Irreducible f := by
    intro hirr
    let q : ℤ[X] := C 32 * X ^ 0 + C 1 * X ^ 1 + C 1 * X ^ 2
    have hmul : f = C 3 * q := by
      dsimp only [f, q]
      simp only [pow_zero, mul_one, pow_one, map_one, map_ofNat]
      ring
    rcases hirr.isUnit_or_isUnit hmul with hu3 | huq
    · rcases isUnit_int_poly_iff.mp hu3 with h | h <;>
        have hc := congrArg (fun u : ℤ[X] ↦ u.coeff 0) h <;> simp at hc
    · have hqc2 : q.coeff 2 = 1 := by simp only [q, coeff_add, coeff_C_mul_X_pow]; decide
      have hqdeg : q.natDegree = 0 := natDegree_eq_zero_of_isUnit huq
      have h2le : 2 ≤ q.natDegree := le_natDegree_of_ne_zero (by omega)
      omega
  refine ⟨f, 2, 5, 3, 2, 1, Nat.prime_two, by decide, by decide, by decide, le_rfl, Or.inl rfl,
    ?_, hdeg, by simp [hf_c2], hbound,
    fun z hz ↦ example2_norm_gt_of_aeval_eq_zero (by decide) (by decide)
      (Or.inl rfl) (by simp [hf_c0]) hdeg hbound hz, by simp [hf_c1], hnot_irr⟩
  simp [hf_c0]

/-- **Erratum counterexample ($\min(2, j)$ misprint for $\min(k, j)$)**: the primitive polynomial
$(X - 16)^3 \in \mathbb{Z}[X]$ satisfies $f_0 = -2^{12} \cdot 1$, $3 \max_{1 \le i \le 3} |a_i| =
2304 < 4096 = 2^{12}$, all roots equal $16$ with $\|16\| > 1$, and $2 \nmid f_3 = 1$
($j = 3 \ge 2$), yet its irreducible factor count in $\mathbb{Z}[X]$ is $3 > 2 = \min(2, 3)$
(consistent with the corrected bound $\min(12, 3) = 3$). -/
theorem example2_counterexample_irredFactorCount_gt_two :
    ∃ (f : ℤ[X]) (p k d m j : ℕ) (s : ℤ),
      f.IsPrimitive ∧ p.Prime ∧ 2 ≤ k ∧ 1 ≤ d ∧ ¬ p ∣ d ∧ 2 ≤ m ∧ 2 ≤ j ∧ j ≤ m ∧
      (s = 1 ∨ s = -1) ∧ f.coeff 0 = s * ((p : ℤ) ^ k * d) ∧ f.natDegree ≤ m ∧ f.coeff m ≠ 0 ∧
      (∀ i ∈ Finset.Icc 1 m, (m : ℤ) * (|f.coeff i| * (d : ℤ) ^ (i - 1)) < (p : ℤ) ^ k) ∧
      (∀ z : ℂ, aeval z f = 0 → (d : ℝ) < ‖z‖) ∧
      ¬ (p : ℤ) ∣ f.coeff j ∧ min 2 j < f.irredFactorCount := by
  let u : ℤ[X] := X - C 16
  let f : ℤ[X] := u ^ 3
  let g : ℤ[X] := C (-4096) * X ^ 0 + C 768 * X ^ 1 + C (-48) * X ^ 2 + C 1 * X ^ 3
  have hfg : f = g := by
    dsimp only [f, u, g]
    simp only [map_neg, map_one, map_ofNat, pow_zero, mul_one, pow_one]
    ring
  have hf_c0 : f.coeff 0 = -4096 := by
    rw [hfg]; simp only [g, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c1 : f.coeff 1 = 768 := by
    rw [hfg]; simp only [g, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c2 : f.coeff 2 = -48 := by
    rw [hfg]; simp only [g, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c3 : f.coeff 3 = 1 := by
    rw [hfg]; simp only [g, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_above : ∀ i > 3, f.coeff i = 0 := fun i hi ↦ by
    rw [hfg]
    simp only [g, coeff_add, coeff_C_mul_X_pow, ite_eq_right (show i ≠ 0 by omega),
      ite_eq_right (show i ≠ 1 by omega), ite_eq_right (show i ≠ 2 by omega),
      ite_eq_right (show i ≠ 3 by omega), add_zero]
  have hdeg : f.natDegree ≤ 3 := natDegree_le_iff_coeff_eq_zero.mpr hf_above
  have hf_prim : f.IsPrimitive := (monic_X_sub_C (16 : ℤ)).pow 3 |>.isPrimitive
  have hbound :
      ∀ i ∈ Finset.Icc 1 3, (3 : ℤ) * (|f.coeff i| * (1 : ℤ) ^ (i - 1)) < (2 : ℕ) ^ 12 :=
    fun i hi ↦ by
      rcases Finset.mem_Icc.mp hi with ⟨_, _⟩
      interval_cases i <;> simp [hf_c1, hf_c2, hf_c3]
  have hu_irr : Irreducible u := by
    have hu_monic : u.Monic := monic_X_sub_C 16
    have hu_deg : u.natDegree = 1 := natDegree_X_sub_C 16
    refine irreducible_of_isPrimitive_of_min_natDegree_eq_zero hu_monic.isPrimitive ?_
        fun a b hmul ↦ ?_
    · intro hunit
      have := natDegree_eq_zero_of_isUnit hunit
      omega
    · have ha0 : a ≠ 0 := left_ne_zero_of_mul (hmul ▸ hu_monic.ne_zero)
      have hb0 : b ≠ 0 := right_ne_zero_of_mul (hmul ▸ hu_monic.ne_zero)
      have hab := natDegree_mul ha0 hb0
      rw [← hmul, hu_deg] at hab
      omega
  have hcount : f.irredFactorCount = 3 := by
    rw [show f = u ^ 3 from rfl, irredFactorCount_pow, irredFactorCount_of_irreducible hu_irr,
      mul_one]
  refine ⟨f, 2, 12, 1, 3, 3, -1, hf_prim, Nat.prime_two, by decide, le_rfl, by decide, by decide,
    by decide, le_rfl, Or.inr rfl, ?_, hdeg, by simp [hf_c3], hbound,
    fun z hz ↦ example2_norm_gt_of_aeval_eq_zero (by decide) le_rfl (Or.inr rfl)
      (by simp [hf_c0]) hdeg hbound hz, by simp [hf_c3], by rw [hcount]; decide⟩
  simp [hf_c0]

/-- **Repaired constant-term dominated irreducibility criterion ($k = 1$)**: if
$f \in \mathbb{Z}[X]$ is primitive of degree at most $m \ge 1$, $f_0 = \pm p d$ with $p$ prime and
$p \nmid d$, $d \ge 1$, and $m |f_i| d^{i - 1} < p$ for all $1 \le i \le m$, then $f$ is irreducible
in $\mathbb{Z}[X]$. -/
theorem example2_irreducible_of_k_eq_one {f : ℤ[X]} {p d m : ℕ} {s : ℤ}
    (hf_prim : f.IsPrimitive) (hp : p.Prime) (hm : 1 ≤ m) (hd : 1 ≤ d) (hpd : ¬ p ∣ d)
    (hs : s = 1 ∨ s = -1) (hf0 : f.coeff 0 = s * ((p : ℤ) ^ 1 * d))
    (hdeg : f.natDegree ≤ m)
    (hbound : ∀ i ∈ Finset.Icc 1 m, (m : ℤ) * (|f.coeff i| * (d : ℤ) ^ (i - 1)) < (p : ℤ) ^ 1) :
    Irreducible f := by
  have hex : ∃ j ∈ Finset.Icc 1 m, ¬ (p : ℤ) ∣ f.coeff j := by
    by_contra! hall
    have hall_coeff : ∀ i : ℕ, (p : ℤ) ∣ f.coeff i := fun i ↦ by
      rcases lt_trichotomy i 1 with hi0 | rfl | _
      · have : i = 0 := by omega
        subst this
        rw [hf0, pow_one]
        exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      · exact hall 1 (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)
      · by_cases him : i ≤ m
        · exact hall i (Finset.mem_Icc.mpr ⟨by omega, him⟩)
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (Nat.lt_of_not_le him))]
          exact dvd_zero _
    have hc_dvd : C (p : ℤ) ∣ f := (C_dvd_iff_dvd_coeff _ _).mpr hall_coeff
    have hpu : IsUnit (p : ℤ) := isPrimitive_iff_isUnit_of_C_dvd.mp hf_prim _ hc_dvd
    rcases Int.isUnit_iff.mp hpu with hp1 | hp1 <;> have := hp.two_le <;> omega
  obtain ⟨j, hj_mem, hpj⟩ := hex
  have hj : 1 ≤ j := (Finset.mem_Icc.mp hj_mem).1
  have hroots : ∀ z : ℂ, aeval z f = 0 → (d : ℝ) < ‖z‖ := fun _ hz ↦
    example2_norm_gt_of_aeval_eq_zero hm hd hs hf0 hdeg hbound hz
  exact (irredFactorCount_le_of_coeff_zero_prime_pow hf_prim hp hd hpd hj hs hf0 hroots hpj).2
    (Or.inl rfl)

/-- **Repaired constant-term dominated factorization criterion**: if $f \in \mathbb{Z}[X]$ is
primitive of degree at most $m \ge 1$, $f_0 = \pm p^k d$ ($p$ prime, $d \ge 1$, $p \nmid d$),
$m |f_i| d^{i - 1} < p^k$ for all $1 \le i \le m$, and $p \nmid f_j$ for some $j \ge 1$, then $f$
has at most $\min(k, j)$ irreducible factors in $\mathbb{Z}[X]$; in particular, if $k = 1$ or
$j = 1$, then $f$ is irreducible. -/
theorem example2_irredFactorCount_le {f : ℤ[X]} {p k d m j : ℕ} {s : ℤ}
    (hf_prim : f.IsPrimitive) (hp : p.Prime) (hm : 1 ≤ m) (hd : 1 ≤ d) (hpd : ¬ p ∣ d)
    (hj : 1 ≤ j) (hs : s = 1 ∨ s = -1) (hf0 : f.coeff 0 = s * ((p : ℤ) ^ k * d))
    (hdeg : f.natDegree ≤ m)
    (hbound : ∀ i ∈ Finset.Icc 1 m, (m : ℤ) * (|f.coeff i| * (d : ℤ) ^ (i - 1)) < (p : ℤ) ^ k)
    (hpj : ¬ (p : ℤ) ∣ f.coeff j) :
    f.irredFactorCount ≤ min k j ∧ ((k = 1 ∨ j = 1) → Irreducible f) := by
  have hroots : ∀ z : ℂ, aeval z f = 0 → (d : ℝ) < ‖z‖ := fun _ hz ↦
    example2_norm_gt_of_aeval_eq_zero hm hd hs hf0 hdeg hbound hz
  exact irredFactorCount_le_of_coeff_zero_prime_pow hf_prim hp hd hpd hj hs hf0 hroots hpj

/-- Concrete joint non-vacuity witness for `example2_irredFactorCount_le` in the
$k \ge 2$, $j = 1$ branch: $4 + X + X^2 \in \mathbb{Z}[X]$ is irreducible. -/
theorem example2_witness_irreducible : Irreducible (4 + X + X ^ 2 : ℤ[X]) := by
  let f : ℤ[X] := C 4 * X ^ 0 + C 1 * X ^ 1 + C 1 * X ^ 2
  have hf_def : f = 4 + X + X ^ 2 := by simp [f]
  rw [← hf_def]
  have hf_c0 : f.coeff 0 = 4 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c1 : f.coeff 1 = 1 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c2 : f.coeff 2 = 1 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_above : ∀ k > 2, f.coeff k = 0 := fun k hk ↦ by
    simp only [f, coeff_add, coeff_C_mul_X_pow, ite_eq_right (show k ≠ 0 by omega),
      ite_eq_right (show k ≠ 1 by omega), ite_eq_right (show k ≠ 2 by omega), add_zero]
  have hdeg : f.natDegree ≤ 2 := natDegree_le_iff_coeff_eq_zero.mpr hf_above
  have hdeg2 : f.natDegree = 2 := natDegree_eq_of_le_of_coeff_ne_zero hdeg (by omega)
  have hf_monic : f.Monic := by rw [Monic, leadingCoeff, hdeg2, hf_c2]
  have hbound : ∀ i ∈ Finset.Icc 1 2, (2 : ℤ) * (|f.coeff i| * (1 : ℤ) ^ (i - 1)) < (2 : ℕ) ^ 2 :=
    fun i hi ↦ by
      rcases Finset.mem_Icc.mp hi with ⟨_, _⟩
      interval_cases i <;> simp [hf_c1, hf_c2]
  exact (example2_irredFactorCount_le (p := 2) (k := 2) (d := 1) (m := 2) (j := 1) (s := 1)
    hf_monic.isPrimitive Nat.prime_two (by decide) le_rfl (by decide) le_rfl (Or.inl rfl)
    (by simp [hf_c0]) hdeg hbound (by simp [hf_c1])).2 (Or.inr rfl)

/-- **Root exclusion for constant-term dominated leading-prime-power polynomials**: if
$\deg f \le m$, $m, d \ge 1$, $f_m = \pm p^k d$, $m |f_i| d^i < |f_0|$ for all $1 \le i \le m - 1$,
and $m p^k d^{m + 1} < |f_0|$, then every complex root $z$ of $f$ satisfies $\|z\| > d$. -/
theorem example3_norm_gt_of_aeval_eq_zero {f : ℤ[X]} {p k d m : ℕ} {s : ℤ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hs : s = 1 ∨ s = -1)
    (hdeg : f.natDegree ≤ m) (hfm : f.coeff m = s * ((p : ℤ) ^ k * d))
    (hbound_mid : ∀ i ∈ Finset.Icc 1 (m - 1), (m : ℤ) * (|f.coeff i| * (d : ℤ) ^ i) < |f.coeff 0|)
    (hbound_lead : (m : ℤ) * ((p : ℤ) ^ k * (d : ℤ) ^ (m + 1)) < |f.coeff 0|)
    {z : ℂ} (hz : aeval z f = 0) : (d : ℝ) < ‖z‖ := by
  refine norm_gt_of_coeff_zero_gt_sum hm hdeg (fun i hi ↦ ?_) hz
  have hi' := Finset.mem_Icc.mp hi
  rcases lt_or_eq_of_le hi'.2 with him | him
  · exact_mod_cast hbound_mid i (Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩)
  · rw [him]
    have hfa_m : |(f.coeff m : ℝ)| = (p : ℝ) ^ k * (d : ℝ) := by
      have h1 : |f.coeff m| = (p : ℤ) ^ k * d := by
        rw [hfm, abs_mul]
        have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> decide
        have hrhs : (0 : ℤ) ≤ (p : ℤ) ^ k * d := by positivity
        rw [hs1, one_mul, abs_of_nonneg hrhs]
      have hcast : |(f.coeff m : ℝ)| = ((|f.coeff m| : ℤ) : ℝ) := by rw [Int.cast_abs]
      rw [hcast, h1]
      push_cast
      rfl
    have hpow_m : (d : ℝ) * (d : ℝ) ^ m = (d : ℝ) ^ (m + 1) := by rw [pow_succ']
    calc (m : ℝ) * (|(f.coeff m : ℝ)| * (d : ℝ) ^ m)
        = (m : ℝ) * ((p : ℝ) ^ k * ((d : ℝ) * (d : ℝ) ^ m)) := by rw [hfa_m]; ring
      _ = (m : ℝ) * ((p : ℝ) ^ k * (d : ℝ) ^ (m + 1)) := by rw [hpow_m]
      _ < |(f.coeff 0 : ℝ)| := by exact_mod_cast hbound_lead

/-- **Leading-coefficient dominated factorization criterion**: if $f \in \mathbb{Z}[X]$ has
$\deg f \le m$ ($m \ge 1$), $f_m = \pm p^k d$ ($p$ prime, $k, d \ge 1$, $p \nmid d$),
$m |f_i| d^i < |f_0|$ for all $1 \le i \le m - 1$, $m p^k d^{m + 1} < |f_0|$,
$|f_0 / q| \le |f_m|$ where $q$ is the smallest prime divisor of $|f_0|$, and $p \nmid f_{m - j}$
for some $1 \le j \le m$, then $f$ is automatically primitive and has at most $\min(k, j)$
irreducible factors in $\mathbb{Z}[X]$; in particular, if $k = 1$ or $j = 1$, then $f$ is
irreducible. -/
theorem example3_irredFactorCount_le {f : ℤ[X]} {p k d m j : ℕ} {s : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k) (hd : 1 ≤ d) (hpd : ¬ p ∣ d)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m) (hs : s = 1 ∨ s = -1)
    (hdeg : f.natDegree ≤ m) (hfm : f.coeff m = s * ((p : ℤ) ^ k * d))
    (hbound_mid : ∀ i ∈ Finset.Icc 1 (m - 1), (m : ℤ) * (|f.coeff i| * (d : ℤ) ^ i) < |f.coeff 0|)
    (hbound_lead : (m : ℤ) * ((p : ℤ) ^ k * (d : ℤ) ^ (m + 1)) < |f.coeff 0|)
    (hq_le : |(f.coeff 0 : ℝ)| / ((f.coeff 0).natAbs.minFac : ℝ) ≤ |(f.coeff m : ℝ)|)
    (hpj : ¬ (p : ℤ) ∣ f.coeff (m - j)) :
    f.irredFactorCount ≤ min k j ∧ ((k = 1 ∨ j = 1) → Irreducible f) := by
  have hfm_ne : f.coeff m ≠ 0 := by
    rw [hfm]
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
    exact mul_ne_zero hs0 (mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))
      (Int.natCast_ne_zero.mpr (by omega)))
  have hf_ne : f ≠ 0 := fun h0 ↦ hfm_ne (by simp [h0])
  have hf_prim : f.IsPrimitive := by
    refine isPrimitive_iff_isUnit_of_C_dvd.mpr fun c hc ↦ ?_
    by_contra hnu
    have hc_ne : c ≠ 0 := fun h0 ↦ hf_ne (eq_zero_of_zero_dvd (by rwa [h0, map_zero] at hc))
    have hc_abs : 2 ≤ c.natAbs := by
      have : ¬ IsUnit c := hnu
      rw [Int.isUnit_iff] at this
      omega
    set r : ℕ := c.natAbs.minFac
    have hr_prime : r.Prime := Nat.minFac_prime (by omega)
    have hr_dvd_c : (r : ℤ) ∣ c := Int.natCast_dvd.mpr (Nat.minFac_dvd c.natAbs)
    have hr_dvd_coeff : ∀ i : ℕ, (r : ℤ) ∣ f.coeff i := fun i ↦
      hr_dvd_c.trans ((C_dvd_iff_dvd_coeff c f).mp hc i)
    have hr_ne_p : r ≠ p := fun hreq ↦ hpj (hreq ▸ hr_dvd_coeff (m - j))
    have hr_dvd_m : r ∣ p ^ k * d := by
      have hm_nat : (f.coeff m).natAbs = p ^ k * d := by
        rw [hfm, Int.natAbs_mul]
        have hs1 : s.natAbs = 1 := by rcases hs with rfl | rfl <;> decide
        rw [hs1, one_mul]
        exact_mod_cast rfl
      exact hm_nat ▸ Int.natCast_dvd.mp (hr_dvd_coeff m)
    have hr_dvd_d : r ∣ d := by
      have hcop : Nat.Coprime r (p ^ k) := (hr_prime.coprime_iff_not_dvd.mpr fun hdvd ↦
        hr_ne_p ((Nat.prime_dvd_prime_iff_eq hr_prime hp).mp hdvd)).pow_right _
      exact hcop.dvd_of_dvd_mul_left hr_dvd_m
    have hr_le_d : r ≤ d := Nat.le_of_dvd hd hr_dvd_d
    have hq_le_r : (f.coeff 0).natAbs.minFac ≤ r :=
      Nat.minFac_le_of_dvd hr_prime.two_le (Int.natCast_dvd.mp (hr_dvd_coeff 0))
    have hq_le_d : ((f.coeff 0).natAbs.minFac : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast hq_le_r.trans hr_le_d
    have hq_pos : (0 : ℝ) < ((f.coeff 0).natAbs.minFac : ℝ) :=
      Nat.cast_pos.mpr (Nat.minFac_pos _)
    have hfa_m : |(f.coeff m : ℝ)| = (p : ℝ) ^ k * (d : ℝ) := by
      have h1 : |f.coeff m| = (p : ℤ) ^ k * d := by
        rw [hfm, abs_mul]
        have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> decide
        have hrhs : (0 : ℤ) ≤ (p : ℤ) ^ k * d := by positivity
        rw [hs1, one_mul, abs_of_nonneg hrhs]
      have hcast : |(f.coeff m : ℝ)| = ((|f.coeff m| : ℤ) : ℝ) := by rw [Int.cast_abs]
      rw [hcast, h1]
      push_cast
      rfl
    have hf0_le : |(f.coeff 0 : ℝ)| ≤ (p : ℝ) ^ k * (d : ℝ) ^ 2 := by
      have h1 : |(f.coeff 0 : ℝ)| ≤ |(f.coeff m : ℝ)| * ((f.coeff 0).natAbs.minFac : ℝ) :=
        (div_le_iff₀ hq_pos).mp hq_le
      have h2 : |(f.coeff m : ℝ)| * ((f.coeff 0).natAbs.minFac : ℝ) ≤
          (p : ℝ) ^ k * (d : ℝ) * (d : ℝ) := by
        rw [hfa_m]
        exact mul_le_mul_of_nonneg_left hq_le_d (by positivity)
      linarith [show (p : ℝ) ^ k * (d : ℝ) * (d : ℝ) = (p : ℝ) ^ k * (d : ℝ) ^ 2 by ring]
    have hpow_le : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ (m + 1) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact pow_le_pow_right₀ hd1 (by omega)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hcontra : |(f.coeff 0 : ℝ)| ≤ (m : ℝ) * ((p : ℝ) ^ k * (d : ℝ) ^ (m + 1)) := by
      have h1 : (p : ℝ) ^ k * (d : ℝ) ^ 2 ≤ (p : ℝ) ^ k * (d : ℝ) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have h2 : (p : ℝ) ^ k * (d : ℝ) ^ (m + 1) ≤ (m : ℝ) * ((p : ℝ) ^ k * (d : ℝ) ^ (m + 1)) :=
        le_mul_of_one_le_left (by positivity) hm1
      linarith
    have hbl : (m : ℝ) * ((p : ℝ) ^ k * (d : ℝ) ^ (m + 1)) < |(f.coeff 0 : ℝ)| := by
      exact_mod_cast hbound_lead
    linarith
  have hroots : ∀ z : ℂ, aeval z f = 0 → (d : ℝ) < ‖z‖ := fun _ hz ↦
    example3_norm_gt_of_aeval_eq_zero hm hd hs hdeg hfm hbound_mid hbound_lead hz
  exact irredFactorCount_le_of_leadingCoeff_prime_pow hf_prim hp hk hd hpd hj hjm hdeg hs hfm
    hroots hq_le hpj

/-- Concrete joint non-vacuity witness for `example3_irredFactorCount_le` with
composite constant term: $9 + X + 4 X^2 \in \mathbb{Z}[X]$ ($p = 2, k = 2, d = 1, m = 2, j = 1$)
is irreducible. -/
theorem example3_witness_irreducible : Irreducible (9 + X + 4 * X ^ 2 : ℤ[X]) := by
  let f : ℤ[X] := C 9 * X ^ 0 + C 1 * X ^ 1 + C 4 * X ^ 2
  have hf_def : f = 9 + X + 4 * X ^ 2 := by simp [f]
  rw [← hf_def]
  have hf_c0 : f.coeff 0 = 9 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c1 : f.coeff 1 = 1 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c2 : f.coeff 2 = 4 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_above : ∀ k > 2, f.coeff k = 0 := fun k hk ↦ by
    simp only [f, coeff_add, coeff_C_mul_X_pow, ite_eq_right (show k ≠ 0 by omega),
      ite_eq_right (show k ≠ 1 by omega), ite_eq_right (show k ≠ 2 by omega), add_zero]
  have hdeg : f.natDegree ≤ 2 := natDegree_le_iff_coeff_eq_zero.mpr hf_above
  have hbound_mid :
      ∀ i ∈ Finset.Icc 1 (2 - 1), (2 : ℤ) * (|f.coeff i| * (1 : ℤ) ^ i) < |f.coeff 0| :=
    fun i hi ↦ by
      have hi' := Finset.mem_Icc.mp hi
      have hi1 : i = 1 := by omega
      subst hi1
      simp [hf_c0, hf_c1]
  have hbound_lead : (2 : ℤ) * ((2 : ℤ) ^ 2 * (1 : ℤ) ^ (2 + 1)) < |f.coeff 0| := by
    simp [hf_c0]
  have hmf : (9 : ℕ).minFac = 3 := by
    have hqp : (9 : ℕ).minFac.Prime := Nat.minFac_prime (by decide)
    have hqd : (9 : ℕ).minFac ∣ 9 := Nat.minFac_dvd 9
    have hqle : (9 : ℕ).minFac ≤ 3 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hqge : 2 ≤ (9 : ℕ).minFac := hqp.two_le
    have h2 : (9 : ℕ).minFac ≠ 2 := fun h ↦ by
      have : 2 ∣ 9 := h ▸ hqd
      revert this; decide
    omega
  have hq_le : |(f.coeff 0 : ℝ)| / ((f.coeff 0).natAbs.minFac : ℝ) ≤ |(f.coeff 2 : ℝ)| := by
    rw [hf_c0, hf_c2, show (9 : ℤ).natAbs = 9 from rfl, hmf]
    norm_num
  exact (example3_irredFactorCount_le (p := 2) (k := 2) (d := 1) (m := 2) (j := 1) (s := 1)
    Nat.prime_two (by decide) le_rfl (by decide) (by decide) le_rfl (by decide) (Or.inl rfl)
    hdeg (by simp [hf_c2]) hbound_mid hbound_lead hq_le (by simp [hf_c1])).2 (Or.inr rfl)

end Examples2And3

end Papers.arxiv_2311_15611
