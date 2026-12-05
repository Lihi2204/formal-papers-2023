/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, Daodao Yang, "Extreme
   values of Dirichlet polynomials with multiplicative coefficients", arXiv:2303.06739 (v1),
   https://arxiv.org/abs/2303.06739. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06739.TiltedEuler

/-!
# Hough's Quadratic Lower Bound and Erratum 2 Disproof

Formalizes under standard Lean axioms Erratum 2's counterexample, the repaired Lemma 2.2, and
the asymptotic exponential lower bound for
`Papers.arxiv_2303_06739.diagonalMainTerm` in Max Wenqiang Xu and Daodao Yang,
*Extreme values of Dirichlet polynomials with multiplicative coefficients*
(`main.tex`).

## Main declarations

- **Erratum 2 disproof and repaired `\label{lem: main}`**:
  - `Papers.arxiv_2303_06739.errata_hough_main_false_at_two`
  - `Papers.arxiv_2303_06739.not_forall_sum_coprime_tilted_max_cube_inv_ge_inv_log`
  - `Papers.arxiv_2303_06739.sum_coprime_tilted_max_cube_inv_ge_universal`
  - `Papers.arxiv_2303_06739.sum_coprime_tilted_max_cube_inv_ge_inv_log`
  - `Papers.arxiv_2303_06739.sum_coprime_tilted_max_cube_inv_ge_exp`
  - `Papers.arxiv_2303_06739.diagonalMainTerm_ge_exp`

## Source correspondence

- `main.tex` (Section 2, lines 233–237 and 247):
  - Lines 233–237:
    `Papers.arxiv_2303_06739.sum_coprime_tilted_max_cube_inv_ge_universal`,
    `Papers.arxiv_2303_06739.sum_coprime_tilted_max_cube_inv_ge_inv_log`,
    `Papers.arxiv_2303_06739.sum_coprime_tilted_max_cube_inv_ge_exp`.
  - Line 247: `Papers.arxiv_2303_06739.diagonalMainTerm_ge_exp`.

## Formalization Notes

In `main.tex` (lines 233–234), the paper
claims uniformly for $z \ge 1$ that
$$\sum_{\substack{m_1, m_2 \le z \\ (m_1, m_2) = 1}} \frac{t(m_1) t(m_2) m_1 m_2}{\max(m_1, m_2)^3}
  \ge \frac{1}{\log z} \Big(\sum_{m \le z} \frac{t(m)}{\sqrt{m}}\Big)^2.$$
At $z = 1$, $1 / \log 1$ is undefined (divides by zero), and at $z = 2$ the strict reverse
inequality holds unconditionally for every $X \in \mathbb{R}$ since $\log 2 < 1$ and
$1/2 < \sqrt{2}$ (`Papers.arxiv_2303_06739.errata_hough_main_false_at_two`,
`Papers.arxiv_2303_06739.not_forall_sum_coprime_tilted_max_cube_inv_ge_inv_log`). The universal
inequality for all $z \ge 1$ requires the Laplace-kernel prefactor
$\frac{4}{4 + 3 \log z} \prod_{p \in \mathcal{P}(X)} (1 + t_X(p)^2 / p)^{-1}$
(`Papers.arxiv_2303_06739.sum_coprime_tilted_max_cube_inv_ge_universal`), while the literal
$1 / \log z$ lower bound holds eventually in $X$ for all $z \ge \exp 5$
(`Papers.arxiv_2303_06739.sum_coprime_tilted_max_cube_inv_ge_inv_log`).
-/

public section

namespace Papers.arxiv_2303_06739

open AnalyticNumberTheory Filter Finset
open scoped Topology

/-! ### Erratum 2 Disproof and Repaired `\label{lem: main}` -/

section MainLemma

/-- Erratum 2 counterexample at $z = 2$: for every $X \in \mathbb{R}$, the coprime quadratic form
with weights $t_X$ at $z = 2$ equals $1 + t_X(2) / 2$, which is strictly smaller than
$(\log 2)^{-1} (1 + t_X(2) / \sqrt{2})^2$. -/
theorem errata_hough_main_false_at_two (X : ℝ) :
    ∑ m₁ ∈ Finset.Icc 1 ⌊(2 : ℝ)⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊(2 : ℝ)⌋₊,
      (if Nat.Coprime m₁ m₂ then
        resonatorTiltedCoeff X m₁ * resonatorTiltedCoeff X m₂ *
          ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3)
      else 0) <
    (1 / Real.log 2) *
      (∑ m ∈ Finset.Icc 1 ⌊(2 : ℝ)⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 := by
  have hfloor : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hset : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have ht_nn : 0 ≤ resonatorTiltedCoeff X 2 := resonatorTiltedCoeff_nonneg X 2
  have h11 : Nat.Coprime 1 1 := by decide
  have h12 : Nat.Coprime 1 2 := by decide
  have h21 : Nat.Coprime 2 1 := by decide
  have h22 : ¬ Nat.Coprime 2 2 := by decide
  rw [hfloor, hset, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    ite_eq_left h11, ite_eq_left h12, ite_eq_left h21, ite_eq_right h22]
  simp only [resonatorTiltedCoeff_one, Nat.cast_one, Nat.cast_ofNat, Real.sqrt_one, div_one]
  have h_lhs : (1 * 1 * (1 * 1) / (max (1 : ℝ) 1) ^ 3 +
      1 * resonatorTiltedCoeff X 2 * (1 * 2) / (max (1 : ℝ) 2) ^ 3) +
      (resonatorTiltedCoeff X 2 * 1 * (2 * 1) / (max (2 : ℝ) 1) ^ 3 + 0) =
      1 + resonatorTiltedCoeff X 2 / 2 := by norm_num; ring
  have h_two_div : 2 / Real.sqrt 2 = Real.sqrt 2 :=
    (div_eq_iff (Real.sqrt_pos.mpr two_pos).ne').mpr (Real.mul_self_sqrt (by norm_num)).symm
  have h_rhs_sq : (1 + resonatorTiltedCoeff X 2 / Real.sqrt 2) ^ 2 =
      1 + Real.sqrt 2 * resonatorTiltedCoeff X 2 + (resonatorTiltedCoeff X 2) ^ 2 / 2 := by
    calc (1 + resonatorTiltedCoeff X 2 / Real.sqrt 2) ^ 2
        = 1 + (2 / Real.sqrt 2) * resonatorTiltedCoeff X 2 +
            (resonatorTiltedCoeff X 2) ^ 2 / Real.sqrt 2 ^ 2 := by ring
      _ = _ := by rw [h_two_div, Real.sq_sqrt (by norm_num)]
  have h_half_lt_sqrt2 : (1 / 2 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h_comp : 1 + resonatorTiltedCoeff X 2 / 2 ≤
      1 + Real.sqrt 2 * resonatorTiltedCoeff X 2 + (resonatorTiltedCoeff X 2) ^ 2 / 2 := by
    nlinarith [sq_nonneg (resonatorTiltedCoeff X 2)]
  have h_inv_gt : 1 < 1 / Real.log 2 :=
    (one_lt_div (Real.log_pos one_lt_two)).mpr (by linarith [Real.log_two_lt_d9])
  rw [h_lhs, h_rhs_sq]; exact h_comp.trans_lt (lt_mul_of_one_lt_left (by positivity) h_inv_gt)

/-- Disproof of the literal `1 / Real.log z` claim for all `z > 1` and every `X : ℝ`. -/
theorem not_forall_sum_coprime_tilted_max_cube_inv_ge_inv_log (X : ℝ) :
    ¬ ∀ z : ℝ, 1 < z →
      (1 / Real.log z) *
          (∑ m ∈ Finset.Icc 1 ⌊z⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 ≤
        ∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊,
          if Nat.Coprime m₁ m₂ then
            resonatorTiltedCoeff X m₁ * resonatorTiltedCoeff X m₂ *
              ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3)
          else 0 := fun h ↦
  (errata_hough_main_false_at_two X).not_ge (h 2 one_lt_two)

/-- Universal Laplace-kernel lower bound for `resonatorTiltedCoeff` valid for every `X : ℝ` and
every `z ≥ 1`. -/
theorem sum_coprime_tilted_max_cube_inv_ge_universal {X z : ℝ} (hz : 1 ≤ z) :
    (4 / (4 + 3 * Real.log z)) *
        (∏ p ∈ resonatorPrimes X, (1 + (resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ)))⁻¹ *
        (∑ m ∈ Finset.Icc 1 ⌊z⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 ≤
      ∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊,
        if Nat.Coprime m₁ m₂ then
          resonatorTiltedCoeff X m₁ * resonatorTiltedCoeff X m₂ *
            ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3)
        else 0 := by
  have h := sum_coprime_sqfreeMultR_max_cube_inv_ge hz
    (fun _ hp ↦ prime_of_mem_resonatorPrimes hp)
    (fun p _ ↦ resonatorTiltedPrimeCoeff_nonneg X p)
    (fun p _ hp ↦ resonatorTiltedPrimeCoeff_eq_zero_of_notMem hp)
  simpa only [← resonatorTiltedCoeff_def] using h

/-- Repaired `1 / Real.log z` lower bound: eventually as $X \to \infty$, the literal $1 / \log z$
inequality holds uniformly for all $z \ge \exp 5$. -/
theorem sum_coprime_tilted_max_cube_inv_ge_inv_log :
    ∀ᶠ X : ℝ in atTop, ∀ {z : ℝ}, Real.exp 5 ≤ z →
      (1 / Real.log z) *
          (∑ m ∈ Finset.Icc 1 ⌊z⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 ≤
        ∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊,
          if Nat.Coprime m₁ m₂ then
            resonatorTiltedCoeff X m₁ * resonatorTiltedCoeff X m₂ *
              ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3)
          else 0 := by
  filter_upwards [tendsto_prod_one_add_tilted_sq_div.eventually_le_const
    (by norm_num : (1 : ℝ) < 20 / 19)] with X hProd
  intro z hz
  have hz1 : 1 ≤ z := (Real.one_le_exp (by norm_num)).trans hz
  have hlogz : 5 ≤ Real.log z := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 5) hz
  have hlogz_pos : 0 < Real.log z := by linarith
  have h43_pos : 0 < 4 + 3 * Real.log z := by linarith
  have hmul_le :
      (∏ p ∈ resonatorPrimes X, (1 + (resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ))) *
          (4 + 3 * Real.log z) ≤ 4 * Real.log z :=
    (mul_le_mul_of_nonneg_right hProd h43_pos.le).trans (by linarith)
  have h_coeff : 1 / Real.log z ≤ (4 / (4 + 3 * Real.log z)) *
      (∏ p ∈ resonatorPrimes X, (1 + (resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ)))⁻¹ := by
    rw [← div_eq_mul_inv, div_div,
      div_le_div_iff₀ hlogz_pos (mul_pos h43_pos (prod_tilted_sq_div_pos X))]
    linarith
  calc (1 / Real.log z) *
          (∑ m ∈ Finset.Icc 1 ⌊z⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2
      ≤ ((4 / (4 + 3 * Real.log z)) *
          (∏ p ∈ resonatorPrimes X, (1 + (resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ)))⁻¹) *
          (∑ m ∈ Finset.Icc 1 ⌊z⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right h_coeff (sq_nonneg _)
    _ ≤ _ := sum_coprime_tilted_max_cube_inv_ge_universal hz1

private lemma tilted_sums_eq_min_prod {X z : ℝ} (hz : 1 ≤ z) :
    let z' := min z ((∏ p ∈ resonatorPrimes X, p : ℕ) : ℝ);
    (∑ m ∈ Finset.Icc 1 ⌊z'⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ) =
        ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ∧
    (∑ m₁ ∈ Finset.Icc 1 ⌊z'⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊z'⌋₊,
        (if Nat.Coprime m₁ m₂ then
          resonatorTiltedCoeff X m₁ * resonatorTiltedCoeff X m₂ *
            ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3)
        else 0) =
      ∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊,
        if Nat.Coprime m₁ m₂ then
          resonatorTiltedCoeff X m₁ * resonatorTiltedCoeff X m₂ *
            ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3)
        else 0) := by
  dsimp only
  let M : ℕ := ∏ p ∈ resonatorPrimes X, p; let z' : ℝ := min z (M : ℝ)
  have hz'1 : 1 ≤ z' := le_min hz (by exact_mod_cast Finset.prod_pos fun p hp ↦
    (prime_of_mem_resonatorPrimes hp).pos)
  have hIcc_sub : Finset.Icc 1 ⌊z'⌋₊ ⊆ Finset.Icc 1 ⌊z⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono (min_le_left z (M : ℝ)))
  have hmem_z' : ∀ {m : ℕ}, m ∈ Finset.Icc 1 ⌊z⌋₊ → resonatorTiltedCoeff X m ≠ 0 →
      m ∈ Finset.Icc 1 ⌊z'⌋₊ := fun {m} hm hm_ne ↦ by
    have hm_le_M : m ≤ M := by
      by_contra! hlt; exact hm_ne (resonatorTiltedCoeff_eq_zero_of_gt_prod hlt)
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
      (Nat.le_floor_iff (zero_le_one.trans hz'1)).mpr (le_min
        ((Nat.le_floor_iff (zero_le_one.trans hz)).mp (Finset.mem_Icc.mp hm).2)
        (by exact_mod_cast hm_le_M))⟩
  refine ⟨Finset.sum_subset hIcc_sub fun m hm hm_not ↦ ?_,
    (Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_subset hIcc_sub fun m₂ hm₂ hm₂_not ↦ ?_).trans
      (Finset.sum_subset hIcc_sub fun m₁ hm₁ hm₁_not ↦ ?_)⟩
  · have ht0 : resonatorTiltedCoeff X m = 0 := by by_contra hne; exact hm_not (hmem_z' hm hne)
    rw [ht0, zero_div]
  · have ht0 : resonatorTiltedCoeff X m₂ = 0 := by by_contra hne; exact hm₂_not (hmem_z' hm₂ hne)
    simp [ht0]
  · have ht0 : resonatorTiltedCoeff X m₁ = 0 := by by_contra hne; exact hm₁_not (hmem_z' hm₁ hne)
    simp [ht0]

/-- Exponential lower bound on the tilted coprime quadratic form: for every $\varepsilon > 0$,
eventually as $X \to \infty$, for every $z > \exp(3 \lambda(X) \log \log \lambda(X))$,
$$\exp((1 - \varepsilon) \lambda(X) / \log \lambda(X)) \le
\sum_{\substack{1 \le m_1, m_2 \le z \\ (m_1, m_2) = 1}}
  \frac{t_X(m_1) t_X(m_2) m_1 m_2}{\max(m_1, m_2)^3}.$$ -/
theorem sum_coprime_tilted_max_cube_inv_ge_exp {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {z : ℝ},
      Real.exp (3 * lambdaParam X * Real.log (Real.log (lambdaParam X))) < z →
      Real.exp ((1 - ε) * (lambdaParam X / Real.log (lambdaParam X))) ≤
        ∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊,
          if Nat.Coprime m₁ m₂ then
            resonatorTiltedCoeff X m₁ * resonatorTiltedCoeff X m₂ *
              ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3)
          else 0 := by
  let C_log : ℝ := |Real.log (2 * (4 + 3 * Real.log 4))|
  have hL_rpow_ge : ∀ᶠ X : ℝ in atTop, (1 + C_log) / (ε / 2) ≤ (lambdaParam X) ^ (1 / 4 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_lambdaParam_atTop).eventually_ge_atTop _
  have hloglog_ge : ∀ᶠ X : ℝ in atTop,
      0 ≤ Real.log (Real.log (lambdaParam X)) ∧ 1 ≤ lambdaParam X :=
    ((Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_lambdaParam_atTop)).eventually_ge_atTop 0).and
      (tendsto_lambdaParam_atTop.eventually_ge_atTop 1)
  filter_upwards [eventually_lambda_interval_valid, half_prod_le_sum_Icc_tilted_div_sqrt,
    eventually_exp_half_sub_le_prod_tilted (show 0 < ε / 4 by positivity),
    tendsto_prod_one_add_tilted_sq_div.eventually_le_const one_lt_two,
    tendsto_lambdaParam_atTop.eventually (eventually_log_le_rpow (r := 1 / 4) (by norm_num)),
    hL_rpow_ge, hloglog_ge] with
    X ⟨hℓ, _, _, _⟩ h_half h_prod_exp hProd_le2 hlog_le hL_rpow ⟨_, hL1⟩
  intro z hz
  let P := resonatorPrimes X
  let L := lambdaParam X
  let ℓ := Real.log L
  let M : ℕ := ∏ p ∈ P, p
  let z' : ℝ := min z (M : ℝ)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hℓ_pos : 0 < ℓ := by linarith
  have hM_pos : 0 < M := Finset.prod_pos fun p hp ↦ (prime_of_mem_resonatorPrimes hp).pos
  have hz1 : 1 ≤ z := (Real.one_le_exp (by positivity)).trans hz.le
  have hz'1 : 1 ≤ z' := le_min hz1 (by exact_mod_cast hM_pos)
  obtain ⟨h_single_eq, h_double_eq⟩ := tilted_sums_eq_min_prod (X := X) hz1
  have hlogz'_le : Real.log z' ≤ Real.log 4 * Real.exp (ℓ ^ 2) := by
    calc Real.log z' ≤ Real.log (M : ℝ) :=
          Real.log_le_log (zero_lt_one.trans_le hz'1) (min_le_right z (M : ℝ))
      _ = ∑ p ∈ P, Real.log (p : ℝ) := by
          dsimp [M]; rw [Nat.cast_prod, Real.log_prod fun p hp ↦
            Nat.cast_ne_zero.mpr (prime_of_mem_resonatorPrimes hp).ne_zero]
      _ ≤ Real.log 4 * Real.exp (ℓ ^ 2) := by
          dsimp [P, ℓ]; rw [resonatorPrimes_def]
          exact sum_primesInRealIcc_log_le (Real.exp_pos _).le
  have h_sum_sq_lb : (1 / 4 : ℝ) * Real.exp ((1 - ε / 2) * (L / ℓ)) ≤
      (∑ m ∈ Finset.Icc 1 ⌊z'⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 := by
    have h_low : (1 / 2 : ℝ) * Real.exp ((1 / 2 - ε / 4) * (L / ℓ)) ≤
        ∑ m ∈ Finset.Icc 1 ⌊z'⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ) := by
      rw [h_single_eq]
      exact (mul_le_mul_of_nonneg_left h_prod_exp (by norm_num)).trans (h_half hz.le)
    have hsq := pow_le_pow_left₀ (by positivity) h_low 2
    rw [mul_pow, ← Real.exp_nat_mul] at hsq
    calc (1 / 4 : ℝ) * Real.exp ((1 - ε / 2) * (L / ℓ))
        = (1 / 2 : ℝ) ^ 2 * Real.exp ((2 : ℕ) * ((1 / 2 - ε / 4) * (L / ℓ))) := by
          congr 1
          · norm_num
          · congr 1; ring
      _ ≤ _ := hsq
  let C₀ : ℝ := 4 + 3 * Real.log 4
  have hC₀_pos : 0 < C₀ := by positivity
  have h_exp_ineq : ℓ ^ 2 + Real.log (2 * C₀) ≤ (ε / 2) * (L / ℓ) := by
    rw [← mul_le_mul_iff_left₀ hℓ_pos, add_mul, mul_assoc (ε / 2), div_mul_cancel₀ _ hℓ_pos.ne']
    have hℓ3 : ℓ ^ 3 ≤ L ^ (3 / 4 : ℝ) :=
      calc ℓ ^ 3 ≤ (L ^ (1 / 4 : ℝ)) ^ 3 := pow_le_pow_left₀ hℓ_pos.le hlog_le 3
        _ = L ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_natCast (L ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul hL_pos.le]; norm_num
    have hℓ1_le : ℓ ≤ L ^ (3 / 4 : ℝ) :=
      hlog_le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
    have h_mul_le : ℓ ^ 2 * ℓ + Real.log (2 * C₀) * ℓ ≤ (1 + C_log) * L ^ (3 / 4 : ℝ) :=
      calc ℓ ^ 2 * ℓ + Real.log (2 * C₀) * ℓ = ℓ ^ 3 + Real.log (2 * C₀) * ℓ := by ring
        _ ≤ L ^ (3 / 4 : ℝ) + C_log * L ^ (3 / 4 : ℝ) := by gcongr; exact le_abs_self _
        _ = (1 + C_log) * L ^ (3 / 4 : ℝ) := by ring
    have hL_eq : L = L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
    refine h_mul_le.trans ?_
    conv_rhs => rw [hL_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' (by positivity : 0 < ε / 2)).mp hL_rpow)
      (Real.rpow_nonneg hL_pos.le (3 / 4 : ℝ))
  have h43_le : 4 + 3 * Real.log z' ≤ C₀ * Real.exp (ℓ ^ 2) := by
    have hexp1 : 1 ≤ Real.exp (ℓ ^ 2) := Real.one_le_exp (sq_nonneg ℓ)
    calc 4 + 3 * Real.log z' ≤ 4 + 3 * (Real.log 4 * Real.exp (ℓ ^ 2)) := by gcongr
      _ ≤ 4 * Real.exp (ℓ ^ 2) + 3 * Real.log 4 * Real.exp (ℓ ^ 2) := by nlinarith
      _ = C₀ * Real.exp (ℓ ^ 2) := by dsimp [C₀]; ring
  have h43_pos : 0 < 4 + 3 * Real.log z' := by linarith [Real.log_nonneg hz'1]
  have h_prefactor : Real.exp (-(ε / 2) * (L / ℓ)) ≤ (4 / (4 + 3 * Real.log z')) *
      (∏ p ∈ P, (1 + (resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ)))⁻¹ * (1 / 4) := by
    have h_inv_step : (Real.exp (ℓ ^ 2))⁻¹ * (2 * C₀)⁻¹ =
        (4 / (C₀ * Real.exp (ℓ ^ 2))) * (1 / 2) * (1 / 4) := by field_simp
    have h_mul1 : 4 / (C₀ * Real.exp (ℓ ^ 2)) * (1 / 2) ≤ (4 / (4 + 3 * Real.log z')) *
        (∏ p ∈ P, (1 + (resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ)))⁻¹ :=
      mul_le_mul (div_le_div_of_nonneg_left (by norm_num) h43_pos h43_le)
        (by simpa using inv_anti₀ (prod_tilted_sq_div_pos X) hProd_le2)
        (by norm_num) (by positivity)
    calc Real.exp (-(ε / 2) * (L / ℓ))
        ≤ Real.exp (-(ℓ ^ 2 + Real.log (2 * C₀))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (ℓ ^ 2))⁻¹ * (2 * C₀)⁻¹ := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity)]
      _ = (4 / (C₀ * Real.exp (ℓ ^ 2))) * (1 / 2) * (1 / 4) := h_inv_step
      _ ≤ (4 / (4 + 3 * Real.log z')) *
            (∏ p ∈ P, (1 + (resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ)))⁻¹ * (1 / 4) :=
          mul_le_mul_of_nonneg_right h_mul1 (by norm_num)
  have h_pref_nn : 0 ≤ (4 / (4 + 3 * Real.log z')) *
      (∏ p ∈ P, (1 + (resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ)))⁻¹ := by positivity
  rw [← h_double_eq]
  calc Real.exp ((1 - ε) * (L / ℓ))
      = Real.exp (-(ε / 2) * (L / ℓ)) * Real.exp ((1 - ε / 2) * (L / ℓ)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ ((4 / (4 + 3 * Real.log z')) *
            (∏ p ∈ P, (1 + (resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ)))⁻¹ * (1 / 4)) *
          Real.exp ((1 - ε / 2) * (L / ℓ)) :=
        mul_le_mul_of_nonneg_right h_prefactor (Real.exp_pos _).le
    _ = (4 / (4 + 3 * Real.log z')) *
          (∏ p ∈ P, (1 + (resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ)))⁻¹ *
          ((1 / 4 : ℝ) * Real.exp ((1 - ε / 2) * (L / ℓ))) := by ring
    _ ≤ (4 / (4 + 3 * Real.log z')) *
          (∏ p ∈ P, (1 + (resonatorTiltedPrimeCoeff X p) ^ 2 / (p : ℝ)))⁻¹ *
          (∑ m ∈ Finset.Icc 1 ⌊z'⌋₊, resonatorTiltedCoeff X m / Real.sqrt (m : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left h_sum_sq_lb h_pref_nn
    _ ≤ _ := sum_coprime_tilted_max_cube_inv_ge_universal hz'1

/-- Exponential lower bound for `diagonalMainTerm X z`: for every $\varepsilon > 0$, eventually as
$X \to \infty$, for every $z > \exp(3 \lambda(X) \log \log \lambda(X))$,
$$\exp\bigl((2 - \varepsilon)\sqrt{\log X / \log \log X}\bigr)
  \le \mathrm{diagonalMainTerm}(X, z).$$
-/
theorem diagonalMainTerm_ge_exp {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {z : ℝ},
      Real.exp (3 * lambdaParam X * Real.log (Real.log (lambdaParam X))) < z →
      Real.exp ((2 - ε) * Real.sqrt (Real.log X / Real.log (Real.log X))) ≤
        diagonalMainTerm X z := by
  let δ : ℝ := min (1 / 2 : ℝ) (ε / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have h_lim : Tendsto (fun X : ℝ ↦ (1 - δ) * ((lambdaParam X / Real.log (lambdaParam X)) /
        Real.sqrt (Real.log X / Real.log (Real.log X)))) atTop (nhds (2 * (1 - δ))) := by
    have h := tendsto_lambda_div_log_lambda_div_sqrt.congr'
      (Eventually.of_forall fun X ↦ by rw [← lambdaParam_def X])
    simpa [mul_comm] using h.const_mul (1 - δ)
  have h_lt : 2 - ε < 2 * (1 - δ) := by
    have hδ_le : δ ≤ ε / 4 := min_le_right _ _
    linarith
  have h_sqrt_pos : ∀ᶠ X : ℝ in atTop, 0 < Real.sqrt (Real.log X / Real.log (Real.log X)) := by
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1,
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0] with X hX1 hX2
    dsimp only [Function.comp_apply] at hX2
    exact Real.sqrt_pos.mpr (div_pos (zero_lt_one.trans hX1) hX2)
  filter_upwards [eventually_exp_three_lambda_lt_X,
    sum_coprime_tilted_max_cube_inv_ge_exp hδ_pos,
    h_lim.eventually_const_le h_lt, h_sqrt_pos] with X hX_gt h_main h_ratio h_sq
  intro z hz
  have h_exp_le : (2 - ε) * Real.sqrt (Real.log X / Real.log (Real.log X)) ≤
      (1 - δ) * (lambdaParam X / Real.log (lambdaParam X)) := by
    have h1 := mul_le_mul_of_nonneg_right h_ratio h_sq.le
    simpa [mul_assoc, div_mul_cancel₀ _ h_sq.ne'] using h1
  rw [diagonalMainTerm_eq_sum_tilted]
  exact (Real.exp_le_exp.mpr h_exp_le).trans (h_main (lt_min hX_gt hz))

end MainLemma

end Papers.arxiv_2303_06739
