module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Chaggara, A. Gahami, and N. Ben
   Romdhane, "Some Expansion Formulas for Brenke Polynomial Sets", arXiv:2301.13643,
   https://arxiv.org/abs/2301.13643. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13643.Defs
public import Papers.arxiv_2301_13643.Operators
public import Papers.arxiv_2301_13643.ConnectionLinearization
public import Papers.arxiv_2301_13643.GouldHopper

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linearization of Generalized Gould–Hopper Polynomials and Generalized Hermite Connection

Formalization of Sections 4.2 and 4.3 of Chaggara, Gahami, and Ben Romdhane, *Some Expansion
Formulas for Brenke Polynomial Sets* (`arXiv:2301.13643`):

* **Section 4.2 (Linearization Formulas for GGHPS)**:
  * Vanishing outside congruence classes (`linCoeff_gghPoly_eq_zero_of_not_dvd`) and explicit
    repaired formula for two-factor GGHPS linearization (`linCoeff_gghPoly`, unnumbered display
    in Section 4.2, with denominator $\gamma_{\mu_2}(j - m(d+1))$ and index bound $m + n \le r$).
  * Arbitrary $N$-fold product linearization formula (`prod_gghPoly_eq_sum`, with explicit
    summation constraint $s_1 + \cdots + s_N \le r$).
* **Section 4.3 (Generalized Hermite Polynomials)**:
  * Normalized generalized Hermite polynomials (`normGenHermitePoly`) and **Proposition 4.3**
    (`connCoeff_genHermitePoly`, `connCoeff_genHermitePoly_real`, `normGenHermitePoly_conn`,
    `normGenHermitePoly_conn_real`, Eq. 4.9), proved via the Pochhammer / Chu–Vandermonde
    identity and holding over arbitrary characteristic-zero fields away from poles.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `linCoeff_gghPoly_eq_zero_of_not_dvd`, `linCoeff_gghPoly`, `prod_gghPoly_eq_sum`: two-factor and
  $N$-fold product linearization formulas for generalized Gould–Hopper polynomials.
* `normGenHermitePoly`, `connCoeff_genHermitePoly`, `connCoeff_genHermitePoly_real`,
  `normGenHermitePoly_conn`, `normGenHermitePoly_conn_real`: Proposition 4.3 for generalized
  Hermite polynomials.

## Source correspondence

`BrenkeExpansion.tex` (Sections 4.2–4.3, lines 976–1086):
* Section 4.2, unnumbered display (`\label{linearization gld hpr}`):
  `linCoeff_gghPoly_eq_zero_of_not_dvd`, `linCoeff_gghPoly`, `prod_gghPoly_eq_sum`.
* Section 4.3, Proposition 4.3, Eq. (4.9) (`\label{conction gener hermite}`):
  `normGenHermitePoly`, `connCoeff_genHermitePoly`, `connCoeff_genHermitePoly_real`,
  `normGenHermitePoly_conn`, `normGenHermitePoly_conn_real`.

## Formalization notes

* Unnumbered display in Section 4.2 (`\label{linearization gld hpr}`): the denominator writes
  $\gamma_{\mu_2}(j - r(d+1))$ in place of $\gamma_{\mu_2}(j - m(d+1))$ and omits the summation
  constraint $m + n \le r$ (and similarly $s_1 + \cdots + s_N \le r$ in the $N$-fold product
  formula).
* Eq. (4.8) (Section 4.3, line 1018): the generating function of $H_n^\mu(x)$ prints
  $e^{-t^{d+1}}$ as a typographical error for $e^{-t^2}$ ($d = 1$).
-/

public section

noncomputable section

open Finset Nat Polynomial PowerSeries

namespace Papers.arxiv_2301_13643

private lemma inv_dunklFact_ne_zero_gh {K : Type*} [Field K] [CharZero K] {μ : K}
    (hμ : ∀ k : ℕ, μ + (2 : K)⁻¹ + (k : K) ≠ 0) (n : ℕ) :
    PowerSeries.coeff n (dunklExpSeries μ) ≠ 0 := by
  rw [coeff_dunklExpSeries]
  exact inv_ne_zero (dunklFact_ne_zero hμ n)

/-! ### Section 4.2: Linearization Formula for Generalized Gould–Hopper Polynomials -/

section Section4_2

/-- Vanishing of GGHPS linearization coefficients $L_{ij}(k)$ whenever `d + 1` does not divide
`i + j - k` (or `k > i + j`) (Section 4.2, line 977). -/
theorem linCoeff_gghPoly_eq_zero_of_not_dvd {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (a₁ a₂ a₃ : K) {μ₁ μ₂ μ₃ : K}
    (hμ₁ : ∀ k : ℕ, μ₁ + (2 : K)⁻¹ + (k : K) ≠ 0)
    (hμ₂ : ∀ k : ℕ, μ₂ + (2 : K)⁻¹ + (k : K) ≠ 0)
    (hμ₃ : ∀ k : ℕ, μ₃ + (2 : K)⁻¹ + (k : K) ≠ 0)
    {i j k : ℕ} (hk : ¬ (k ≤ i + j ∧ d + 1 ∣ i + j - k)) :
    linCoeff (gghPoly d a₃ μ₃) (gghPoly d a₁ μ₁) (gghPoly d a₂ μ₂) i j k = 0 := by
  by_cases hle : k ≤ i + j
  · have hndvd : ¬ (d + 1 ∣ i + j - k) := fun hd ↦ hk ⟨hle, hd⟩
    have hlin := linCoeff_brenke (A₁ := gghSeries d a₃) (B₁ := dunklExpSeries μ₃)
      (A₂ := gghSeries d a₁) (B₂ := dunklExpSeries μ₁)
      (A₃ := gghSeries d a₂) (B₃ := dunklExpSeries μ₂)
      (by simp) (by simp) (by simp)
      (inv_dunklFact_ne_zero_gh hμ₃) (inv_dunklFact_ne_zero_gh hμ₁)
      (inv_dunklFact_ne_zero_gh hμ₂) hle
    change linCoeff (gghPoly d a₃ μ₃) (gghPoly d a₁ μ₁) (gghPoly d a₂ μ₂) i j k = _ at hlin
    rw [hlin]
    refine mul_eq_zero.mpr (Or.inr ?_)
    refine Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun m hm ↦ ?_
    simp only [Finset.mem_range] at hn hm
    split_ifs with hknm
    · rw [coeff_gghSeries, coeff_gghSeries, coeff_gghSeries_inv]
      by_cases hn1 : d + 1 ∣ i - n
      · by_cases hm1 : d + 1 ∣ j - m
        · have hnm_dvd : ¬ (d + 1 ∣ n + m - k) := by
            intro h3
            apply hndvd
            rw [show i + j - k = (i - n) + (j - m) + (n + m - k) by omega]
            exact dvd_add (dvd_add hn1 hm1) h3
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnm_dvd), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm1), mul_zero, zero_mul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1), mul_zero, zero_mul, zero_mul]
    · rfl
  · exact linCoeff_eq_zero_of_lt (natDegree_gghPoly_le d a₁ μ₁ i) (natDegree_gghPoly_le d a₂ μ₂ j)
      (by omega)

/-- **Section 4.2 (`\label{linearization gld hpr}`, unnumbered display, with errata fixed)**:
explicit linearization coefficients for $Q_i^{(d+1)}(x, a_1, \mu_1) Q_j^{(d+1)}(x, a_2, \mu_2)$
in the basis $\{Q_k^{(d+1)}(x, a_3, \mu_3)\}$, with corrected denominator
$\gamma_{\mu_2}(j - m(d+1))$ (paper wrote $\gamma_{\mu_2}(j - r(d+1))$) and explicit summation
constraint $m + n \le r$:
$$L_{ij}(i + j - r(d+1)) = \frac{i! j!}{(i + j - r(d+1))!}
\sum_{\substack{0 \le n \le \lfloor i/(d+1) \rfloor \\
0 \le m \le \lfloor j/(d+1) \rfloor \\ m + n \le r}}
\frac{a_1^n a_2^m (-a_3)^{r - m - n}}{n! m! (r - m - n)!}
\frac{\gamma_{\mu_3}(i + j - (m + n)(d+1))}
{\gamma_{\mu_1}(i - n(d+1)) \gamma_{\mu_2}(j - m(d+1))}.$$ -/
theorem linCoeff_gghPoly {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (a₁ a₂ a₃ : K) {μ₁ μ₂ μ₃ : K}
    (hμ₁ : ∀ k : ℕ, μ₁ + (2 : K)⁻¹ + (k : K) ≠ 0)
    (hμ₂ : ∀ k : ℕ, μ₂ + (2 : K)⁻¹ + (k : K) ≠ 0)
    (hμ₃ : ∀ k : ℕ, μ₃ + (2 : K)⁻¹ + (k : K) ≠ 0)
    {i j r : ℕ} (hr : r ≤ (i + j) / (d + 1)) :
    linCoeff (gghPoly d a₃ μ₃) (gghPoly d a₁ μ₁) (gghPoly d a₂ μ₂) i j (i + j - r * (d + 1)) =
      ((i ! : K) * (j ! : K) / ((i + j - r * (d + 1))! : K)) *
        ∑ n ∈ Finset.range (i / (d + 1) + 1),
          ∑ m ∈ Finset.range (j / (d + 1) + 1),
            if m + n ≤ r then
              (a₁ ^ n * a₂ ^ m * (-a₃) ^ (r - m - n) /
                  ((n ! : K) * (m ! : K) * ((r - m - n)! : K))) *
                (dunklFact μ₃ (i + j - (m + n) * (d + 1)) /
                  (dunklFact μ₁ (i - n * (d + 1)) * dunklFact μ₂ (j - m * (d + 1))))
            else 0 := by
  have hrm : r * (d + 1) ≤ i + j :=
    (Nat.mul_le_mul_right (d + 1) hr).trans (Nat.div_mul_le_self (i + j) (d + 1))
  have hle : i + j - r * (d + 1) ≤ i + j := Nat.sub_le (i + j) _
  have hlin := linCoeff_brenke (A₁ := gghSeries d a₃) (B₁ := dunklExpSeries μ₃)
    (A₂ := gghSeries d a₁) (B₂ := dunklExpSeries μ₁)
    (A₃ := gghSeries d a₂) (B₃ := dunklExpSeries μ₂)
    (by simp) (by simp) (by simp)
    (inv_dunklFact_ne_zero_gh hμ₃) (inv_dunklFact_ne_zero_gh hμ₁)
    (inv_dunklFact_ne_zero_gh hμ₂) hle
  change linCoeff (gghPoly d a₃ μ₃) (gghPoly d a₁ μ₁) (gghPoly d a₂ μ₂) i j
    (i + j - r * (d + 1)) = _ at hlin
  rw [hlin]
  congr 1
  have hflip :
      ∑ x ∈ Finset.range (i + 1), ∑ y ∈ Finset.range (j + 1),
        (if i + j - r * (d + 1) ≤ x + y then
          (PowerSeries.coeff x (dunklExpSeries μ₁) * PowerSeries.coeff y (dunklExpSeries μ₂) /
              PowerSeries.coeff (x + y) (dunklExpSeries μ₃)) *
            PowerSeries.coeff (i - x) (gghSeries d a₁) *
            PowerSeries.coeff (j - y) (gghSeries d a₂) *
            PowerSeries.coeff (x + y - (i + j - r * (d + 1))) (gghSeries d a₃)⁻¹
        else 0) =
      ∑ x ∈ (Finset.range (i + 1)).filter (fun x ↦ d + 1 ∣ i - x),
        ∑ y ∈ (Finset.range (j + 1)).filter (fun y ↦ d + 1 ∣ j - y),
          (if i + j - r * (d + 1) ≤ x + y then
            (PowerSeries.coeff x (dunklExpSeries μ₁) * PowerSeries.coeff y (dunklExpSeries μ₂) /
                PowerSeries.coeff (x + y) (dunklExpSeries μ₃)) *
              PowerSeries.coeff (i - x) (gghSeries d a₁) *
              PowerSeries.coeff (j - y) (gghSeries d a₂) *
              PowerSeries.coeff (x + y - (i + j - r * (d + 1))) (gghSeries d a₃)⁻¹
          else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : d + 1 ∣ i - x
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : d + 1 ∣ j - y
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
        simp [coeff_gghSeries d a₂ (j - y), hy]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [coeff_gghSeries d a₁ (i - x), hx]
  rw [hflip]
  refine Finset.sum_nbij' (fun x ↦ (i - x) / (d + 1)) (fun n ↦ i - n * (d + 1)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    rw [Finset.mem_range]
    rcases hx.2 with ⟨n, hn⟩
    have hmul : (d + 1) * n = n * (d + 1) := mul_comm (d + 1) n
    have hni : n * (d + 1) ≤ i := by omega
    rw [hn, mul_comm (d + 1) n, Nat.mul_div_cancel n (Nat.succ_pos d)]
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr hni)
  · intro n hn
    simp only [Finset.mem_range, Finset.mem_filter] at hn ⊢
    have hni : n * (d + 1) ≤ i :=
      (Nat.mul_le_mul_right (d + 1) (Nat.lt_succ_iff.mp hn)).trans (Nat.div_mul_le_self i (d + 1))
    exact ⟨Nat.lt_succ_of_le (Nat.sub_le i _), ⟨n, by rw [Nat.sub_sub_self hni, mul_comm]⟩⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    rcases hx.2 with ⟨n, hn⟩
    have hmul : (d + 1) * n = n * (d + 1) := mul_comm (d + 1) n
    rw [hn, mul_comm (d + 1) n, Nat.mul_div_cancel n (Nat.succ_pos d)]; omega
  · intro n hn
    simp only [Finset.mem_range] at hn
    have hni : n * (d + 1) ≤ i :=
      (Nat.mul_le_mul_right (d + 1) (Nat.lt_succ_iff.mp hn)).trans (Nat.div_mul_le_self i (d + 1))
    rw [Nat.sub_sub_self hni, Nat.mul_div_cancel n (Nat.succ_pos d)]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    rcases hx.2 with ⟨n, hn⟩
    have hmulx : (d + 1) * n = n * (d + 1) := mul_comm (d + 1) n
    have hdivx : (i - x) / (d + 1) = n := by
      rw [hn, mul_comm (d + 1) n, Nat.mul_div_cancel n (Nat.succ_pos d)]
    have hx_eq : x = i - n * (d + 1) := by omega
    rw [hdivx]
    refine Finset.sum_nbij' (fun y ↦ (j - y) / (d + 1)) (fun m ↦ j - m * (d + 1)) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_range] at hy
      rw [Finset.mem_range]
      rcases hy.2 with ⟨m, hm⟩
      have hmuly : (d + 1) * m = m * (d + 1) := mul_comm (d + 1) m
      have hmj : m * (d + 1) ≤ j := by omega
      rw [hm, mul_comm (d + 1) m, Nat.mul_div_cancel m (Nat.succ_pos d)]
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr hmj)
    · intro m hm
      simp only [Finset.mem_range, Finset.mem_filter] at hm ⊢
      have hmj : m * (d + 1) ≤ j :=
        (Nat.mul_le_mul_right (d + 1) (Nat.lt_succ_iff.mp hm)).trans (Nat.div_mul_le_self j (d + 1))
      exact ⟨Nat.lt_succ_of_le (Nat.sub_le j _), ⟨m, by rw [Nat.sub_sub_self hmj, mul_comm]⟩⟩
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_range] at hy
      rcases hy.2 with ⟨m, hm⟩
      have hmuly : (d + 1) * m = m * (d + 1) := mul_comm (d + 1) m
      rw [hm, mul_comm (d + 1) m, Nat.mul_div_cancel m (Nat.succ_pos d)]; omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      have hmj : m * (d + 1) ≤ j :=
        (Nat.mul_le_mul_right (d + 1) (Nat.lt_succ_iff.mp hm)).trans (Nat.div_mul_le_self j (d + 1))
      rw [Nat.sub_sub_self hmj, Nat.mul_div_cancel m (Nat.succ_pos d)]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_range] at hy
      rcases hy.2 with ⟨m, hm⟩
      have hmuly : (d + 1) * m = m * (d + 1) := mul_comm (d + 1) m
      have hdivy : (j - y) / (d + 1) = m := by
        rw [hm, mul_comm (d + 1) m, Nat.mul_div_cancel m (Nat.succ_pos d)]
      have hy_eq : y = j - m * (d + 1) := by omega
      have hni : n * (d + 1) ≤ i := by omega
      have hmj : m * (d + 1) ≤ j := by omega
      rw [hdivy, hx_eq, hy_eq]
      have hsum_xy : (i - n * (d + 1)) + (j - m * (d + 1)) = i + j - (m + n) * (d + 1) := by
        rw [Nat.add_mul]; omega
      have hcond_iff :
          (i + j - r * (d + 1) ≤ (i - n * (d + 1)) + (j - m * (d + 1))) ↔ m + n ≤ r := by
        rw [hsum_xy]
        constructor
        · intro hle'
          have h1 : (m + n) * (d + 1) ≤ r * (d + 1) := by
            have hmn_le : (m + n) * (d + 1) ≤ i + j := by rw [Nat.add_mul]; omega
            omega
          exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos d)
        · intro hmnr
          have h1 : (m + n) * (d + 1) ≤ r * (d + 1) := Nat.mul_le_mul_right (d + 1) hmnr
          omega
      by_cases hmnr : m + n ≤ r
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcond_iff.mpr hmnr) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hmnr h)]
        have hdiff_sub :
            i + j - (m + n) * (d + 1) - (i + j - r * (d + 1)) = (r - m - n) * (d + 1) := by
          rw [Nat.sub_mul, Nat.sub_mul]
          have h1 : (m + n) * (d + 1) ≤ r * (d + 1) := Nat.mul_le_mul_right (d + 1) hmnr
          rw [Nat.add_mul] at h1
          omega
        rw [hsum_xy, coeff_dunklExpSeries, coeff_dunklExpSeries, coeff_dunklExpSeries,
          Nat.sub_sub_self hni, Nat.sub_sub_self hmj, coeff_gghSeries, coeff_gghSeries,
          coeff_gghSeries_inv, hdiff_sub,
          ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_left (d + 1) n) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_left (d + 1) m) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_left (d + 1) (r - m - n)) h),
          Nat.mul_div_cancel n (Nat.succ_pos d),
          Nat.mul_div_cancel m (Nat.succ_pos d),
          Nat.mul_div_cancel (r - m - n) (Nat.succ_pos d)]
        have h1 := dunklFact_ne_zero hμ₁ (i - n * (d + 1))
        have h2 := dunklFact_ne_zero hμ₂ (j - m * (d + 1))
        have h3 := dunklFact_ne_zero hμ₃ (i + j - (m + n) * (d + 1))
        field_simp [h1, h2, h3]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcond_iff.mp h) hmnr),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hmnr)]

/-- **Arbitrary $N$-fold product linearization formula for GGHPS** (Section 4.2, lines 995–1011,
with explicit summation constraint $s_1 + \cdots + s_N \le r$):
$$\prod_{u=1}^N Q_{i_u}^{(d+1)}(x, a_u, \mu_u) =
\sum_{r=0}^{\lfloor (i_1 + \cdots + i_N)/(d+1) \rfloor}
\frac{i_1! \cdots i_N!}{(i_1 + \cdots + i_N - r(d+1))!}
\left(\sum_{\substack{0 \le s_u \le \lfloor i_u/(d+1) \rfloor \\ \sum s_u \le r}}
\frac{a_1^{s_1} \cdots a_N^{s_N} (-a_{N+1})^{r - \sum s_u}}{s_1! \cdots s_N! (r - \sum s_u)!}
\frac{\gamma_{\mu_{N+1}}(\sum i_u - (d+1) \sum s_u)}
{\prod_{u=1}^N \gamma_{\mu_u}(i_u - (d+1)s_u)}\right)
Q_{\sum i_u - r(d+1)}^{(d+1)}(x, a_{N+1}, \mu_{N+1}).$$ -/
theorem prod_gghPoly_eq_sum {K : Type*} [Field K] [CharZero K]
    (d N : ℕ) (idx : Fin N → ℕ) (a : Fin N → K) (a_out : K)
    (μ : Fin N → K) {μ_out : K}
    (hμ_out : ∀ k : ℕ, μ_out + (2 : K)⁻¹ + (k : K) ≠ 0) :
    ∏ u : Fin N, gghPoly d (a u) (μ u) (idx u) =
      ∑ r ∈ Finset.range ((∑ u : Fin N, idx u) / (d + 1) + 1),
        (((∏ u : Fin N, ((idx u)! : K)) /
              (((∑ u : Fin N, idx u) - r * (d + 1))! : K)) *
            ∑ s ∈ Fintype.piFinset (fun u : Fin N ↦ Finset.range (idx u / (d + 1) + 1)),
              if (∑ u : Fin N, s u) ≤ r then
                ((∏ u : Fin N, a u ^ s u) * (-a_out) ^ (r - ∑ u : Fin N, s u) /
                    ((∏ u : Fin N, ((s u)! : K)) * ((r - ∑ u : Fin N, s u)! : K))) *
                  (dunklFact μ_out ((∑ u : Fin N, idx u) - (d + 1) * ∑ u : Fin N, s u) /
                    ∏ u : Fin N, dunklFact (μ u) (idx u - (d + 1) * s u))
              else 0) •
          gghPoly d a_out μ_out ((∑ u : Fin N, idx u) - r * (d + 1)) := by
  have hfactor : ∀ u : Fin N,
      gghPoly d (a u) (μ u) (idx u) =
        ∑ k ∈ Finset.range (idx u / (d + 1) + 1),
          (((idx u)! : K) * a u ^ k / ((k ! : K) * dunklFact (μ u) (idx u - (d + 1) * k))) •
            (Polynomial.X : K[X]) ^ (idx u - (d + 1) * k) := by
    intro u
    rw [gghPoly_eq_sum_monomial, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]; congr 1; ring
  have hprod_expand :
      ∏ u : Fin N, gghPoly d (a u) (μ u) (idx u) =
        ∑ s ∈ Fintype.piFinset (fun u : Fin N ↦ Finset.range (idx u / (d + 1) + 1)),
          ((∏ u : Fin N, ((idx u)! : K)) * (∏ u : Fin N, a u ^ s u) /
              ((∏ u : Fin N, ((s u)! : K)) *
                ∏ u : Fin N, dunklFact (μ u) (idx u - (d + 1) * s u))) •
            (Polynomial.X : K[X]) ^ ((∑ u : Fin N, idx u) - (d + 1) * ∑ u : Fin N, s u) := by
    simp_rw [hfactor]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Fintype.mem_piFinset, Finset.mem_range] at hs
    have hs_le : ∀ u : Fin N, (d + 1) * s u ≤ idx u := fun u ↦ by
      rw [mul_comm]
      exact (Nat.mul_le_mul_right (d + 1) (Nat.lt_succ_iff.mp (hs u))).trans
        (Nat.div_mul_le_self (idx u) (d + 1))
    have hpow_sum :
        (∏ u : Fin N, (Polynomial.X : K[X]) ^ (idx u - (d + 1) * s u)) =
          (Polynomial.X : K[X]) ^ ((∑ u : Fin N, idx u) - (d + 1) * ∑ u : Fin N, s u) := by
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      have hadd_sub :
          ∑ u : Fin N, (idx u - (d + 1) * s u) + ∑ u : Fin N, (d + 1) * s u =
            ∑ u : Fin N, idx u := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hs_le u)
      rw [Finset.mul_sum]
      omega
    have hsmul_prod :
        ∏ u : Fin N,
            (((idx u)! : K) * a u ^ s u /
                (((s u)! : K) * dunklFact (μ u) (idx u - (d + 1) * s u))) •
              (Polynomial.X : K[X]) ^ (idx u - (d + 1) * s u) =
          (∏ u : Fin N,
              ((idx u)! : K) * a u ^ s u /
                (((s u)! : K) * dunklFact (μ u) (idx u - (d + 1) * s u))) •
            ∏ u : Fin N, (Polynomial.X : K[X]) ^ (idx u - (d + 1) * s u) := by
      simp_rw [Polynomial.smul_eq_C_mul]
      rw [Finset.prod_mul_distrib, map_prod]
    rw [hsmul_prod, hpow_sum]
    congr 1
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rw [hprod_expand]
  let S : Finset (Fin N → ℕ) :=
    Fintype.piFinset (fun u : Fin N ↦ Finset.range (idx u / (d + 1) + 1))
  let I : ℕ := ∑ u : Fin N, idx u
  have hX_expand : ∀ s ∈ S,
      ((∏ u : Fin N, ((idx u)! : K)) * (∏ u : Fin N, a u ^ s u) /
          ((∏ u : Fin N, ((s u)! : K)) * ∏ u : Fin N, dunklFact (μ u) (idx u - (d + 1) * s u))) •
        (Polynomial.X : K[X]) ^ (I - (d + 1) * ∑ u : Fin N, s u) =
      ∑ r ∈ Finset.range (I / (d + 1) + 1),
        if (∑ u : Fin N, s u) ≤ r then
          (((∏ u : Fin N, ((idx u)! : K)) / ((I - r * (d + 1))! : K)) *
            ((∏ u : Fin N, a u ^ s u) * (-a_out) ^ (r - ∑ u : Fin N, s u) /
                ((∏ u : Fin N, ((s u)! : K)) * ((r - ∑ u : Fin N, s u)! : K))) *
              (dunklFact μ_out (I - (d + 1) * ∑ u : Fin N, s u) /
                ∏ u : Fin N, dunklFact (μ u) (idx u - (d + 1) * s u))) •
            gghPoly d a_out μ_out (I - r * (d + 1))
        else 0 := by
    intro s hs
    simp only [S, Fintype.mem_piFinset, Finset.mem_range] at hs
    set M := I - (d + 1) * ∑ u : Fin N, s u
    have hs_sum_le : (d + 1) * ∑ u : Fin N, s u ≤ I := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [mul_comm]
      exact (Nat.mul_le_mul_right (d + 1) (Nat.lt_succ_iff.mp (hs u))).trans
        (Nat.div_mul_le_self (idx u) (d + 1))
    have hs_div : ∑ u : Fin N, s u ≤ I / (d + 1) := by
      exact (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr (by rw [mul_comm]; exact hs_sum_le)
    have hinv := monomial_eq_sum_gghPoly d a_out hμ_out M
    have hdM : dunklFact μ_out M ≠ 0 := dunklFact_ne_zero hμ_out M
    have hXM : (Polynomial.X : K[X]) ^ M =
        dunklFact μ_out M • ∑ k ∈ Finset.range (M / (d + 1) + 1),
          ((-a_out) ^ k / ((k ! : K) * ((M - (d + 1) * k)! : K))) •
            gghPoly d a_out μ_out (M - (d + 1) * k) := by
      rw [← hinv, smul_smul, mul_inv_cancel₀ hdM, one_smul]
    rw [hXM, smul_smul, Finset.smul_sum]
    have hsum_nbij :
        ∑ k ∈ Finset.range (M / (d + 1) + 1),
          ((∏ u : Fin N, ((idx u)! : K)) * (∏ u : Fin N, a u ^ s u) /
              ((∏ u : Fin N, ((s u)! : K)) *
                ∏ u : Fin N, dunklFact (μ u) (idx u - (d + 1) * s u)) *
            dunklFact μ_out M) •
            (((-a_out) ^ k / ((k ! : K) * ((M - (d + 1) * k)! : K))) •
              gghPoly d a_out μ_out (M - (d + 1) * k)) =
        ∑ r ∈ (Finset.range (I / (d + 1) + 1)).filter (fun r ↦ ∑ u : Fin N, s u ≤ r),
          (((∏ u : Fin N, ((idx u)! : K)) / ((I - r * (d + 1))! : K)) *
            ((∏ u : Fin N, a u ^ s u) * (-a_out) ^ (r - ∑ u : Fin N, s u) /
                ((∏ u : Fin N, ((s u)! : K)) * ((r - ∑ u : Fin N, s u)! : K))) *
              (dunklFact μ_out M / ∏ u : Fin N, dunklFact (μ u) (idx u - (d + 1) * s u))) •
            gghPoly d a_out μ_out (I - r * (d + 1)) := by
      have hM_div : M / (d + 1) = I / (d + 1) - ∑ u : Fin N, s u :=
        Nat.sub_mul_div I (d + 1) (∑ u : Fin N, s u)
      refine Finset.sum_nbij' (fun k ↦ k + ∑ u : Fin N, s u) (fun r ↦ r - ∑ u : Fin N, s u)
        ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range, Finset.mem_filter] at hk ⊢
        rw [hM_div] at hk
        exact ⟨by omega, by omega⟩
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        rw [Finset.mem_range, hM_div]
        omega
      · intro k _; simp
      · intro r hr
        simp only [Finset.mem_filter] at hr
        exact Nat.sub_add_cancel hr.2
      · intro k _
        rw [smul_smul, Nat.add_sub_cancel]
        have hM_sub : M - (d + 1) * k = I - (k + ∑ u : Fin N, s u) * (d + 1) := by
          dsimp [M]
          have h1 : (k + ∑ u : Fin N, s u) * (d + 1) =
              (d + 1) * ∑ u : Fin N, s u + (d + 1) * k := by
            ring
          omega
        rw [hM_sub]
        congr 1; ring
    rw [hsum_nbij, Finset.sum_filter]
  rw [Finset.sum_congr rfl hX_expand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs
  · congr 1; ring
  · rw [mul_zero, zero_smul]

end Section4_2

/-! ### Section 4.3: Generalized Hermite Polynomials -/

section Section4_3

/-- Normalized generalized Hermite polynomials (Section 4.3, line 1030):
$$\widehat{H}_n^\mu(x) = \frac{\gamma_\mu(n)}{n! \lfloor n/2 \rfloor!} H_n^\mu(x).$$ -/
@[expose] def normGenHermitePoly {K : Type*} [Field K] [CharZero K] (μ : K) (n : ℕ) : K[X] :=
  (dunklFact μ n / ((n ! : K) * ((n / 2)! : K))) • genHermitePoly μ n

theorem normGenHermitePoly_def {K : Type*} [Field K] [CharZero K] (μ : K) (n : ℕ) :
    normGenHermitePoly μ n =
      (dunklFact μ n / ((n ! : K) * ((n / 2)! : K))) • genHermitePoly μ n :=
  rfl

private lemma pochhammer_add_gh {R : Type*} [CommRing R] (a : R) (q m : ℕ) :
    pochhammer a (q + m) = pochhammer a q * pochhammer (a + (q : R)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [← Nat.add_assoc, pochhammer_succ_right, pochhammer_succ_right, ih, Nat.cast_add]
      ring

private lemma dunklFact_ratio_even {K : Type*} [Field K] [CharZero K]
    (μ₁ μ₂ : K) (hμ₂ : ∀ r : ℕ, μ₂ + (2 : K)⁻¹ + (r : K) ≠ 0) (k n : ℕ) :
    dunklFact μ₁ (2 * k) / dunklFact μ₂ (2 * (k + n)) =
      ((k ! : K) / ((4 : K) ^ n * ((k + n)! : K))) *
        (pochhammer (μ₁ + (2 : K)⁻¹) k / pochhammer (μ₂ + (2 : K)⁻¹) (k + n)) := by
  rw [dunklFact_two_mul, dunklFact_two_mul]
  have h2k : (2 : K) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h4n : (4 : K) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac : ((k + n)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (k + n).factorial_ne_zero
  have hp2 : pochhammer (μ₂ + (2 : K)⁻¹) (k + n) ≠ 0 := pochhammer_ne_zero hμ₂ (k + n)
  have hpow4 : (2 : K) ^ (2 * (k + n)) = (2 : K) ^ (2 * k) * (4 : K) ^ n := by
    rw [mul_add, pow_add, show (4 : K) = (2 : K) ^ 2 by norm_num, ← pow_mul]
  rw [hpow4]
  field_simp [h2k, h4n, hfac, hp2]

private lemma dunklFact_ratio_odd {K : Type*} [Field K] [CharZero K]
    (μ₁ μ₂ : K) (hμ₂ : ∀ r : ℕ, μ₂ + (2 : K)⁻¹ + (r : K) ≠ 0) (k n : ℕ) :
    dunklFact μ₁ (2 * k + 1) / dunklFact μ₂ (2 * (k + n) + 1) =
      ((k ! : K) / ((4 : K) ^ n * ((k + n)! : K))) *
        (pochhammer (μ₁ + (2 : K)⁻¹) (k + 1) / pochhammer (μ₂ + (2 : K)⁻¹) (k + n + 1)) := by
  rw [dunklFact_two_mul_add_one, dunklFact_two_mul_add_one]
  have h2k : (2 : K) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h4n : (4 : K) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac : ((k + n)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (k + n).factorial_ne_zero
  have hp2 : pochhammer (μ₂ + (2 : K)⁻¹) (k + n + 1) ≠ 0 := pochhammer_ne_zero hμ₂ (k + n + 1)
  have hpow4 : (2 : K) ^ (2 * (k + n) + 1) = (2 : K) ^ (2 * k + 1) * (4 : K) ^ n := by
    rw [show 2 * (k + n) + 1 = (2 * k + 1) + 2 * n by omega, pow_add,
      show (4 : K) = (2 : K) ^ 2 by norm_num, ← pow_mul]
  rw [hpow4]
  field_simp [h2k, h4n, hfac, hp2]

private lemma dunklFact_ratio_shift {K : Type*} [Field K] [CharZero K]
    (μ₁ μ₂ : K) (hμ₂ : ∀ r : ℕ, μ₂ + (2 : K)⁻¹ + (r : K) ≠ 0) (m j : ℕ) :
    dunklFact μ₁ m / dunklFact μ₂ (m + 2 * j) =
      (((m / 2)! : K) / ((4 : K) ^ j * ((m / 2 + j)! : K))) *
        (pochhammer (μ₁ + (2 : K)⁻¹) ((m + 1) / 2) /
          pochhammer (μ₂ + (2 : K)⁻¹) ((m + 1) / 2 + j)) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k, show 2 * k + 2 * j = 2 * (k + j) by omega, show (2 * k) / 2 = k by omega,
      show (2 * k + 1) / 2 = k by omega]
    exact dunklFact_ratio_even μ₁ μ₂ hμ₂ k j
  · rw [show 2 * k + 1 + 2 * j = 2 * (k + j) + 1 by omega, show (2 * k + 1) / 2 = k by omega,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega, show k + 1 + j = k + j + 1 by omega]
    exact dunklFact_ratio_odd μ₁ μ₂ hμ₂ k j

private lemma dunklFact_ratio_same_gh {K : Type*} [Field K] [CharZero K]
    (μ₁ μ₂ : K) (hμ₂ : ∀ r : ℕ, μ₂ + (2 : K)⁻¹ + (r : K) ≠ 0) (n : ℕ) :
    dunklFact μ₁ n / dunklFact μ₂ n =
      pochhammer (μ₁ + (2 : K)⁻¹) ((n + 1) / 2) / pochhammer (μ₂ + (2 : K)⁻¹) ((n + 1) / 2) := by
  rcases Nat.even_or_odd n with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · have h2p : p + p = 2 * p := by omega
    rw [h2p, dunklFact_two_mul, dunklFact_two_mul, show (2 * p + 1) / 2 = p by omega]
    have h2pow : (2 : K) ^ (2 * p) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hfac : (p ! : K) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
    have hpoch2 : pochhammer (μ₂ + (2 : K)⁻¹) p ≠ 0 := pochhammer_ne_zero hμ₂ p
    field_simp [h2pow, hfac, hpoch2]
  · rw [dunklFact_two_mul_add_one, dunklFact_two_mul_add_one,
      show (2 * p + 1 + 1) / 2 = p + 1 by omega]
    have h2pow : (2 : K) ^ (2 * p + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hfac : (p ! : K) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
    have hpoch2 : pochhammer (μ₂ + (2 : K)⁻¹) (p + 1) ≠ 0 := pochhammer_ne_zero hμ₂ (p + 1)
    field_simp [h2pow, hfac, hpoch2]

private lemma chuVandermonde_choose {K : Type*} [Field K] [CharZero K] (γ δ : K)
    (hδ : ∀ r : ℕ, δ + (r : K) ≠ 0) (i : ℕ) :
    ∑ m ∈ Finset.range (i + 1),
      (-1 : K) ^ (i - m) * (i.choose m : K) * (pochhammer γ m / pochhammer δ m) =
      (-1 : K) ^ i * (pochhammer (δ - γ) i / pochhammer δ i) := by
  induction i generalizing γ δ with
  | zero => simp
  | succ i ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pochhammer_zero,
        div_one]
      have hsplit :
          ∑ m ∈ Finset.range (i + 1),
              (-1 : K) ^ (i + 1 - (m + 1)) * ((i + 1).choose (m + 1) : K) *
                (pochhammer γ (m + 1) / pochhammer δ (m + 1)) =
            (∑ m ∈ Finset.range (i + 1),
              (-1 : K) ^ (i + 1 - (m + 1)) * (i.choose (m + 1) : K) *
                (pochhammer γ (m + 1) / pochhammer δ (m + 1))) +
            (∑ m ∈ Finset.range (i + 1),
              (-1 : K) ^ (i - m) * (i.choose m : K) *
                (pochhammer γ (m + 1) / pochhammer δ (m + 1))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Nat.choose_succ_succ i m, Nat.cast_add, Nat.succ_sub_succ]
        ring
      have hrearr :
          (∑ m ∈ Finset.range (i + 1),
              (-1 : K) ^ (i + 1 - (m + 1)) * ((i + 1).choose (m + 1) : K) *
                (pochhammer γ (m + 1) / pochhammer δ (m + 1))) +
            (-1 : K) ^ (i + 1) =
          ((-1 : K) ^ (i + 1) +
            ∑ m ∈ Finset.range (i + 1),
              (-1 : K) ^ (i + 1 - (m + 1)) * (i.choose (m + 1) : K) *
                (pochhammer γ (m + 1) / pochhammer δ (m + 1))) +
          ∑ m ∈ Finset.range (i + 1),
            (-1 : K) ^ (i - m) * (i.choose m : K) *
              (pochhammer γ (m + 1) / pochhammer δ (m + 1)) := by
        rw [hsplit]; ring
      rw [hrearr]
      have hfirst :
          (-1 : K) ^ (i + 1) +
            ∑ m ∈ Finset.range (i + 1),
              (-1 : K) ^ (i + 1 - (m + 1)) * (i.choose (m + 1) : K) *
                (pochhammer γ (m + 1) / pochhammer δ (m + 1)) =
          - ∑ m ∈ Finset.range (i + 1),
            (-1 : K) ^ (i - m) * (i.choose m : K) * (pochhammer γ m / pochhammer δ m) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have hlast : (-1 : K) ^ (i + 1 - (i + 1)) * (i.choose (i + 1) : K) *
            (pochhammer γ (i + 1) / pochhammer δ (i + 1)) = 0 := by
          simp
        rw [hlast, add_zero]
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pochhammer_zero,
          div_one]
        rw [add_comm ((-1 : K) ^ (i + 1)), neg_add]
        refine congr_arg₂ (· + ·) ?_ (by rw [_root_.pow_succ']; ring)
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        simp only [Finset.mem_range] at hm
        have hpow : (-1 : K) ^ (i + 1 - (m + 1)) = - ((-1 : K) ^ (i - (m + 1))) := by
          have hexp : i + 1 - (m + 1) = (i - (m + 1)) + 1 := by omega
          rw [hexp, _root_.pow_succ']
          ring
        rw [hpow]
        ring
      have hsecond :
          ∑ m ∈ Finset.range (i + 1),
              (-1 : K) ^ (i - m) * (i.choose m : K) *
                (pochhammer γ (m + 1) / pochhammer δ (m + 1)) =
            (γ / δ) * ∑ m ∈ Finset.range (i + 1),
              (-1 : K) ^ (i - m) * (i.choose m : K) *
                (pochhammer (γ + 1) m / pochhammer (δ + 1) m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [pochhammer_succ_left γ m, pochhammer_succ_left δ m]
        ring
      have hδ_shift : ∀ r : ℕ, (δ + 1) + (r : K) ≠ 0 := fun r ↦ by
        have h := hδ (1 + r)
        push_cast at h
        rwa [← add_assoc] at h
      rw [hfirst, hsecond, ih γ δ hδ, ih (γ + 1) (δ + 1) hδ_shift]
      have hdiff1 : (δ + 1) - (γ + 1) = δ - γ := by ring
      have hpoch_rel : δ * pochhammer (δ + 1) i = pochhammer δ i * (δ + ↑i) := by
        rw [← pochhammer_succ_left, ← pochhammer_succ_right]
      rw [hdiff1, pochhammer_succ_right δ i, pochhammer_succ_right (δ - γ) i, ← hpoch_rel]
      have hδ0 : δ ≠ 0 := by simpa using hδ 0
      have hδi : pochhammer (δ + 1) i ≠ 0 := pochhammer_ne_zero hδ_shift i
      have hδi0 : pochhammer δ i ≠ 0 := pochhammer_ne_zero hδ i
      have hδri : δ + (i : K) ≠ 0 := hδ i
      rw [_root_.pow_succ']
      field_simp [hδ0, hδi, hδi0, hδri]
      rw [hpoch_rel]
      ring

private lemma pochhammer_chu_sum_shift {K : Type*} [Field K] [CharZero K]
    (μ₁ μ₂ : K) (hμ₂ : ∀ r : ℕ, μ₂ + (2 : K)⁻¹ + (r : K) ≠ 0) (q i : ℕ) :
    ∑ k ∈ Finset.range (i + 1),
      (pochhammer (μ₁ + (2 : K)⁻¹) (q + i - k) / pochhammer (μ₂ + (2 : K)⁻¹) (q + i - k)) *
        ((1 : K) ^ (i - k) / ((i - k)! : K)) * ((-1 : K) ^ k / (k ! : K)) =
      ((-1 : K) ^ i / (i ! : K)) *
        (pochhammer (μ₁ + (2 : K)⁻¹) q / pochhammer (μ₂ + (2 : K)⁻¹) (q + i)) *
        pochhammer (μ₂ - μ₁) i := by
  have hshift :
      ∑ k ∈ Finset.range (i + 1),
        (pochhammer (μ₁ + (2 : K)⁻¹) (q + i - k) / pochhammer (μ₂ + (2 : K)⁻¹) (q + i - k)) *
          ((1 : K) ^ (i - k) / ((i - k)! : K)) * ((-1 : K) ^ k / (k ! : K)) =
      ((i ! : K)⁻¹) *
        (pochhammer (μ₁ + (2 : K)⁻¹) q / pochhammer (μ₂ + (2 : K)⁻¹) q) *
        ∑ m ∈ Finset.range (i + 1),
          (-1 : K) ^ (i - m) * (i.choose m : K) *
            (pochhammer (μ₁ + (2 : K)⁻¹ + (q : K)) m /
              pochhammer (μ₂ + (2 : K)⁻¹ + (q : K)) m) := by
    rw [← Finset.sum_flip, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_range] at hm
    have hmi : m ≤ i := Nat.lt_succ_iff.mp hm
    have hq_sub : q + i - (i - m) = q + m := by omega
    rw [Nat.sub_sub_self hmi, hq_sub, one_pow]
    have hq2_ne : pochhammer (μ₂ + (2 : K)⁻¹) q ≠ 0 := pochhammer_ne_zero hμ₂ q
    have hqm2_ne : pochhammer (μ₂ + (2 : K)⁻¹ + (q : K)) m ≠ 0 :=
      pochhammer_ne_zero (fun r ↦ by
        rw [add_assoc, ← Nat.cast_add]; exact hμ₂ (q + r)) m
    have hifac : (i ! : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    have hmfac : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have himfac : ((i - m)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (i - m).factorial_ne_zero
    have hch_ne : (i.choose m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmi).ne'
    have hchoose : (i.choose m : K) * ((m ! : K) * ((i - m)! : K)) = (i ! : K) := by
      have hnat : i.choose m * (m ! * (i - m)!) = i ! := by
        rw [← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial hmi
      exact_mod_cast hnat
    rw [pochhammer_add_gh, pochhammer_add_gh, ← hchoose]
    field_simp [hq2_ne, hqm2_ne, hifac, hmfac, himfac, hch_ne]
  have hchu := chuVandermonde_choose (μ₁ + (2 : K)⁻¹ + (q : K)) (μ₂ + (2 : K)⁻¹ + (q : K))
    (fun r ↦ by rw [add_assoc, ← Nat.cast_add]; exact hμ₂ (q + r)) i
  rw [hshift, hchu]
  have hdiff : (μ₂ + (2 : K)⁻¹ + (q : K)) - (μ₁ + (2 : K)⁻¹ + (q : K)) = μ₂ - μ₁ := by ring
  have hq2_ne : pochhammer (μ₂ + (2 : K)⁻¹) q ≠ 0 := pochhammer_ne_zero hμ₂ q
  have hqi2_ne : pochhammer (μ₂ + (2 : K)⁻¹ + (q : K)) i ≠ 0 :=
    pochhammer_ne_zero (fun r ↦ by rw [add_assoc, ← Nat.cast_add]; exact hμ₂ (q + r)) i
  rw [hdiff, pochhammer_add_gh]
  field_simp [hq2_ne, hqi2_ne]

private lemma connCoeff_genHermitePoly_eq_ggh {K : Type*} [Field K] [CharZero K]
    {μ₁ μ₂ : K} (hμ₁ : ∀ r : ℕ, μ₁ + (2 : K)⁻¹ + (r : K) ≠ 0)
    {m n : ℕ} (hm : m ≤ n) :
    connCoeff (genHermitePoly μ₁) (genHermitePoly μ₂) m n =
      connCoeff (gghPoly 1 (-1 : K) μ₁) (gghPoly 1 (-1 : K) μ₂) m n := by
  have hpoly : genHermitePoly μ₂ n =
      ∑ j ∈ Finset.range (n + 1),
        connCoeff (gghPoly 1 (-1 : K) μ₁) (gghPoly 1 (-1 : K) μ₂) j n •
          genHermitePoly μ₁ j := by
    have hexp := eq_sum_connCoeff (isPolynomialSet_gghPoly 1 (-1 : K) hμ₁)
      (natDegree_gghPoly_le 1 (-1 : K) μ₂ n)
    have hcomp := congr_arg (fun p : K[X] ↦ p.comp (Polynomial.C (2 : K) * Polynomial.X)) hexp
    rw [Polynomial.sum_comp] at hcomp
    change genHermitePoly μ₂ n = _ at hcomp
    rw [hcomp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.mul_comp,
      Polynomial.C_comp]
    rfl
  exact (connCoeff_unique (isPolynomialSet_genHermitePoly hμ₁) hpoly m hm).symm

/-- **Proposition 4.3 (unnormalized connection coefficients, general field)**:
for any characteristic-zero field $K$ and parameters $\mu_1, \mu_2 \notin -1/2 - \mathbb{N}$,
$$C_{n - 2k}(n) = \frac{(-1)^k}{k!} \frac{n!}{(n - 2k)!}
\frac{4^k \lfloor n/2 \rfloor!}{\lfloor n/2 - k \rfloor!}
\frac{\gamma_{\mu_1}(n - 2k)}{\gamma_{\mu_2}(n)} (\mu_2 - \mu_1)_k.$$
Notice that this strictly generalizes the real-parameter hypothesis $-1/2 < \mu_1 < \mu_2$ of the
paper! -/
theorem connCoeff_genHermitePoly {K : Type*} [Field K] [CharZero K]
    {μ₁ μ₂ : K}
    (hμ₁ : ∀ r : ℕ, μ₁ + (2 : K)⁻¹ + (r : K) ≠ 0)
    (hμ₂ : ∀ r : ℕ, μ₂ + (2 : K)⁻¹ + (r : K) ≠ 0)
    {n k : ℕ} (hk : k ≤ n / 2) :
    connCoeff (genHermitePoly μ₁) (genHermitePoly μ₂) (n - 2 * k) n =
      ((-1 : K) ^ k / (k ! : K)) * ((n ! : K) / ((n - 2 * k)! : K)) *
        (4 : K) ^ k * (((n / 2)! : K) / (((n / 2 - k)! : K))) *
        (dunklFact μ₁ (n - 2 * k) / dunklFact μ₂ n) * pochhammer (μ₂ - μ₁) k := by
  rw [connCoeff_genHermitePoly_eq_ggh hμ₁ (Nat.sub_le n (2 * k)),
    show 2 * k = k * (1 + 1) by omega,
    gghPoly_connCoeff_eq_sum 1 (-1 : K) (-1 : K) hμ₁ hμ₂ (by simpa [one_add_one_eq_two] using hk)]
  have hm_eq : n - k * (1 + 1) = n - 2 * k := by omega
  rw [hm_eq, show (-(-1 : K)) = (1 : K) by ring]
  set m := n - 2 * k
  have hm2k : n = m + 2 * k := by omega
  have hsum_eq :
      ∑ r ∈ Finset.range (k + 1),
        (dunklFact μ₁ (n - r * (1 + 1)) / dunklFact μ₂ (n - r * (1 + 1))) *
          ((1 : K) ^ (k - r) / ((k - r)! : K)) * ((-1 : K) ^ r / (r ! : K)) =
      ∑ r ∈ Finset.range (k + 1),
        (pochhammer (μ₁ + (2 : K)⁻¹) ((m + 1) / 2 + k - r) /
            pochhammer (μ₂ + (2 : K)⁻¹) ((m + 1) / 2 + k - r)) *
          ((1 : K) ^ (k - r) / ((k - r)! : K)) * ((-1 : K) ^ r / (r ! : K)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Finset.mem_range] at hr
    have hrk : r ≤ k := Nat.lt_succ_iff.mp hr
    have hn_r : n - r * (1 + 1) = m + 2 * (k - r) := by omega
    have hdiv_arg : (m + 2 * (k - r) + 1) / 2 = (m + 1) / 2 + k - r := by omega
    rw [hn_r, dunklFact_ratio_same_gh μ₁ μ₂ hμ₂ (m + 2 * (k - r)), hdiv_arg]
  rw [hsum_eq, pochhammer_chu_sum_shift μ₁ μ₂ hμ₂ ((m + 1) / 2) k]
  have hrat := dunklFact_ratio_shift μ₁ μ₂ hμ₂ m k
  rw [← hm2k] at hrat
  have h4k : (4 : K) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac_m : ((m / 2)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (m / 2).factorial_ne_zero
  have hfac_mk : ((m / 2 + k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (m / 2 + k).factorial_ne_zero
  have hn_div2 : n / 2 = m / 2 + k := by omega
  rw [hrat, hn_div2, Nat.add_sub_cancel]
  change ((n ! : K) / (m ! : K)) *
      (((-1 : K) ^ k / (k ! : K)) *
        (pochhammer (μ₁ + (2 : K)⁻¹) ((m + 1) / 2) /
          pochhammer (μ₂ + (2 : K)⁻¹) ((m + 1) / 2 + k)) *
        pochhammer (μ₂ - μ₁) k) =
    ((-1 : K) ^ k / (k ! : K)) * ((n ! : K) / (m ! : K)) *
      (4 : K) ^ k * (((m / 2 + k)! : K) / ((m / 2)! : K)) *
      ((((m / 2)! : K) / ((4 : K) ^ k * ((m / 2 + k)! : K))) *
        (pochhammer (μ₁ + (2 : K)⁻¹) ((m + 1) / 2) /
          pochhammer (μ₂ + (2 : K)⁻¹) ((m + 1) / 2 + k))) *
      pochhammer (μ₂ - μ₁) k
  field_simp [h4k, hfac_m, hfac_mk]

/-- Real-parameter specialization of `connCoeff_genHermitePoly` under the paper's standing
hypothesis $-1/2 < \mu_1 < \mu_2$. -/
theorem connCoeff_genHermitePoly_real {μ₁ μ₂ : ℝ} (hμ₁ : -1 / 2 < μ₁) (hμ₁₂ : μ₁ < μ₂)
    {n k : ℕ} (hk : k ≤ n / 2) :
    connCoeff (genHermitePoly μ₁) (genHermitePoly μ₂) (n - 2 * k) n =
      ((-1 : ℝ) ^ k / (k ! : ℝ)) * ((n ! : ℝ) / ((n - 2 * k)! : ℝ)) *
        (4 : ℝ) ^ k * (((n / 2)! : ℝ) / (((n / 2 - k)! : ℝ))) *
        (dunklFact μ₁ (n - 2 * k) / dunklFact μ₂ n) * pochhammer (μ₂ - μ₁) k :=
  connCoeff_genHermitePoly
    (fun r ↦ by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith)
    (fun r ↦ by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith)
    hk

/-- **Proposition 4.3** (Eq. 4.9, `\label{conction gener hermite}`, general field):
$$\widehat{H}_n^{\mu_2}(x) =
  \sum_{k=0}^{\lfloor n/2 \rfloor} \frac{(-1)^k 4^k}{k!} (\mu_2 - \mu_1)_k
  \widehat{H}_{n-2k}^{\mu_1}(x)$$
over any characteristic-zero field $K$ with $\mu_1, \mu_2 \notin -1/2 - \mathbb{N}$. -/
theorem normGenHermitePoly_conn {K : Type*} [Field K] [CharZero K]
    {μ₁ μ₂ : K}
    (hμ₁ : ∀ r : ℕ, μ₁ + (2 : K)⁻¹ + (r : K) ≠ 0)
    (hμ₂ : ∀ r : ℕ, μ₂ + (2 : K)⁻¹ + (r : K) ≠ 0)
    (n : ℕ) :
    normGenHermitePoly μ₂ n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (((-1 : K) ^ k * (4 : K) ^ k / (k ! : K)) * pochhammer (μ₂ - μ₁) k) •
          normGenHermitePoly μ₁ (n - 2 * k) := by
  have hexp := eq_sum_connCoeff (isPolynomialSet_genHermitePoly hμ₁)
    (natDegree_genHermitePoly_le μ₂ n)
  have hfilter :
      ∑ m ∈ Finset.range (n + 1),
        connCoeff (genHermitePoly μ₁) (genHermitePoly μ₂) m n • genHermitePoly μ₁ m =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ 2 ∣ n - m),
        connCoeff (genHermitePoly μ₁) (genHermitePoly μ₂) m n • genHermitePoly μ₁ m := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_range] at hm
    split_ifs with h2
    · rfl
    · rw [connCoeff_genHermitePoly_eq_ggh hμ₁ (Nat.lt_succ_iff.mp hm),
        gghPoly_connCoeff_eq_zero_of_not_dvd 1 (-1 : K) (-1 : K) hμ₁ hμ₂
          (fun h ↦ h2 (by simpa [one_add_one_eq_two] using h.2)),
        zero_smul]
  have hreindex :
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ 2 ∣ n - m),
        connCoeff (genHermitePoly μ₁) (genHermitePoly μ₂) m n • genHermitePoly μ₁ m =
      ∑ k ∈ Finset.range (n / 2 + 1),
        connCoeff (genHermitePoly μ₁) (genHermitePoly μ₂) (n - 2 * k) n •
          genHermitePoly μ₁ (n - 2 * k) := by
    refine Finset.sum_nbij' (fun m ↦ (n - m) / 2) (fun k ↦ n - 2 * k) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      omega
    · intro k hk
      simp only [Finset.mem_range, Finset.mem_filter] at hk ⊢
      exact ⟨by omega, ⟨k, by omega⟩⟩
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      have hsub : n - 2 * ((n - m) / 2) = m := by omega
      rw [hsub]
  rw [normGenHermitePoly_def, hexp, hfilter, hreindex, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_range] at hk
  have hkn : k ≤ n / 2 := Nat.lt_succ_iff.mp hk
  rw [normGenHermitePoly_def, smul_smul, smul_smul, connCoeff_genHermitePoly hμ₁ hμ₂ hkn]
  congr 1
  have hnfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hnd2fac : ((n / 2)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n / 2).factorial_ne_zero
  have hsubfac : ((n - 2 * k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - 2 * k).factorial_ne_zero
  have hsubd2fac : (((n / 2 - k)! : K)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (n / 2 - k).factorial_ne_zero
  have hkfac : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hd2 : dunklFact μ₂ n ≠ 0 := dunklFact_ne_zero hμ₂ n
  have hdiv_eq : (n - 2 * k) / 2 = n / 2 - k := by omega
  rw [hdiv_eq]
  field_simp [hnfac, hnd2fac, hsubfac, hsubd2fac, hkfac, hd2]

/-- **Proposition 4.3** (Eq. 4.9, `\label{conction gener hermite}`, real parameters):
$$\widehat{H}_n^{\mu_2}(x) =
  \sum_{k=0}^{\lfloor n/2 \rfloor} \frac{(-1)^k 4^k}{k!} (\mu_2 - \mu_1)_k
  \widehat{H}_{n-2k}^{\mu_1}(x)$$
for $\mu_2 > \mu_1 > -1/2$. -/
theorem normGenHermitePoly_conn_real {μ₁ μ₂ : ℝ} (hμ₁ : -1 / 2 < μ₁) (hμ₁₂ : μ₁ < μ₂)
    (n : ℕ) :
    normGenHermitePoly μ₂ n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (((-1 : ℝ) ^ k * (4 : ℝ) ^ k / (k ! : ℝ)) * pochhammer (μ₂ - μ₁) k) •
          normGenHermitePoly μ₁ (n - 2 * k) :=
  normGenHermitePoly_conn
    (fun r ↦ by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith)
    (fun r ↦ by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith)
    n

end Section4_3

end Papers.arxiv_2301_13643
